#!/usr/bin/env bash
# verify_all.sh: 4-gate Lean 4.37.0 verification for ProbCombCLT.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--skip-build | --build-only]

Runs the 4-gate Lean 4.37.0 verification suite for ProbCombCLT:
  Gate 1  Static hygiene on all 18 .lean files (module headers, zero sorry/admit/unsafe/custom axioms)
  Gate 2  Strict compilation via `lake build --wfail`
  Gate 3  Independent kernel replay via `lake env leanchecker` on ProbCombCLT and Audit
  Gate 4  Axiom audit on all 85 headline declarations in Audit.lean ([propext, Classical.choice, Quot.sound])

Options:
  --skip-build   Skip Gate 2 and audit existing build artifacts
  --build-only   Stop after Gate 2 (hygiene + strict build)
  -h, --help     Show this help message
EOF
}

SKIP_BUILD=0
BUILD_ONLY=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"
export PATH="$HOME/.elan/bin:$PATH"

command -v lake >/dev/null || {
  echo "lake not found. Install elan (https://github.com/leanprover/elan) first." >&2
  exit 1
}

echo "=== Gate 1: Static hygiene and module headers ==="
LEAN_FILES=()
while IFS= read -r f; do
  LEAN_FILES+=("$f")
done < <(find ProbCombCLT.lean Audit.lean ProbCombCLT -name '*.lean' | LC_ALL=C sort)

if [[ "${#LEAN_FILES[@]}" -ne 18 ]]; then
  echo "FAIL: expected 18 .lean files, found ${#LEAN_FILES[@]}" >&2
  exit 1
fi

python3 - "${LEAN_FILES[@]}" <<'PY'
import re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|skipKernelTC)\b|@\[extern|^\s*(unsafe|axiom)\b", re.M)
for path in sys.argv[1:]:
    text = open(path, encoding="utf-8").read()
    first = text.splitlines()[0] if text.splitlines() else ""
    if first != "module":
        sys.exit(f"FAIL: {path} missing leading 'module' header")
    code = strip_lean_comments(text)
    m = FORBIDDEN.search(code)
    if m:
        sys.exit(f"FAIL: forbidden token {m.group(0)!r} in {path}")
PY
echo "  PASS: All ${#LEAN_FILES[@]} files start with 'module' and contain zero forbidden tokens."

if command -v ruby >/dev/null 2>&1; then
  ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed cleanly."
elif python3 -c 'import yaml' 2>/dev/null; then
  python3 -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed cleanly."
fi

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Gate 2: Strict build (lake build --wfail) ==="
  lake build --wfail
  echo "  PASS: lake build --wfail succeeded with 0 errors and 0 warnings."
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
  echo "Build-only mode complete (Gates 1-2 passed)."
  exit 0
fi

echo "=== Gate 3: Independent kernel replay (leanchecker) ==="
lake env leanchecker ProbCombCLT
lake env leanchecker Audit
echo "  PASS: leanchecker verified ProbCombCLT and Audit cleanly."

echo "=== Gate 4: Axiom audit (Audit.lean) ==="
AUDIT_OUT="$(lake env lean Audit.lean 2>&1)"
python3 - "$AUDIT_OUT" <<'PY'
import re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]+)\]", out, flags=re.S)
if len(matches) != 85:
    sys.exit(f"FAIL: expected 85 audited declarations, saw {len(matches)}")
bad = []
for decl, ax_str in matches:
    axs = [a.strip() for a in ax_str.split(",") if a.strip()]
    extra = [a for a in axs if a not in allowed]
    if extra:
        bad.append((decl, extra))
if bad:
    for decl, extra in bad:
        print(f"FAIL: non-standard axioms {extra} in {decl}", file=sys.stderr)
    sys.exit(1)
print("  PASS: All 85/85 audited declarations depend strictly on [propext, Classical.choice, Quot.sound].")
PY
echo "ALL 4 GATES PASSED."
