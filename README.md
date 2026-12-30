# ProbCombCLT

**James Kurz** · Independent Researcher · `james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

![ProbCombCLT: Reusable Lean 4.37.0 Library for Probabilistic Combinatorics and CLTs](assets/social-preview.png)

Formalizing limit theorems in random graph theory and probabilistic combinatorics usually stalls on the same reusable infrastructure: converting falling-factorial moment expansions into Gaussian central moments, turning weak convergence into sharp concentration-interval widths, passing error terms through Slutsky perturbations, and managing discrete entropy or multi-level asymptotic parameter chains.

`ProbCombCLT` packages that reusable core as a standalone Lean 4.37.0 + Mathlib library (`18` `module`-headed `.lean` files, `4,489` lines, `349` theorems and lemmas, zero `sorry`). Every one of the `85` audited headline declarations in [`Audit.lean`](Audit.lean) passes independent kernel replay via `leanchecker` and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## What the Library Provides

1. **Gao–Wormald factorial-moment CLT module (`ProbCombCLT/CLT/GaoWormaldCLT.lean`):** Proves the exact real Stirling-of-the-second-kind power identity $x^n = \sum_{k=0}^n S(n,k)(x)_k$, explicit central-moment formulas of orders 2, 3, and 4, all-orders binomial-Gaussian cancellation across every moment order $r \ge 0$, and general transfers turning raw-moment or factorial-moment expansions matching $\mathcal{N}(\mu_n, \sigma_n^2)$ directly into convergence of standardized central moments.
2. **Gaussian CDF, quantile, width-transfer, and Slutsky API (`ProbCombCLT/CLT/GaussianTransfer.lean`):** Constructs the standard normal CDF $\Phi$ and quantile function $\Phi^{-1}$ with exact derivatives, symmetry, and unimodality; proves Pólya's uniform convergence theorem; transfers normal convergence to exact fixed-mass concentration widths $2\Phi^{-1}((1+u)/2)\sigma_n$ (including discrete integer-valued width corollaries when $\sigma_n \to \infty$); proves both abstract and measure-theoretic Slutsky perturbation theorems; and bridges Fejér-smoothed bounds directly to CDF convergence.
3. **Esseen smoothing, discrete entropy, and fibre resampling:** Provides Fejér-kernel Esseen smoothing (`FejerKernel`), measure-free balanced maps and finite-set Shannon entropy with Gibbs and submodularity inequalities (`Balanced`, `FinsetEntropy`, `SampleSpace`, `Independent`, `Entropy`, `FibreResampling`), plus combinatorics and parameter-scale utilities (`PowerOfTwo`, `BinaryLogarithms`, `GrowthScale`, `TensorPowerTrick`, `SumBounds`, `CardBound`, `MethodOfTypes`).

## Quick Verification

With [`elan`](https://github.com/leanprover/elan) installed, download the prebuilt Mathlib cache and run the 4-gate verification script in one command:

```bash
lake exe cache get
./verify_all.sh
```

`./verify_all.sh` runs four checks sequentially:
1. **Static hygiene:** verifies all `18` `.lean` files begin with a Lean 4 `module` header and contain zero `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `@[extern]`, `skipKernelTC`, or custom `axiom` declarations.
2. **Strict build:** runs `lake build --wfail` (`0` errors, `0` warnings).
3. **Independent kernel replay:** runs `lake env leanchecker` on both `ProbCombCLT` and `Audit`.
4. **Axiom audit:** runs `lake env lean Audit.lean` and confirms all `85/85` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Guide

All 16 library modules are re-exported by [`ProbCombCLT.lean`](ProbCombCLT.lean) and audited in [`Audit.lean`](Audit.lean).

| Module | Lines | Theorems | License | Highlights |
|---|---:|---:|---|---|
| [`ProbCombCLT/CLT/GaoWormaldCLT.lean`](ProbCombCLT/CLT/GaoWormaldCLT.lean) | 596 | 36 | MIT | Real falling factorials, Stirling inversion, all-orders binomial-Gaussian cancellation, factorial-to-central CLT transfers |
| [`ProbCombCLT/CLT/GaussianTransfer.lean`](ProbCombCLT/CLT/GaussianTransfer.lean) | 846 | 41 | MIT | `stdNormalCDF` ($\Phi$), `stdNormalQuantile` ($\Phi^{-1}$), unimodality, Pólya uniformity, exact width transfer, Slutsky, Fejér bridge |
| [`ProbCombCLT/CLT/FejerKernel.lean`](ProbCombCLT/CLT/FejerKernel.lean) | 217 | 8 | Apache-2.0 | Fejér kernel, Fourier representation, Esseen smoothing inequality |
| [`ProbCombCLT/Discrete/Balanced.lean`](ProbCombCLT/Discrete/Balanced.lean) | 262 | 15 | MIT | Measure-free balanced maps, surjective homomorphisms, expectation invariance |
| [`ProbCombCLT/Discrete/FinsetEntropy.lean`](ProbCombCLT/Discrete/FinsetEntropy.lean) | 335 | 11 | MIT | Finite-set Shannon entropy, Gibbs inequality, max-entropy bound, submodularity |
| [`ProbCombCLT/Discrete/SampleSpace.lean`](ProbCombCLT/Discrete/SampleSpace.lean) | 246 | 33 | Apache-2.0 | Finite sample spaces, local permutations, disjoint pattern equivalences |
| [`ProbCombCLT/Discrete/Independent.lean`](ProbCombCLT/Discrete/Independent.lean) | 306 | 46 | Apache-2.0 | Measure-free discrete independence, uniform pairs, quotient shifts |
| [`ProbCombCLT/Discrete/Entropy.lean`](ProbCombCLT/Discrete/Entropy.lean) | 181 | 12 | Apache-2.0 | Discrete Shannon entropy, submodularity, $L^1$/$L^2$ moment-entropy bounds |
| [`ProbCombCLT/Discrete/FibreResampling.lean`](ProbCombCLT/Discrete/FibreResampling.lean) | 117 | 7 | Apache-2.0 | Fibre resampling tables, diagonal balance, pair entropy bounds |
| [`ProbCombCLT/Combinatorics/CardBound.lean`](ProbCombCLT/Combinatorics/CardBound.lean) | 285 | 19 | Apache-2.0 | `CardLE` algebra, triangle counting, grid Nullstellensatz, monotone gap lemma |
| [`ProbCombCLT/Combinatorics/MethodOfTypes.lean`](ProbCombCLT/Combinatorics/MethodOfTypes.lean) | 104 | 7 | Apache-2.0 | Letter counts, rearrangement inequalities, method-of-types bounds |
| [`ProbCombCLT/Analysis/TensorPowerTrick.lean`](ProbCombCLT/Analysis/TensorPowerTrick.lean) | 85 | 8 | Apache-2.0 | Tensor-power amplification and sub-multiplicative limit bounds |
| [`ProbCombCLT/Analysis/SumBounds.lean`](ProbCombCLT/Analysis/SumBounds.lean) | 117 | 8 | Apache-2.0 | Exponential tail sums, `one_add_log_pow_le_rpow`, product-sum convergence |
| [`ProbCombCLT/Parameters/PowerOfTwo.lean`](ProbCombCLT/Parameters/PowerOfTwo.lean) | 54 | 5 | Apache-2.0 | Dyadic exponent bounds and `log_bound` automation |
| [`ProbCombCLT/Parameters/BinaryLogarithms.lean`](ProbCombCLT/Parameters/BinaryLogarithms.lean) | 121 | 29 | Apache-2.0 | Upper/lower dyadic log bounds and `polyLog` inequalities |
| [`ProbCombCLT/Parameters/GrowthScale.lean`](ProbCombCLT/Parameters/GrowthScale.lean) | 368 | 64 | Apache-2.0 | Multi-level `GrowthScale`, `Absorbs`, `DimAbsorbs`, intermediate scale construction |
| [`ProbCombCLT.lean`](ProbCombCLT.lean) & [`Audit.lean`](Audit.lean) | 249 | 0 | MIT | Root export and 85-declaration `#check` / `#print axioms` verification harness |

*(Module counts reflect the `18` `.lean` files totaling `4,489` lines and `349` theorems/lemmas verified under Lean `4.37.0`.)*

## Using as a Lake Dependency

Add `probcomb_clt` to your `lakefile.toml` (matching `leanprover/lean4:v4.37.0` and `mathlib4` `v4.37.0`):

```toml
[[require]]
name = "probcomb_clt"
git = "https://github.com/jameskurz-personal/lean-probcomb-clt.git"
rev = "main"
```

Then import `ProbCombCLT` or individual submodules such as `ProbCombCLT.CLT.GaoWormaldCLT` and `ProbCombCLT.CLT.GaussianTransfer`.

## Licensing and Upstream Attribution

This repository uses dual licensing with explicit per-file attribution:

- **MIT License ([`LICENSE`](LICENSE)):** applies to all original modules authored by James Kurz (`ProbCombCLT/CLT/GaoWormaldCLT.lean`, `ProbCombCLT/CLT/GaussianTransfer.lean`, `ProbCombCLT/Discrete/Balanced.lean`, `ProbCombCLT/Discrete/FinsetEntropy.lean`, `ProbCombCLT.lean`, `Audit.lean`) and repository infrastructure (`verify_all.sh`, `.github/workflows/verify.yml`).
- **Apache License 2.0 ([`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0) and [`NOTICE`](NOTICE)):** applies to the 12 foundational utility modules (`FejerKernel`, `SampleSpace`, `Independent`, `Entropy`, `FibreResampling`, `CardBound`, `MethodOfTypes`, `TensorPowerTrick`, `SumBounds`, `PowerOfTwo`, `BinaryLogarithms`, `GrowthScale`), adapted and ported to Lean 4.37.0 with `module` headers from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b`). See [`NOTICE`](NOTICE) for the exact file-by-file provenance map.

## About

**Author:** James Kurz · Independent Researcher · `james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

This library was developed with AI assistance for proof engineering, porting to Lean 4.37.0 `module` headers, and test-harness construction, under human direction and architectural review. Every theorem is mechanically checked by the Lean 4.37.0 kernel and replayed by `leanchecker` with zero `sorry` and strictly standard axioms; the library has not undergone external human peer review. Bug reports, suggestions, and downstream integration notes are welcome at `james.kurz@gmail.com`.

- Citation metadata: [`CITATION.cff`](CITATION.cff)
- Licenses: [`LICENSE`](LICENSE) (MIT) · [`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0) · [`NOTICE`](NOTICE)
