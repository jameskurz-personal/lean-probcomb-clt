module

public import Mathlib.Tactic

/-!
# Power-of-Two Parameter Bound Tactic (`log_bound`)

Adapted from `constantterm/gln` (`ForMathlib/Circuit/PowerOfTwoBoundCost.lean`, Apache-2.0)
and ported to Lean 4.37.0 with `module` headers by James Kurz (ORCID: 0009-0005-1784-7675).

Provides compositional power-of-two upper bounds (`a ≤ 2 ^ j` and `a < 2 ^ j`) for nested
sums, products, and powers, together with the `log_step` and `log_bound` tactics.
-/

@[expose] public section

namespace ProbCombCLT.PowerOfTwo

variable {a b i j : ℕ}

theorem le_two_pow_of_exponent_le (h : a ≤ 2 ^ i) (e : i ≤ j) : a ≤ 2 ^ j :=
  h.trans (Nat.pow_le_pow_right two_pos e)

theorem log_strict (h : a ≤ 2 ^ i) (e : i < j) : a < 2 ^ j :=
  h.trans_lt (Nat.pow_lt_pow_right one_lt_two e)

theorem add_le_two_pow_max_add_one (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  grw [le_two_pow_of_exponent_le h (le_max_left i j),
    le_two_pow_of_exponent_le h' (le_max_right i j), pow_succ, mul_two]

theorem log_mul (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add ..).symm

theorem log_pow (h : a ≤ 2 ^ i) : a ^ j ≤ 2 ^ (i * j) :=
  (Nat.pow_le_pow_left h j).trans_eq (pow_mul ..).symm

syntax "log_step" : tactic
macro_rules | `(tactic| log_step) => `(tactic| with_reducible first
  | exact le_rfl | assumption
  | (apply ProbCombCLT.PowerOfTwo.add_le_two_pow_max_add_one; log_step; log_step)
  | (apply ProbCombCLT.PowerOfTwo.log_mul; log_step; log_step)
  | (apply ProbCombCLT.PowerOfTwo.log_pow; log_step)
  | exact Nat.lt_two_pow_self.le)

macro "log_bound" : tactic => `(tactic| (
  try simp only [← pow_add, ← pow_mul, one_mul, mul_one]
  with_reducible first
    | apply ProbCombCLT.PowerOfTwo.le_two_pow_of_exponent_le
    | apply ProbCombCLT.PowerOfTwo.log_strict
  log_step
  omega))

end ProbCombCLT.PowerOfTwo
