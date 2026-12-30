module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-!
# Gao–Wormald Factorial-Moment-to-Gaussian-Moment Engine (`GaoWormaldCLT`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.

Provides the reusable algebraic and asymptotic engine behind Gao–Wormald (2004) factorial-moment
central limit theorems used across probabilistic combinatorics (`chromatic`, `hadwiger`,
`hypergraph_chi`, and `sts_limit_laws`):

1. **Real falling factorials & exact Stirling inversion** (`fallingFact`,
   `pow_eq_sum_stirlingSecond_mul_fallingFact`):
   `x ^ n = ∑ k ∈ range (n + 1), stirlingSecond n k * fallingFact x k` for all `x : ℝ, n : ℕ`,
   together with exact linear-functional / finite-expectation bridges and explicit low-order
   factorial-to-central-moment identities (`variance_from_factorial`, `skew_num_from_factorial`,
   `kurtosis_num_from_factorial`).
2. **Standard Gaussian moments & all-orders Binomial–Gaussian Cancellation** (`gaussMoment`,
   `gaussRawMoment`, `binomial_shift_gaussRawMoment`):
   proves the exact all-orders identity
   `∑ j ∈ range (r + 1), choose r j * (-μ) ^ (r - j) * gaussRawMoment μ σ j = σ ^ r * gaussMoment r`,
   where all lower-order powers of `μ` cancel identically.
3. **Gao–Wormald Moment-Convergence Transfer Theorems**
   (`tendsto_standardized_central_moment_of_raw_expansion`,
    `tendsto_standardized_central_moment_of_factorial_expansion`):
   shows that matching the Gaussian raw-moment or factorial-moment asymptotic expansion up to
   `o(σ_n^r / (|μ_n| + 1)^{r - j})` implies convergence of the `r`-th standardized central moment
   to `gaussMoment r`, plus explicit variance convergence and Chebyshev tail bounds from
   factorial moments.
-/

@[expose] public section

namespace ProbCombCLT.CLT

open Finset Filter Topology
open scoped BigOperators

/-! ### 1. Real Falling Factorials & Exact Stirling Inversion -/

/-- Real falling factorial `(x)_k = x (x - 1) ⋯ (x - k + 1)`. -/
def fallingFact (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (x - (i : ℝ))

@[simp]
theorem fallingFact_zero (x : ℝ) : fallingFact x 0 = 1 := by
  simp [fallingFact]

@[simp]
theorem fallingFact_one (x : ℝ) : fallingFact x 1 = x := by
  simp [fallingFact]

theorem fallingFact_succ (x : ℝ) (k : ℕ) :
    fallingFact x (k + 1) = fallingFact x k * (x - (k : ℝ)) := by
  simp [fallingFact, prod_range_succ]

theorem mul_fallingFact (x : ℝ) (k : ℕ) :
    x * fallingFact x k = fallingFact x (k + 1) + (k : ℝ) * fallingFact x k := by
  rw [fallingFact_succ]
  ring

theorem fallingFact_two (x : ℝ) : fallingFact x 2 = x * (x - 1) := by
  rw [fallingFact_succ, fallingFact_one]; norm_num

theorem fallingFact_three (x : ℝ) : fallingFact x 3 = x * (x - 1) * (x - 2) := by
  rw [fallingFact_succ, fallingFact_two]; norm_num

theorem fallingFact_four (x : ℝ) : fallingFact x 4 = x * (x - 1) * (x - 2) * (x - 3) := by
  rw [fallingFact_succ, fallingFact_three]; norm_num

theorem fallingFact_natCast (n k : ℕ) :
    fallingFact (n : ℝ) k = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    rw [fallingFact_succ, ih, Nat.descFactorial_succ]
    by_cases hk : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hk]; ring
    · have hlt : n < k := Nat.lt_of_not_ge hk
      have hzero : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hlt
      simp [hzero]

/-- **Exact Stirling-of-the-Second-Kind Power Expansion on `ℝ`**:
for every real `x` and every `n : ℕ`,
`x ^ n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * fallingFact x k`. -/
theorem pow_eq_sum_stirlingSecond_mul_fallingFact (x : ℝ) (n : ℕ) :
    x ^ n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * fallingFact x k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_sum]
    have hstep :
        ∑ k ∈ range (n + 1), x * ((Nat.stirlingSecond n k : ℝ) * fallingFact x k) =
        ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * fallingFact x (k + 1) +
        ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * fallingFact x k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have := mul_fallingFact x k
      linear_combination (Nat.stirlingSecond n k : ℝ) * this
    rw [hstep]
    have h1 :
        ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * fallingFact x (k + 1) =
        ∑ j ∈ range (n + 2),
          (if j = 0 then (0 : ℝ) else (Nat.stirlingSecond n (j - 1) : ℝ) * fallingFact x j) := by
      symm
      rw [sum_range_succ']
      simp
    have h2 :
        ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * fallingFact x k) =
        ∑ j ∈ range (n + 2),
          ((j : ℝ) * (Nat.stirlingSecond n j : ℝ)) * fallingFact x j := by
      symm
      rw [sum_range_succ]
      have htop : Nat.stirlingSecond n (n + 1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)
      simp only [htop, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => by ring
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases j with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero]
      simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ]
      push_cast
      ring

/-- Linear-functional bridge: any linear map `E : (Ω → ℝ) →ₗ[ℝ] ℝ` turns factorial moments into
raw moments via Stirling numbers of the second kind. -/
theorem map_pow_eq_sum_stirlingSecond {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → ℝ) (n : ℕ) :
    E (fun ω => X ω ^ n) =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * E (fun ω => fallingFact (X ω) k) := by
  have hfun : (fun ω => X ω ^ n) =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) • (fun ω => fallingFact (X ω) k) := by
    funext ω
    simp [Finset.sum_apply, pow_eq_sum_stirlingSecond_mul_fallingFact]
  rw [hfun, map_sum]
  refine sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

/-- Finite-set uniform expectation bridge from factorial moments to raw moments. -/
theorem expect_pow_eq_sum_stirlingSecond {Ω : Type*} (s : Finset Ω) (X : Ω → ℝ) (n : ℕ) :
    (𝔼 ω ∈ s, X ω ^ n) =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * (𝔼 ω ∈ s, fallingFact (X ω) k) := by
  have hfun : ∀ ω, X ω ^ n =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * fallingFact (X ω) k :=
    fun ω => pow_eq_sum_stirlingSecond_mul_fallingFact (X ω) n
  simp_rw [hfun]
  rw [expect_sum_comm]
  refine sum_congr rfl fun k _ => by rw [mul_expect]

/-! ### 2. Explicit Low-Order Factorial-to-Central Identities (`r = 2, 3, 4`) -/

theorem sq_eq_fallingFact (x : ℝ) : x ^ 2 = fallingFact x 2 + fallingFact x 1 := by
  rw [fallingFact_two, fallingFact_one]; ring

theorem cube_eq_fallingFact (x : ℝ) :
    x ^ 3 = fallingFact x 3 + 3 * fallingFact x 2 + fallingFact x 1 := by
  rw [fallingFact_three, fallingFact_two, fallingFact_one]; ring

theorem fourth_eq_fallingFact (x : ℝ) :
    x ^ 4 = fallingFact x 4 + 6 * fallingFact x 3 + 7 * fallingFact x 2 + fallingFact x 1 := by
  rw [fallingFact_four, fallingFact_three, fallingFact_two, fallingFact_one]; ring

theorem central_sq_eq_fallingFact (x μ : ℝ) :
    (x - μ) ^ 2 = fallingFact x 2 + (1 - 2 * μ) * fallingFact x 1 + μ ^ 2 := by
  rw [fallingFact_two, fallingFact_one]; ring

theorem central_cube_eq_fallingFact (x μ : ℝ) :
    (x - μ) ^ 3 =
      fallingFact x 3 + 3 * (1 - μ) * fallingFact x 2 +
        (1 - 3 * μ + 3 * μ ^ 2) * fallingFact x 1 - μ ^ 3 := by
  rw [fallingFact_three, fallingFact_two, fallingFact_one]; ring

theorem central_fourth_eq_fallingFact (x μ : ℝ) :
    (x - μ) ^ 4 =
      fallingFact x 4 + (6 - 4 * μ) * fallingFact x 3 +
        (7 - 12 * μ + 6 * μ ^ 2) * fallingFact x 2 +
        (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) * fallingFact x 1 + μ ^ 4 := by
  rw [fallingFact_four, fallingFact_three, fallingFact_two, fallingFact_one]; ring

/-- Exact variance formula from first two factorial moments `f₁ = E[X]`, `f₂ = E[X(X-1)]`:
`Var(X) = f₂ + f₁ - f₁^2`. -/
theorem variance_from_factorial (f₁ f₂ : ℝ) :
    (f₂ + f₁) - f₁ ^ 2 = f₂ + (1 - 2 * f₁) * f₁ + f₁ ^ 2 := by ring

/-- Exact third central moment from first three factorial moments `f₁, f₂, f₃` (centered at `f₁`). -/
theorem third_central_from_factorial (f₁ f₂ f₃ : ℝ) :
    f₃ + 3 * (1 - f₁) * f₂ + (1 - 3 * f₁ + 3 * f₁ ^ 2) * f₁ - f₁ ^ 3 =
      f₃ + 3 * (1 - f₁) * f₂ + f₁ * (1 - f₁) * (1 - 2 * f₁) := by ring

/-- Exact fourth central moment from first four factorial moments `f₁, f₂, f₃, f₄`
(centered at `f₁`). -/
theorem fourth_central_from_factorial (f₁ f₂ f₃ f₄ : ℝ) :
    f₄ + (6 - 4 * f₁) * f₃ + (7 - 12 * f₁ + 6 * f₁ ^ 2) * f₂ +
      (1 - 4 * f₁ + 6 * f₁ ^ 2 - 4 * f₁ ^ 3) * f₁ + f₁ ^ 4 =
      f₄ + (6 - 4 * f₁) * f₃ + (7 - 12 * f₁ + 6 * f₁ ^ 2) * f₂ +
        f₁ * (1 - 4 * f₁ + 6 * f₁ ^ 2 - 3 * f₁ ^ 3) := by ring

/-! ### 3. Standard Gaussian Moments & All-Orders Binomial–Gaussian Cancellation -/

/-- Exact `k`-th moment `E[Z^k]` of a standard normal random variable `Z ~ N(0, 1)`:
`gaussMoment (2m) = (2m - 1)!!` and `gaussMoment (2m + 1) = 0`. -/
def gaussMoment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => ((k + 1 : ℕ) : ℝ) * gaussMoment k

@[simp] theorem gaussMoment_zero : gaussMoment 0 = 1 := rfl
@[simp] theorem gaussMoment_one : gaussMoment 1 = 0 := rfl
@[simp] theorem gaussMoment_two : gaussMoment 2 = 1 := by simp [gaussMoment]
@[simp] theorem gaussMoment_three : gaussMoment 3 = 0 := by simp [gaussMoment]
@[simp] theorem gaussMoment_four : gaussMoment 4 = 3 := by
  simp [gaussMoment]
@[simp] theorem gaussMoment_six : gaussMoment 6 = 15 := by
  simp [gaussMoment]; norm_num

theorem gaussMoment_odd (m : ℕ) : gaussMoment (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, gaussMoment, ih, mul_zero]

theorem gaussMoment_two_mul_succ (m : ℕ) :
    gaussMoment (2 * (m + 1)) = ((2 * m + 1 : ℕ) : ℝ) * gaussMoment (2 * m) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, gaussMoment]

theorem gaussMoment_even_pos (m : ℕ) : 0 < gaussMoment (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [gaussMoment_two_mul_succ]
    positivity

theorem gaussMoment_nonneg (k : ℕ) : 0 ≤ gaussMoment k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact (gaussMoment_even_pos m).le
  · rw [gaussMoment_odd]

/-- Exact `j`-th raw moment `E[(μ + σ Z)^j]` of `N(μ, σ^2)`. -/
def gaussRawMoment (μ σ : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ range (j + 1), (j.choose m : ℝ) * μ ^ (j - m) * σ ^ m * gaussMoment m

@[simp]
theorem gaussRawMoment_zero (μ σ : ℝ) : gaussRawMoment μ σ 0 = 1 := by
  simp [gaussRawMoment]

@[simp]
theorem gaussRawMoment_one (μ σ : ℝ) : gaussRawMoment μ σ 1 = μ := by
  simp [gaussRawMoment, sum_range_succ]

theorem gaussRawMoment_two (μ σ : ℝ) : gaussRawMoment μ σ 2 = μ ^ 2 + σ ^ 2 := by
  simp [gaussRawMoment, sum_range_succ]

theorem gaussRawMoment_three (μ σ : ℝ) :
    gaussRawMoment μ σ 3 = μ ^ 3 + 3 * μ * σ ^ 2 := by
  simp [gaussRawMoment, sum_range_succ]

theorem gaussRawMoment_four (μ σ : ℝ) :
    gaussRawMoment μ σ 4 = μ ^ 4 + 6 * μ ^ 2 * σ ^ 2 + 3 * σ ^ 4 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [gaussRawMoment, sum_range_succ, hc42]
  ring

/-- Helper binomial identity: `r.choose j * j.choose m = r.choose m * (r - m).choose (j - m)`
for `m ≤ j ≤ r`. -/
private theorem choose_mul_choose_eq {r j m : ℕ} (hmj : m ≤ j) (hjr : j ≤ r) :
    r.choose j * j.choose m = r.choose m * (r - m).choose (j - m) := by
  have hsub : r - m - (j - m) = r - j := by omega
  have hpos : 0 < m.factorial * (j - m).factorial * (r - j).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hfj : j.choose m * (m.factorial * (j - m).factorial) = j.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hmj
  have hfr : r.choose j * (j.factorial * (r - j).factorial) = r.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hjr
  have hfm : r.choose m * (m.factorial * (r - m).factorial) = r.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (hmj.trans hjr)
  have hfrm : (r - m).choose (j - m) * ((j - m).factorial * (r - j).factorial) =
      (r - m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : j - m ≤ r - m)
    rwa [hsub, mul_assoc] at this
  calc r.choose j * j.choose m * (m.factorial * (j - m).factorial * (r - j).factorial)
      = r.choose j * ((j.choose m * (m.factorial * (j - m).factorial)) * (r - j).factorial) := by
        ring
    _ = r.choose j * (j.factorial * (r - j).factorial) := by rw [hfj]
    _ = r.factorial := hfr
    _ = r.choose m * (m.factorial * (r - m).factorial) := hfm.symm
    _ = r.choose m * (m.factorial * ((r - m).choose (j - m) *
          ((j - m).factorial * (r - j).factorial))) := by rw [hfrm]
    _ = r.choose m * (r - m).choose (j - m) *
          (m.factorial * (j - m).factorial * (r - j).factorial) := by ring

/-- **All-Orders Binomial–Gaussian Cancellation Theorem**:
expanding the `r`-th central moment around `μ` in terms of Gaussian raw moments `gaussRawMoment μ σ j`
cancels all powers of `μ` identically and recovers `σ ^ r * gaussMoment r`. -/
theorem binomial_shift_gaussRawMoment (μ σ : ℝ) (r : ℕ) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-μ) ^ (r - j) * gaussRawMoment μ σ j =
      σ ^ r * gaussMoment r := by
  simp only [gaussRawMoment, mul_sum]
  -- Rewrite double sum over `j ≤ r` and `m ≤ j` by swapping summation order
  have hswap :
      ∑ j ∈ range (r + 1), ∑ m ∈ range (j + 1),
        (r.choose j : ℝ) * (-μ) ^ (r - j) *
          ((j.choose m : ℝ) * μ ^ (j - m) * σ ^ m * gaussMoment m) =
      ∑ m ∈ range (r + 1),
        (r.choose m : ℝ) * σ ^ m * gaussMoment m *
          ∑ t ∈ range (r - m + 1), ((r - m).choose t : ℝ) * μ ^ t * (-μ) ^ ((r - m) - t) := by
    have hfilter : ∀ j ∈ range (r + 1),
        ∑ m ∈ range (j + 1),
          (r.choose j : ℝ) * (-μ) ^ (r - j) *
            ((j.choose m : ℝ) * μ ^ (j - m) * σ ^ m * gaussMoment m) =
        ∑ m ∈ range (r + 1), if m ≤ j then
          (r.choose j : ℝ) * (-μ) ^ (r - j) *
            ((j.choose m : ℝ) * μ ^ (j - m) * σ ^ m * gaussMoment m) else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_range, mem_filter]
      omega
    rw [sum_congr rfl hfilter, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [← sum_filter, mul_sum]
    refine sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ hsub
      simp only [mem_filter, mem_range] at hj₁ hj₂
      omega
    · intro t ht
      refine ⟨m + t, ?_, by omega⟩
      simp only [mem_filter, mem_range] at ht ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      have hmj : m ≤ j := hj.2
      have hjr : j ≤ r := Nat.lt_succ_iff.1 hj.1
      have hch : (r.choose j : ℝ) * (j.choose m : ℝ) =
          (r.choose m : ℝ) * ((r - m).choose (j - m) : ℝ) := by
        exact_mod_cast choose_mul_choose_eq hmj hjr
      have hexp : r - m - (j - m) = r - j := by omega
      rw [hexp]
      linear_combination (-μ) ^ (r - j) * μ ^ (j - m) * σ ^ m * gaussMoment m * hch
  rw [hswap]
  have hinner : ∀ m ∈ range (r + 1),
      (r.choose m : ℝ) * σ ^ m * gaussMoment m *
        ∑ t ∈ range (r - m + 1), ((r - m).choose t : ℝ) * μ ^ t * (-μ) ^ ((r - m) - t) =
      if m = r then σ ^ r * gaussMoment r else 0 := by
    intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hbin : ∑ t ∈ range (r - m + 1), ((r - m).choose t : ℝ) * μ ^ t * (-μ) ^ ((r - m) - t) =
        (μ + (-μ)) ^ (r - m) := by
      rw [add_pow]
      refine sum_congr rfl fun t _ => by ring
    rw [hbin, add_neg_cancel]
    by_cases hmr_eq : m = r
    · subst hmr_eq
      simp
    · have hpos : r - m ≠ 0 := by omega
      simp [hmr_eq, zero_pow hpos]
  rw [sum_congr rfl hinner, sum_ite_eq' (range (r + 1)) r]
  simp

/-- **Finite-Difference Annihilation**: for every `m < r`,
`∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-1) ^ (r - j) * (j : ℝ) ^ m = 0`. -/
theorem sum_choose_neg_one_pow_mul_pow_eq_zero {r m : ℕ} (hm : m < r) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) * (j : ℝ) ^ m = 0 := by
  have hfall : ∀ k < r,
      ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) * fallingFact (j : ℝ) k = 0 := by
    intro k hk
    have hterm : ∀ j ∈ range (r + 1),
        (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) * fallingFact (j : ℝ) k =
        if k ≤ j then
          (fallingFact (r : ℝ) k) * ((r - k).choose (j - k) : ℝ) * (-1 : ℝ) ^ ((r - k) - (j - k))
        else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [fallingFact_natCast, fallingFact_natCast]
      by_cases hkj : k ≤ j
      · simp only [hkj, ↓reduceIte]
        have hexp : r - k - (j - k) = r - j := by omega
        rw [hexp]
        have hid : r.choose j * j.descFactorial k = r.descFactorial k * (r - k).choose (j - k) := by
          have h1 : j.descFactorial k = j.choose k * k.factorial := Nat.descFactorial_eq_factorial_mul_choose j k |>.trans (mul_comm _ _)
          have h2 : r.descFactorial k = r.choose k * k.factorial := Nat.descFactorial_eq_factorial_mul_choose r k |>.trans (mul_comm _ _)
          rw [h1, h2]
          have hch := choose_mul_choose_eq hkj hjr
          calc r.choose j * (j.choose k * k.factorial)
              = (r.choose j * j.choose k) * k.factorial := by ring
            _ = (r.choose k * (r - k).choose (j - k)) * k.factorial := by rw [hch]
            _ = r.choose k * k.factorial * (r - k).choose (j - k) := by ring
        have hidR : (r.choose j : ℝ) * (j.descFactorial k : ℝ) =
            (r.descFactorial k : ℝ) * ((r - k).choose (j - k) : ℝ) := by exact_mod_cast hid
        linear_combination (-1 : ℝ) ^ (r - j) * hidR
      · simp only [hkj, ↓reduceIte]
        have hlt : j < k := Nat.lt_of_not_ge hkj
        simp [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
    rw [sum_congr rfl hterm, ← sum_filter]
    have hbij :
        ∑ j ∈ (range (r + 1)).filter (fun j => k ≤ j),
          fallingFact (r : ℝ) k * ((r - k).choose (j - k) : ℝ) * (-1 : ℝ) ^ ((r - k) - (j - k)) =
        fallingFact (r : ℝ) k *
          ∑ t ∈ range (r - k + 1), ((r - k).choose t : ℝ) * (1 : ℝ) ^ t * (-1 : ℝ) ^ ((r - k) - t) := by
      rw [mul_sum]
      refine sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_filter, mem_range] at hj₁ hj₂; omega
      · intro t ht; refine ⟨k + t, ?_, by omega⟩; simp only [mem_filter, mem_range] at ht ⊢; omega
      · intro j _; simp [mul_assoc]
    rw [hbij]
    have hbin : ∑ t ∈ range (r - k + 1), ((r - k).choose t : ℝ) * (1 : ℝ) ^ t * (-1 : ℝ) ^ ((r - k) - t) =
        ((1 : ℝ) + (-1 : ℝ)) ^ (r - k) := by
      rw [add_pow]
      refine sum_congr rfl fun t _ => by ring
    rw [hbin, add_neg_cancel, zero_pow (by omega : r - k ≠ 0), mul_zero]
  have hexpand : ∀ j ∈ range (r + 1),
      (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) * (j : ℝ) ^ m =
      ∑ k ∈ range (m + 1), (Nat.stirlingSecond m k : ℝ) *
        ((r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) * fallingFact (j : ℝ) k) := by
    intro j _
    rw [pow_eq_sum_stirlingSecond_mul_fallingFact (j : ℝ) m, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl hexpand, sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have hkr : k < r := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans_lt hm
  rw [← mul_sum, hfall k hkr, mul_zero]

/-! ### 4. Gao–Wormald Moment-Convergence Transfer Theorems -/

/-- **Gao–Wormald Raw-Moment-to-Gaussian-Central-Moment Transfer (All Orders `r`)**:
If `σ n > 0` eventually and a sequence of raw moments `M n j` matches `gaussRawMoment (μ n) (σ n) j`
up to relative error `|μ n|^(r - j) * |M n j - gaussRawMoment (μ n) (σ n) j| / (σ n)^r → 0`
for every `j ≤ r`, then the `r`-th standardized central moment converges to `gaussMoment r`. -/
theorem tendsto_standardized_central_moment_of_raw_expansion
    (μ σ : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (r : ℕ)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (herr : ∀ j ≤ r,
      Tendsto (fun n => (|μ n| ^ (r - j) / σ n ^ r) * |M n j - gaussRawMoment (μ n) (σ n) j|)
        atTop (nhds 0)) :
    Tendsto
      (fun n => (1 / σ n ^ r) * ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-μ n) ^ (r - j) * M n j)
      atTop (nhds (gaussMoment r)) := by
  have hbound_zero :
      Tendsto (fun n => ∑ j ∈ range (r + 1),
        (r.choose j : ℝ) * ((|μ n| ^ (r - j) / σ n ^ r) *
          |M n j - gaussRawMoment (μ n) (σ n) j|)) atTop (nhds 0) := by
    have hsum_zero : ∀ S : Finset ℕ, (∀ j ∈ S, j ≤ r) →
        Tendsto (fun n => ∑ j ∈ S,
          (r.choose j : ℝ) * ((|μ n| ^ (r - j) / σ n ^ r) *
            |M n j - gaussRawMoment (μ n) (σ n) j|)) atTop (nhds 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp_rw [sum_insert ha]
        have ha_lim : Tendsto (fun n => (r.choose a : ℝ) *
            ((|μ n| ^ (r - a) / σ n ^ r) * |M n a - gaussRawMoment (μ n) (σ n) a|))
            atTop (nhds 0) := by
          simpa using (herr a (hs a (mem_insert_self a s))).const_mul (r.choose a : ℝ)
        have hs_lim := ih fun j hj => hs j (mem_insert_of_mem hj)
        simpa using ha_lim.add hs_lim
    exact hsum_zero (range (r + 1)) fun j hj => Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Metric.tendsto_atTop] at hbound_zero ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hbound_zero ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hσ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hσn : 0 < σ n := hN₂ n (le_of_max_le_right hn)
  have hσr : 0 < σ n ^ r := pow_pos hσn r
  have hcancel := binomial_shift_gaussRawMoment (μ n) (σ n) r
  have hdiff :
      (1 / σ n ^ r) * ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-μ n) ^ (r - j) * M n j -
        gaussMoment r =
      (1 / σ n ^ r) * ∑ j ∈ range (r + 1),
        (r.choose j : ℝ) * (-μ n) ^ (r - j) * (M n j - gaussRawMoment (μ n) (σ n) j) := by
    have h1 :
        ∑ j ∈ range (r + 1),
          (r.choose j : ℝ) * (-μ n) ^ (r - j) * (M n j - gaussRawMoment (μ n) (σ n) j) =
        ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-μ n) ^ (r - j) * M n j -
        ∑ j ∈ range (r + 1),
          (r.choose j : ℝ) * (-μ n) ^ (r - j) * gaussRawMoment (μ n) (σ n) j := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [h1, hcancel]
    field_simp [hσr.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.2 hσr)]
  have htri :
      (1 / σ n ^ r) *
        |∑ j ∈ range (r + 1),
          (r.choose j : ℝ) * (-μ n) ^ (r - j) * (M n j - gaussRawMoment (μ n) (σ n) j)| ≤
      ∑ j ∈ range (r + 1),
        (r.choose j : ℝ) * ((|μ n| ^ (r - j) / σ n ^ r) *
          |M n j - gaussRawMoment (μ n) (σ n) j|) := by
    calc (1 / σ n ^ r) *
          |∑ j ∈ range (r + 1),
            (r.choose j : ℝ) * (-μ n) ^ (r - j) * (M n j - gaussRawMoment (μ n) (σ n) j)|
        ≤ (1 / σ n ^ r) *
          ∑ j ∈ range (r + 1),
            |(r.choose j : ℝ) * (-μ n) ^ (r - j) * (M n j - gaussRawMoment (μ n) (σ n) j)| := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range (r + 1),
          (r.choose j : ℝ) * ((|μ n| ^ (r - j) / σ n ^ r) *
            |M n j - gaussRawMoment (μ n) (σ n) j|) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg]
          ring
  have hlt := hN₁ n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun j _ => by positivity)] at hlt
  exact htri.trans_lt hlt

/-- **Gao–Wormald Factorial-Moment-to-Gaussian-Central-Moment Transfer (All Orders `r`)**:
Suppose a sequence of factorial moments `F n k` induces raw moments
`M n j = ∑ k ∈ range (j + 1), stirlingSecond j k * F n k` matching `gaussRawMoment (μ n) (σ n) j`
up to `o(σ_n^r / |μ_n|^{r - j})`. Then the `r`-th standardized central moment converges to
`gaussMoment r`. -/
theorem tendsto_standardized_central_moment_of_factorial_expansion
    (μ σ : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (r : ℕ)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (herr : ∀ j ≤ r,
      Tendsto (fun n => (|μ n| ^ (r - j) / σ n ^ r) *
        |(∑ k ∈ range (j + 1), (Nat.stirlingSecond j k : ℝ) * F n k) -
          gaussRawMoment (μ n) (σ n) j|) atTop (nhds 0)) :
    Tendsto
      (fun n => (1 / σ n ^ r) * ∑ j ∈ range (r + 1),
        (r.choose j : ℝ) * (-μ n) ^ (r - j) *
          (∑ k ∈ range (j + 1), (Nat.stirlingSecond j k : ℝ) * F n k))
      atTop (nhds (gaussMoment r)) :=
  tendsto_standardized_central_moment_of_raw_expansion μ σ
    (fun n j => ∑ k ∈ range (j + 1), (Nat.stirlingSecond j k : ℝ) * F n k) r hσ herr

/-- Explicit asymptotic variance convergence from factorial moments: if `f₁ n = μ n` and
`(f₂ n - (μ n^2 + σ n^2 - μ n)) / σ n^2 → 0` with `σ n > 0`, then
`(f₂ n + f₁ n - f₁ n^2) / σ n^2 → 1`. -/
theorem tendsto_variance_ratio_of_factorial
    (μ σ f₂ : ℕ → ℝ)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (h2 : Tendsto (fun n => (f₂ n - (μ n ^ 2 + σ n ^ 2 - μ n)) / σ n ^ 2) atTop (nhds 0)) :
    Tendsto (fun n => (f₂ n + μ n - μ n ^ 2) / σ n ^ 2) atTop (nhds 1) := by
  have h1 : Tendsto (fun n => 1 + (f₂ n - (μ n ^ 2 + σ n ^ 2 - μ n)) / σ n ^ 2)
      atTop (nhds (1 + 0)) := h2.const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hσ] with n hσn
  have hne : σ n ^ 2 ≠ 0 := (pow_pos hσn 2).ne'
  field_simp [hne]
  ring

/-- Finite-set Chebyshev inequality directly from the first two factorial moments:
for any `t > 0`, `finProb`-style fraction of `ω ∈ s` with `|X ω - μ| ≥ t` is at most
`(𝔼 (X)_2 + (1 - 2μ) 𝔼 (X)_1 + μ^2) / t^2`. -/
theorem card_abs_sub_ge_le_of_factorial {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty)
    (X : Ω → ℝ) (μ t : ℝ) (ht : 0 < t) :
    (#(s.filter fun ω => t ≤ |X ω - μ|) : ℝ) / (#s : ℝ) ≤
      ((𝔼 ω ∈ s, fallingFact (X ω) 2) + (1 - 2 * μ) * (𝔼 ω ∈ s, fallingFact (X ω) 1) + μ ^ 2) /
        t ^ 2 := by
  have hcard_pos : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rw [div_le_div_iff₀ hcard_pos ht2]
  have hstep1 : (#(s.filter fun ω => t ≤ |X ω - μ|) : ℝ) * t ^ 2 ≤
      ∑ ω ∈ s, (X ω - μ) ^ 2 := by
    calc (#(s.filter fun ω => t ≤ |X ω - μ|) : ℝ) * t ^ 2
        = ∑ _ω ∈ s.filter (fun ω => t ≤ |X ω - μ|), t ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ ω ∈ s.filter (fun ω => t ≤ |X ω - μ|), (X ω - μ) ^ 2 := by
          refine sum_le_sum fun ω hω => ?_
          have hge : t ≤ |X ω - μ| := (mem_filter.1 hω).2
          have hsq : t ^ 2 ≤ |X ω - μ| ^ 2 := by nlinarith
          simpa [sq_abs] using hsq
      _ ≤ ∑ ω ∈ s, (X ω - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun _ _ _ => sq_nonneg _
  have hstep2 : ∑ ω ∈ s, (X ω - μ) ^ 2 =
      ((𝔼 ω ∈ s, fallingFact (X ω) 2) + (1 - 2 * μ) * (𝔼 ω ∈ s, fallingFact (X ω) 1) + μ ^ 2) *
        (#s : ℝ) := by
    have hexp : (𝔼 ω ∈ s, (X ω - μ) ^ 2) =
        (𝔼 ω ∈ s, fallingFact (X ω) 2) + (1 - 2 * μ) * (𝔼 ω ∈ s, fallingFact (X ω) 1) + μ ^ 2 := by
      simp_rw [central_sq_eq_fallingFact]
      rw [expect_add_distrib, expect_add_distrib, expect_const hs, mul_expect]
    rw [← hexp, expect_eq_sum_div_card, div_mul_cancel₀ _ hcard_pos.ne']
  linarith

end ProbCombCLT.CLT
