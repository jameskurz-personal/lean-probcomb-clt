module

public import ProbCombCLT.CLT.FejerKernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Exact Gaussian CDF / Quantile, Interval-Width Transfer, Slutsky & Esseen Bridge

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.

Provides the reusable analytic transfer theorems converting normal convergence
`(X_n - μ_n) / σ_n ⇒ N(0, 1)` into exact fixed-mass concentration interval widths across
probabilistic combinatorics (`chromatic`, `hadwiger`, `hypergraph_chi`, `sts_limit_laws`):

1. **Standard Normal PDF `stdNormalPDF`, CDF `stdNormalCDF` (`Φ`), and Quantile
   `stdNormalQuantile` (`Φ⁻¹`)**: continuity, strict monotonicity, `1 / √(2π)`-Lipschitzness,
   symmetry `Φ(-x) = 1 - Φ(x)`, `Φ(0) = 1 / 2`, limits `0` at `-∞` and `1` at `+∞`, and
   exact inverse `stdNormalCDF (stdNormalQuantile u) = u` on `(0, 1)`.
2. **Gaussian Unimodality & Minimum Fixed-Mass Interval Width (`minMassWidth`)**:
   proves `Φ(a + w) - Φ(a) ≤ 2 Φ(w / 2) - 1` for all `a ∈ ℝ, w ≥ 0`, and
   `minMassWidth stdNormalCDF u = 2 * stdNormalQuantile ((1 + u) / 2)`.
3. **Pólya Uniformity & Exact Width-Transfer Theorems**:
   - `tendsto_uniform_of_tendstoCDF`: pointwise CDF convergence to `Φ` implies uniform convergence.
   - `tendsto_minMassWidth_of_tendstoCDF`: `minMassWidth (F n) u → 2 Φ⁻¹((1 + u)/2)`.
   - `tendsto_minMassWidth_rescaled`: for `G n x = F n ((x - μ n) / σ n)` with `σ n > 0`,
     `minMassWidth (G n) u / (2 * Φ⁻¹((1 + u)/2) * σ n) → 1`.
   - `tendsto_intIntervalWidth_of_tendstoCDF`: discrete/integer-valued width corollary when
     `σ n → ∞`.
4. **Slutsky Perturbation (`tendstoCDF_of_slutsky_sandwich`, `tendstoCDF_of_measure_slutsky`)**:
   if `(X_n - μ_n) / σ_n ⇒ N(0, 1)` and `R_n / σ_n →_P 0`, then `(X_n + R_n - μ_n) / σ_n ⇒ N(0, 1)`
   and preserves the exact asymptotic concentration width.
5. **Esseen Smoothing Bridge (`tendstoCDF_stdNormal_of_fejer_smoothed`)**:
   connects `FejerKernel.abs_le_of_smoothed_le` directly to `TendstoCDF` and width transfer.
-/

@[expose] public section

namespace ProbCombCLT.CLT

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

/-! ### 1. Standard Normal PDF `ϕ`, CDF `Φ`, and Quantile `Φ⁻¹` -/

/-- Standard normal probability density `ϕ(x) = (2π)^{-1/2} exp(-x^2 / 2)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x ϕ(t) dt`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Iic x, stdNormalPDF t

theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [stdNormalPDF, gaussianPDFReal]

theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  (stdNormalPDF_pos x).le

theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  have h : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdNormalPDF_eq
  rw [h]
  fun_prop

theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF_eq]

theorem stdNormalPDF_le_inv_sqrt_two_pi (x : ℝ) :
    stdNormalPDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdNormalPDF_eq]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

theorem stdNormalPDF_le_one (x : ℝ) : stdNormalPDF x ≤ 1 := by
  refine (stdNormalPDF_le_inv_sqrt_two_pi x).trans ?_
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.two_le_pi]
  exact inv_le_one_of_one_le₀ hpi

theorem integrable_stdNormalPDF : Integrable stdNormalPDF :=
  integrable_gaussianPDFReal 0 1

theorem integral_stdNormalPDF_eq_one : ∫ t, stdNormalPDF t = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem stdNormalCDF_sub_eq_intervalIntegral (a b : ℝ) :
    stdNormalCDF b - stdNormalCDF a = ∫ t in a..b, stdNormalPDF t := by
  have h_le : ∀ u v : ℝ, u ≤ v →
      stdNormalCDF v - stdNormalCDF u = ∫ t in u..v, stdNormalPDF t := by
    intro u v huv
    rw [intervalIntegral.integral_of_le huv]
    have hsplit : Iic v = Iic u ∪ Ioc u v := (Iic_union_Ioc_eq_Iic huv).symm
    have hdisj : Disjoint (Iic u) (Ioc u v) := Set.disjoint_left.2 fun t ht1 ht2 => by
      exact not_lt_of_ge ht1 ht2.1
    have hadd := setIntegral_union hdisj measurableSet_Ioc
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
    rw [← hsplit] at hadd
    change stdNormalCDF v = stdNormalCDF u + ∫ t in Ioc u v, stdNormalPDF t at hadd
    linarith
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · rw [intervalIntegral.integral_symm, ← h_le b a hba]
    ring

theorem hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have h0 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, stdNormalPDF t) (stdNormalPDF x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_stdNormalPDF.intervalIntegrable 0 x)
      (continuous_stdNormalPDF.stronglyMeasurableAtFilter _ _)
      continuous_stdNormalPDF.continuousAt
  have heq : stdNormalCDF = fun y => stdNormalCDF 0 + ∫ t in (0 : ℝ)..y, stdNormalPDF t := by
    funext y
    linarith [stdNormalCDF_sub_eq_intervalIntegral 0 y]
  rw [heq]
  simpa using h0.const_add (stdNormalCDF 0)

theorem continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdNormalCDF x).continuousAt

theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_stdNormalCDF x).deriv]
    exact stdNormalPDF_pos x

theorem stdNormalCDF_sub_le (a b : ℝ) (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b - a) := by
  rw [stdNormalCDF_sub_eq_intervalIntegral, intervalIntegral.integral_of_le hab]
  have hle : ∫ t in Ioc a b, stdNormalPDF t ≤
      ∫ _t in Ioc a b, (Real.sqrt (2 * Real.pi))⁻¹ := by
    refine setIntegral_mono_on integrable_stdNormalPDF.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ =>
      stdNormalPDF_le_inv_sqrt_two_pi t
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

theorem stdNormalCDF_sub_le_one_mul (a b : ℝ) (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a ≤ b - a := by
  refine (stdNormalCDF_sub_le a b hab).trans ?_
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    exact inv_le_one_of_one_le₀ this
  nlinarith

theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  have hIoi : ∫ t in Ioi x, stdNormalPDF t = 1 - stdNormalCDF x := by
    have hunion : Iic x ∪ Ioi x = univ := Iic_union_Ioi
    have hdisj : Disjoint (Iic x) (Ioi x) := disjoint_left.2 fun t ht1 ht2 => not_lt_of_ge ht1 ht2
    have hadd := setIntegral_union hdisj measurableSet_Ioi
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
    rw [hunion, setIntegral_univ, integral_stdNormalPDF_eq_one] at hadd
    change 1 = stdNormalCDF x + ∫ t in Ioi x, stdNormalPDF t at hadd
    linarith
  have hneg : ∫ t in Iic (-x), stdNormalPDF t = ∫ t in Ioi x, stdNormalPDF t := by
    rw [← _root_.integral_comp_neg_Ioi x stdNormalPDF]
    simp_rw [stdNormalPDF_neg]
  exact hneg.trans hIoi

@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0
  simp only [neg_zero] at h
  linarith

theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (nhds 1) := by
  have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext t
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge t
  have hseq : Tendsto (fun n : ℕ => stdNormalCDF n) atTop (nhds 1) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := stdNormalPDF)
      (s := fun n : ℕ => Iic (n : ℝ)) (fun n => measurableSet_Iic)
      (fun a b hab => Iic_subset_Iic.2 (Nat.cast_le.2 hab))
      (by rw [hunion]; exact integrable_stdNormalPDF.integrableOn)
    rw [hunion, setIntegral_univ, integral_stdNormalPDF_eq_one] at h
    exact h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨N, hN⟩ := (tendsto_order.1 hseq).1 a ha |>.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
    exact (hN N le_rfl).trans_le (strictMono_stdNormalCDF.monotone hx)
  · filter_upwards with x
    have hle1 : stdNormalCDF x ≤ 1 := by
      rw [← integral_stdNormalPDF_eq_one]
      exact setIntegral_le_integral integrable_stdNormalPDF (ae_of_all _ stdNormalPDF_nonneg)
    exact hle1.trans_lt hb

theorem tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (nhds 0) := by
  have h := (tendsto_stdNormalCDF_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr fun x => ?_
  dsimp only [Function.comp]
  have := stdNormalCDF_neg (-x)
  simp only [neg_neg] at this
  linarith

theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  have hlt : stdNormalCDF (x - 1) < stdNormalCDF x := strictMono_stdNormalCDF (by linarith)
  have hnonneg : 0 ≤ stdNormalCDF (x - 1) :=
    setIntegral_nonneg measurableSet_Iic fun t _ => stdNormalPDF_nonneg t
  linarith

theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  have h := stdNormalCDF_pos (-x)
  rw [stdNormalCDF_neg] at h
  linarith

theorem exists_unique_stdNormalCDF {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃! z : ℝ, stdNormalCDF z = u := by
  obtain ⟨x₁, hx₁⟩ := ((tendsto_order.1 tendsto_stdNormalCDF_atBot).2 u hu.1).exists
  obtain ⟨x₂, hx₂⟩ := ((tendsto_order.1 tendsto_stdNormalCDF_atTop).1 u hu.2).exists
  have hle : x₁ ≤ x₂ := by
    by_contra hgt
    have := strictMono_stdNormalCDF (lt_of_not_ge hgt)
    linarith
  have hmem : u ∈ Icc (stdNormalCDF x₁) (stdNormalCDF x₂) := ⟨hx₁.le, hx₂.le⟩
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc hle continuous_stdNormalCDF.continuousOn hmem
  exact ⟨z, hz, fun z' hz' => strictMono_stdNormalCDF.injective (hz'.trans hz.symm)⟩

/-- Standard normal quantile function `Φ⁻¹(u)` on `(0, 1)` (defined as `0` outside `(0, 1)`). -/
noncomputable def stdNormalQuantile (u : ℝ) : ℝ :=
  if hu : u ∈ Ioo (0 : ℝ) 1 then (exists_unique_stdNormalCDF hu).choose else 0

theorem stdNormalCDF_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdNormalCDF (stdNormalQuantile u) = u := by
  simp only [stdNormalQuantile, hu, ↓reduceDIte]
  exact (exists_unique_stdNormalCDF hu).choose_spec.1

theorem stdNormalQuantile_cdf (z : ℝ) : stdNormalQuantile (stdNormalCDF z) = z := by
  have hu : stdNormalCDF z ∈ Ioo (0 : ℝ) 1 := ⟨stdNormalCDF_pos z, stdNormalCDF_lt_one z⟩
  exact strictMono_stdNormalCDF.injective (stdNormalCDF_quantile hu)

theorem stdNormalQuantile_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdNormalQuantile (1 - u) = -stdNormalQuantile u := by
  have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  apply strictMono_stdNormalCDF.injective
  rw [stdNormalCDF_quantile hu', stdNormalCDF_neg, stdNormalCDF_quantile hu]

theorem stdNormalQuantile_pos {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    0 < stdNormalQuantile u := by
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hu2⟩
  by_contra hle
  have h1 : stdNormalCDF (stdNormalQuantile u) ≤ stdNormalCDF 0 :=
    strictMono_stdNormalCDF.monotone (not_lt.1 hle)
  rw [stdNormalCDF_quantile hu, stdNormalCDF_zero] at h1
  linarith

theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_contra hle
  have h1 := strictMono_stdNormalCDF.monotone (not_lt.1 hle)
  rw [stdNormalCDF_quantile hu, stdNormalCDF_quantile hv] at h1
  linarith

theorem continuousOn_stdNormalQuantile : ContinuousOn stdNormalQuantile (Ioo (0 : ℝ) 1) := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let z := stdNormalQuantile u
  have hlo : stdNormalCDF (z - ε / 2) < u := by
    rw [← stdNormalCDF_quantile hu]
    exact strictMono_stdNormalCDF (by linarith)
  have hhi : u < stdNormalCDF (z + ε / 2) := by
    rw [← stdNormalCDF_quantile hu]
    exact strictMono_stdNormalCDF (by linarith)
  refine ⟨min (u - stdNormalCDF (z - ε / 2)) (stdNormalCDF (z + ε / 2) - u),
    lt_min (by linarith) (by linarith), fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : stdNormalCDF (z - ε / 2) < stdNormalCDF (stdNormalQuantile v) := by
    rw [stdNormalCDF_quantile hv]
    linarith [(abs_lt.1 hdist).1, min_le_left (u - stdNormalCDF (z - ε / 2))
      (stdNormalCDF (z + ε / 2) - u)]
  have h2 : stdNormalCDF (stdNormalQuantile v) < stdNormalCDF (z + ε / 2) := by
    rw [stdNormalCDF_quantile hv]
    linarith [(abs_lt.1 hdist).2, min_le_right (u - stdNormalCDF (z - ε / 2))
      (stdNormalCDF (z + ε / 2) - u)]
  have hz1 : z - ε / 2 < stdNormalQuantile v := strictMono_stdNormalCDF.lt_iff_lt.1 h1
  have hz2 : stdNormalQuantile v < z + ε / 2 := strictMono_stdNormalCDF.lt_iff_lt.1 h2
  rw [abs_lt]
  constructor <;> linarith

/-! ### 2. Gaussian Unimodality & Minimum Fixed-Mass Interval Width -/

/-- **Gaussian Unimodality (Symmetric Interval Optimality)**:
for any width `w ≥ 0`, the standard normal mass `Φ(a + w) - Φ(a)` is maximized at the symmetric
interval `a = -w / 2`, where it equals `2 Φ(w / 2) - 1`. -/
theorem stdNormalCDF_interval_le_symmetric (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    stdNormalCDF (a + w) - stdNormalCDF a ≤ 2 * stdNormalCDF (w / 2) - 1 := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
  let g : ℝ → ℝ := fun x => stdNormalCDF (x + w) - stdNormalCDF x
  have hderiv : ∀ x, HasDerivAt g (stdNormalPDF (x + w) - stdNormalPDF x) x := fun x => by
    have h1 : HasDerivAt (fun y => stdNormalCDF (y + w)) (stdNormalPDF (x + w)) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_stdNormalCDF (x + w)).comp x ((hasDerivAt_id x).add_const w)
    exact h1.sub (hasDerivAt_stdNormalCDF x)
  have hg_sym : g (-w / 2) = 2 * stdNormalCDF (w / 2) - 1 := by
    dsimp [g]
    have hrew : -w / 2 + w = w / 2 := by ring
    have hneg : -w / 2 = -(w / 2) := by ring
    rw [hrew, hneg, stdNormalCDF_neg]
    ring
  rw [← hg_sym]
  change g a ≤ g (-w / 2)
  have hsign : ∀ x, 0 ≤ stdNormalPDF (x + w) - stdNormalPDF x ↔ x ≤ -w / 2 := by
    intro x
    rw [sub_nonneg, stdNormalPDF_eq, stdNormalPDF_eq]
    have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [mul_le_mul_iff_right₀ hpos, Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith
  rcases le_total a (-w / 2) with hle | hge
  · have hmono : MonotoneOn g (Iic (-w / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hderiv x).deriv]
      exact (hsign x).2 (le_of_lt (by simpa [interior_Iic] using hx))
    exact hmono hle (le_refl _) hle
  · have hanti : AntitoneOn g (Ici (-w / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hderiv x).deriv]
      have hx' : -w / 2 < x := by simpa [interior_Ici] using hx
      have hnot : ¬ (0 ≤ stdNormalPDF (x + w) - stdNormalPDF x) := by
        rw [hsign]; linarith
      linarith
    exact hanti (le_refl _) hge hge

theorem stdNormalCDF_symmetric_interval (w : ℝ) :
    stdNormalCDF (-w / 2 + w) - stdNormalCDF (-w / 2) = 2 * stdNormalCDF (w / 2) - 1 := by
  have hrew : -w / 2 + w = w / 2 := by ring
  have hneg : -w / 2 = -(w / 2) := by ring
  rw [hrew, hneg, stdNormalCDF_neg]
  ring

/-- Abstract monotone `[0, 1]`-valued cumulative distribution function. -/
def IsCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1)

theorem isCDF_stdNormalCDF : IsCDF stdNormalCDF :=
  ⟨strictMono_stdNormalCDF.monotone, fun x => (stdNormalCDF_pos x).le,
    fun x => (stdNormalCDF_lt_one x).le⟩

/-- Pointwise convergence of a sequence of CDFs to a limit CDF `G`. -/
def TendstoCDF (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun n => F n x) atTop (nhds (G x))

/-- Minimum width `w ≥ 0` of a real interval `(a, a + w]` capturing CDF mass at least `u`. -/
noncomputable def minMassWidth (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {w : ℝ | 0 ≤ w ∧ ∃ a : ℝ, u ≤ F (a + w) - F a}

/-- Exact minimum fixed-mass interval width of the standard normal `N(0, 1)` is
`2 * Φ⁻¹((1 + u) / 2)`. -/
theorem minMassWidth_stdNormalCDF {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    minMassWidth stdNormalCDF u = 2 * stdNormalQuantile ((1 + u) / 2) := by
  have hu' : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hq_pos : 0 < stdNormalQuantile ((1 + u) / 2) :=
    stdNormalQuantile_pos (by linarith [hu.1]) hu'.2
  set w₀ := 2 * stdNormalQuantile ((1 + u) / 2)
  have hw₀_mem : w₀ ∈ {w : ℝ | 0 ≤ w ∧ ∃ a : ℝ, u ≤ stdNormalCDF (a + w) - stdNormalCDF a} := by
    refine ⟨by positivity, -w₀ / 2, ?_⟩
    rw [stdNormalCDF_symmetric_interval]
    have hhalf : w₀ / 2 = stdNormalQuantile ((1 + u) / 2) := by dsimp [w₀]; ring
    rw [hhalf, stdNormalCDF_quantile hu']
    linarith
  refine le_antisymm (csInf_le ⟨0, fun w hw => hw.1⟩ hw₀_mem) ?_
  refine le_csInf ⟨w₀, hw₀_mem⟩ fun w hw => ?_
  obtain ⟨hw0, a, ha⟩ := hw
  have hsym := ha.trans (stdNormalCDF_interval_le_symmetric a hw0)
  have hle : (1 + u) / 2 ≤ stdNormalCDF (w / 2) := by linarith
  rw [← stdNormalCDF_quantile hu'] at hle
  have hq := strictMono_stdNormalCDF.le_iff_le.1 hle
  dsimp [w₀]
  linarith

/-- Scaling property of `minMassWidth`: rescaling `G x = F ((x - μ) / σ)` with `σ > 0`
scales `minMassWidth` by exactly `σ`. -/
theorem minMassWidth_affine_rescale (F : ℝ → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    minMassWidth (fun x => F ((x - μ) / σ)) u = σ * minMassWidth F u := by
  unfold minMassWidth
  have hset :
      {w : ℝ | 0 ≤ w ∧ ∃ a : ℝ, u ≤ F ((a + w - μ) / σ) - F ((a - μ) / σ)} =
      (fun v => σ * v) '' {v : ℝ | 0 ≤ v ∧ ∃ b : ℝ, u ≤ F (b + v) - F b} := by
    ext w
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hw, a, ha⟩
      refine ⟨w / σ, ⟨div_nonneg hw hσ.le, (a - μ) / σ, ?_⟩, mul_div_cancel₀ w hσ.ne'⟩
      have hrew : (a - μ) / σ + w / σ = (a + w - μ) / σ := by ring
      rwa [hrew]
    · rintro ⟨v, ⟨hv, b, hb⟩, rfl⟩
      refine ⟨mul_nonneg hσ.le hv, μ + σ * b, ?_⟩
      have h1 : (μ + σ * b + σ * v - μ) / σ = b + v := by field_simp [hσ.ne']; ring
      have h2 : (μ + σ * b - μ) / σ = b := by field_simp [hσ.ne']; ring
      rwa [h1, h2]
  rw [hset]
  set S : Set ℝ := {v : ℝ | 0 ≤ v ∧ ∃ b : ℝ, u ≤ F (b + v) - F b}
  rcases S.eq_empty_or_nonempty with hE | hNE
  · simp [hE]
  · have hbdd : BddBelow S := ⟨0, fun _ hv => hv.1⟩
    have hbdd_im : BddBelow ((fun v => σ * v) '' S) :=
      ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact mul_nonneg hσ.le hv.1⟩
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hσ]
      refine le_csInf hNE fun v hv => ?_
      rw [div_le_iff₀' hσ]
      exact csInf_le hbdd_im ⟨v, hv, rfl⟩
    · refine le_csInf (hNE.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hv) hσ.le

/-! ### 3. Pólya Uniform Convergence & Exact Fixed-Mass Width Transfer -/

/-- **Pólya's Uniform Convergence Theorem**: if `F n` are monotone `[0, 1]`-valued CDFs converging
pointwise to `stdNormalCDF`, then convergence is uniform on all of `ℝ`. -/
theorem tendsto_uniform_of_tendstoCDF {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, IsCDF (F n)) (hconv : TendstoCDF F stdNormalCDF) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |F n x - stdNormalCDF x| ≤ ε := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := ((tendsto_order.1 tendsto_stdNormalCDF_atBot).2 (ε / 3) (by positivity)).exists
  obtain ⟨M₂, hM₂⟩ := ((tendsto_order.1 tendsto_stdNormalCDF_atTop).1 (1 - ε / 3)
    (by linarith)).exists
  set M := max (max (-M₁) M₂) 1 with hMdef
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlo : stdNormalCDF (-M) < ε / 3 := by
    have : -M ≤ M₁ := by
      have := le_max_left (-M₁) M₂
      have := le_max_left (max (-M₁) M₂) 1
      linarith
    exact (strictMono_stdNormalCDF.monotone this).trans_lt hM₁
  have hhi : 1 - ε / 3 < stdNormalCDF M := by
    have : M₂ ≤ M := (le_max_right (-M₁) M₂).trans (le_max_left _ _)
    exact hM₂.trans_le (strictMono_stdNormalCDF.monotone this)
  -- Partition `[-M, M]` into `K` equal subintervals of length `2M / K ≤ ε / 3`
  obtain ⟨K, hK⟩ := exists_nat_gt (6 * M / ε)
  have hKpos : 0 < K := by
    by_contra h0
    have : K = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 6 * M / ε := by positivity
    linarith
  let grid (k : ℕ) : ℝ := -M + (k : ℝ) * (2 * M / (K : ℝ))
  have hgrid0 : grid 0 = -M := by simp [grid]
  have hgridK : grid K = M := by
    dsimp [grid]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hKpos.ne'
    field_simp [hKne]; ring
  have hstep : 2 * M / (K : ℝ) ≤ ε / 3 := by
    have hKposR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
    rw [div_le_iff₀ hKposR]
    have h1 : 6 * M < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hK
    linarith
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (K + 1),
      |F n (grid k) - stdNormalCDF (grid k)| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro k _
    have hk := Metric.tendsto_atTop.1 (hconv (grid k)) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := hk
    exact eventually_atTop.2 ⟨N, fun n hn => by
      simpa [Real.dist_eq] using (hN n hn).le⟩
  filter_upwards [hev] with n hn x
  have hFn := hF n
  rcases lt_or_ge x (-M) with hxlo | hxge
  · have h1 : F n x ≤ F n (-M) := hFn.1 hxlo.le
    have h2 : |F n (-M) - stdNormalCDF (-M)| ≤ ε / 3 := by
      simpa [hgrid0] using hn 0 (Finset.mem_range.2 (Nat.succ_pos K))
    have h3 : 0 ≤ F n x := hFn.2.1 x
    have h4 : 0 ≤ stdNormalCDF x := (stdNormalCDF_pos x).le
    have h5 : stdNormalCDF x ≤ stdNormalCDF (-M) := strictMono_stdNormalCDF.monotone hxlo.le
    rw [abs_le]
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
  · rcases lt_or_ge M x with hxhi | hxle
    · have h1 : F n M ≤ F n x := hFn.1 hxhi.le
      have h2 : |F n M - stdNormalCDF M| ≤ ε / 3 := by
        simpa [hgridK] using hn K (Finset.mem_range.2 (Nat.lt_succ_self K))
      have h3 : F n x ≤ 1 := hFn.2.2 x
      have h4 : stdNormalCDF x ≤ 1 := (stdNormalCDF_lt_one x).le
      have h5 : stdNormalCDF M ≤ stdNormalCDF x := strictMono_stdNormalCDF.monotone hxhi.le
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
    · -- `x ∈ [-M, M]`: locate cell `k` with `grid k ≤ x ≤ grid (k + 1)`
      have hKposR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
      have hstep_pos : 0 < 2 * M / (K : ℝ) := by positivity
      let t := (x + M) / (2 * M / (K : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hstep_pos.le
      have htK : t ≤ (K : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have hKne : (K : ℝ) ≠ 0 := hKposR.ne'
        have : (K : ℝ) * (2 * M / (K : ℝ)) = 2 * M := by field_simp [hKne]
        linarith
      let k := min (K - 1) ⌊t⌋₊
      have hk_lt : k < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hKpos one_pos)
      have hkx_lo : grid k ≤ x := by
        have hk_le : (k : ℝ) ≤ t := by
          exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le ht0)
        dsimp [grid]
        have := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
        rw [div_mul_cancel₀ _ hstep_pos.ne'] at this
        linarith
      have hkx_hi : x ≤ grid (k + 1) := by
        rcases le_or_gt (K - 1) ⌊t⌋₊ with hge' | hlt'
        · have hk_eq : k = K - 1 := min_eq_left hge'
          have hk1 : k + 1 = K := by omega
          rw [hk1, hgridK]; exact hxle
        · have hk_eq : k = ⌊t⌋₊ := min_eq_right hlt'.le
          have hlt_t : t < (k + 1 : ℝ) := by
            rw [hk_eq]; exact Nat.lt_floor_add_one t
          dsimp [grid]
          have := mul_lt_mul_of_pos_right hlt_t hstep_pos
          rw [div_mul_cancel₀ _ hstep_pos.ne'] at this
          push_cast
          linarith
      have hgk := hn k (Finset.mem_range.2 (by omega))
      have hgk1 := hn (k + 1) (Finset.mem_range.2 (by omega))
      have hΦ_diff : stdNormalCDF (grid (k + 1)) - stdNormalCDF (grid k) ≤ ε / 3 := by
        have hdiff : grid (k + 1) - grid k = 2 * M / (K : ℝ) := by
          dsimp [grid]; push_cast; ring
        have hle_g : grid k ≤ grid (k + 1) := by linarith
        exact (stdNormalCDF_sub_le_one_mul _ _ hle_g).trans (by rw [hdiff]; exact hstep)
      have hΦ_lo : stdNormalCDF (grid k) ≤ stdNormalCDF x := strictMono_stdNormalCDF.monotone hkx_lo
      have hΦ_hi : stdNormalCDF x ≤ stdNormalCDF (grid (k + 1)) :=
        strictMono_stdNormalCDF.monotone hkx_hi
      have hF_lo : F n (grid k) ≤ F n x := hFn.1 hkx_lo
      have hF_hi : F n x ≤ F n (grid (k + 1)) := hFn.1 hkx_hi
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 hgk).1, (abs_le.1 hgk).2,
        (abs_le.1 hgk1).1, (abs_le.1 hgk1).2]

/-- **Exact Standardized Concentration-Width Transfer Theorem**:
if `F n` are CDFs converging pointwise to `stdNormalCDF`, then for every target mass `u ∈ (0, 1)`,
`minMassWidth (F n) u → 2 * Φ⁻¹((1 + u) / 2)`. -/
theorem tendsto_minMassWidth_of_tendstoCDF {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, IsCDF (F n)) (hconv : TendstoCDF F stdNormalCDF)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => minMassWidth (F n) u) atTop
      (nhds (2 * stdNormalQuantile ((1 + u) / 2))) := by
  have hu' : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set z₀ := stdNormalQuantile ((1 + u) / 2)
  have hz₀_pos : 0 < z₀ := stdNormalQuantile_pos (by linarith [hu.1]) hu'.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` small enough that shifting `u` by `± 2δ` shifts `2 Φ⁻¹((1+u)/2)` by `< ε`
  have hcont := Metric.continuousWithinAt_iff.1 (continuousOn_stdNormalQuantile ((1 + u) / 2) hu')
    (ε / 2) (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀_map⟩ := hcont
  let δ := min (min (δ₀ / 2) ((1 - u) / 4)) (u / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith [hu.2])) (by linarith [hu.1])
  have hu_plus : (1 + (u + 2 * δ)) / 2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : δ ≤ (1 - u) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_minus : (1 + (u - 2 * δ)) / 2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : δ ≤ u / 4 := min_le_right _ _
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd_plus : dist ((1 + (u + 2 * δ)) / 2) ((1 + u) / 2) < δ₀ := by
    rw [Real.dist_eq]
    have h1 : (1 + (u + 2 * δ)) / 2 - (1 + u) / 2 = δ := by ring
    have h2 : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [h1, abs_of_pos hδ_pos]; linarith
  have hd_minus : dist ((1 + (u - 2 * δ)) / 2) ((1 + u) / 2) < δ₀ := by
    rw [Real.dist_eq]
    have h1 : (1 + (u - 2 * δ)) / 2 - (1 + u) / 2 = -δ := by ring
    have h2 : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [h1, abs_neg, abs_of_pos hδ_pos]; linarith
  have hq_plus := hδ₀_map hu_plus hd_plus
  have hq_minus := hδ₀_map hu_minus hd_minus
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_uniform_of_tendstoCDF hF hconv δ hδ_pos)
  refine ⟨N, fun n hn => ?_⟩
  have hunif := hN n hn
  set w_plus := 2 * stdNormalQuantile ((1 + (u + 2 * δ)) / 2)
  set w_minus := 2 * stdNormalQuantile ((1 + (u - 2 * δ)) / 2)
  have hw_plus_pos : 0 < w_plus := by
    have := stdNormalQuantile_pos (by linarith [hu.1, hδ_pos]) hu_plus.2
    positivity
  have hw_plus_mem : w_plus ∈ {w : ℝ | 0 ≤ w ∧ ∃ a : ℝ, u ≤ F n (a + w) - F n a} := by
    refine ⟨hw_plus_pos.le, -w_plus / 2, ?_⟩
    have h1 := abs_le.1 (hunif (-w_plus / 2 + w_plus))
    have h2 := abs_le.1 (hunif (-w_plus / 2))
    have hsym := stdNormalCDF_symmetric_interval w_plus
    have hhalf : w_plus / 2 = stdNormalQuantile ((1 + (u + 2 * δ)) / 2) := by dsimp [w_plus]; ring
    rw [hhalf, stdNormalCDF_quantile hu_plus] at hsym
    linarith
  have hupper : minMassWidth (F n) u ≤ w_plus :=
    csInf_le ⟨0, fun _ hw => hw.1⟩ hw_plus_mem
  have hlower : w_minus ≤ minMassWidth (F n) u := by
    refine le_csInf ⟨w_plus, hw_plus_mem⟩ fun w hw => ?_
    obtain ⟨hw0, a, ha⟩ := hw
    have h1 := abs_le.1 (hunif (a + w))
    have h2 := abs_le.1 (hunif a)
    have hΦ_ge : u - 2 * δ ≤ stdNormalCDF (a + w) - stdNormalCDF a := by linarith
    have hsym := hΦ_ge.trans (stdNormalCDF_interval_le_symmetric a hw0)
    have hle : (1 + (u - 2 * δ)) / 2 ≤ stdNormalCDF (w / 2) := by linarith
    rw [← stdNormalCDF_quantile hu_minus] at hle
    have hq := strictMono_stdNormalCDF.le_iff_le.1 hle
    dsimp [w_minus]
    linarith
  rw [Real.dist_eq, abs_lt]
  rw [Real.dist_eq] at hq_plus hq_minus
  constructor
  · linarith [(abs_lt.1 hq_minus).1]
  · linarith [(abs_lt.1 hq_plus).2]

/-- **Exact Rescaled Concentration-Width Transfer Theorem**:
if `G n x = F n ((x - μ n) / σ n)` with `σ n > 0`, `F n` CDFs converging to `stdNormalCDF`,
then for every `u ∈ (0, 1)`,
`minMassWidth (G n) u / (2 * Φ⁻¹((1 + u) / 2) * σ n) → 1`. -/
theorem tendsto_minMassWidth_rescaled {F : ℕ → ℝ → ℝ} {μ σ : ℕ → ℝ}
    (hF : ∀ n, IsCDF (F n)) (hconv : TendstoCDF F stdNormalCDF)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n =>
        minMassWidth (fun x => F n ((x - μ n) / σ n)) u /
          (2 * stdNormalQuantile ((1 + u) / 2) * σ n))
      atTop (nhds 1) := by
  have hu' : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set c := 2 * stdNormalQuantile ((1 + u) / 2)
  have hc_pos : 0 < c := by
    have := stdNormalQuantile_pos (by linarith [hu.1]) hu'.2
    positivity
  have hbase := (tendsto_minMassWidth_of_tendstoCDF hF hconv hu).div_const c
  rw [div_self hc_pos.ne'] at hbase
  refine hbase.congr' ?_
  filter_upwards [hσ] with n hσn
  rw [minMassWidth_affine_rescale (F n) (μ n) hσn u]
  field_simp [hc_pos.ne', hσn.ne']

/-- **Discrete / Integer-Valued Concentration-Width Corollary**:
when `σ n → +∞` and an integer-valued width sequence `k n : ℕ` lies within an additive `O(1)`
constant `C` of `minMassWidth (G n) u` (for example, the shortest integer interval of length `k_n`
capturing mass `≥ u`), we have `k n / (2 * Φ⁻¹((1 + u) / 2) * σ n) → 1`. -/
theorem tendsto_intIntervalWidth_of_tendstoCDF {F : ℕ → ℝ → ℝ} {μ σ : ℕ → ℝ} {k : ℕ → ℕ}
    (hF : ∀ n, IsCDF (F n)) (hconv : TendstoCDF F stdNormalCDF)
    (hσ_top : Tendsto σ atTop atTop)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {C : ℝ}
    (hk : ∀ᶠ n in atTop,
      |(k n : ℝ) - minMassWidth (fun x => F n ((x - μ n) / σ n)) u| ≤ C) :
    Tendsto (fun n => (k n : ℝ) / (2 * stdNormalQuantile ((1 + u) / 2) * σ n))
      atTop (nhds 1) := by
  have hu' : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set c := 2 * stdNormalQuantile ((1 + u) / 2)
  have hc_pos : 0 < c := by
    have := stdNormalQuantile_pos (by linarith [hu.1]) hu'.2
    positivity
  have hσ_pos : ∀ᶠ n in atTop, 0 < σ n := hσ_top.eventually (eventually_gt_atTop 0)
  have hmain := tendsto_minMassWidth_rescaled (μ := μ) hF hconv hσ_pos hu
  have herr_zero : Tendsto (fun n =>
      ((k n : ℝ) - minMassWidth (fun x => F n ((x - μ n) / σ n)) u) / (c * σ n))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n => (max C 0) / (c * σ n)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop (hσ_top.const_mul_atTop hc_pos)
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hk, hσ_pos] with n hkn hσn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hc_pos hσn)]
    exact div_le_div_of_nonneg_right (hkn.trans (le_max_left C 0)) (mul_pos hc_pos hσn).le
  have hsum := hmain.add herr_zero
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hσ_pos] with n _
  change minMassWidth (fun x => F n ((x - μ n) / σ n)) u / (c * σ n) +
      ((k n : ℝ) - minMassWidth (fun x => F n ((x - μ n) / σ n)) u) / (c * σ n) =
    (k n : ℝ) / (c * σ n)
  rw [← add_div, add_sub_cancel]

/-! ### 4. Slutsky Perturbation Theorem (Abstract Sandwich + Measure-Theoretic Form) -/

/-- **Abstract Slutsky Sandwich**: if `F_X → Φ` pointwise and `F_Y` satisfies the two-sided
Slutsky sandwich `F_X (x - ε) - δ(ε, n) ≤ F_Y x ≤ F_X (x + ε) + δ(ε, n)` with `δ(ε, n) → 0`
for every `ε > 0`, then `F_Y → Φ` pointwise. -/
theorem tendstoCDF_of_slutsky_sandwich {FX FY : ℕ → ℝ → ℝ}
    (hFX : TendstoCDF FX stdNormalCDF)
    (hsand : ∀ ε > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ∀ x : ℝ, FX n (x - ε) - δ n ≤ FY n x ∧ FY n x ≤ FX n (x + ε) + δ n) :
    TendstoCDF FY stdNormalCDF := by
  intro x
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `ε > 0` so `Φ(x + ε) - Φ(x) ≤ η / 4` and `Φ(x) - Φ(x - ε) ≤ η / 4`
  let ε := η / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hsand ε hε
  have h1 := Metric.tendsto_atTop.1 (hFX (x - ε)) (η / 4) (by positivity)
  have h2 := Metric.tendsto_atTop.1 (hFX (x + ε)) (η / 4) (by positivity)
  have h3 := Metric.tendsto_atTop.1 hδ_lim (η / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  obtain ⟨N₃, hN₃⟩ := h3
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 hδ_ev
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => ?_⟩
  have hle1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hle2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hle3 : N₃ ≤ n := (le_max_left N₃ N₄).trans ((le_max_right _ _).trans hn)
  have hle4 : N₄ ≤ n := (le_max_right N₃ N₄).trans ((le_max_right _ _).trans hn)
  have hs := hN₄ n hle4 x
  have hb1 := abs_lt.1 (by simpa [Real.dist_eq] using hN₁ n hle1)
  have hb2 := abs_lt.1 (by simpa [Real.dist_eq] using hN₂ n hle2)
  have hb3 := abs_lt.1 (by simpa [Real.dist_eq, sub_zero] using hN₃ n hle3)
  have hΦ_up : stdNormalCDF (x + ε) - stdNormalCDF x ≤ ε :=
    stdNormalCDF_sub_le_one_mul x (x + ε) (by linarith) |>.trans_eq (by ring)
  have hΦ_lo : stdNormalCDF x - stdNormalCDF (x - ε) ≤ ε :=
    stdNormalCDF_sub_le_one_mul (x - ε) x (by linarith) |>.trans_eq (by ring)
  rw [Real.dist_eq, abs_lt]
  have hε_eq : ε = η / 4 := rfl
  constructor
  · linarith [hs.1, hb1.1, hb3.2, hΦ_lo, hε_eq]
  · linarith [hs.2, hb2.2, hb3.2, hΦ_up, hε_eq]

/-- **Measure-Theoretic Slutsky Theorem**: on any probability space `(Ω, P)`, if
`Y_n = X_n + R_n`, the CDF of `(X_n - μ_n) / σ_n` converges to `Φ`, and `R_n / σ_n →_P 0`
(i.e. `P(|R_n| > ε σ_n) → 0` for every `ε > 0`), then the CDF of `(Y_n - μ_n) / σ_n` also
converges to `Φ`. -/
theorem tendstoCDF_of_measure_slutsky {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X R : ℕ → Ω → ℝ) (μ σ : ℕ → ℝ)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (hX : TendstoCDF (fun n x => (P {ω | (X n ω - μ n) / σ n ≤ x}).toReal) stdNormalCDF)
    (hR : ∀ ε > 0, Tendsto (fun n => (P {ω | ε * σ n < |R n ω|}).toReal) atTop (nhds 0)) :
    TendstoCDF (fun n x => (P {ω | (X n ω + R n ω - μ n) / σ n ≤ x}).toReal) stdNormalCDF := by
  refine tendstoCDF_of_slutsky_sandwich hX fun ε hε => ?_
  refine ⟨fun n => (P {ω | ε * σ n < |R n ω|}).toReal, hR ε hε, ?_⟩
  filter_upwards [hσ] with n hσn x
  have hfin : ∀ s : Set Ω, P s ≠ ⊤ := fun s => measure_ne_top P s
  have hsub_lo : {ω | (X n ω - μ n) / σ n ≤ x - ε} ⊆
      {ω | (X n ω + R n ω - μ n) / σ n ≤ x} ∪ {ω | ε * σ n < |R n ω|} := by
    intro ω hω
    by_cases hbig : ε * σ n < |R n ω|
    · exact Or.inr hbig
    · left
      have hle : |R n ω| ≤ ε * σ n := not_lt.1 hbig
      have hR_le : R n ω ≤ ε * σ n := (abs_le.1 hle).2
      have hX_le : X n ω - μ n ≤ (x - ε) * σ n := (div_le_iff₀ hσn).1 hω
      change (X n ω + R n ω - μ n) / σ n ≤ x
      rw [div_le_iff₀ hσn]
      linarith
  have hsub_hi : {ω | (X n ω + R n ω - μ n) / σ n ≤ x} ⊆
      {ω | (X n ω - μ n) / σ n ≤ x + ε} ∪ {ω | ε * σ n < |R n ω|} := by
    intro ω hω
    by_cases hbig : ε * σ n < |R n ω|
    · exact Or.inr hbig
    · left
      have hle : |R n ω| ≤ ε * σ n := not_lt.1 hbig
      have hR_ge : -(ε * σ n) ≤ R n ω := (abs_le.1 hle).1
      have hY_le : X n ω + R n ω - μ n ≤ x * σ n := (div_le_iff₀ hσn).1 hω
      change (X n ω - μ n) / σ n ≤ x + ε
      rw [div_le_iff₀ hσn]
      linarith
  have hmeas_lo : (P {ω | (X n ω - μ n) / σ n ≤ x - ε}).toReal ≤
      (P {ω | (X n ω + R n ω - μ n) / σ n ≤ x}).toReal +
        (P {ω | ε * σ n < |R n ω|}).toReal := by
    have h1 := (measure_mono (μ := P) hsub_lo).trans (measure_union_le (μ := P) _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩) h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _)] at h2
  have hmeas_hi : (P {ω | (X n ω + R n ω - μ n) / σ n ≤ x}).toReal ≤
      (P {ω | (X n ω - μ n) / σ n ≤ x + ε}).toReal +
        (P {ω | ε * σ n < |R n ω|}).toReal := by
    have h1 := (measure_mono (μ := P) hsub_hi).trans (measure_union_le (μ := P) _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩) h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _)] at h2
  exact ⟨by linarith, hmeas_hi⟩

/-- **Slutsky Width-Preservation Corollary**: under the hypotheses of
`tendstoCDF_of_measure_slutsky`, `Y_n = X_n + R_n` has the exact same asymptotic fixed-mass
concentration width `minMassWidth (G_{Y_n}) u / (2 * Φ⁻¹((1 + u)/2) * σ_n) → 1`. -/
theorem tendsto_minMassWidth_of_measure_slutsky {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X R : ℕ → Ω → ℝ) (μ σ : ℕ → ℝ)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (hX : TendstoCDF (fun n x => (P {ω | (X n ω - μ n) / σ n ≤ x}).toReal) stdNormalCDF)
    (hR : ∀ ε > 0, Tendsto (fun n => (P {ω | ε * σ n < |R n ω|}).toReal) atTop (nhds 0))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n =>
        minMassWidth (fun x => (P {ω | (X n ω + R n ω - μ n) / σ n ≤ (x - μ n) / σ n}).toReal) u /
          (2 * stdNormalQuantile ((1 + u) / 2) * σ n))
      atTop (nhds 1) := by
  have hFY_cdf : ∀ n, IsCDF (fun x => (P {ω | (X n ω + R n ω - μ n) / σ n ≤ x}).toReal) := by
    intro n
    refine ⟨fun x y hxy => ?_, fun _ => ENNReal.toReal_nonneg, fun x => ?_⟩
    · have hsub : {ω | (X n ω + R n ω - μ n) / σ n ≤ x} ⊆
          {ω | (X n ω + R n ω - μ n) / σ n ≤ y} := fun _ hω => le_trans hω hxy
      exact ENNReal.toReal_mono (measure_ne_top P _) (P.mono hsub)
    · have hle : P {ω | (X n ω + R n ω - μ n) / σ n ≤ x} ≤ P univ := P.mono (subset_univ _)
      simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top P univ) hle
  exact tendsto_minMassWidth_rescaled hFY_cdf
    (tendstoCDF_of_measure_slutsky P X R μ σ hσ hX hR) hσ hu

/-! ### 5. Esseen Fejér-Smoothing-to-Gaussian-CDF Bridge -/

/-- **Esseen Smoothing Bridge to Gaussian CDF & Width Transfer**:
if `F n` are monotone `[0, 1]`-valued CDFs whose Fejér-smoothed discrepancy against `stdNormalCDF`
at bandwidth `T n → +∞` satisfies `|∫ u, (F n (x - u / T n) - Φ(x - u / T n)) * fejerKernel u| ≤ Δ n`
with `Δ n → 0`, then `TendstoCDF F stdNormalCDF` (and hence uniform convergence and exact
fixed-mass width transfer hold automatically). -/
theorem tendstoCDF_stdNormal_of_fejer_smoothed {F : ℕ → ℝ → ℝ} {T Δ : ℕ → ℝ}
    (hF : ∀ n, IsCDF (F n))
    (hT : Tendsto T atTop atTop)
    (hΔ : Tendsto Δ atTop (nhds 0))
    (hsmooth : ∀ᶠ n in atTop, ∀ x : ℝ,
      |∫ u, (F n (x - u / T n) - stdNormalCDF (x - u / T n)) * fejerKernel u| ≤ Δ n) :
    TendstoCDF F stdNormalCDF := by
  obtain ⟨C, hC0, hEsseen⟩ := abs_le_of_smoothed_le
  have hTpos : ∀ᶠ n in atTop, 0 < T n := hT.eventually (eventually_gt_atTop 0)
  have hbound : Tendsto (fun n => C * (Δ n + (Real.sqrt (2 * Real.pi))⁻¹ / T n))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n => (Real.sqrt (2 * Real.pi))⁻¹ / T n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hT
    simpa using (hΔ.add hinv).const_mul C
  intro x
  have hsub : Tendsto (fun n => F n x - stdNormalCDF x) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hsmooth, hTpos] with n hsn hTn
    have hD_meas : Measurable fun y => F n y - stdNormalCDF y :=
      (hF n).1.measurable.sub continuous_stdNormalCDF.measurable
    have hD_bdd : ∀ y, |F n y - stdNormalCDF y| ≤ 1 := fun y => by
      rw [abs_le]
      have h1 := (hF n).2.1 y
      have h2 := (hF n).2.2 y
      have h3 := (stdNormalCDF_pos y).le
      have h4 := (stdNormalCDF_lt_one y).le
      constructor <;> linarith
    have hD_mono : ∀ y s, 0 ≤ s →
        (F n y - stdNormalCDF y) - (Real.sqrt (2 * Real.pi))⁻¹ * s ≤
          F n (y + s) - stdNormalCDF (y + s) := fun y s hs => by
      have h1 : F n y ≤ F n (y + s) := (hF n).1 (by linarith)
      have h2 : stdNormalCDF (y + s) - stdNormalCDF y ≤ (Real.sqrt (2 * Real.pi))⁻¹ * s := by
        simpa using stdNormalCDF_sub_le y (y + s) (by linarith)
      linarith
    have hres := hEsseen (fun y => F n y - stdNormalCDF y) (Real.sqrt (2 * Real.pi))⁻¹ (T n) (Δ n) 1
      hD_meas hD_bdd (by positivity) hTn hD_mono hsn x
    simpa [Real.norm_eq_abs] using hres
  simpa using hsub.add_const (stdNormalCDF x)

end ProbCombCLT.CLT
