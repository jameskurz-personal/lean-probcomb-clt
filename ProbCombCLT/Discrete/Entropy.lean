module

public import ProbCombCLT.Analysis.SumBounds
public import ProbCombCLT.Discrete.FinsetEntropy
public import ProbCombCLT.Discrete.Independent

/-!
# Shannon Entropy on Measure-Free `SampleSpace`

Adapted from `constantterm/gln` (`ForMathlib/Entropy/Basic.lean` and
`ForMathlib/Entropy/Bounds.lean`, Apache-2.0) and ported to Lean 4.37.0 with `module`
headers by James Kurz (ORCID: 0009-0005-1784-7675).
-/

@[expose] public section

namespace ProbCombCLT.Discrete

open Function Filter Real Finset
open Fintype (card)
open scoped BigOperators

variable {Γ Δ α β σ : Type} [Fintype Γ] [Fintype Δ] [Fintype σ]

theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    finProb univ (p <| f ·) = finProb univ p := by
  classical simpa only [finProb_eq_expect] using hf.expect_comp (if p · then 1 else 0)

noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => finEntropy univ fun w : Pattern I => X (updateFinset 0 I w)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}

theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) :
    entropy (κ ∘ T) = 𝔼 x, finSurprisal univ κ (κ x) := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [finEntropy, finSurprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply,
    pattern_updateFinset]

theorem Uniform.entropy_eq (hT : Uniform T) : entropy T = log (Fintype.card Γ) := by
  have := hT.nonempty
  classical
  have h1 := hT.entropy_comp id
  have h2 : ∀ x : Γ, finSurprisal univ (id : Γ → Γ) x = log (Fintype.card Γ) := by
    intro x
    have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hfilt : (univ.filter fun y : Γ => y = x) = {x} := by ext y; simp
    simp only [finSurprisal, finProb, id_eq, hfilt, card_singleton, Nat.cast_one, card_univ,
      Real.log_div one_ne_zero hcard, Real.log_one, zero_sub, neg_neg]
  simp only [h2] at h1
  simpa using h1

theorem entropy_comp_injective {f : α → β} (hf : Injective f) : entropy (f ∘ X) = entropy X := by
  simp only [entropy, finEntropy, finSurprisal, finProb, comp_apply]
  congr 1
  funext I
  refine expect_congr rfl fun x _ => ?_
  have hfilt : ∀ (inst₁ : DecidablePred fun y : Pattern I =>
      f (X (updateFinset 0 I y)) = f (X (updateFinset 0 I x)))
      (inst₂ : DecidablePred fun y : Pattern I =>
        X (updateFinset 0 I y) = X (updateFinset 0 I x)),
      @Finset.filter _ _ inst₁ univ = @Finset.filter _ _ inst₂ univ := by
    intro _ _
    ext y
    simp [hf.eq_iff]
  rw [hfilt]

theorem entropy_const (a : α) : entropy (fun _ => a) = 0 :=
  ((uniform_pattern ∅).entropy_comp fun _ => a).trans (by
    have h : (𝔼 x : Pattern ∅, finSurprisal univ (fun _ : Pattern ∅ => a) a) =
        finEntropy univ (fun _ : Pattern ∅ => a) := rfl
    rw [h, finEntropy_const])

theorem entropy_pair_add_entropy_le {γ : Type} {Z : SampleSpace → γ} (hX : IsLocal X)
    (hY : IsLocal Y) (hZX : Z.FactorsThrough X) (hZY : Z.FactorsThrough Y) :
    entropy (pair X Y) + entropy Z ≤ entropy X + entropy Y := by
  obtain ⟨I, hXI, hYI⟩ := hX.exists_dependsOn_and hY
  obtain ⟨h, rfl⟩ : ∃ h, Z = h ∘ pattern I := exists_eq_comp_pattern fun _ _ eq => hZX (hXI eq)
  obtain ⟨f, rfl⟩ : ∃ f, X = f ∘ pattern I := exists_eq_comp_pattern hXI
  obtain ⟨g, rfl⟩ : ∃ g, Y = g ∘ pattern I := exists_eq_comp_pattern hYI
  have of_f : h.FactorsThrough f := (pattern_surjective I).forall₂.2 hZX
  have of_g : h.FactorsThrough g := (pattern_surjective I).forall₂.2 hZY
  have transfer {δ : Type} (κ : Pattern I → δ) : entropy (κ ∘ pattern I) = finEntropy univ κ :=
    (uniform_pattern I).entropy_comp κ
  calc entropy ((fun w => (f w, g w)) ∘ pattern I) + entropy (h ∘ pattern I)
      = finEntropy univ (fun w => (f w, g w)) + finEntropy univ h := by rw [transfer, transfer]
    _ ≤ finEntropy univ f + finEntropy univ g := finEntropy_prod_add_le of_f of_g
    _ = entropy (f ∘ pattern I) + entropy (g ∘ pattern I) := by rw [transfer, transfer]

theorem entropy_le_of_factorsThrough (hX : IsLocal X) (h : Y.FactorsThrough X) :
    entropy Y ≤ entropy X := by
  have diagonal : entropy (pair X X) = entropy X :=
    entropy_comp_injective (f := fun a => (a, a)) fun _ _ => congrArg Prod.fst
  linarith [entropy_pair_add_entropy_le hX hX h h]

theorem entropy_nonneg (hX : IsLocal X) : 0 ≤ entropy X :=
  entropy_const () ▸ entropy_le_of_factorsThrough hX fun _ _ _ => rfl

theorem Uniform.entropy_le_of_expect_abs_le (hT : Uniform T) {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    entropy (κ ∘ T) ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  have := hT.nonempty
  let ℓ (z : ℤ) := log (1 + 2 / s) + s * |(z : ℝ)|
  have total (t : Finset ℤ) : ∑ z ∈ t, exp (-ℓ z) ≤ 1 := calc
    ∑ z ∈ t, exp (-ℓ z)
      = (∑ z ∈ t, exp (-s) ^ z.natAbs) / (1 + 2 / s) := by
        simp [ℓ, ← sub_eq_add_neg, exp_sub, exp_log
          (by positivity : 0 < 1 + 2 / s), ← exp_natCast_mul, sum_div, mul_comm]
    _ ≤ (1 + 2 / s) / (1 + 2 / s) := by gcongr; exact sum_exp_neg_pow_natAbs_le pos t
    _ ≤ 1 := div_self_le_one _
  calc entropy (κ ∘ T) ≤ 𝔼 x, ∑ i, ℓ (κ x i) := by
        refine hT.entropy_comp κ ▸ finEntropy_le_expect univ_nonempty
          (t := Fintype.piFinset fun i => univ.image (κ · i))
          (by simp) (fun a => ∑ i, ℓ (a i)) ?_
        simp only [← sum_neg_distrib, exp_sum, ← prod_univ_sum (f := fun _ z => exp (-ℓ z))]
        exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => total _
    _ = ∑ i, (log (1 + 2 / s) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, expect_add_distrib, mul_expect]
    _ ≤ _ := by grw [le, sum_const, card_univ, nsmul_eq_mul]

theorem entropy_pair_le (hX : IsLocal X) (hY : IsLocal Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  simpa [entropy_const] using
    entropy_pair_add_entropy_le (Z := fun _ => ()) hX hY (fun _ _ _ => rfl) fun _ _ _ => rfl

theorem Uniform.entropy_prodMap {T : SampleSpace → Γ × Δ} (hT : Uniform T) (f : Γ → α) (g : Δ → β) :
    entropy (Prod.map f g ∘ T) = entropy ((f ·.1) ∘ T) + entropy ((g ·.2) ∘ T) := by
  have := hT.nonempty
  have : Nonempty Γ := ⟨(T 0).1⟩
  have : Nonempty Δ := ⟨(T 0).2⟩
  have h1Γ : finProb (univ : Finset Γ) (fun _ => True) = 1 := by
    simp [finProb, Fintype.card_ne_zero]
  have h1Δ : finProb (univ : Finset Δ) (fun _ => True) = 1 := by
    simp [finProb, Fintype.card_ne_zero]
  simp only [hT.entropy_comp, ← expect_add_distrib]
  refine expect_congr rfl fun x mem => ?_
  rw [finSurprisal, finSurprisal, finSurprisal, ← neg_add,
    ← log_mul (finProb_pos mem (by rfl)).ne' (finProb_pos mem (by rfl)).ne',
    ← univ_product_univ]
  have hleft : finProb (univ ×ˢ univ : Finset (Γ × Δ)) (fun z => f z.1 = f x.1) =
      finProb (univ : Finset Γ) (fun a => f a = f x.1) := by
    have := finProb_product_and (univ : Finset Γ) (univ : Finset Δ) (fun a => f a = f x.1) (fun _ => True)
    simpa [h1Δ] using this
  have hright : finProb (univ ×ˢ univ : Finset (Γ × Δ)) (fun z => g z.2 = g x.2) =
      finProb (univ : Finset Δ) (fun b => g b = g x.2) := by
    have := finProb_product_and (univ : Finset Γ) (univ : Finset Δ) (fun _ => True) (fun b => g b = g x.2)
    simpa [h1Γ] using this
  have hboth : finProb (univ ×ˢ univ : Finset (Γ × Δ)) (fun z => Prod.map f g z = Prod.map f g x) =
      finProb (univ : Finset Γ) (fun a => f a = f x.1) *
        finProb (univ : Finset Δ) (fun b => g b = g x.2) := by
    simpa [Prod.map, Prod.ext_iff] using
      finProb_product_and (univ : Finset Γ) (univ : Finset Δ) (fun a => f a = f x.1) (fun b => g b = g x.2)
  rw [hleft, hright, hboth]

theorem Uniform.entropy_le_of_expect_sq_le (hT : Uniform T) {κ : Γ → σ → ℤ} {s : ℝ} (hs : 1 ≤ s)
    (le : ∀ i, 𝔼 x, (κ x i : ℝ) ^ 2 ≤ s ^ 2) : entropy (κ ∘ T) ≤ card σ * (log s + 4) := by
  have := hT.nonempty
  have hs_pos : 0 < s := by linarith
  have abs_le (z : ℝ) : |z| ≤ s + z ^ 2 / s := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hs_pos]
    nlinarith [sq_nonneg (|z| - s), sq_abs z]
  have mean (i) : 𝔼 x, |(κ x i : ℝ)| ≤ s + s ^ 2 / s := by
    grw [abs_le, expect_add_distrib, ← expect_div, le, Fintype.expect_const]
  have log_le : log (1 + 2 / s⁻¹) ≤ log (s * exp 2) := by
    apply Real.log_le_log (by positivity)
    have hexp : (3 : ℝ) ≤ exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    rw [div_inv_eq_mul]
    nlinarith
  have hbound := hT.entropy_le_of_expect_abs_le (inv_pos.2 hs_pos) mean
  have hstep : log (1 + 2 / s⁻¹) + s⁻¹ * (s + s ^ 2 / s) ≤ log s + 4 := by
    have hmul : s⁻¹ * (s + s ^ 2 / s) = 2 := by field_simp; ring
    have hlog2 : log (s * exp 2) = log s + 2 := by
      rw [log_mul hs_pos.ne' (exp_pos _).ne', log_exp]
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))

end ProbCombCLT.Discrete
