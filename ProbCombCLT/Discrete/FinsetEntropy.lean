module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Finite-Set Uniform Probability, Surprisal & Shannon Entropy

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.

Clean standalone Lean 4.37.0 foundation for uniform probability `finProb`, fibres `finFibre`,
surprisal `finSurprisal`, and Shannon entropy `finEntropy` on finite sets, including Gibbs'
inequality (`finEntropy_le_expect`), the maximum-entropy bound (`finEntropy_le_log_card`),
and submodularity (`finEntropy_prod_add_le`).
-/

@[expose] public section

namespace ProbCombCLT.Discrete

open Function Real Finset
open scoped BigOperators

section FinsetProb

open scoped Classical

variable {α β γ δ : Type*}

/-- Uniform probability of predicate `p` on a finite set `s`. -/
noncomputable def finProb (s : Finset α) (p : α → Prop) : ℝ :=
  (#(s.filter p) : ℝ) / (#s : ℝ)

/-- Fibre of `f` through `a` inside `s`. -/
noncomputable def finFibre (s : Finset α) (f : α → β) (a : α) : Finset α :=
  s.filter (fun x => f x = f a)

/-- Surprisal `-log P(f = b)` on `s`. -/
noncomputable def finSurprisal (s : Finset α) (f : α → β) (b : β) : ℝ :=
  -Real.log (finProb s fun x => f x = b)

/-- Shannon entropy `E_{x ∈ s} [-log P(f = f x)]`. -/
noncomputable def finEntropy (s : Finset α) (f : α → β) : ℝ :=
  𝔼 x ∈ s, finSurprisal s f (f x)

theorem finProb_eq_expect (s : Finset α) (p : α → Prop) [DecidablePred p] :
    finProb s p = 𝔼 x ∈ s, if p x then (1 : ℝ) else 0 := by
  simp only [finProb, expect_eq_sum_div_card, sum_boole]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable s p _)

theorem finProb_pos {s : Finset α} {p : α → Prop} {x : α} (hx : x ∈ s) (hpx : p x) :
    0 < finProb s p := by
  classical
  unfold finProb
  have h1 : 0 < #(s.filter p) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hpx⟩⟩
  have h2 : 0 < #s := card_pos.2 ⟨x, hx⟩
  positivity

theorem finProb_nonneg (s : Finset α) (p : α → Prop) : 0 ≤ finProb s p := by
  classical
  unfold finProb
  positivity

theorem finProb_product_and (s : Finset α) (t : Finset β) (p : α → Prop) (q : β → Prop) :
    finProb (s ×ˢ t) (fun z => p z.1 ∧ q z.2) = finProb s p * finProb t q := by
  simp only [finProb, card_product]
  have hcard : ∀ (inst : DecidablePred fun z : α × β => p z.1 ∧ q z.2),
      #(@Finset.filter _ (fun z => p z.1 ∧ q z.2) inst (s ×ˢ t)) =
        #(s.filter p) * #(t.filter q) := by
    intro inst
    rw [← card_product]
    congr 1
    ext ⟨a, b⟩
    simp [and_assoc, and_left_comm]
  rw [hcard]
  push_cast
  ring

theorem finFibre_nonempty {s : Finset α} {f : α → β} {x : α} (hx : x ∈ s) :
    (finFibre s f x).Nonempty :=
  ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩

theorem finSurprisal_eq_log_sub {s : Finset α} {f : α → β} {x : α} (hx : x ∈ s) :
    finSurprisal s f (f x) = Real.log (#s : ℝ) - Real.log (#(finFibre s f x) : ℝ) := by
  have hs : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨x, hx⟩).ne'
  have hf : (#(finFibre s f x) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (finFibre_nonempty hx).card_ne_zero
  simp only [finSurprisal, finProb, finFibre] at hf ⊢
  rw [Real.log_div hf hs]
  ring

theorem finEntropy_const (s : Finset α) (b : β) : finEntropy s (fun _ => b) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [finEntropy]
  · have hcard : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
    simp only [finEntropy, finSurprisal, finProb, filter_true, div_self hcard, Real.log_one,
      neg_zero, expect_const_zero]

/-- **Gibbs' Inequality** on finite sets: if `∑_{b ∈ t} exp (-ℓ b) ≤ 1`, then
`finEntropy s f ≤ 𝔼 x ∈ s, ℓ (f x)`. -/
theorem finEntropy_le_expect {s : Finset α} (hs : s.Nonempty) {f : α → β} {t : Finset β}
    (hmaps : ∀ x ∈ s, f x ∈ t) (ℓ : β → ℝ) (hsum : ∑ b ∈ t, Real.exp (-ℓ b) ≤ 1) :
    finEntropy s f ≤ 𝔼 x ∈ s, ℓ (f x) := by
  classical
  have hcard_pos : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  have hsub : finEntropy s f - 𝔼 x ∈ s, ℓ (f x) ≤ 0 := by
    have h1 : finEntropy s f - 𝔼 x ∈ s, ℓ (f x) =
        𝔼 x ∈ s, Real.log (Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x)) := by
      rw [finEntropy, ← expect_sub_distrib]
      refine expect_congr rfl fun x hx => ?_
      have hp : 0 < finProb s (fun y => f y = f x) := finProb_pos hx rfl
      rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, finSurprisal]
      ring
    rw [h1]
    have h2 : (𝔼 x ∈ s, Real.log (Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x))) ≤
        𝔼 x ∈ s, (Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x) - 1) := by
      refine expect_le_expect fun x hx => ?_
      have hp : 0 < finProb s (fun y => f y = f x) := finProb_pos hx rfl
      exact Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos _) hp)
    refine h2.trans ?_
    rw [expect_sub_distrib, expect_const hs, expect_eq_sum_div_card]
    have hfib : (∑ x ∈ s, Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x)) / (#s : ℝ) =
        ∑ b ∈ s.image f, Real.exp (-ℓ b) := by
      rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun x hx => mem_image_of_mem f hx),
        sum_div]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hb
      have hx₀' : x₀ ∈ s.filter (fun y => f y = f x₀) := mem_filter.2 ⟨hx₀, rfl⟩
      have hcnt : (#(s.filter (fun y => f y = f x₀)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (card_pos.2 ⟨x₀, hx₀'⟩).ne'
      have hsum_eq : ∑ x ∈ s with f x = f x₀,
          Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x) =
          (#(s.filter (fun y => f y = f x₀)) : ℝ) *
            (Real.exp (-ℓ (f x₀)) / finProb s (fun y => f y = f x₀)) := by
        calc ∑ x ∈ s with f x = f x₀, Real.exp (-ℓ (f x)) / finProb s (fun y => f y = f x)
            = ∑ _x ∈ s with f _x = f x₀,
                Real.exp (-ℓ (f x₀)) / finProb s (fun y => f y = f x₀) :=
              sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
          _ = _ := by simp [nsmul_eq_mul]
      rw [hsum_eq]
      simp only [finProb]
      field_simp [hcnt, hcard_pos.ne']
    rw [hfib]
    have himg : s.image f ⊆ t := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact hmaps x hx
    have hle1 : ∑ b ∈ s.image f, Real.exp (-ℓ b) ≤ ∑ b ∈ t, Real.exp (-ℓ b) :=
      sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => (Real.exp_pos _).le
    linarith
  linarith

theorem finEntropy_le_log_card {s : Finset α} (hs : s.Nonempty) {f : α → β} {t : Finset β}
    (hmaps : ∀ x ∈ s, f x ∈ t) : finEntropy s f ≤ Real.log (#t : ℝ) := by
  have ht : t.Nonempty := let ⟨x, hx⟩ := hs; ⟨f x, hmaps x hx⟩
  have ht_pos : (0 : ℝ) < #t := Nat.cast_pos.2 ht.card_pos
  have h1 := finEntropy_le_expect hs hmaps (fun _ => Real.log (#t : ℝ)) (by
    rw [sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log ht_pos, mul_inv_cancel₀ ht_pos.ne'])
  simpa [expect_const hs] using h1

private theorem finProb_sum_fiber {α ε δ : Type*} (s : Finset α) (k : α → ε) (h' : ε → δ)
    (h : α → δ) (hh' : h = h' ∘ k) (d : δ) :
    ∑ e ∈ (s.image k).filter (fun e => h' e = d), finProb s (fun y => k y = e) =
      finProb s (fun y => h y = d) := by
  simp only [finProb, ← sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [← card_biUnion (by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((mem_filter.1 hy₁).2.symm.trans (mem_filter.1 hy₂).2))]
  congr 1
  ext y
  simp only [mem_biUnion, mem_filter, mem_image]
  constructor
  · rintro ⟨e, ⟨_, rfl⟩, hy, rfl⟩
    exact ⟨hy, by rw [hh', comp_apply]⟩
  · rintro ⟨hy, hyd⟩
    exact ⟨k y, ⟨⟨y, hy, rfl⟩, by simpa [hh'] using hyd⟩, hy, rfl⟩

/-- **Submodularity of Shannon Entropy** on finite sets: if `h` factors through both `f` and `g`,
then `H(f, g) + H(h) ≤ H(f) + H(g)`. -/
theorem finEntropy_prod_add_le {s : Finset α} {f : α → β} {g : α → γ} {h : α → δ}
    (hf : h.FactorsThrough f) (hg : h.FactorsThrough g) :
    finEntropy s (fun x => (f x, g x)) + finEntropy s h ≤ finEntropy s f + finEntropy s g := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [finEntropy]
  have hcard_pos : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  let pf (b : β) := finProb s (fun y => f y = b)
  let pg (c : γ) := finProb s (fun y => g y = c)
  let ph (d : δ) := finProb s (fun y => h y = d)
  let pfg (p : β × γ) := finProb s (fun y => (f y, g y) = p)
  suffices hdiff : (finEntropy s (fun x => (f x, g x)) + finEntropy s h) -
      (finEntropy s f + finEntropy s g) ≤ 0 by linarith
  have hexp : (finEntropy s (fun x => (f x, g x)) + finEntropy s h) -
      (finEntropy s f + finEntropy s g) =
      𝔼 x ∈ s, Real.log ((pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x))) := by
    simp only [finEntropy, ← expect_add_distrib, ← expect_sub_distrib]
    refine expect_congr rfl fun x hx => ?_
    have hpf : 0 < pf (f x) := finProb_pos hx rfl
    have hpg : 0 < pg (g x) := finProb_pos hx rfl
    have hph : 0 < ph (h x) := finProb_pos hx rfl
    have hpfg : 0 < pfg (f x, g x) := finProb_pos hx rfl
    rw [Real.log_div (mul_pos hpf hpg).ne' (mul_pos hpfg hph).ne',
      Real.log_mul hpf.ne' hpg.ne', Real.log_mul hpfg.ne' hph.ne']
    simp only [finSurprisal, pf, pg, ph, pfg]
    ring
  rw [hexp]
  have hlog : (𝔼 x ∈ s, Real.log ((pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x)))) ≤
      𝔼 x ∈ s, ((pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x)) - 1) := by
    refine expect_le_expect fun x hx => ?_
    have hpf : 0 < pf (f x) := finProb_pos hx rfl
    have hpg : 0 < pg (g x) := finProb_pos hx rfl
    have hph : 0 < ph (h x) := finProb_pos hx rfl
    have hpfg : 0 < pfg (f x, g x) := finProb_pos hx rfl
    exact Real.log_le_sub_one_of_pos (div_pos (mul_pos hpf hpg) (mul_pos hpfg hph))
  refine hlog.trans ?_
  rw [expect_sub_distrib, expect_const hs, expect_eq_sum_div_card]
  obtain ⟨x₀, hx₀⟩ := hs
  have : Nonempty β := ⟨f x₀⟩
  have : Nonempty γ := ⟨g x₀⟩
  have : Nonempty δ := ⟨h x₀⟩
  obtain ⟨h₁, hh₁⟩ := (factorsThrough_iff h).1 hf
  obtain ⟨h₂, hh₂⟩ := (factorsThrough_iff h).1 hg
  let fg (x : α) : β × γ := (f x, g x)
  have hgrp : (∑ x ∈ s, (pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x))) / (#s : ℝ) =
      ∑ p ∈ s.image fg, (pf p.1 * pg p.2) / ph (h₁ p.1) := by
    rw [← sum_fiberwise_of_maps_to (g := fg) (t := s.image fg) (fun x hx => mem_image_of_mem fg hx),
      sum_div]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.1 hp
    have hx₁' : x₁ ∈ s.filter (fun y => fg y = fg x₁) := mem_filter.2 ⟨hx₁, rfl⟩
    have hcnt : (#(s.filter (fun y => fg y = fg x₁)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_pos.2 ⟨x₁, hx₁'⟩).ne'
    have hsum_eq : ∑ x ∈ s with fg x = fg x₁,
        (pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x)) =
        (#(s.filter (fun y => fg y = fg x₁)) : ℝ) *
          ((pf (f x₁) * pg (g x₁)) / (pfg (f x₁, g x₁) * ph (h₁ (f x₁)))) := by
      calc ∑ x ∈ s with fg x = fg x₁, (pf (f x) * pg (g x)) / (pfg (f x, g x) * ph (h x))
          = ∑ _x ∈ s with fg _x = fg x₁,
              (pf (f x₁) * pg (g x₁)) / (pfg (f x₁, g x₁) * ph (h₁ (f x₁))) := by
            refine sum_congr rfl fun x hx => ?_
            have hfx : f x = f x₁ := congrArg Prod.fst (mem_filter.1 hx).2
            have hgx : g x = g x₁ := congrArg Prod.snd (mem_filter.1 hx).2
            have hhx : h x = h₁ (f x₁) := by rw [hh₁, comp_apply, hfx]
            rw [hfx, hgx, hhx]
        _ = _ := by simp [nsmul_eq_mul]
    rw [hsum_eq]
    have hph_ne : ph (h₁ (f x₁)) ≠ 0 := by
      have : h₁ (f x₁) = h x₁ := (congrFun hh₁ x₁).symm
      rw [this]
      exact (finProb_pos (p := fun y => h y = h x₁) hx₁ rfl).ne'
    simp only [pfg, fg, finProb] at hcnt ⊢
    have hcnt' : (#({x ∈ s | (f x, g x) = (f x₁, g x₁)}) : ℝ) ≠ 0 := by convert hcnt
    field_simp [hcnt', hcard_pos.ne', hph_ne]
    rw [mul_assoc]
    convert mul_div_cancel_left₀ (pf (f x₁) * pg (g x₁)) hcnt'
  rw [hgrp]
  have hsub_dom : s.image fg ⊆ (s.image f ×ˢ s.image g).filter (fun p => h₁ p.1 = h₂ p.2) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem f hx, mem_image_of_mem g hx⟩, ?_⟩
    have e1 : h₁ (f x) = h x := (congrFun hh₁ x).symm
    have e2 : h₂ (g x) = h x := (congrFun hh₂ x).symm
    exact e1.trans e2.symm
  have hle_prod : ∑ p ∈ s.image fg, (pf p.1 * pg p.2) / ph (h₁ p.1) ≤
      ∑ p ∈ (s.image f ×ˢ s.image g).filter (fun p => h₁ p.1 = h₂ p.2),
        (pf p.1 * pg p.2) / ph (h₁ p.1) := by
    refine sum_le_sum_of_subset_of_nonneg hsub_dom fun p _ _ => ?_
    exact div_nonneg (mul_nonneg (finProb_nonneg _ _) (finProb_nonneg _ _)) (finProb_nonneg _ _)
  have hmaps_h : ∀ p ∈ (s.image f ×ˢ s.image g).filter (fun p => h₁ p.1 = h₂ p.2),
      h₁ p.1 ∈ s.image h := by
    intro p hp
    obtain ⟨x, hx, hfx⟩ := mem_image.1 (mem_product.1 (mem_filter.1 hp).1).1
    rw [← hfx, ← comp_apply (f := h₁) (g := f), ← hh₁]
    exact mem_image_of_mem h hx
  have hprod_eval : ∑ p ∈ (s.image f ×ˢ s.image g).filter (fun p => h₁ p.1 = h₂ p.2),
        (pf p.1 * pg p.2) / ph (h₁ p.1) = ∑ d ∈ s.image h, ph d := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : β × γ => h₁ p.1) (t := s.image h) hmaps_h]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.1 hd
    have hph_pos : 0 < ph (h x₁) := finProb_pos hx₁ rfl
    have hset : ((s.image f ×ˢ s.image g).filter (fun p => h₁ p.1 = h₂ p.2)).filter
        (fun p => h₁ p.1 = h x₁) =
        ((s.image f).filter (fun b => h₁ b = h x₁)) ×ˢ
          ((s.image g).filter (fun c => h₂ c = h x₁)) := by
      ext ⟨b, c⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hb, hc⟩, heq⟩, h1⟩
        exact ⟨⟨hb, h1⟩, ⟨hc, heq.symm.trans h1⟩⟩
      · rintro ⟨⟨hb, h1⟩, ⟨hc, h2⟩⟩
        exact ⟨⟨⟨hb, hc⟩, h1.trans h2.symm⟩, h1⟩
    rw [hset]
    have hcongr : ∑ p ∈ ((s.image f).filter (fun b => h₁ b = h x₁)) ×ˢ
          ((s.image g).filter (fun c => h₂ c = h x₁)), (pf p.1 * pg p.2) / ph (h₁ p.1) =
        (∑ b ∈ (s.image f).filter (fun b => h₁ b = h x₁), pf b) *
        (∑ c ∈ (s.image g).filter (fun c => h₂ c = h x₁), pg c) / ph (h x₁) := by
      rw [sum_product, sum_mul_sum, sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [sum_div]
      refine sum_congr rfl fun c _ => ?_
      rw [(mem_filter.1 hb).2]
    rw [hcongr, finProb_sum_fiber s f h₁ h hh₁ (h x₁), finProb_sum_fiber s g h₂ h hh₂ (h x₁)]
    change (ph (h x₁) * ph (h x₁)) / ph (h x₁) = ph (h x₁)
    field_simp [hph_pos.ne']
  have hsum_one : ∑ d ∈ s.image h, ph d = 1 := by
    simp only [ph, finProb, ← sum_div]
    have hcard_all : ∑ d ∈ s.image h, #(s.filter (fun y => h y = d)) = #s := by
      rw [← card_biUnion (by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((mem_filter.1 hy₁).2.symm.trans (mem_filter.1 hy₂).2))]
      congr 1
      ext y
      simp only [mem_biUnion, mem_filter, mem_image]
      constructor
      · rintro ⟨_, _, hy, _⟩; exact hy
      · intro hy; exact ⟨h y, ⟨y, hy, rfl⟩, hy, rfl⟩
    rw [← Nat.cast_sum, hcard_all, div_self hcard_pos.ne']
  linarith

end FinsetProb

end ProbCombCLT.Discrete
