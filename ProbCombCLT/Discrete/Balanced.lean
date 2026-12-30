module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic

/-!
# Balanced Maps (Uniform-Fiber Surjections)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.

Clean standalone Lean 4.37.0 implementation of `IsBalanced` (uniform-fiber surjections),
powering measure-free discrete probability, independence, entropy, and fibre resampling.
-/

@[expose] public section

namespace ProbCombCLT.Discrete

open Function Finset
open scoped BigOperators

/-- A map `f : α → β` is *balanced* if there exists a nonempty auxiliary fibre type `γ`
and a fibre-coordinate map `r : α → γ` such that `a ↦ (f a, r a)` is a bijection `α ≃ β × γ`.
Equivalently, all fibres of `f` are nonempty and mutually bijective. -/
def IsBalanced {α β : Type} (f : α → β) : Prop :=
  ∃ (γ : Type) (_ : Nonempty γ) (r : α → γ), Bijective fun a => (f a, r a)

namespace IsBalanced

variable {α β γ δ : Type}

theorem of_bijective {f : α → β} (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, ⟨()⟩, fun _ => (),
    ⟨fun _ _ h => hf.1 (congrArg Prod.fst h),
     fun ⟨b, ()⟩ => let ⟨a, ha⟩ := hf.2 b; ⟨a, Prod.ext ha rfl⟩⟩⟩

theorem surjective {f : α → β} (hf : IsBalanced f) : Surjective f := by
  obtain ⟨γ, ⟨c⟩, r, hbij⟩ := hf
  intro b
  obtain ⟨a, ha⟩ := hbij.2 (b, c)
  exact ⟨a, congrArg Prod.fst ha⟩

theorem comp {f : β → γ} {g : α → β} (hf : IsBalanced f) (hg : IsBalanced g) :
    IsBalanced (f ∘ g) := by
  obtain ⟨γ₁, ⟨c₁⟩, r₁, hb₁⟩ := hf
  obtain ⟨γ₂, ⟨c₂⟩, r₂, hb₂⟩ := hg
  refine ⟨γ₁ × γ₂, ⟨(c₁, c₂)⟩, fun a => (r₁ (g a), r₂ a), ?_, ?_⟩
  · intro a₁ a₂ h
    have hfg : f (g a₁) = f (g a₂) := congrArg Prod.fst h
    have hr1 : r₁ (g a₁) = r₁ (g a₂) := congrArg (fun p => p.2.1) h
    have hr2 : r₂ a₁ = r₂ a₂ := congrArg (fun p => p.2.2) h
    have hg_eq : g a₁ = g a₂ := hb₁.1 (Prod.ext hfg hr1)
    exact hb₂.1 (Prod.ext hg_eq hr2)
  · rintro ⟨z, d₁, d₂⟩
    obtain ⟨b, hb⟩ := hb₁.2 (z, d₁)
    obtain ⟨a, ha⟩ := hb₂.2 (b, d₂)
    have hga : g a = b := congrArg Prod.fst ha
    have hr2a : r₂ a = d₂ := congrArg Prod.snd ha
    have hfb : f b = z := congrArg Prod.fst hb
    have hr1b : r₁ b = d₁ := congrArg Prod.snd hb
    exact ⟨a, Prod.ext (by simp [hga, hfb]) (Prod.ext (by simp [hga, hr1b]) hr2a)⟩

theorem prodMap {f : α → β} {g : γ → δ} (hf : IsBalanced f) (hg : IsBalanced g) :
    IsBalanced (Prod.map f g) := by
  obtain ⟨γ₁, ⟨c₁⟩, r₁, hb₁⟩ := hf
  obtain ⟨γ₂, ⟨c₂⟩, r₂, hb₂⟩ := hg
  refine ⟨γ₁ × γ₂, ⟨(c₁, c₂)⟩, fun p => (r₁ p.1, r₂ p.2), ?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hf1 : (f a₁, r₁ a₁) = (f a₂, r₁ a₂) :=
      Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h)
    have hg1 : (g b₁, r₂ b₁) = (g b₂, r₂ b₂) :=
      Prod.ext (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2.2) h)
    exact Prod.ext (hb₁.1 hf1) (hb₂.1 hg1)
  · rintro ⟨⟨b, d⟩, d₁, d₂⟩
    obtain ⟨a, ha⟩ := hb₁.2 (b, d₁)
    obtain ⟨c, hc⟩ := hb₂.2 (d, d₂)
    have hfa : f a = b := congrArg Prod.fst ha
    have hr1a : r₁ a = d₁ := congrArg Prod.snd ha
    have hgc : g c = d := congrArg Prod.fst hc
    have hr2c : r₂ c = d₂ := congrArg Prod.snd hc
    exact ⟨(a, c), Prod.ext (Prod.ext hfa hgc) (Prod.ext hr1a hr2c)⟩

theorem piMap {ι : Type} {α β : ι → Type} {f : ∀ i, α i → β i}
    (hf : ∀ i, IsBalanced (f i)) : IsBalanced (fun (g : ∀ i, α i) i => f i (g i)) := by
  choose γ hne r hbij using hf
  refine ⟨∀ i, γ i, ⟨fun i => Classical.choice (hne i)⟩, fun g i => r i (g i), ?_, ?_⟩
  · intro g₁ g₂ h
    funext i
    exact (hbij i).1 (Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i))
  · rintro ⟨b, c⟩
    choose a ha using fun i => (hbij i).2 (b i, c i)
    exact ⟨a, Prod.ext (funext fun i => congrArg Prod.fst (ha i))
      (funext fun i => congrArg Prod.snd (ha i))⟩

theorem of_comp [Finite α] {f : β → γ} {g : α → β}
    (hfg : IsBalanced (f ∘ g)) (hg : IsBalanced g) : IsBalanced f := by
  have hg_surj : Surjective g := hg.surjective
  have hfg_surj : Surjective (f ∘ g) := hfg.surjective
  obtain ⟨γ₁, ⟨c₁⟩, r₁, hb₁⟩ := hfg
  obtain ⟨γ₂, ⟨c₂⟩, r₂, hb₂⟩ := hg
  have : Finite β := Finite.of_surjective g hg_surj
  have : Finite γ := Finite.of_surjective (f ∘ g) hfg_surj
  rcases isEmpty_or_nonempty γ with hEmpty | ⟨⟨z₀⟩⟩
  · refine ⟨Unit, ⟨()⟩, fun _ => (),
      ⟨fun b => isEmptyElim (f b), fun ⟨z, _⟩ => isEmptyElim z⟩⟩
  have : Nonempty γ := ⟨z₀⟩
  have : Nonempty β := by
    obtain ⟨a, _⟩ := hfg_surj z₀
    exact ⟨g a⟩
  have : Finite γ₁ := Finite.of_surjective r₁ (Prod.snd_surjective.comp hb₁.2)
  have : Finite γ₂ := Finite.of_surjective r₂ (Prod.snd_surjective.comp hb₂.2)
  let e₁ := Equiv.ofBijective _ hb₁
  let e₂ := Equiv.ofBijective _ hb₂
  have hfib_card : ∀ z : γ, Nat.card {b // f b = z} * Nat.card γ₂ = Nat.card γ₁ := by
    intro z
    have eq1 : {a // f (g a) = z} ≃ γ₁ :=
      { toFun := fun ⟨a, _⟩ => r₁ a
        invFun := fun d => ⟨e₁.symm (z, d), congrArg Prod.fst (e₁.apply_symm_apply (z, d))⟩
        left_inv := fun ⟨a, ha⟩ => Subtype.ext <| by
          apply hb₁.1
          have h := e₁.apply_symm_apply (z, r₁ a)
          have h1 : f (g (e₁.symm (z, r₁ a))) = z := congrArg Prod.fst h
          have h2 : r₁ (e₁.symm (z, r₁ a)) = r₁ a := congrArg Prod.snd h
          exact Prod.ext (h1.trans ha.symm) h2
        right_inv := fun d => congrArg Prod.snd (e₁.apply_symm_apply (z, d)) }
    have eq2 : {a // f (g a) = z} ≃ {b // f b = z} × γ₂ :=
      { toFun := fun ⟨a, ha⟩ => (⟨g a, ha⟩, r₂ a)
        invFun := fun ⟨⟨b, hb⟩, d⟩ =>
          ⟨e₂.symm (b, d), by
            have h : g (e₂.symm (b, d)) = b := congrArg Prod.fst (e₂.apply_symm_apply (b, d))
            rw [h]; exact hb⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext <| by
          apply hb₂.1
          exact e₂.apply_symm_apply (g a, r₂ a)
        right_inv := fun ⟨⟨b, hb⟩, d⟩ => by
          have h := e₂.apply_symm_apply (b, d)
          have h1 : g (e₂.symm (b, d)) = b := congrArg Prod.fst h
          have h2 : r₂ (e₂.symm (b, d)) = d := congrArg Prod.snd h
          exact Prod.ext (Subtype.ext h1) h2 }
    rw [← Nat.card_prod, ← Nat.card_congr eq2, Nat.card_congr eq1]
  have hpos₂ : 0 < Nat.card γ₂ := Nat.card_pos_iff.2 ⟨⟨c₂⟩, inferInstance⟩
  have hpos₁ : 0 < Nat.card γ₁ := Nat.card_pos_iff.2 ⟨⟨c₁⟩, inferInstance⟩
  have hfib_eq : ∀ z : γ, Nat.card {b // f b = z} = Nat.card {b // f b = z₀} := fun z =>
    Nat.eq_of_mul_eq_mul_right hpos₂ ((hfib_card z).trans (hfib_card z₀).symm)
  have hne₀ : Nonempty {b // f b = z₀} := by
    have hpos0 : 0 < Nat.card {b // f b = z₀} := by
      have := hfib_card z₀
      nlinarith
    exact (Nat.card_pos_iff.1 hpos0).1
  have heq : ∀ z : γ, Nonempty ({b // f b = z} ≃ {b // f b = z₀}) := fun z =>
    Finite.card_eq.1 (hfib_eq z)
  let φ (z : γ) : {b // f b = z} ≃ {b // f b = z₀} := Classical.choice (heq z)
  refine ⟨{b // f b = z₀}, hne₀, fun b => φ (f b) ⟨b, rfl⟩, ⟨?_, ?_⟩⟩
  · intro b₁ b₂ h
    have hf_eq : f b₁ = f b₂ := congrArg Prod.fst h
    have hr_eq : φ (f b₁) ⟨b₁, rfl⟩ = φ (f b₂) ⟨b₂, rfl⟩ := congrArg Prod.snd h
    have haux : ∀ (z₁ z₂ : γ) (hz : z₁ = z₂) (hb₁ : f b₁ = z₁) (hb₂ : f b₂ = z₂),
        φ z₁ ⟨b₁, hb₁⟩ = φ z₂ ⟨b₂, hb₂⟩ → b₁ = b₂ := by
      rintro _ _ rfl hb₁ hb₂ hφ
      exact congrArg Subtype.val ((φ _).injective hφ)
    exact haux (f b₁) (f b₂) hf_eq rfl rfl hr_eq
  · rintro ⟨z, d⟩
    let b := (φ z).symm d
    refine ⟨b.1, Prod.ext b.2 ?_⟩
    have haux : ∀ (z' : γ) (x : β) (hx : f x = z'), φ (f x) ⟨x, rfl⟩ = φ z' ⟨x, hx⟩ := by
      rintro _ x rfl; rfl
    dsimp only
    rw [haux z b.1 b.2]
    exact (φ z).apply_symm_apply d

theorem exists_perm [Finite α] {f₁ f₂ : α → β} (h₁ : IsBalanced f₁) (h₂ : IsBalanced f₂) :
    ∃ e : Equiv.Perm α, f₁ ∘ e = f₂ := by
  have h1_surj : Surjective f₁ := h₁.surjective
  obtain ⟨γ₁, ⟨c₁⟩, r₁, hb₁⟩ := h₁
  obtain ⟨γ₂, ⟨c₂⟩, r₂, hb₂⟩ := h₂
  have : Finite β := Finite.of_surjective f₁ h1_surj
  rcases isEmpty_or_nonempty β with hEmpty | ⟨⟨b₀⟩⟩
  · exact ⟨1, funext fun a => isEmptyElim (f₁ a)⟩
  have : Nonempty β := ⟨b₀⟩
  have : Finite γ₁ := Finite.of_surjective r₁ (Prod.snd_surjective.comp hb₁.2)
  have : Finite γ₂ := Finite.of_surjective r₂ (Prod.snd_surjective.comp hb₂.2)
  have hcard1 : Nat.card α = Nat.card β * Nat.card γ₁ := by
    rw [← Nat.card_prod]; exact Nat.card_congr (Equiv.ofBijective _ hb₁)
  have hcard2 : Nat.card α = Nat.card β * Nat.card γ₂ := by
    rw [← Nat.card_prod]; exact Nat.card_congr (Equiv.ofBijective _ hb₂)
  have hposβ : 0 < Nat.card β := Nat.card_pos_iff.2 ⟨⟨b₀⟩, inferInstance⟩
  have hγ : Nat.card γ₁ = Nat.card γ₂ :=
    Nat.eq_of_mul_eq_mul_left hposβ (hcard1.symm.trans hcard2)
  obtain ⟨ψ⟩ : Nonempty (γ₁ ≃ γ₂) := Finite.card_eq.1 hγ
  let e₁ := Equiv.ofBijective _ hb₁
  let e₂ := Equiv.ofBijective _ hb₂
  let e : Equiv.Perm α := e₂.trans ((Equiv.prodCongr (Equiv.refl β) ψ.symm).trans e₁.symm)
  refine ⟨e, funext fun a => ?_⟩
  have h : f₁ (e₁.symm (f₂ a, ψ.symm (r₂ a))) = f₂ a :=
    congrArg Prod.fst (e₁.apply_symm_apply (f₂ a, ψ.symm (r₂ a)))
  exact h

theorem of_surjective_addMonoidHom [AddCommGroup α] [AddCommGroup β] (φ : α →+ β)
    (hφ : Surjective φ) : IsBalanced φ := by
  choose s hs using hφ
  refine ⟨φ.ker, ⟨0⟩, fun a => ⟨a - s (φ a), by simp [hs]⟩, ?_, ?_⟩
  · intro a₁ a₂ h
    have h1 : φ a₁ = φ a₂ := congrArg Prod.fst h
    have h2 : a₁ - s (φ a₁) = a₂ - s (φ a₂) := congrArg (Subtype.val ∘ Prod.snd) h
    rw [h1] at h2
    exact sub_left_inj.1 h2
  · rintro ⟨b, ⟨k, hk⟩⟩
    have hfk : φ k = 0 := hk
    refine ⟨s b + k, Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp [hs, hfk]
    · simp [hs, hfk]

theorem expect_comp [Fintype α] [Fintype β] [Nonempty α] {f : α → β} (hf : IsBalanced f)
    (φ : β → ℝ) : 𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, ⟨c⟩, r, bijective⟩ := hf
  have : Nonempty β := ⟨f (Classical.arbitrary α)⟩
  have : Finite γ := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  let _ := Fintype.ofFinite γ
  have : Nonempty γ := ⟨c⟩
  simp [Fintype.expect_bijective _ bijective _ (φ ·.1) fun _ => rfl,
    ← univ_product_univ, expect_product]

end IsBalanced

theorem isBalanced_id {α : Type} : IsBalanced (id : α → α) :=
  .of_bijective bijective_id

theorem isBalanced_fst {α β : Type} [Nonempty β] : IsBalanced (Prod.fst : α × β → α) :=
  ⟨β, ‹_›, Prod.snd, bijective_id⟩

theorem isBalanced_snd {α β : Type} [Nonempty α] : IsBalanced (Prod.snd : α × β → β) :=
  ⟨α, ‹_›, Prod.fst, (Equiv.prodComm α β).bijective⟩

theorem isBalanced_swap {α β : Type} : IsBalanced (Prod.swap : α × β → β × α) :=
  .of_bijective (Equiv.prodComm α β).bijective

theorem isBalanced_eval {σ : Type} {α : σ → Type} [∀ i, Nonempty (α i)] (i : σ) :
    IsBalanced (fun (x : ∀ j, α j) => x i) := by
  classical
  refine ⟨∀ j : {j // j ≠ i}, α j, ⟨fun j => Classical.arbitrary (α j.1)⟩,
    fun x j => x j.1, (Equiv.piSplitAt i α).bijective⟩

theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} [∀ i, Nonempty (α i)]
    {i : τ → σ} (hi : Injective i) :
    IsBalanced (fun (x : ∀ s, α s) (t : τ) => x (i t)) := by
  classical
  let P (s : σ) : Prop := s ∈ Set.range i
  let e1 : (∀ s, α s) ≃ (∀ s : {s // P s}, α s.1) × (∀ s : {s // ¬P s}, α s.1) :=
    Equiv.piEquivPiSubtypeProd P α
  let eRange : τ ≃ {s // P s} := Equiv.ofBijective (fun t => ⟨i t, t, rfl⟩)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e2 : (∀ s : {s // P s}, α s.1) ≃ (∀ t : τ, α (i t)) :=
    Equiv.piCongrLeft' (fun s : {s // P s} => α s.1) eRange.symm
  refine ⟨∀ s : {s // ¬P s}, α s.1, ⟨fun s => Classical.arbitrary (α s.1)⟩,
    fun x s => x s.1, (e1.trans (Equiv.prodCongrLeft fun _ => e2)).bijective⟩

end ProbCombCLT.Discrete
