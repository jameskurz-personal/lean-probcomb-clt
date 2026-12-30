module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Tactic

/-!
# Real-Valued Cardinality Calculus (`CardLE`), Grid Nullstellensatz & Bucketing

Adapted from `constantterm/gln` (`ForMathlib/Combinatorics/CardBound.lean`, Apache-2.0) and
ported to Lean 4.37.0 with `module` headers by James Kurz (ORCID: 0009-0005-1784-7675).
-/

@[expose] public section

namespace ProbCombCLT

/-- `CardLE s x` asserts that `s` is finite with real cardinality at most `x`. -/
def CardLE {α : Type*} (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x

namespace CardLE

variable {α β : Type*} {s t : Set α} {x y : ℝ}

theorem natCast_iff {n : ℕ} : CardLE s n ↔ s.encard ≤ n := by
  rw [CardLE, Nat.cast_le, Set.encard_le_coe_iff_finite_ncard_le]

theorem mono (h : CardLE t x) (hst : s ⊆ t) (hxy : x ≤ y) : CardLE s y :=
  ⟨h.1.subset hst, by grw [Set.ncard_le_ncard hst h.1, h.2, hxy]⟩

theorem union (hs : CardLE s x) (ht : CardLE t y) : CardLE (s ∪ t) (x + y) :=
  ⟨hs.1.union ht.1, by grw [Set.ncard_union_le, Nat.cast_add, hs.2, ht.2]⟩

theorem biUnion {ι : Type*} (I : Finset ι) {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i ∈ I, CardLE (s i) (x i)) : CardLE (⋃ i ∈ I, s i) (∑ i ∈ I, x i) := by
  refine ⟨I.finite_toSet.biUnion fun i hi ↦ (h i hi).1, ?_⟩
  have hncard : (⋃ i ∈ I, s i).ncard ≤ ∑ i ∈ I, (s i).ncard := by
    classical
    clear h
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  grw [hncard, Nat.cast_sum]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

theorem image (h : CardLE s x) (f : α → β) : CardLE (f '' s) x :=
  ⟨h.1.image f, by grw [Set.ncard_image_le h.1, h.2]⟩

theorem of_injOn {t : Set β} (h : CardLE t x) {f : α → β} (maps : Set.MapsTo f s t)
    (inj : Set.InjOn f s) : CardLE s x :=
  ⟨h.1.of_injOn maps inj, by grw [Set.ncard_le_ncard_of_injOn f maps inj h.1, h.2]⟩

theorem biUnion_of_cardLE {t : Set β} (h : CardLE t x) {s : β → Set α} (hy : 0 ≤ y)
    (hs : ∀ b ∈ t, CardLE (s b) y) : CardLE (⋃ b ∈ t, s b) (x * y) := by
  obtain ⟨T, rfl⟩ := h.1.exists_finset_coe
  exact (CardLE.biUnion T hs).mono Set.Subset.rfl (by grw [← h.2]; simp)

theorem of_fibers {t : Set β} (h : CardLE t x) {f : α → β} (maps : Set.MapsTo f s t)
    (hy : 0 ≤ y) (fiber : ∀ b ∈ t, CardLE {a ∈ s | f a = b} y) : CardLE s (x * y) :=
  (h.biUnion_of_cardLE hy fiber).mono (fun _ ha ↦ Set.mem_biUnion (maps ha) ⟨ha, rfl⟩) le_rfl

theorem pi {ι : Type*} [Fintype ι] {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i, CardLE (s i) (x i)) : CardLE (Set.univ.pi s) (∏ i, x i) := by
  refine ⟨Set.Finite.pi fun i ↦ (h i).1, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi, Nat.cast_prod]
  gcongr with i
  exact (h i).2

theorem pi_pow {ι : Type*} [Fintype ι] {s : ι → Set α} (h : ∀ i, CardLE (s i) x) :
    CardLE (Set.univ.pi s) (x ^ Fintype.card ι) := by
  simpa using CardLE.pi h

end CardLE

theorem encard_le_mul_of_encard_fiber_le {α β : Type*} {s : Set α} {f : α → β} {m n : ℕ}
    (image_le : (f '' s).encard ≤ m) (fiber_le : ∀ a ∈ s, {b ∈ s | f b = f a}.encard ≤ n) :
    s.encard ≤ (m * n : ℕ) := by
  simp only [← CardLE.natCast_iff] at image_le fiber_le ⊢
  exact mod_cast image_le.of_fibers (Set.mapsTo_image f s) n.cast_nonneg
    (Set.forall_mem_image.2 fiber_le)

theorem abs_card_Icc_ceil_floor_sub_le {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have ceil_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have card_eq : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ :=
    mod_cast Int.card_Icc_of_le _ _ ceil_le
  rw [card_eq, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · linarith [Int.floor_le b, Int.le_ceil a]

theorem abs_ncard_triangle_sub_le {β γ : ℝ} (pos : 0 < γ) (n : ℕ) {T : Set (ℤ × ℤ)}
    (hT : ∀ u v : ℤ, (u, v) ∈ T ↔ 0 ≤ v ∧ (u : ℝ) ∈ Set.Icc (β * v) (β * v + γ * (n - v))) :
    T.Finite ∧ |(T.ncard : ℝ) - γ / 2 * n ^ 2| ≤ (γ + 1) * (n + 1) := by
  let row (v : ℕ) : Finset ℤ := Finset.Icc ⌈β * v⌉ ⌊β * v + γ * (n - v)⌋
  have T_eq : T = ((Finset.range (n + 1)).sigma row).image fun x ↦ (x.2, (x.1 : ℤ)) := by
    ext ⟨u, v⟩
    simp only [hT, row, Set.mem_Icc, Finset.coe_image, Set.mem_image, Sigma.exists, Finset.mem_coe,
      Finset.mem_sigma, Finset.mem_Icc, Int.ceil_le, Int.le_floor, Prod.mk.injEq]
    constructor
    · rintro ⟨v_nonneg, left, right⟩
      lift v to ℕ using v_nonneg
      push_cast at left right
      have v_le : (v : ℝ) ≤ n := by nlinarith
      exact ⟨v, u, ⟨Finset.mem_range_succ_iff.2 (mod_cast v_le), left, right⟩, rfl, rfl⟩
    · rintro ⟨v, u, ⟨-, left, right⟩, rfl, rfl⟩
      exact ⟨by simp, mod_cast left, mod_cast right⟩
  have rows : |∑ v ∈ Finset.range (n + 1), ((row v).card - γ * (n - v))| ≤ n + 1 := by
    grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 1 fun v hv ↦ ?_]
    · simp
    have v_le : (v : ℝ) ≤ n := mod_cast Finset.mem_range_succ_iff.1 hv
    simpa only [add_sub_cancel_left] using abs_card_Icc_ceil_floor_sub_le
      (le_add_of_nonneg_right (a := β * v) (mul_nonneg pos.le (sub_nonneg.2 v_le)))
  have card_eq : T.ncard = ∑ v ∈ Finset.range (n + 1), (row v).card := by
    rw [T_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun x y eq ↦ by grind,
      Finset.card_sigma]
  have lengths : ∑ v ∈ Finset.range (n + 1), γ * (n - v) = γ / 2 * n ^ 2 + γ * n / 2 := by
    convert Finset.sum_range_sub' (fun v : ℕ ↦ γ / 2 * (n - v) * (n + 1 - v)) (n + 1) using 2 <;>
      push_cast <;> ring
  have count : |(T.ncard : ℝ) - (γ / 2 * n ^ 2 + γ * n / 2)| ≤ (n + 1 : ℝ) := by
    rwa [card_eq, Nat.cast_sum, ← lengths, ← Finset.sum_sub_distrib]
  rw [abs_le] at count ⊢
  exact ⟨T_eq ▸ Finset.finite_toSet _, by nlinarith [count.1], by nlinarith [count.2]⟩

theorem exists_classes_mul_abs_sub_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    ∃ f : ℝ → SignType × ℤ, CardLE (f '' {r | |Real.log r| ≤ L}) (18 * L * P) ∧
      ∀ r s, f r = f s → P * |r - s| ≤ |r| := by
  refine ⟨fun r ↦ (SignType.sign r, ⌊2 * P * Real.log r⌋), ?few, fun r s same ↦ ?close⟩
  case few =>
    let x := 2 * P * L
    have large : 2 ≤ x := by nlinarith
    let box : Finset (SignType × ℤ) := .univ ×ˢ .Icc ⌊-x⌋ ⌊x⌋
    have card_eq : (box.card : ℤ) = 3 * (⌊x⌋ + 1 - ⌊-x⌋) := by
      rw [Finset.card_product, Nat.cast_mul,
        Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))]
      rfl
    refine CardLE.mono ⟨box.finite_toSet, le_rfl⟩ (Set.image_subset_iff.2 fun r hr ↦ ?_) ?_
    · have le : |2 * P * Real.log r| ≤ x := by grw [abs_mul, abs_of_pos (by positivity), hr.out]
      simpa [box] using ⟨Int.floor_mono (neg_le_of_abs_le le), Int.floor_mono (le_of_abs_le le)⟩
    · rify at card_eq
      rw [Set.ncard_coe_finset, card_eq]
      linarith [Int.floor_le x, Int.lt_floor_add_one (-x)]
  case close =>
    obtain ⟨sign_eq, floor_eq⟩ := Prod.mk.inj same
    let t := Real.log s - Real.log r
    have close : 2 * P * |t| < 1 := by
      have hfeq : (⌊2 * P * Real.log r⌋ : ℝ) = (⌊2 * P * Real.log s⌋ : ℝ) := by
        exact_mod_cast floor_eq
      have hfl : |2 * P * Real.log r - 2 * P * Real.log s| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [Int.floor_le (2 * P * Real.log r),
          Int.lt_floor_add_one (2 * P * Real.log r),
          Int.floor_le (2 * P * Real.log s), Int.lt_floor_add_one (2 * P * Real.log s)]
      have hrew : 2 * P * Real.log r - 2 * P * Real.log s = -(2 * P * t) := by
        dsimp [t]; ring
      rw [hrew, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * P)] at hfl
      exact hfl
    have polar (x : ℝ) : (SignType.sign x : ℝ) * Real.exp (Real.log x) = x := by
      obtain rfl | ne := eq_or_ne x 0
      · simp
      · rw [Real.exp_log_eq_abs ne]
        rcases lt_or_gt_of_ne ne with h | h
        · have hs : SignType.sign x = SignType.neg := by
            change (if 0 < x then (1 : SignType) else if x < 0 then -1 else 0) = -1
            split_ifs <;> first | rfl | linarith
          rw [hs, abs_of_neg h]; simp
        · have hs : SignType.sign x = SignType.pos := by
            change (if 0 < x then (1 : SignType) else if x < 0 then -1 else 0) = 1
            split_ifs with h1
            · rfl
            · exact absurd h h1
          rw [hs, abs_of_pos h]; simp
    have s_eq : s = r * Real.exp t := by
      calc s = (SignType.sign r : ℝ) * Real.exp (Real.log r + t) := by
            simp [t, sign_eq, polar]
        _ = r * Real.exp t := by rw [Real.exp_add, ← mul_assoc, polar]
    calc P * |r - s| = P * |Real.exp t - 1| * |r| := by
          rw [s_eq, abs_sub_comm, ← mul_sub_one, abs_mul]
          ring
      _ ≤ P * (2 * |t|) * |r| := by
          grw [Real.abs_exp_sub_one_le (by nlinarith [abs_nonneg t])]
      _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- Vanishing-on-grid lemma on `Fin n` (Schwartz–Zippel / Combinatorial Nullstellensatz core). -/
private theorem mvPolynomial_eq_zero_of_eval_zero_at_prod_fin {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) R) (V : Fin n → Finset R),
      (∀ j, P.degreeOf j < (V j).card) →
      (∀ t : Fin n → R, (∀ j, t j ∈ V j) → MvPolynomial.eval t P = 0) → P = 0
  | 0, P, _, _, hzero => by
    have hP : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]
    rw [hP, hzero Fin.elim0 (fun j => Fin.elim0 j), map_zero]
  | n + 1, P, V, hdeg, hzero => by
    let Q : Polynomial (MvPolynomial (Fin n) R) := MvPolynomial.finSuccEquiv R n P
    suffices hQ : Q = 0 from (MvPolynomial.finSuccEquiv R n).injective (by simpa [Q] using hQ)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    change Q.coeff d = 0
    refine mvPolynomial_eq_zero_of_eval_zero_at_prod_fin (Q.coeff d) (fun i => V i.succ) ?_ ?_
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P i d).trans_lt (hdeg i.succ)
    · intro t' ht'
      let q : Polynomial R := Q.map (MvPolynomial.eval t')
      have hq_deg : q.natDegree < (V 0).card :=
        Polynomial.natDegree_map_le.trans_lt
          ((MvPolynomial.natDegree_finSuccEquiv P).le.trans_lt (hdeg 0))
      have hq_zero : q = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (V 0) (fun a ha => ?_) hq_deg
        have hev := MvPolynomial.eval_eq_eval_mv_eval' t' a P
        simpa [q, Q, Fin.cons_zero, Fin.cons_succ] using hev.symm.trans
          (hzero (Fin.cons a t') (Fin.cases ha ht'))
      simpa [q] using congrArg (fun p : Polynomial R => p.coeff d) hq_zero

/-- Combinatorial Nullstellensatz / Schwartz–Zippel vanishing-on-grid lemma for any finite index
type `ι`: a polynomial over an integral domain whose degree in each variable `j` is strictly less
than `#(V j)` and which vanishes on the product grid `∏ j, V j` is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_zero_at_prod_finset {ι R : Type*} [Fintype ι] [CommRing R]
    [IsDomain R] (P : MvPolynomial ι R) (V : ι → Finset R)
    (hdeg : ∀ j, P.degreeOf j < (V j).card)
    (hzero : ∀ t : ι → R, (∀ j, t j ∈ V j) → MvPolynomial.eval t P = 0) : P = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : MvPolynomial (Fin (Fintype.card ι)) R := MvPolynomial.rename e P
  have hP' : P' = 0 := by
    refine mvPolynomial_eq_zero_of_eval_zero_at_prod_fin P' (fun k => V (e.symm k)) ?_ ?_
    · intro k
      have hd : P'.degreeOf k ≤ P.degreeOf (e.symm k) := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
          MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
        refine Finset.sup_le fun m hm => ?_
        have hval : (Finsupp.mapDomain e m) k = m (e.symm k) := by
          simp [Finsupp.mapDomain_equiv_apply]
        change (Finsupp.mapDomain e m) k ≤ _
        rw [hval]
        exact Finset.le_sup (f := fun s : ι →₀ ℕ => s (e.symm k)) hm
      exact hd.trans_lt (hdeg (e.symm k))
    · intro t ht
      rw [MvPolynomial.eval_rename]
      exact hzero (t ∘ e) (fun j => by simpa using ht (e j))
  exact MvPolynomial.rename_injective e e.injective (by simpa [P'] using hP')

theorem mvPolynomial_cardLE_of_grid_subset {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    {x : ℝ} {D : ℕ} {S : Set (MvPolynomial ι R)} {U : Set R}
    (hS : CardLE S x) (ne_zero : 0 ∉ S) (degree_le : ∀ P ∈ S, P.totalDegree ≤ D)
    (cover : ∀ t : ι → R, (∀ j, t j ∈ U) → ∃ P ∈ S, MvPolynomial.eval t P = 0) :
    CardLE U (x * D) := by
  obtain ⟨S, rfl⟩ := hS.1.exists_finset_coe
  suffices CardLE U (S.card * D : ℕ) from this.mono Set.Subset.rfl (by grw [← hS.2]; simp)
  by_contra large
  rw [CardLE.natCast_iff, not_le] at large
  obtain ⟨V, subset, card_eq⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt large)
  lift V to Finset R using Set.finite_of_encard_eq_coe card_eq
  have degree_lt (j : ι) : (∏ P ∈ S, P).degreeOf j < V.card :=
    calc (∏ P ∈ S, P).degreeOf j ≤ ∑ P ∈ S, P.totalDegree := by
          grw [MvPolynomial.degreeOf_le_totalDegree, MvPolynomial.totalDegree_finsetProd]
      _ ≤ S.card * D := Finset.sum_le_card_nsmul _ _ _ degree_le
      _ < V.card := Nat.lt_of_succ_le (mod_cast card_eq.ge)
  have vanishes (t : ι → R) (ht : ∀ j, t j ∈ V) : MvPolynomial.eval t (∏ P ∈ S, P) = 0 := by
    obtain ⟨P, hP, root⟩ := cover t fun j ↦ subset (ht j)
    rw [map_prod, Finset.prod_eq_zero hP root]
  have prod_eq_zero : ∏ P ∈ S, P = 0 :=
    mvPolynomial_eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ V) degree_lt vanishes
  exact ne_zero (by simpa [Finset.prod_eq_zero_iff] using prod_eq_zero)

theorem finite_exists_natCast_notMem {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) : ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn ↦ mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq ↦ Nat.cast_injective eq) hB

theorem monotone_exists_gap {ι α : Type*} [Fintype ι] [LinearOrder α] {u : ℕ → α}
    (mono : Monotone u) (a : ι → α) :
    ∃ j ≤ Fintype.card ι, ∀ i, u j < a i → u (j + 1) < a i := by
  by_contra! crowded
  choose f lower upper using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have increasing : StrictMono (a ∘ f) :=
    fun j j' lt ↦ ((upper j).trans (mono lt)).trans_lt (lower j')
  simpa using Fintype.card_le_of_injective f increasing.injective.of_comp

end ProbCombCLT
