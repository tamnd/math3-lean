/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 4: axioms and signs in ordered abelian groups

This module has the tools for the theories of ordered abelian groups in Chapter 4 of the volume F8.

* `qelmOagAxioms z p l`: the axioms of the ordered abelian groups in a language with a symbol `z`
  for `0`, a symbol `p` for `+` and a symbol `l` for `<`. The models are the ordered abelian groups.
* `QelmSameSign x y`: the elements `x` and `y` of two ordered groups have the same sign.
* `qelm_same_cut`: the main step of the elimination for divisible groups. If finitely many
  expressions `m x + b` are given, then a solution in one group has a partner in the other group
  that gives all of them the same signs.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w'

/-! ### Axioms -/

section Axioms

variable {L : Language.{u, v}} (z : L.Functions 0) (p : L.Functions 2) (l : L.Relations 2)

/-- The term `0`. -/
def qelmZeroT {α : Type w} : L.Term α :=
  Term.func z ![]

/-- The term `s + t`. -/
def qelmAddT {α : Type w} (s t : L.Term α) : L.Term α :=
  p.apply₂ s t

/-- The formula `s < t`. -/
def qelmLtT {α : Type w} (s t : L.Term α) : L.Formula α :=
  l.formula₂ s t

/-- The sum of `n` terms `t`. -/
def qelmTimesT {α : Type w} : ℕ → L.Term α → L.Term α
  | 0, _ => qelmZeroT z
  | n + 1, t => qelmAddT p (qelmTimesT n t) t

/-- One of the three variables of the axioms. -/
abbrev qelmX (i : Fin 3) : L.Term (Fin 3) :=
  Term.var i

/-- The axioms of the ordered abelian groups. -/
inductive QelmOagAxiom : L.Sentence → Prop
  | add_assoc : QelmOagAxiom (mstrAll
      ((qelmAddT p (qelmAddT p (qelmX 0) (qelmX 1)) (qelmX 2)).equal
        (qelmAddT p (qelmX 0) (qelmAddT p (qelmX 1) (qelmX 2)))))
  | add_comm : QelmOagAxiom (mstrAll
      ((qelmAddT p (qelmX 0) (qelmX 1)).equal (qelmAddT p (qelmX 1) (qelmX 0))))
  | zero_add : QelmOagAxiom (mstrAll ((qelmAddT p (qelmZeroT z) (qelmX 0)).equal (qelmX 0)))
  | neg : QelmOagAxiom (mstrAll (Formula.iExs (Fin 1)
      ((qelmAddT p (Term.var (Sum.inr 0)) (Term.var (Sum.inl (0 : Fin 3)))).equal (qelmZeroT z))))
  | irrefl : QelmOagAxiom (mstrAll (qelmLtT l (qelmX 0) (qelmX 0)).not)
  | trans : QelmOagAxiom (mstrAll ((qelmLtT l (qelmX 0) (qelmX 1)).imp
      ((qelmLtT l (qelmX 1) (qelmX 2)).imp (qelmLtT l (qelmX 0) (qelmX 2)))))
  | total : QelmOagAxiom (mstrAll (qelmLtT l (qelmX 0) (qelmX 1) ⊔
      ((qelmX 0).equal (qelmX 1) ⊔ qelmLtT l (qelmX 1) (qelmX 0))))
  | add_lt : QelmOagAxiom (mstrAll ((qelmLtT l (qelmX 0) (qelmX 1)).imp
      (qelmLtT l (qelmAddT p (qelmX 0) (qelmX 2)) (qelmAddT p (qelmX 1) (qelmX 2)))))

/-- The theory of the ordered abelian groups. -/
def qelmOagAxioms : L.Theory :=
  {σ | QelmOagAxiom z p l σ}

/-- The symbols `0`, `+` and `<` have in the structure `M` the meaning that they have in the ordered
group `M`. -/
structure QelmOagCompat (M : Type w) [L.Structure M] [AddCommGroup M] [LinearOrder M] : Prop where
  zero : ∀ x : Fin 0 → M, funMap z x = 0
  add : ∀ x : Fin 2 → M, funMap p x = x 0 + x 1
  lt : ∀ x : Fin 2 → M, RelMap l x ↔ x 0 < x 1

section Compat

variable {z p l} {M : Type w} [L.Structure M] [AddCommGroup M] [LinearOrder M]
  (hM : QelmOagCompat z p l M) {α : Type w'}

include hM

theorem QelmOagCompat.zeroT (v : α → M) : (qelmZeroT z).realize v = 0 :=
  hM.zero _

theorem QelmOagCompat.addT (s t : L.Term α) (v : α → M) :
    (qelmAddT p s t).realize v = s.realize v + t.realize v :=
  Term.realize_functions_apply₂.trans (hM.add _)

theorem QelmOagCompat.ltT (s t : L.Term α) (v : α → M) :
    (qelmLtT l s t).Realize v ↔ s.realize v < t.realize v :=
  Formula.realize_rel₂.trans (hM.lt _)

theorem QelmOagCompat.timesT (n : ℕ) (t : L.Term α) (v : α → M) :
    (qelmTimesT z p n t).realize v = n • t.realize v := by
  induction n with
  | zero => exact (hM.zeroT v).trans (zero_nsmul _).symm
  | succ n ih => rw [qelmTimesT, hM.addT, ih, succ_nsmul]

/-- An ordered abelian group is a model of the axioms. -/
theorem QelmOagCompat.model [IsOrderedAddMonoid M] : M ⊨ qelmOagAxioms z p l := by
  refine (Theory.model_iff _).2 ?_
  rintro φ (hφ : QelmOagAxiom z p l φ)
  cases hφ <;> refine (mstr_realize_all M _).2 fun x => ?_
  · refine Formula.realize_equal.2 ?_
    rw [hM.addT, hM.addT, hM.addT, hM.addT, add_assoc]
  · refine Formula.realize_equal.2 ?_
    rw [hM.addT, hM.addT, add_comm]
  · refine Formula.realize_equal.2 ?_
    rw [hM.addT, hM.zeroT, zero_add]
  · refine Formula.realize_iExs.2 ⟨fun _ => -x 0, Formula.realize_equal.2 ?_⟩
    rw [hM.addT, hM.zeroT]
    exact neg_add_cancel _
  · exact Formula.realize_not.2 fun h => lt_irrefl _ ((hM.ltT _ _ _).1 h)
  · refine Formula.realize_imp.2 fun h1 => Formula.realize_imp.2 fun h2 => ?_
    exact (hM.ltT _ _ _).2 (((hM.ltT _ _ _).1 h1).trans ((hM.ltT _ _ _).1 h2))
  · refine Formula.realize_sup.2 ((lt_trichotomy (x 0) (x 1)).imp (fun h => (hM.ltT _ _ _).2 h)
      fun h => Formula.realize_sup.2 (h.imp (fun h => Formula.realize_equal.2 h)
        fun h => (hM.ltT _ _ _).2 h))
  · refine Formula.realize_imp.2 fun h => (hM.ltT _ _ _).2 ?_
    rw [hM.addT, hM.addT]
    exact add_lt_add_left ((hM.ltT _ _ _).1 h) _

end Compat

variable {z p l} in
/-- A model of the axioms is an ordered abelian group with the operations of the structure. -/
theorem qelm_oag_model {M : Type w} [L.Structure M] (h : M ⊨ qelmOagAxioms z p l) :
    ∃ (_ : AddCommGroup M) (_ : LinearOrder M), IsOrderedAddMonoid M ∧ QelmOagCompat z p l M := by
  classical
  have law : ∀ {φ : L.Formula (Fin 3)}, QelmOagAxiom z p l (mstrAll φ) →
      ∀ x : Fin 3 → M, φ.Realize x := fun {φ} hφ =>
    (mstr_realize_all M φ).1 ((Theory.model_iff _).1 h _ hφ)
  let A : M → M → M := fun x y => funMap p ![x, y]
  let O : M := funMap z ![]
  let R : M → M → Prop := fun x y => RelMap l ![x, y]
  have hA : ∀ {α : Type} (s t : L.Term α) (v : α → M),
      (qelmAddT p s t).realize v = A (s.realize v) (t.realize v) := fun s t v =>
    Term.realize_functions_apply₂
  have hO : ∀ {α : Type} (v : α → M), (qelmZeroT z).realize v = O := fun v =>
    congrArg (funMap z) (Subsingleton.elim _ _)
  have hR : ∀ {α : Type} (s t : L.Term α) (v : α → M),
      (qelmLtT l s t).Realize v ↔ R (s.realize v) (t.realize v) := fun s t v =>
    Formula.realize_rel₂
  have assoc : ∀ x y t, A (A x y) t = A x (A y t) := fun x y t => by
    have h1 := Formula.realize_equal.1 (law .add_assoc ![x, y, t])
    rw [hA, hA, hA, hA] at h1
    exact h1
  have comm : ∀ x y, A x y = A y x := fun x y => by
    have h1 := Formula.realize_equal.1 (law .add_comm ![x, y, y])
    rw [hA, hA] at h1
    exact h1
  have zadd : ∀ x, A O x = x := fun x => by
    have h1 := Formula.realize_equal.1 (law .zero_add ![x, x, x])
    rw [hA, hO] at h1
    exact h1
  have neg : ∀ x, ∃ y, A y x = O := fun x => by
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 (law .neg ![x, x, x])
    have h1 := Formula.realize_equal.1 hy
    rw [hA, hO] at h1
    exact ⟨y 0, h1⟩
  have irrefl : ∀ x, ¬ R x x := fun x h1 =>
    Formula.realize_not.1 (law .irrefl ![x, x, x]) ((hR _ _ _).2 h1)
  have trans : ∀ x y t, R x y → R y t → R x t := fun x y t h1 h2 =>
    (hR _ _ _).1 (Formula.realize_imp.1 (Formula.realize_imp.1 (law .trans ![x, y, t])
      ((hR _ _ _).2 h1)) ((hR _ _ _).2 h2))
  have total : ∀ x y, R x y ∨ x = y ∨ R y x := fun x y => by
    obtain h1 | h1 := Formula.realize_sup.1 (law .total ![x, y, y])
    · have h2 := (hR _ _ _).1 h1
      exact Or.inl h2
    · obtain h2 | h2 := Formula.realize_sup.1 h1
      · have h3 := Formula.realize_equal.1 h2
        exact Or.inr (Or.inl h3)
      · have h3 := (hR _ _ _).1 h2
        exact Or.inr (Or.inr h3)
  have alt : ∀ x y t, R x y → R (A x t) (A y t) := fun x y t h1 => by
    have h2 := (hR _ _ _).1 (Formula.realize_imp.1 (law .add_lt ![x, y, t]) ((hR _ _ _).2 h1))
    rw [hA, hA] at h2
    exact h2
  choose N hN using neg
  let _ : Add M := ⟨A⟩
  let _ : Neg M := ⟨N⟩
  let _ : Zero M := ⟨O⟩
  let G : AddCommGroup M := { AddGroup.ofLeftAxioms assoc zadd hN with add_comm := comm }
  let W : LinearOrder M :=
    { le := fun x y => x = y ∨ R x y
      lt := R
      le_refl := fun x => Or.inl rfl
      le_trans := by
        rintro x y t (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (trans _ _ _ h1 h2)
      lt_iff_le_not_ge := fun x y => by
        refine ⟨fun h1 => ⟨Or.inr h1, ?_⟩, ?_⟩
        · rintro (rfl | h2)
          · exact irrefl _ h1
          · exact irrefl _ (trans _ _ _ h1 h2)
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd (Or.inl rfl) h2
          · exact h1
      le_antisymm := by
        rintro x y (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact absurd (trans _ _ _ h1 h2) (irrefl _)
      le_total := fun x y => by
        obtain h1 | h1 | h1 := total x y
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      toDecidableLE := Classical.decRel _ }
  have two : ∀ x : Fin 2 → M, ![x 0, x 1] = x := fun x => funext fun i => by
    fin_cases i <;> rfl
  refine ⟨G, W, { add_le_add_left := ?_ }, ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rintro x y (rfl | h1) t
    · exact Or.inl rfl
    · exact Or.inr (alt _ _ _ h1)
  · exact congrArg (funMap z) (Subsingleton.elim _ _)
  · exact congrArg (funMap p) (two x).symm
  · exact iff_of_eq (congrArg (RelMap l) (two x).symm)

end Axioms

/-! ### Signs -/

section Signs

/-- Two elements of ordered groups have the same sign. -/
def QelmSameSign {M : Type w} {N : Type w'} [Zero M] [LT M] [Zero N] [LT N] (x : M) (y : N) :
    Prop :=
  (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

variable {M : Type w} [AddCommGroup M] [LinearOrder M] {N : Type w'} [AddCommGroup N]
  [LinearOrder N]

theorem QelmSameSign.eq_zero {x : M} {y : N} (h : QelmSameSign x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro h1
    exact le_antisymm (not_lt.1 fun h2 => (h.1.2 h2).ne' h1) (not_lt.1 fun h2 =>
      (h.2.2 h2).ne h1)
  · intro h1
    exact le_antisymm (not_lt.1 fun h2 => (h.1.1 h2).ne' h1) (not_lt.1 fun h2 =>
      (h.2.1 h2).ne h1)

theorem qelm_sameSign_pos {x : M} {y : N} (hx : 0 < x) (hy : 0 < y) : QelmSameSign x y :=
  ⟨iff_of_true hx hy, iff_of_false hx.not_gt hy.not_gt⟩

theorem qelm_sameSign_neg {x : M} {y : N} (hx : x < 0) (hy : y < 0) : QelmSameSign x y :=
  ⟨iff_of_false hx.not_gt hy.not_gt, iff_of_true hx hy⟩

theorem qelm_zsmul_pos_iff [IsOrderedAddMonoid M] {n : ℤ} (hn : 0 < n) (x : M) :
    0 < n • x ↔ 0 < x := by
  have h := zsmul_lt_zsmul_iff_right hn (a := 0) (b := x)
  rwa [smul_zero] at h

theorem qelm_zsmul_neg_iff [IsOrderedAddMonoid M] {n : ℤ} (hn : 0 < n) (x : M) :
    n • x < 0 ↔ x < 0 := by
  have h := zsmul_lt_zsmul_iff_right hn (a := x) (b := 0)
  rwa [smul_zero] at h

variable [IsOrderedAddMonoid M] [IsOrderedAddMonoid N]

theorem qelm_sameSign_zsmul {n : ℤ} (hn : 0 < n) {x : M} {y : N} :
    QelmSameSign (n • x) (n • y) ↔ QelmSameSign x y := by
  rw [QelmSameSign, QelmSameSign, qelm_zsmul_pos_iff hn, qelm_zsmul_pos_iff hn,
    qelm_zsmul_neg_iff hn, qelm_zsmul_neg_iff hn]

theorem qelm_sameSign_neg_iff {x : M} {y : N} :
    QelmSameSign (-x) (-y) ↔ QelmSameSign x y := by
  rw [QelmSameSign, QelmSameSign, neg_pos, neg_pos, neg_lt_zero, neg_lt_zero]
  exact and_comm

/-- An ordered abelian group in which each element is divisible by `2` is dense. -/
theorem qelm_dense (hN : ∀ (y : N) (n : ℤ), 0 < n → ∃ x, n • x = y) : DenselyOrdered N := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨t, ht⟩ := hN (x + y) 2 two_pos
  refine ⟨t, ?_, ?_⟩
  · refine (zsmul_lt_zsmul_iff_right (two_pos : (0 : ℤ) < 2)).1 ?_
    rw [ht, two_zsmul]
    exact add_lt_add_right hxy x
  · refine (zsmul_lt_zsmul_iff_right (two_pos : (0 : ℤ) < 2)).1 ?_
    rw [ht, two_zsmul]
    exact add_lt_add_left hxy y

/-- The main step for coefficients `m ≥ 0`. -/
theorem qelm_same_cut_nonneg [Nontrivial N] (hN : ∀ (y : N) (n : ℤ), 0 < n → ∃ x, n • x = y)
    {ι : Type*} [Finite ι] (m : ι → ℤ) (b : ι → M) (c : ι → N) (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i j (k r : ℤ), QelmSameSign (k • b i + r • b j) (k • c i + r • c j)) (d : M) :
    ∃ e : N, ∀ i, QelmSameSign (m i • d + b i) (m i • e + c i) := by
  classical
  have h0 : ∀ i, QelmSameSign (b i) (c i) := fun i => by
    have h1 := h i i 1 0
    rwa [one_smul, one_smul, zero_smul, zero_smul, add_zero, add_zero] at h1
  by_cases h1 : ∃ i, 0 < m i ∧ m i • d + b i = 0
  · obtain ⟨i, hi, h2⟩ := h1
    obtain ⟨e, he⟩ := hN (-c i) (m i) hi
    have h3 : m i • d = -b i := eq_neg_of_add_eq_zero_left h2
    refine ⟨e, fun j => (qelm_sameSign_zsmul hi).1 ?_⟩
    have h4 : m i • (m j • d + b j) = m i • b j + (-m j) • b i := by
      rw [smul_add, smul_comm, h3, smul_neg, neg_smul, add_comm]
    have h5 : m i • (m j • e + c j) = m i • c j + (-m j) • c i := by
      rw [smul_add, smul_comm, he, smul_neg, neg_smul, add_comm]
    rw [h4, h5]
    exact h j i _ _
  · have h2 : ∀ i, ∃ x : N, 0 < m i → m i • x = -c i := fun i => by
      by_cases hi : 0 < m i
      · obtain ⟨x, hx⟩ := hN (-c i) (m i) hi
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h3 => absurd h3 hi⟩
    choose p hp using h2
    have := qelm_dense hN
    have := Fintype.ofFinite ι
    obtain ⟨e, he1, he2⟩ := Order.exists_between_finsets
      ((Finset.univ.filter fun i => 0 < m i ∧ 0 < m i • d + b i).image p)
      ((Finset.univ.filter fun i => 0 < m i ∧ m i • d + b i < 0).image p) (by
        intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.1 hi).2
        obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
        have h3 : 0 < m j • b i + (-m i) • b j := by
          have h4 : m j • b i + (-m i) • b j =
              m j • (m i • d + b i) + m i • -(m j • d + b j) := by module
          rw [h4]
          exact add_pos ((qelm_zsmul_pos_iff hj1 _).2 hi2)
            ((qelm_zsmul_pos_iff hi1 _).2 (neg_pos.2 hj2))
        have h5 := (h i j (m j) (-m i)).1.1 h3
        have h6 : (m i * m j) • p j - (m i * m j) • p i = m j • c i + (-m i) • c j := by
          have h7 : (m i * m j) • p j - (m i * m j) • p i =
              m i • (m j • p j) - m j • (m i • p i) := by module
          rw [h7, hp i hi1, hp j hj1]
          module
        refine (zsmul_lt_zsmul_iff_right (mul_pos hi1 hj1)).1 (sub_pos.1 ?_)
        rw [h6]
        exact h5)
    refine ⟨e, fun i => ?_⟩
    obtain hi | hi := (hm i).eq_or_lt
    · rw [← hi, zero_smul, zero_smul, zero_add, zero_add]
      exact h0 i
    · have h3 : m i • e + c i = m i • (e - p i) := by
        rw [smul_sub, hp i hi, sub_neg_eq_add]
      obtain h4 | h4 | h4 := lt_trichotomy (m i • d + b i) 0
      · refine qelm_sameSign_neg h4 ?_
        rw [h3]
        exact (qelm_zsmul_neg_iff hi _).2 (sub_neg.2 (he2 _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h4⟩))))
      · exact absurd ⟨i, hi, h4⟩ h1
      · refine qelm_sameSign_pos h4 ?_
        rw [h3]
        exact (qelm_zsmul_pos_iff hi _).2 (sub_pos.2 (he1 _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h4⟩))))

/-- The main step of the elimination for divisible groups. Let `M` and `N` be ordered abelian
groups, let `N` be divisible and not `0`, and let finitely many expressions `m x + b` in `M` and
`m x + c` in `N` be given, such that corresponding integer combinations of two of the constants have
the same sign. Then for each `d` in `M` there is an `e` in `N` such that `m d + b` and `m e + c`
always have the same sign. -/
theorem qelm_same_cut [Nontrivial N] (hN : ∀ (y : N) (n : ℤ), 0 < n → ∃ x, n • x = y)
    {ι : Type*} [Finite ι] (m : ι → ℤ) (b : ι → M) (c : ι → N)
    (h : ∀ i j (k r : ℤ), QelmSameSign (k • b i + r • b j) (k • c i + r • c j)) (d : M) :
    ∃ e : N, ∀ i, QelmSameSign (m i • d + b i) (m i • e + c i) := by
  have h1 : ∀ i, ∃ s : ℤ, 0 ≤ s * m i ∧ (s = 1 ∨ s = -1) := fun i => by
    obtain h2 | h2 := le_total 0 (m i)
    · exact ⟨1, by rwa [one_mul], Or.inl rfl⟩
    · exact ⟨-1, by rwa [neg_one_mul, neg_nonneg], Or.inr rfl⟩
  choose s hs hs' using h1
  obtain ⟨e, he⟩ := qelm_same_cut_nonneg hN (fun i => s i * m i) (fun i => s i • b i)
    (fun i => s i • c i) hs (fun i j k r => by
      have h2 := h i j (k * s i) (r * s j)
      rwa [mul_smul, mul_smul, mul_smul, mul_smul] at h2) d
  refine ⟨e, fun i => ?_⟩
  have h2 := he i
  rw [mul_smul, mul_smul, ← smul_add, ← smul_add] at h2
  obtain h3 | h3 := hs' i
  · rwa [h3, one_smul, one_smul] at h2
  · rw [h3, neg_smul, neg_smul, one_smul, one_smul] at h2
    exact qelm_sameSign_neg_iff.1 h2

end Signs

end Math3.F8
