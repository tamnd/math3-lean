/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Math3.F8.Ch03Saturation

/-!
# F8 Chapter 3: isomorphic ultrapowers

This module ties Section 3.6 of the volume F8. Under the continuum hypothesis two elementarily
equivalent structures with at most `2^ℵ₀` elements, in a countable language, have isomorphic
ultrapowers over `ℕ`.

A partial elementary map from `A` to `B` is given by the set `S ⊆ A × B` of its pairs, and
`UlprPairs L S` says that each formula has the same truth value at the first and at the second
members of the pairs.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal Math3.F2

universe u v w w' w''

/-! ### Sets of pairs -/

section Pairs

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]

variable (L) in
/-- The set `S` of pairs is a partial elementary map: a formula whose variables are pairs of `S` is
true for the first members exactly when it is true for the second members. -/
def UlprPairs (S : Set (A × B)) : Prop :=
  ∀ φ : L.Formula S, φ.Realize (fun s : S => s.1.1) ↔ φ.Realize fun s : S => s.1.2

/-- The defining property for a formula with any variables. -/
theorem UlprPairs.formula {S : Set (A × B)} (h : UlprPairs L S) {Q : Type w''} (φ : L.Formula Q)
    (p : Q → A × B) (hp : ∀ q, p q ∈ S) :
    φ.Realize (fun q => (p q).1) ↔ φ.Realize fun q => (p q).2 := by
  have h1 := h (φ.relabel fun q => (⟨p q, hp q⟩ : S))
  rw [Formula.realize_relabel, Formula.realize_relabel] at h1
  exact h1

theorem UlprPairs.mono {S S' : Set (A × B)} (h : UlprPairs L S') (hs : S ⊆ S') : UlprPairs L S :=
  fun φ => h.formula φ (fun s => s.1) fun s => hs s.2

/-- The empty map is partial elementary when the structures are elementarily equivalent. -/
theorem ulpr_pairs_empty (h : A ≅[L] B) : UlprPairs L (∅ : Set (A × B)) := by
  intro φ
  let e : (∅ : Set (A × B)) → Empty := fun s => absurd s.2 (Set.notMem_empty _)
  have hA : A ⊨ (φ.relabel e : L.Sentence) ↔ φ.Realize fun s : (∅ : Set (A × B)) => s.1.1 :=
    Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize
      (funext fun s => absurd s.2 (Set.notMem_empty _))))
  have hB : B ⊨ (φ.relabel e : L.Sentence) ↔ φ.Realize fun s : (∅ : Set (A × B)) => s.1.2 :=
    Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize
      (funext fun s => absurd s.2 (Set.notMem_empty _))))
  exact hA.symm.trans ((h.realize_sentence _).trans hB)

/-- A set of pairs is a partial elementary map when each finite part of it is one. -/
theorem ulpr_pairs_finite {S : Set (A × B)}
    (h : ∀ F : Finset (A × B), (F : Set (A × B)) ⊆ S → UlprPairs L (F : Set (A × B))) :
    UlprPairs L S := by
  classical
  intro φ
  have hF : ((φ.freeVarFinset.image Subtype.val : Finset (A × B)) : Set (A × B)) ⊆ S := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact s.2
  have h1 := (h _ hF).formula (BoundedFormula.restrictFreeVar φ id : L.Formula φ.freeVarFinset)
    (fun s => s.1.1) fun s => Finset.mem_coe.2 (Finset.mem_image_of_mem _ s.2)
  have hA := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (xs := default)
    (v := fun s : φ.freeVarFinset => s.1.1.1) (fun s : S => s.1.1) fun _ => rfl
  have hB := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (xs := default)
    (v := fun s : φ.freeVarFinset => s.1.1.2) (fun s : S => s.1.2) fun _ => rfl
  exact hA.symm.trans (h1.trans hB)

/-- The union of a chain of partial elementary maps is a partial elementary map. The chain can be
empty, since the structures are elementarily equivalent. -/
theorem ulpr_pairs_iUnion (h₀ : A ≅[L] B) {ι : Type w''} [LinearOrder ι] {S : ι → Set (A × B)}
    (hmono : Monotone S) (h : ∀ i, UlprPairs L (S i)) : UlprPairs L (⋃ i, S i) := by
  refine ulpr_pairs_finite fun F hF => ?_
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact (ulpr_pairs_empty h₀).mono (by simp)
  · choose i hi using fun p : F => Set.mem_iUnion.1 (hF p.2)
    have : Nonempty F := hne.to_subtype
    obtain ⟨q, -, hq⟩ := Finset.exists_max_image (Finset.univ : Finset F) i Finset.univ_nonempty
    exact (h (i q)).mono fun p hp => hmono (hq ⟨p, hp⟩ (Finset.mem_univ _)) (hi ⟨p, hp⟩)

/-- The inverse of a partial elementary map is a partial elementary map. -/
theorem UlprPairs.swap {S : Set (A × B)} (h : UlprPairs L S) :
    UlprPairs L (Prod.swap ⁻¹' S : Set (B × A)) :=
  fun φ => (h.formula φ (fun s => s.1.swap) fun s => s.2).symm

end Pairs

/-! ### One step -/

section Step

variable {L : Language.{u, v}} [Countable L.Symbols] {I : Type w} {U : Ultrafilter I}
  {M : I → Type w'} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {A : Type w''} [L.Structure A]

/-- A countable partial elementary map into an ultraproduct extends to a map that is defined at one
more given element. -/
theorem ulpr_forth (hU : UlprIsCountablyIncomplete U) {S : Set (A × LskUltraproduct U M)}
    (hS : S.Countable) (h : UlprPairs L S) (a : A) :
    ∃ b : LskUltraproduct U M, UlprPairs L (insert (a, b) S) := by
  classical
  have hS' : Countable S := hS.to_subtype
  have hcount : Countable (L.Formula (S ⊕ Fin 1)) := ulpr_countable_formula
  let Γ : Set (L.Formula (S ⊕ Fin 1)) :=
    {φ | φ.Realize (Sum.elim (fun s : S => s.1.1) fun _ => a)}
  have hne : Γ.Nonempty := ⟨⊤, BoundedFormula.realize_top.2 trivial⟩
  obtain ⟨φ, hφ⟩ := (Set.to_countable Γ).exists_eq_range hne
  have hφ' : ∀ m, (φ m).Realize (Sum.elim (fun s : S => s.1.1) fun _ => a) := fun m => by
    have h1 : φ m ∈ Γ := hφ ▸ Set.mem_range_self m
    exact h1
  obtain ⟨c, hc⟩ := ulpr_exists_tuple (fun s : S => s.1.2)
  obtain ⟨x, hx⟩ := ulpr_solve_list hU c φ fun n => by
    rw [hc]
    have h1 : (Formula.iExs (Fin 1) (Formula.iInf fun m : Fin (n + 1) => φ m)).Realize
        fun s : S => s.1.1 :=
      Formula.realize_iExs.2 ⟨fun _ => a, Formula.realize_iInf.2 fun m => hφ' m⟩
    obtain ⟨x, hx⟩ := Formula.realize_iExs.1 ((h _).1 h1)
    exact ⟨x, fun m hm => Formula.realize_iInf.1 hx ⟨m, Nat.lt_succ_of_le hm⟩⟩
  rw [hc] at hx
  have hx0 : x = fun _ => x 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have key : ∀ ψ ∈ Γ, ψ.Realize (Sum.elim (fun s : S => s.1.2) fun _ => x 0) := fun ψ hψ => by
    rw [hφ] at hψ
    obtain ⟨m, rfl⟩ := hψ
    rw [← hx0]
    exact hx m
  refine ⟨x 0, fun θ => ?_⟩
  let g : (insert (a, x 0) S : Set (A × LskUltraproduct U M)) → S ⊕ Fin 1 := fun p =>
    if hp : p.1 ∈ S then Sum.inl ⟨p.1, hp⟩ else Sum.inr 0
  have hg₁ : ∀ p, Sum.elim (fun s : S => s.1.1) (fun _ => a) (g p) = p.1.1 := fun p => by
    by_cases hp : p.1 ∈ S
    · simp [g, hp]
    · have h2 : p.1 = (a, x 0) := (Set.mem_insert_iff.1 p.2).resolve_right hp
      simp [g, hp, congrArg Prod.fst h2]
  have hg₂ : ∀ p, Sum.elim (fun s : S => s.1.2) (fun _ => x 0) (g p) = p.1.2 := fun p => by
    by_cases hp : p.1 ∈ S
    · simp [g, hp]
    · have h2 : p.1 = (a, x 0) := (Set.mem_insert_iff.1 p.2).resolve_right hp
      simp [g, hp, congrArg Prod.snd h2]
  have h₁ : θ.relabel g ∈ Γ ↔ θ.Realize fun p => p.1.1 :=
    Formula.realize_relabel.trans (iff_of_eq (congrArg θ.Realize (funext hg₁)))
  have h₂ : (θ.relabel g).Realize (Sum.elim (fun s : S => s.1.2) fun _ => x 0) ↔
      θ.Realize fun p => p.1.2 :=
    Formula.realize_relabel.trans (iff_of_eq (congrArg θ.Realize (funext hg₂)))
  refine ⟨fun h3 => h₂.1 (key _ (h₁.2 h3)), fun h3 => ?_⟩
  by_contra h4
  exact key (θ.relabel g).not (fun h5 => h4 (h₁.1 h5)) (h₂.2 h3)

variable {J : Type w} {V : Ultrafilter J} {N : J → Type w''} [∀ j, L.Structure (N j)]
  [∀ j, Nonempty (N j)]

/-- One step of the construction. A countable partial elementary map between two ultraproducts
extends to a countable one that has a given element in its domain and a given element in its
image. -/
theorem ulpr_back_and_forth (hU : UlprIsCountablyIncomplete U) (hV : UlprIsCountablyIncomplete V)
    {S : Set (LskUltraproduct U M × LskUltraproduct V N)} (hS : S.Countable) (h : UlprPairs L S)
    (a : LskUltraproduct U M) (b : LskUltraproduct V N) :
    ∃ S' : Set (LskUltraproduct U M × LskUltraproduct V N), S ⊆ S' ∧ S'.Countable ∧
      UlprPairs L S' ∧ (∃ y, (a, y) ∈ S') ∧ ∃ x, (x, b) ∈ S' := by
  obtain ⟨y, hy⟩ := ulpr_forth hV hS h a
  have hS₁ : (insert (a, y) S).Countable := hS.insert _
  obtain ⟨x, hx⟩ := ulpr_forth hU (hS₁.preimage Prod.swap_injective) hy.swap b
  have heq : Prod.swap ⁻¹' insert (b, x) (Prod.swap ⁻¹' insert (a, y) S) =
      insert (x, b) (insert (a, y) S) := by
    ext ⟨p, q⟩
    simp only [Set.mem_preimage, Set.mem_insert_iff, Prod.swap_prod_mk, Prod.mk.injEq,
      and_comm (a := q = b)]
  refine ⟨insert (x, b) (insert (a, y) S),
    (Set.subset_insert _ _).trans (Set.subset_insert _ _), hS₁.insert _, ?_,
    ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩, x, Set.mem_insert _ _⟩
  rw [← heq]
  exact hx.swap

end Step

/-! ### The construction of length `ω₁` -/

/-- An ultrapower over `ℕ` of a structure with at most `2^ℵ₀` elements has at most `2^ℵ₀`
elements. -/
theorem ulpr_size_le (U : Ultrafilter ℕ) {M : Type w} (hM : #M ≤ 2 ^ ℵ₀) :
    #(UlprUltrapower U M) ≤ 2 ^ ℵ₀ := by
  refine (Cardinal.mk_le_of_surjective (f := fun a : ℕ → M => ulprMk U a)
    fun x => ulpr_exists_rep x).trans ?_
  have h1 : #(ℕ → M) = #M ^ (ℵ₀ : Cardinal.{w}) := by simp
  rw [h1]
  refine (Cardinal.power_le_power_right hM).trans ?_
  rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- A nonempty type with at most `2^ℵ₀` elements is listed by the ordinals below `ω₁` when the
continuum hypothesis holds. -/
theorem ulpr_exists_list (hCH : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ₁) {A : Type w} [Nonempty A]
    (hA : #A ≤ 2 ^ ℵ₀) : ∃ m : (ℵ₁ : Cardinal.{0}).ord.ToType → A, Function.Surjective m := by
  have h1 : Cardinal.lift.{0} #A ≤ Cardinal.lift.{w} #(ℵ₁ : Cardinal.{0}).ord.ToType := by
    rw [Cardinal.mk_ord_toType, ← hCH, Cardinal.lift_uzero, Cardinal.lift_power,
      Cardinal.lift_two, Cardinal.lift_aleph0]
    exact hA
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 h1
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- **Theorem (Isomorphic ultrapowers under the continuum hypothesis).** Assume `2^ℵ₀ = ℵ₁`. Let
`L` be a countable language, let `M ≡ N` be `L`-structures with at most `2^ℵ₀` elements, and let
`U` be a nonprincipal ultrafilter on `ℕ`. Then `M^ℕ / U ≅ N^ℕ / U`.

In Lean: the proof is the back and forth construction of the book. It needs no separate case for
finite structures, because a list of the elements in a sequence of length `ω₁` may repeat them. -/
@[book "thm:ulpr-isomorphic-ch"]
theorem ulpr_isomorphic_ch (hCH : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ₁) {L : Language.{u, v}}
    [Countable L.Symbols] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M]
    [Nonempty N] (h : M ≅[L] N) (hM : #M ≤ 2 ^ ℵ₀) (hN : #N ≤ 2 ^ ℵ₀) {U : Ultrafilter ℕ}
    (hU : UlprIsNonprincipal U) : Nonempty (UlprUltrapower U M ≃[L] UlprUltrapower U N) := by
  classical
  have hinc := ulpr_incomplete_nat hU
  have hequiv : UlprUltrapower U M ≅[L] UlprUltrapower U N :=
    ((ulprDiagonalEmbedding L U M).elementarilyEquivalent.symm.trans h).trans
      (ulprDiagonalEmbedding L U N).elementarilyEquivalent
  let W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  obtain ⟨m, hm⟩ := ulpr_exists_list hCH (ulpr_size_le U hM)
  obtain ⟨n, hn⟩ := ulpr_exists_list hCH (ulpr_size_le U hN)
  have hinitial : ∀ i : W, Countable (Set.Iio i) := fun i => by
    have h1 : #(Set.Iio i) < #W := Cardinal.mk_Iio_lt i (by
      rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType, Cardinal.lt_aleph_one_iff] at h1
    exact Cardinal.mk_le_aleph0_iff.1 h1
  have hstep : ∀ (S : Set (UlprUltrapower U M × UlprUltrapower U N)) (i : W),
      ∃ S' : Set (UlprUltrapower U M × UlprUltrapower U N), S ⊆ S' ∧
        (S.Countable → UlprPairs L S → S'.Countable ∧ UlprPairs L S' ∧
          (∃ y, (m i, y) ∈ S') ∧ ∃ x, (x, n i) ∈ S') := fun S i => by
    by_cases hS : S.Countable ∧ UlprPairs L S
    · obtain ⟨S', h1, h2, h3, h4⟩ := ulpr_back_and_forth hinc hinc hS.1 hS.2 (m i) (n i)
      exact ⟨S', h1, fun _ _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨S, subset_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose G hsub hG using hstep
  let T : W → Set (UlprUltrapower U M × UlprUltrapower U N) :=
    WellFoundedLT.fix fun i T => G (⋃ j : Set.Iio i, T j.1 j.2) i
  have hT : ∀ i, T i = G (⋃ j : Set.Iio i, T j.1) i := WellFoundedLT.fix_eq _
  have hmono : Monotone T := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact subset_rfl
    · rw [hT j]
      exact (Set.subset_iUnion (fun k : Set.Iio j => T k.1) ⟨i, hlt⟩).trans (hsub _ j)
  have hgood : ∀ i, (T i).Countable ∧ UlprPairs L (T i) ∧
      (∃ y, (m i, y) ∈ T i) ∧ ∃ x, (x, n i) ∈ T i := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have := hinitial i
      rw [hT i]
      exact hG _ i (Set.countable_iUnion fun j : Set.Iio i => (ih j.1 j.2).1)
        (ulpr_pairs_iUnion hequiv (fun j k hjk => hmono hjk) fun j : Set.Iio i => (ih j.1 j.2).2.1)
  have hall : UlprPairs L (⋃ i, T i) := ulpr_pairs_iUnion hequiv hmono fun i => (hgood i).2.1
  have hdom : ∀ x, ∃ y, (x, y) ∈ ⋃ i, T i := fun x => by
    obtain ⟨i, rfl⟩ := hm x
    obtain ⟨y, hy⟩ := (hgood i).2.2.1
    exact ⟨y, Set.mem_iUnion.2 ⟨i, hy⟩⟩
  choose g hg using hdom
  let e : UlprUltrapower U M ↪ₑ[L] UlprUltrapower U N :=
    ⟨g, fun _ φ x => (hall.formula φ (fun q => (x q, g (x q))) fun q => hg (x q)).symm⟩
  refine mstr_equiv_of_bijective e ⟨e.injective, fun y => ?_⟩
  obtain ⟨i, rfl⟩ := hn y
  obtain ⟨x, hx⟩ := (hgood i).2.2.2
  refine ⟨x, ?_⟩
  have h1 := hall.formula ((Term.var 0 : L.Term (Fin 2)).equal (Term.var 1))
    ![(x, g x), (x, n i)] fun q => by
      fin_cases q
      · exact hg x
      · exact Set.mem_iUnion.2 ⟨i, hx⟩
  rw [Formula.realize_equal, Formula.realize_equal] at h1
  exact h1.1 rfl

end Math3.F8
