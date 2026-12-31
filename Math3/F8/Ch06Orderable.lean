/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# F8 Chapter 6: fields that have an order

* Formally real fields, `RcfmFormallyReal`, and the cones of a field, `RcfmIsCone`.
* One more element for a cone, `rcfm_cone_step`, and an order from a cone, `rcfm_maximal_cone`.
* The theorem of Artin and Schreier, `rcfm_orderable`, and the elements that are not negative in
  each order, `rcfm_positive`.

An order of a field `K` is a value `o : LinearOrder K` with `IsStrictOrderedRing K`. So a statement
about each order of `K` is a statement about each such value.
-/

namespace Math3.F8

universe u

variable {K : Type u} [Field K]

/-- **Formally real field.** "A field `K` is **formally real** if `-1` is not a sum of squares in
`K`."

In Lean: `IsSumSq x` of Mathlib says that `x` is a sum of finitely many squares. -/
@[book "def:rcfm-formally-real"]
def RcfmFormallyReal (K : Type u) [Field K] : Prop := ¬ IsSumSq (-1 : K)

/-- The class `IsSemireal` of Mathlib is the same property for a field. -/
theorem rcfm_formallyReal_iff : RcfmFormallyReal K ↔ IsSemireal K :=
  isSemireal_iff_not_isSumSq_neg_one.symm

/-- A field with an order is formally real. -/
theorem rcfm_formallyReal_of_order [LinearOrder K] [IsStrictOrderedRing K] :
    RcfmFormallyReal K := fun h => absurd h.nonneg (not_le.2 neg_one_lt_zero)

/-- In a formally real field a square plus a sum of squares is `0` only if the square is `0`. -/
theorem RcfmFormallyReal.eq_zero (h : RcfmFormallyReal K) {x s : K} (hs : IsSumSq s)
    (e : x * x + s = 0) : x = 0 := by
  by_contra h0
  refine h ?_
  have h1 : (-1 : K) = s * (x⁻¹ * x⁻¹) := by
    have h2 : s = -(x * x) := by linear_combination e
    rw [h2]
    field_simp
  rw [h1]
  exact hs.mul (IsSumSq.mul_self _)

/-- A cone of a field: it is closed under sums and products, it contains each square, and it does
not contain `-1`. -/
structure RcfmIsCone (P : Set K) : Prop where
  /-- A cone is closed under sums. -/
  add_mem : ∀ {x y : K}, x ∈ P → y ∈ P → x + y ∈ P
  /-- A cone is closed under products. -/
  mul_mem : ∀ {x y : K}, x ∈ P → y ∈ P → x * y ∈ P
  /-- A cone contains each square. -/
  sq_mem : ∀ x : K, x ^ 2 ∈ P
  /-- A cone does not contain `-1`. -/
  neg_one_notMem : (-1 : K) ∉ P

theorem RcfmIsCone.zero_mem {P : Set K} (h : RcfmIsCone P) : (0 : K) ∈ P := by
  have h1 := h.sq_mem 0
  rwa [zero_pow two_ne_zero] at h1

theorem RcfmIsCone.one_mem {P : Set K} (h : RcfmIsCone P) : (1 : K) ∈ P := by
  have h1 := h.sq_mem 1
  rwa [one_pow] at h1

/-- Each cone contains the sums of squares. -/
theorem RcfmIsCone.sumSq_mem {P : Set K} (h : RcfmIsCone P) {s : K} (hs : IsSumSq s) : s ∈ P := by
  induction hs with
  | zero => exact h.zero_mem
  | sq_add a _ ih =>
    refine h.add_mem ?_ ih
    rw [← sq]
    exact h.sq_mem a

/-- An element of a cone with its negative in the cone is `0`. -/
theorem RcfmIsCone.eq_zero {P : Set K} (h : RcfmIsCone P) {a : K} (h1 : a ∈ P) (h2 : -a ∈ P) :
    a = 0 := by
  by_contra h0
  refine h.neg_one_notMem ?_
  have e : (-1 : K) = -a * a * a⁻¹ ^ 2 := by field_simp
  rw [e]
  exact h.mul_mem (h.mul_mem h2 h1) (h.sq_mem _)

/-- The sums of squares of a formally real field are a cone. -/
theorem rcfm_cone_sumSq (h : RcfmFormallyReal K) : RcfmIsCone {s : K | IsSumSq s} where
  add_mem h1 h2 := h1.add h2
  mul_mem h1 h2 := h1.mul h2
  sq_mem x := by
    have h1 := IsSumSq.mul_self x
    rwa [← sq] at h1
  neg_one_notMem := h

/-- **One more element.** "Let `P` be a cone of a field `K`, and let `a ∈ K` with `a ∉ P`. Then
`P - aP = {x - ay : x, y ∈ P}` is a cone. It contains `P` and `-a`." -/
@[book "lem:rcfm-cone-step"]
theorem rcfm_cone_step {P : Set K} (hP : RcfmIsCone P) {a : K} (ha : a ∉ P) :
    RcfmIsCone {z : K | ∃ x ∈ P, ∃ y ∈ P, z = x - a * y} ∧
      P ⊆ {z : K | ∃ x ∈ P, ∃ y ∈ P, z = x - a * y} ∧
      -a ∈ {z : K | ∃ x ∈ P, ∃ y ∈ P, z = x - a * y} := by
  have sub : P ⊆ {z : K | ∃ x ∈ P, ∃ y ∈ P, z = x - a * y} := fun x hx =>
    ⟨x, hx, 0, hP.zero_mem, by ring⟩
  refine ⟨⟨?_, ?_, fun x => sub (hP.sq_mem x), ?_⟩, sub, 0, hP.zero_mem, 1, hP.one_mem, by ring⟩
  · rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
    exact ⟨x + x', hP.add_mem hx hx', y + y', hP.add_mem hy hy', by ring⟩
  · rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
    exact ⟨x * x' + a ^ 2 * (y * y'),
      hP.add_mem (hP.mul_mem hx hx') (hP.mul_mem (hP.sq_mem a) (hP.mul_mem hy hy')),
      x * y' + x' * y, hP.add_mem (hP.mul_mem hx hy') (hP.mul_mem hx' hy), by ring⟩
  · rintro ⟨x, hx, y, hy, e⟩
    by_cases h0 : y = 0
    · refine hP.neg_one_notMem ?_
      rw [e, h0, mul_zero, sub_zero]
      exact hx
    · refine ha ?_
      have e1 : a = (x + 1) * y * y⁻¹ ^ 2 := by
        have e2 : x + 1 = a * y := by linear_combination -e
        rw [e2]
        field_simp
      rw [e1]
      exact hP.mul_mem (hP.mul_mem (hP.add_mem hx hP.one_mem) hy) (hP.sq_mem _)

/-- The linear order with the cone `P` as the set of the elements that are not negative. -/
@[instance_reducible]
noncomputable def rcfmConeOrder (P : Set K) (hP : RcfmIsCone P) (tot : ∀ a : K, a ∈ P ∨ -a ∈ P) :
    LinearOrder K where
  le x y := y - x ∈ P
  le_refl x := by
    rw [sub_self]
    exact hP.zero_mem
  le_trans x y z h1 h2 := by
    have e : z - x = (z - y) + (y - x) := by ring
    rw [e]
    exact hP.add_mem h2 h1
  le_antisymm x y h1 h2 := by
    have h3 : -(y - x) ∈ P := by
      rw [neg_sub]
      exact h2
    exact (sub_eq_zero.1 (hP.eq_zero h1 h3)).symm
  le_total x y := by
    have h1 := tot (y - x)
    rw [neg_sub] at h1
    exact h1
  toDecidableLE := Classical.decRel _

/-- A cone that contains `a` or `-a` for each `a` is the set of the elements `≥ 0` of an order. -/
theorem rcfm_order_of_cone {P : Set K} (hP : RcfmIsCone P) (tot : ∀ a : K, a ∈ P ∨ -a ∈ P) :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ ∀ x : K, 0 ≤ x ↔ x ∈ P := by
  let o : LinearOrder K := rcfmConeOrder P hP tot
  have le_iff : ∀ x y : K, x ≤ y ↔ y - x ∈ P := fun _ _ => Iff.rfl
  have nonneg : ∀ x : K, 0 ≤ x ↔ x ∈ P := fun x => by rw [le_iff, sub_zero]
  have : IsOrderedAddMonoid K :=
    { add_le_add_left := fun a b h c => by
        rw [le_iff] at h ⊢
        have e : b + c - (a + c) = b - a := by ring
        rwa [e] }
  have : ZeroLEOneClass K := ⟨(nonneg 1).2 hP.one_mem⟩
  refine ⟨o, IsStrictOrderedRing.of_mul_pos fun a b ha hb => ?_, nonneg⟩
  exact lt_of_le_of_ne ((nonneg _).2 (hP.mul_mem ((nonneg a).1 ha.le) ((nonneg b).1 hb.le)))
    (mul_ne_zero ha.ne' hb.ne').symm

/-- **Maximal cones are orders.** "Let `P₀` be a cone of a field `K`. Then there is an order `<`
of `K` such that `x ≥ 0` for each `x ∈ P₀`." -/
@[book "lem:rcfm-maximal-cone"]
theorem rcfm_maximal_cone {P₀ : Set K} (hP : RcfmIsCone P₀) :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ ∀ x ∈ P₀, 0 ≤ x := by
  obtain ⟨P, sub, hm⟩ := zorn_subset_nonempty {P : Set K | RcfmIsCone P} (fun c hc ch ne => by
    refine ⟨⋃₀ c, ⟨?_, ?_, fun x => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
      rcases ch.total hs ht with h | h
      · exact ⟨t, ht, (hc ht).add_mem (h hx) hy⟩
      · exact ⟨s, hs, (hc hs).add_mem hx (h hy)⟩
    · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
      rcases ch.total hs ht with h | h
      · exact ⟨t, ht, (hc ht).mul_mem (h hx) hy⟩
      · exact ⟨s, hs, (hc hs).mul_mem hx (h hy)⟩
    · obtain ⟨s, hs⟩ := ne
      exact ⟨s, hs, (hc hs).sq_mem x⟩
    · rintro ⟨s, hs, h⟩
      exact (hc hs).neg_one_notMem h) P₀ hP
  have cone : RcfmIsCone P := hm.1
  obtain ⟨o, ho, h⟩ := rcfm_order_of_cone cone fun a => by
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · obtain ⟨h1, h2, h3⟩ := rcfm_cone_step cone ha
      exact Or.inr (hm.2 h1 h2 h3)
  exact ⟨o, ho, fun x hx => (h x).2 (sub hx)⟩

/-- **Artin and Schreier.** "A field has an order if and only if it is formally real." -/
@[book "thm:rcfm-orderable"]
theorem rcfm_orderable (K : Type u) [Field K] :
    (∃ _ : LinearOrder K, IsStrictOrderedRing K) ↔ RcfmFormallyReal K := by
  constructor
  · rintro ⟨o, ho⟩
    exact rcfm_formallyReal_of_order
  · intro h
    obtain ⟨o, ho, -⟩ := rcfm_maximal_cone (rcfm_cone_sumSq h)
    exact ⟨o, ho⟩

/-- **Sums of squares are the totally positive elements.** "Let `K` be a field of characteristic
different from `2`, and let `a ∈ K`. Then `a` is a sum of squares in `K` if and only if `a ≥ 0` in
each order of `K`." -/
@[book "cor:rcfm-positive"]
theorem rcfm_positive (h2 : ringChar K ≠ 2) (a : K) :
    IsSumSq a ↔ ∀ [LinearOrder K] [IsStrictOrderedRing K], 0 ≤ a := by
  refine ⟨fun h _ _ => h.nonneg, fun h => ?_⟩
  by_cases hK : RcfmFormallyReal K
  · by_contra ha
    obtain ⟨h1, -, h3⟩ := rcfm_cone_step (rcfm_cone_sumSq hK) (a := a) ha
    obtain ⟨o, ho, h4⟩ := rcfm_maximal_cone h1
    have h5 : 0 ≤ a := h
    have h6 : a = 0 := le_antisymm (neg_nonneg.1 (h4 _ h3)) h5
    refine ha ?_
    rw [h6]
    exact IsSumSq.zero
  · have h1 : IsSumSq (-1 : K) := not_not.1 hK
    have h3 : (2 : K) ≠ 0 := Ring.two_ne_zero h2
    have e : a = (a + 1) / 2 * ((a + 1) / 2) + -1 * ((a - 1) / 2 * ((a - 1) / 2)) := by
      field_simp
      ring
    rw [e]
    exact (IsSumSq.mul_self _).add (h1.mul (IsSumSq.mul_self _))

end Math3.F8
