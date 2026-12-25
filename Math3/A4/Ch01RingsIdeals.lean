/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.SimpleRing.Matrix
import Math3.Core

/-!
# A4 Chapter 1: Rings and Ideals

The statements of Chapter 1 of A4 Rings. A ring of the book is a type with `Ring R` in
Mathlib, and a commutative ring is a type with `CommRing R`. The book words each notion with
elements and sets. This file gives the book form as a predicate and proves that it agrees
with the notion of Mathlib: `IsUnit`, `IsNilpotent`, `IsIdempotentElem`, `Subring`,
`Set.center`, `RingHom`, `RingHom.ker`, `RingEquiv` and `Ideal`.

An ideal of the book is two-sided. For a commutative ring this is `Ideal R` of Mathlib. For the
matrix ring, the two-sided ideals are `TwoSidedIdeal (Matrix _ _ F)`.
-/

namespace Math3.A4

open Matrix

section Ring

variable {R : Type*}

/-- The axioms of a ring of the book, for a type with an addition, a multiplication, a
negation, a zero and a one: `(R, +)` is an abelian group, the multiplication is associative,
`1` is an identity, and both distributive laws hold. -/
@[book "def:rng-ring"]
def RingAxioms (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] [One R] : Prop :=
  (∀ a b c : R, a + b + c = a + (b + c)) ∧ (∀ a : R, 0 + a = a ∧ a + 0 = a) ∧
    (∀ a : R, -a + a = 0 ∧ a + -a = 0) ∧ (∀ a b : R, a + b = b + a) ∧
    (∀ a b c : R, a * b * c = a * (b * c)) ∧ (∀ a : R, 1 * a = a ∧ a * 1 = a) ∧
    (∀ a b c : R, a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c)

/-- A ring of Mathlib satisfies the ring axioms of the book. -/
theorem ringAxioms_of_ring [Ring R] : RingAxioms R :=
  ⟨add_assoc, fun a => ⟨zero_add a, add_zero a⟩, fun a => ⟨neg_add_cancel a, add_neg_cancel a⟩,
    add_comm, mul_assoc, fun a => ⟨one_mul a, mul_one a⟩,
    fun a b c => ⟨mul_add a b c, add_mul a b c⟩⟩

/-- A ring is commutative when `ab = ba` for all `a` and `b`. -/
@[book "def:rng-commutative"]
def IsCommutative (R : Type*) [Mul R] : Prop :=
  ∀ a b : R, a * b = b * a

/-- A commutative ring of Mathlib is commutative in the sense of the book. -/
theorem isCommutative_of_commRing [CommRing R] : IsCommutative R :=
  mul_comm

/-- The basic rules of ring arithmetic, in the order of the book. -/
@[book "prop:rng-basic-rules"]
theorem basic_rules [Ring R] (a b c : R) :
    (0 * a = 0 ∧ a * 0 = 0) ∧ (-a * b = -(a * b) ∧ a * -b = -(a * b)) ∧ -a * -b = a * b ∧
      -1 * a = -a ∧ ((1 : R) = 0 → ∀ x : R, x = 0) ∧
      (a * (b - c) = a * b - a * c ∧ (a - b) * c = a * c - b * c) := by
  refine ⟨⟨zero_mul a, mul_zero a⟩, ⟨neg_mul a b, mul_neg a b⟩, neg_mul_neg a b, neg_one_mul a,
    fun h x => ?_, ⟨mul_sub a b c, sub_mul a b c⟩⟩
  rw [← mul_one x, h, mul_zero]

/-- An element `a` is a unit when there is `b` with `ab = ba = 1`. -/
@[book "def:rng-unit"]
def IsUnitElem [Ring R] (a : R) : Prop :=
  ∃ b : R, a * b = 1 ∧ b * a = 1

/-- A unit of the book is a unit `IsUnit a` of Mathlib. -/
theorem isUnitElem_iff [Ring R] (a : R) : IsUnitElem a ↔ IsUnit a :=
  isUnit_iff_exists.symm

/-- The units of a ring form a group: the product of two units is a unit, `1` is a unit, and
the inverse of a unit is a unit. The group of units is `Rˣ` in Mathlib. -/
@[book "prop:rng-units-group"]
theorem units_group [Ring R] :
    (∀ a b : R, IsUnit a → IsUnit b → IsUnit (a * b)) ∧ IsUnit (1 : R) ∧
      ∀ a : R, IsUnit a → ∃ b : R, IsUnit b ∧ a * b = 1 ∧ b * a = 1 := by
  refine ⟨fun a b ha hb => ha.mul hb, isUnit_one, fun a ha => ?_⟩
  obtain ⟨u, rfl⟩ := ha
  exact ⟨↑u⁻¹, u⁻¹.isUnit, u.mul_inv, u.inv_mul⟩

/-- An element `a` is a zero divisor when `a ≠ 0` and `ab = 0` or `ba = 0` for some `b ≠ 0`. -/
@[book "def:rng-zero-divisor"]
def IsZeroDivisor [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)

/-- A unit is never a zero divisor. -/
theorem not_isZeroDivisor_of_isUnit [Ring R] {a : R} (h : IsUnit a) : ¬IsZeroDivisor a := by
  rintro ⟨-, b, hb, hab | hba⟩
  · exact hb ((h.mul_right_eq_zero).mp hab)
  · exact hb ((h.mul_left_eq_zero).mp hba)

/-- In `ℤ/n` with `n ≥ 2`, a nonzero `a` with `gcd(a, n) = 1` is a unit, a nonzero `a` with
`gcd(a, n) > 1` is a zero divisor, and no element is both. -/
@[book "prop:rng-zn-unit-or-zero-divisor"]
theorem zmod_unit_or_zero_divisor {n : ℕ} (hn : 2 ≤ n) (a : ZMod n) (ha : a ≠ 0) :
    (Nat.gcd a.val n = 1 → IsUnit a) ∧ (1 < Nat.gcd a.val n → IsZeroDivisor a) ∧
      ¬(IsUnit a ∧ IsZeroDivisor a) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => not_isZeroDivisor_of_isUnit h.1 h.2⟩
  · rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime _ _).mpr h
  · set g := Nat.gcd a.val n with hg
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a.val n
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right a.val n
    rw [← hg] at hk hm
    have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmn : m < n := by
      rw [hm]; exact lt_mul_left hm0 h
    refine ⟨ha, (m : ZMod n), ?_, Or.inl ?_⟩
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd hm0 hd) (by omega)
    · rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hk]
      exact ⟨k, by rw [hm]; ring⟩

/-- An element `a` is nilpotent when `a ^ m = 0` for some `m ≥ 1`. -/
@[book "def:rng-nilpotent"]
def IsNilpotentElem [Ring R] (a : R) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ a ^ m = 0

/-- A nilpotent element of the book is `IsNilpotent a` of Mathlib. -/
theorem isNilpotentElem_iff [Ring R] (a : R) : IsNilpotentElem a ↔ IsNilpotent a := by
  constructor
  · rintro ⟨m, -, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_zero] at hm
      rw [pow_one, ← mul_one a, hm, mul_zero]
    · exact ⟨m, h0, hm⟩

/-- An element `e` is idempotent when `e ^ 2 = e`. -/
@[book "def:rng-idempotent"]
def IsIdempotent [Ring R] (e : R) : Prop :=
  e ^ 2 = e

/-- An idempotent element of the book is `IsIdempotentElem e` of Mathlib. -/
theorem isIdempotent_iff [Ring R] (e : R) : IsIdempotent e ↔ IsIdempotentElem e := by
  rw [IsIdempotent, IsIdempotentElem, sq]

/-- A division ring is a ring with `1 ≠ 0` in which each nonzero element is a unit. -/
@[book "def:rng-division-ring"]
def IsDivisionRing (R : Type*) [Ring R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → IsUnit a

/-- A division ring of Mathlib is a division ring of the book. -/
theorem isDivisionRing_of_divisionRing [DivisionRing R] : IsDivisionRing R :=
  ⟨one_ne_zero, fun _ ha => ha.isUnit⟩

/-- A subset `S` is a subring when it is the carrier of a subring: a ring under the operations
of `R`, with the same `1`. -/
@[book "def:rng-subring"]
def IsSubring [Ring R] (S : Set R) : Prop :=
  ∃ T : Subring R, (T : Set R) = S

/-- The subring test: `S` is a subring exactly when `1 ∈ S` and `S` is closed under
subtraction and multiplication. -/
@[book "prop:rng-subring-test"]
theorem isSubring_iff [Ring R] (S : Set R) :
    IsSubring S ↔
      1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.one_mem, fun a ha b hb => T.sub_mem ha hb, fun a ha b hb => T.mul_mem ha hb⟩
  · rintro ⟨h1, hsub, hmul⟩
    have h0 : (0 : R) ∈ S := by simpa using hsub 1 h1 1 h1
    have hneg : ∀ a ∈ S, -a ∈ S := fun a ha => by simpa using hsub 0 h0 a ha
    refine ⟨{ carrier := S
              one_mem' := h1
              mul_mem' := fun ha hb => hmul _ ha _ hb
              zero_mem' := h0
              add_mem' := fun {a b} ha hb => ?_
              neg_mem' := fun ha => hneg _ ha }, rfl⟩
    simpa using hsub a ha (-b) (hneg b hb)

/-- The center of a ring: the elements that commute with every element. -/
@[book "def:rng-center"]
def center (R : Type*) [Ring R] : Set R :=
  {a | ∀ b : R, a * b = b * a}

/-- The center of the book is the center `Set.center R` of Mathlib. -/
theorem center_eq [Ring R] : center R = Set.center R := by
  ext a
  rw [Semigroup.mem_center_iff]
  exact ⟨fun h b => (h b).symm, fun h b => (h b).symm⟩

/-- For a field `F`, the center of `M_n(F)` is the set of scalar matrices `c I`. -/
@[book "prop:rng-matrix-center"]
theorem matrix_center (F : Type*) [Field F] (n : ℕ) :
    center (Matrix (Fin n) (Fin n) F) =
      Set.range (fun c : F => c • (1 : Matrix (Fin n) (Fin n) F)) := by
  rw [center_eq, Matrix.center_eq_range]
  ext M
  simp [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

end Ring

section Hom

variable {R S : Type*} [Ring R] [Ring S]

/-- A ring homomorphism is a map that keeps sums, products and `1`. -/
@[book "def:rng-homomorphism"]
def IsRingHom (φ : R → S) : Prop :=
  (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧ φ 1 = 1

/-- A ring homomorphism of the book is a bundled `R →+* S` of Mathlib. -/
theorem isRingHom_iff (φ : R → S) : IsRingHom φ ↔ ∃ f : R →+* S, ⇑f = φ := by
  constructor
  · rintro ⟨hadd, hmul, hone⟩
    refine ⟨{ toFun := φ, map_one' := hone, map_mul' := hmul, map_add' := hadd
              map_zero' := ?_ }, rfl⟩
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  · rintro ⟨f, rfl⟩
    exact ⟨map_add f, map_mul f, map_one f⟩

/-- There is exactly one ring homomorphism `ℤ → R`, and it sends `k` to `k • 1`. -/
@[book "prop:rng-from-z"]
theorem from_int : (∀ f g : ℤ →+* R, f = g) ∧ ∀ k : ℤ, Int.castRingHom R k = k • (1 : R) :=
  ⟨fun f g => Subsingleton.elim f g, fun k => by simp⟩

/-- The kernel `{a : φ a = 0}` of a ring homomorphism. -/
@[book "def:rng-kernel"]
def ker (φ : R →+* S) : Set R :=
  {a | φ a = 0}

/-- The image `{φ a : a ∈ R}` of a ring homomorphism. -/
@[book "def:rng-kernel"]
def im (φ : R →+* S) : Set S :=
  Set.range φ

/-- The kernel of the book is the kernel `RingHom.ker φ` of Mathlib. -/
theorem ker_eq (φ : R →+* S) : ker φ = (RingHom.ker φ : Set R) := by
  ext a
  simp [ker, RingHom.mem_ker]

/-- A ring isomorphism is a ring homomorphism that is a bijection. -/
@[book "def:rng-isomorphism"]
def IsRingIso (φ : R →+* S) : Prop :=
  Function.Bijective φ

/-- Two rings are isomorphic when there is a ring isomorphism between them. -/
@[book "def:rng-isomorphism"]
def Isomorphic (R S : Type*) [Ring R] [Ring S] : Prop :=
  Nonempty (R ≃+* S)

/-- A ring isomorphism of the book is a ring equivalence `R ≃+* S` of Mathlib. -/
theorem isRingIso_iff (φ : R →+* S) : IsRingIso φ ↔ ∃ e : R ≃+* S, ⇑e = φ := by
  constructor
  · intro h
    exact ⟨RingEquiv.ofBijective φ h, rfl⟩
  · rintro ⟨e, he⟩
    rw [IsRingIso, ← he]
    exact e.bijective

/-- An ideal is an additive subgroup `I` with `ra ∈ I` and `ar ∈ I` for all `r` and all
`a ∈ I`. -/
@[book "def:rng-ideal"]
def IsIdeal (I : Set R) : Prop :=
  0 ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a ∈ I, -a ∈ I) ∧
    ∀ r : R, ∀ a ∈ I, r * a ∈ I ∧ a * r ∈ I

/-- In a commutative ring, an ideal of the book is an ideal `Ideal R` of Mathlib. -/
theorem isIdeal_iff {A : Type*} [CommRing A] (I : Set A) :
    IsIdeal I ↔ ∃ J : Ideal A, (J : Set A) = I := by
  constructor
  · rintro ⟨h0, hadd, -, hmul⟩
    exact ⟨{ carrier := I, zero_mem' := h0, add_mem' := fun ha hb => hadd _ ha _ hb
             smul_mem' := fun r a ha => (hmul r a ha).1 }, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.zero_mem, fun a ha b hb => J.add_mem ha hb, fun a ha => J.neg_mem ha,
      fun r a ha => ⟨J.mul_mem_left r ha, J.mul_mem_right r ha⟩⟩

/-- The ideal test: a nonempty `I` is an ideal exactly when it is closed under subtraction
and under multiplication by any `r` on either side. An ideal is all of the ring exactly when
it contains `1`, and exactly when it contains a unit. -/
@[book "prop:rng-ideal-test"]
theorem ideal_test (I : Set R) (hI : I.Nonempty) :
    IsIdeal I ↔ (∀ a ∈ I, ∀ b ∈ I, a - b ∈ I) ∧ ∀ r : R, ∀ a ∈ I, r * a ∈ I ∧ a * r ∈ I := by
  constructor
  · rintro ⟨-, hadd, hneg, hmul⟩
    exact ⟨fun a ha b hb => by simpa [sub_eq_add_neg] using hadd a ha (-b) (hneg b hb), hmul⟩
  · rintro ⟨hsub, hmul⟩
    obtain ⟨x, hx⟩ := hI
    have h0 : (0 : R) ∈ I := by simpa using hsub x hx x hx
    have hneg : ∀ a ∈ I, -a ∈ I := fun a ha => by simpa using hsub 0 h0 a ha
    exact ⟨h0, fun a ha b hb => by simpa using hsub a ha (-b) (hneg b hb), hneg, hmul⟩

/-- An ideal is all of the ring exactly when it contains `1`, and exactly when it contains a
unit. -/
@[book "prop:rng-ideal-test"]
theorem ideal_eq_top_iff {A : Type*} [CommRing A] (I : Ideal A) :
    (I = ⊤ ↔ (1 : A) ∈ I) ∧ (I = ⊤ ↔ ∃ u ∈ I, IsUnit u) := by
  refine ⟨Ideal.eq_top_iff_one I, ⟨fun h => ⟨1, h ▸ Submodule.mem_top, isUnit_one⟩, ?_⟩⟩
  rintro ⟨u, hu, hunit⟩
  exact Ideal.eq_top_of_isUnit_mem I hu hunit

/-- The kernel of a ring homomorphism is an ideal. -/
@[book "thm:rng-kernel-ideal"]
theorem ker_isIdeal (φ : R →+* S) : IsIdeal (ker φ) := by
  refine ⟨map_zero φ, fun a ha b hb => ?_, fun a ha => ?_, fun r a ha => ⟨?_, ?_⟩⟩
  · change φ (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  · change φ (-a) = 0
    rw [map_neg, ha, neg_zero]
  · change φ (r * a) = 0
    rw [map_mul, ha, mul_zero]
  · change φ (a * r) = 0
    rw [map_mul, ha, zero_mul]

end Hom

section Ideals

variable {A : Type*} [CommRing A]

/-- The ideal generated by `a_1, ..., a_n`: the set of the sums `r_1 a_1 + ... + r_n a_n`. -/
@[book "def:rng-generated-ideal"]
def generated {n : ℕ} (a : Fin n → A) : Set A :=
  {x | ∃ r : Fin n → A, x = ∑ i, r i * a i}

/-- The principal ideal `(a) = {ra : r ∈ A}`. -/
@[book "def:rng-generated-ideal"]
def principal (a : A) : Set A :=
  {x | ∃ r : A, x = r * a}

/-- The ideal generated by `a_1, ..., a_n` is `Ideal.span` of the set of the `a_i`. -/
theorem generated_eq {n : ℕ} (a : Fin n → A) :
    generated a = (Ideal.span (Set.range a) : Set A) := by
  ext x
  rw [SetLike.mem_coe, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  simp only [generated, Set.mem_ofPred_eq, smul_eq_mul]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- The principal ideal `(a)` is `Ideal.span {a}`. -/
theorem principal_eq (a : A) : principal a = (Ideal.span {a} : Set A) := by
  ext x
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- The sum, the intersection and the product of two ideals. The sum is the set of the
`a + b`; the product is the smallest ideal that holds each `ab`, the ideal of the finite sums
`a_1 b_1 + ... + a_k b_k`. Then `IJ ⊆ I ∩ J ⊆ I ⊆ I + J`, and `I + J` is the smallest ideal
that contains `I` and `J`.

Partial: The statement is proved for a commutative ring, where an ideal is an `Ideal` of Mathlib.
The case of a ring that is not commutative, with two-sided ideals, is left out. -/
@[book "prop:rng-ideal-operations"]
theorem ideal_operations (I J : Ideal A) :
    (∀ x, x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      ((I ⊓ J : Ideal A) : Set A) = (I : Set A) ∩ (J : Set A) ∧
      (∀ K : Ideal A, I * J ≤ K ↔ ∀ a ∈ I, ∀ b ∈ J, a * b ∈ K) ∧
      (I * J ≤ I ⊓ J ∧ I ⊓ J ≤ I ∧ I ≤ I ⊔ J) ∧ ∀ K : Ideal A, I ≤ K → J ≤ K → I ⊔ J ≤ K :=
  ⟨fun _ => Submodule.mem_sup, Submodule.coe_inf, fun _ => Ideal.mul_le,
    ⟨Ideal.mul_le_inf, inf_le_left, le_sup_left⟩, fun _ hI hJ => sup_le hI hJ⟩

/-- Every ideal of `ℤ` is `(n)` for exactly one integer `n ≥ 0`. -/
@[book "thm:rng-ideals-of-z"]
theorem ideals_of_int (I : Ideal ℤ) : ∃! n : ℕ, I = Ideal.span {(n : ℤ)} := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  rw [Ideal.submodule_span_eq] at hg
  refine ⟨g.natAbs, ?_, fun m hm => ?_⟩
  · dsimp only
    rw [hg, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs,
      Int.natAbs_natCast]
  · rw [hg, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs,
      Int.natAbs_natCast] at hm
    exact hm.symm

/-- A commutative ring with `1 ≠ 0` is a field exactly when its only ideals are `0` and the
ring itself. -/
@[book "thm:rng-field-ideals"]
theorem isField_iff_ideals [Nontrivial A] : IsField A ↔ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤ := by
  rw [Ring.isField_iff_isSimpleOrder_ideal]
  exact ⟨fun h I => h.eq_bot_or_eq_top I, fun h => ⟨h⟩⟩

end Ideals

/-- A ring homomorphism from a field to a ring with `1 ≠ 0` is one to one. -/
@[book "prop:rng-hom-from-field"]
theorem hom_from_field_injective {F S : Type*} [Field F] [Ring S] [Nontrivial S]
    (φ : F →+* S) : Function.Injective φ :=
  φ.injective

/-- For a field `F` and `n ≥ 1`, the only two-sided ideals of `M_n(F)` are `0` and the whole
ring. -/
@[book "prop:rng-matrix-ideals"]
theorem matrix_ideals (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n)
    (I : TwoSidedIdeal (Matrix (Fin n) (Fin n) F)) : I = ⊥ ∨ I = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleOrder.eq_bot_or_eq_top I

end Math3.A4
