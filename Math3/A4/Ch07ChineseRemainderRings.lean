/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 7: The Chinese Remainder Theorem for Rings

The statements of Chapter 7 of A4 Rings. Coprime ideals are `I ⊔ J = ⊤`, which is
`IsCoprime I J` of Mathlib. The theorem itself is `Ideal.quotientInfRingEquivPiQuotient`, and the
version for integers is `ZMod.prodEquivPi`. Lagrange interpolation is `Lagrange.interpolate`.
-/

namespace Math3.A4

open Function

section Coprime

variable {R : Type*} [CommRing R]

/-- Two ideals are coprime when `I + J = R`. -/
@[book "def:rcrt-coprime"]
def AreCoprimeIdeals (I J : Ideal R) : Prop :=
  I ⊔ J = ⊤

/-- A family of ideals is pairwise coprime when `I_i + I_j = R` for `i ≠ j`. -/
@[book "def:rcrt-coprime"]
def PairwiseCoprimeIdeals {ι : Type*} (I : ι → Ideal R) : Prop :=
  Pairwise fun i j => AreCoprimeIdeals (I i) (I j)

/-- Coprime ideals of the book are `IsCoprime I J` of Mathlib. -/
theorem areCoprimeIdeals_iff (I J : Ideal R) : AreCoprimeIdeals I J ↔ IsCoprime I J :=
  Ideal.isCoprime_iff_sup_eq.symm

/-- Two different maximal ideals are coprime; if `I` is coprime to each `J_i`, it is coprime to
their product and their intersection; and if `I` and `J` are coprime, so are `I^m` and `J^n`. -/
@[book "lem:rcrt-coprime-product"]
theorem coprime_product {ι : Type*} :
    (∀ M M' : Ideal R, M.IsMaximal → M'.IsMaximal → M ≠ M' → AreCoprimeIdeals M M') ∧
      (∀ (I : Ideal R) (s : Finset ι) (J : ι → Ideal R),
        (∀ i ∈ s, AreCoprimeIdeals I (J i)) →
          AreCoprimeIdeals I (∏ i ∈ s, J i) ∧ AreCoprimeIdeals I (⨅ i ∈ s, J i)) ∧
      (∀ (I J : Ideal R) (m n : ℕ), AreCoprimeIdeals I J → AreCoprimeIdeals (I ^ m) (J ^ n)) := by
  refine ⟨fun M M' hM hM' hne => hM.coprime_of_ne hM' hne, fun I s J h => ⟨?_, ?_⟩,
    fun I J m n h => ?_⟩
  · rw [areCoprimeIdeals_iff]
    exact IsCoprime.prod_right fun i hi => (areCoprimeIdeals_iff _ _).mp (h i hi)
  · exact Ideal.sup_iInf_eq_top h
  · rw [areCoprimeIdeals_iff] at h ⊢
    exact h.pow

/-- For coprime `I` and `J`, `IJ = I ∩ J`; for pairwise coprime `I_1, …, I_k`, the product is
the intersection. -/
@[book "prop:rcrt-product-inter"]
theorem product_inter {ι : Type*} :
    (∀ I J : Ideal R, AreCoprimeIdeals I J → I * J = I ⊓ J) ∧
      ∀ (s : Finset ι) (I : ι → Ideal R), (s : Set ι).Pairwise (fun i j => AreCoprimeIdeals (I i)
        (I j)) → ∏ i ∈ s, I i = ⨅ i ∈ s, I i := by
  refine ⟨fun I J h => Ideal.mul_eq_inf_of_isCoprime ((areCoprimeIdeals_iff _ _).mp h),
    fun s I h => ?_⟩
  exact Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i hi j hj hij =>
    (areCoprimeIdeals_iff _ _).mp (h hi hj hij)

/-- The Chinese remainder theorem: for pairwise coprime `I_1, …, I_k`, the map
`φ : R → R/I_1 × ⋯ × R/I_k` is onto, `I_1 ⋯ I_k = I_1 ∩ ⋯ ∩ I_k`, and `φ` induces an
isomorphism `R/(I_1 ⋯ I_k) ≅ R/I_1 × ⋯ × R/I_k`. -/
@[book "thm:rcrt-crt"]
theorem crt {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hI : PairwiseCoprimeIdeals I) :
    Function.Surjective (fun x : R => fun i => Ideal.Quotient.mk (I i) x) ∧
      ∏ i, I i = ⨅ i, I i ∧ ∃ e : (R ⧸ ∏ i, I i) ≃+* ∀ i, R ⧸ I i,
        ∀ x : R, e (Ideal.Quotient.mk _ x) = fun i => Ideal.Quotient.mk (I i) x := by
  have hcop : Pairwise (IsCoprime on I) := fun i j h => (areCoprimeIdeals_iff _ _).mp (hI h)
  have hprod : ∏ i, I i = ⨅ i, I i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      fun i _ j _ h => hcop h
  refine ⟨fun y => ?_, hprod,
    ⟨(Ideal.quotEquivOfEq hprod).trans (Ideal.quotientInfRingEquivPiQuotient I hcop),
      fun x => rfl⟩⟩
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hcop y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x, funext fun i => by rw [← hq, Ideal.quotientInfToPiQuotient_mk']⟩

end Coprime

/-- The Chinese remainder theorem for integers: for pairwise coprime positive `m_1, …, m_k` with
product `M`, `ℤ/M ≅ ℤ/m_1 × ⋯ × ℤ/m_k` as rings, by `x ↦ (x mod m_1, …, x mod m_k)`; each system
`x ≡ a_i (mod m_i)` has a solution, and two solutions differ by a multiple of `M`. -/
@[book "cor:rcrt-f1"]
theorem crt_int {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (Nat.Coprime on m)) :
    (∃ e : ZMod (∏ i, m i) ≃+* ∀ i, ZMod (m i), ∀ x : ℤ, e x = fun i => (x : ZMod (m i))) ∧
      (∀ a : ι → ℤ, ∃ x : ℤ, ∀ i, x ≡ a i [ZMOD m i]) ∧
      ∀ x y : ℤ, (∀ i, x ≡ y [ZMOD m i]) → ((∏ i, m i : ℕ) : ℤ) ∣ y - x := by
  have : NeZero (∏ i, m i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'⟩
  set e := ZMod.prodEquivPi m hcop
  have he : ∀ x : ℤ, e (x : ZMod (∏ i, m i)) = fun i => (x : ZMod (m i)) := by
    intro x
    funext i
    rw [ZMod.prodEquivPi_apply, map_intCast]
  refine ⟨⟨e, he⟩, fun a => ?_, fun x y h => ?_⟩
  · set z := e.symm (fun i => (a i : ZMod (m i)))
    refine ⟨(z.cast : ℤ), fun i => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    have h1 := congrFun (he (z.cast : ℤ)) i
    rw [ZMod.intCast_zmod_cast, RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  · have hxy : e (x : ZMod (∏ i, m i)) = e (y : ZMod (∏ i, m i)) := by
      rw [he, he]
      funext i
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i)
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp (e.injective hxy)).dvd

section Product

/-- The product of rings `R_1 × ⋯ × R_k`, with the operations in each place. -/
@[book "def:rcrt-product-ring"]
abbrev ProdRing {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] : Type _ :=
  ∀ i, R i

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]

/-- The operations of `ProdRing R` are taken in each place. -/
theorem prodRing_ops (x y : ProdRing R) (i : ι) :
    (x + y) i = x i + y i ∧ (x * y) i = x i * y i ∧ (0 : ProdRing R) i = 0 ∧
      (1 : ProdRing R) i = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In a product of rings: the units are the tuples of units, so `P^× ≅ ∏ R_i^×`; each ideal is
a product of ideals `I_i` of the factors; and the idempotents are the tuples of idempotents. -/
@[book "prop:rcrt-units-product"]
theorem units_product [Finite ι] :
    (∀ x : ProdRing R, IsUnit x ↔ ∀ i, IsUnit (x i)) ∧
      Nonempty ((ProdRing R)ˣ ≃* ∀ i, (R i)ˣ) ∧
      (∀ I : Ideal (ProdRing R), ∃ J : ∀ i, Ideal (R i), ∀ x, x ∈ I ↔ ∀ i, x i ∈ J i) ∧
      ∀ x : ProdRing R, IsIdempotentElem x ↔ ∀ i, IsIdempotentElem (x i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun x => Pi.isUnit_iff, ⟨MulEquiv.piUnits⟩, fun I => ?_, fun x => ?_⟩
  · refine ⟨fun i => I.map (Pi.evalRingHom R i),
      fun x => ⟨fun hx i => Ideal.mem_map_of_mem _ hx, fun h => ?_⟩⟩
    have hs : ∀ i, Pi.single i (x i) ∈ I := by
      intro i
      have hsurj : Function.Surjective (Pi.evalRingHom R i) :=
        fun r => ⟨Pi.single i r, Pi.single_eq_same i r⟩
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp (h i)
      have hxy : Pi.single i (x i) = Pi.single i 1 * y := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [← hyx]
        · simp [hj]
      rw [hxy]
      exact I.mul_mem_left _ hy
    rw [← Finset.univ_sum_single x]
    exact I.sum_mem fun i _ => hs i
  · simp only [IsIdempotentElem, funext_iff, Pi.mul_apply]

end Product

section Idempotent

universe u

variable {R : Type u} [CommRing R]

/-- A unit that is idempotent is `1`. -/
theorem eq_one_of_isUnit_idem {u : R} (hu : IsUnit u) (h : IsIdempotentElem u) : u = 1 :=
  hu.mul_left_cancel (by rw [h.eq, mul_one])

/-- For an idempotent `e`, `1 - e` is idempotent, `e(1 - e) = 0`, and
`R ≅ R/(1 - e) × R/(e)`. The set `Re` is a ring with identity `e`, isomorphic to `R/(1 - e)`.
When `e ≠ 0, 1`, both factors are nonzero. With `product_iff_idempotent`, `R` is a product of
two nonzero rings exactly when it has an idempotent other than `0` and `1`.

Partial: The statement that `Re` is a ring with identity `e`, isomorphic to `R/(1 - e)`, is left
out. -/
@[book "prop:rcrt-idempotent-split"]
theorem idempotent_split {e : R} (he : IsIdempotentElem e) :
    (IsIdempotentElem (1 - e) ∧ e * (1 - e) = 0) ∧
      Nonempty (R ≃+* (R ⧸ Ideal.span {1 - e}) × (R ⧸ Ideal.span {e})) ∧
      (e ≠ 0 → e ≠ 1 →
        Nontrivial (R ⧸ Ideal.span {1 - e}) ∧ Nontrivial (R ⧸ Ideal.span {e})) := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hcop : IsCoprime (Ideal.span {1 - e}) (Ideal.span {e}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have := Submodule.add_mem_sup (Ideal.mem_span_singleton_self (1 - e))
      (Ideal.mem_span_singleton_self e)
    rwa [sub_add_cancel] at this
  have hinf : Ideal.span {1 - e} ⊓ Ideal.span {e} = (⊥ : Ideal R) := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hcop,
      Ideal.span_singleton_mul_span_singleton, mul_comm, h0, Ideal.span_singleton_eq_bot]
  refine ⟨⟨he.one_sub, h0⟩, ⟨(RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq hinf.symm).trans (Ideal.quotientInfEquivQuotientProd _ _ hcop))⟩,
    fun hne0 hne1 => ⟨?_, ?_⟩⟩
  · rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    intro hu
    apply hne0
    have := eq_one_of_isUnit_idem hu he.one_sub
    rw [sub_eq_self] at this
    exact this
  · rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact fun hu => hne1 (eq_one_of_isUnit_idem hu he)

/-- `R` is a product of two nonzero rings exactly when it has an idempotent other than `0` and
`1`. -/
@[book "prop:rcrt-idempotent-split"]
theorem product_iff_idempotent :
    (∃ A B : Type u, ∃ (_ : CommRing A) (_ : CommRing B), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (R ≃+* A × B)) ↔ ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  constructor
  · rintro ⟨A, B, _, _, _, _, ⟨φ⟩⟩
    refine ⟨φ.symm (1, 0), ?_, ?_, ?_⟩
    · change φ.symm (1, 0) * φ.symm (1, 0) = φ.symm (1, 0)
      rw [← map_mul]
      simp
    · intro h
      have := congrArg φ h
      simp only [RingEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at this
      exact one_ne_zero this.1
    · intro h
      have := congrArg φ h
      simp only [RingEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at this
      exact zero_ne_one this.2
  · rintro ⟨e, he, h0, h1⟩
    obtain ⟨-, ⟨φ⟩, hnt⟩ := idempotent_split he
    obtain ⟨hA, hB⟩ := hnt h0 h1
    exact ⟨_, _, inferInstance, inferInstance, hA, hB, ⟨φ⟩⟩

end Idempotent

/-- Lagrange interpolation: for distinct `a_0, …, a_n` and any `b_0, …, b_n` in a field, there
is exactly one `f` of degree less than `n + 1` with `f(a_i) = b_i`, and it is
`∑ b_i l_i` with `l_i = ∏_{j ≠ i} (x - a_j)/(a_i - a_j)`. -/
@[book "thm:rcrt-interpolation"]
theorem interpolation {F : Type*} [Field F] (n : ℕ) (a : Fin (n + 1) → F)
    (ha : Function.Injective a) (b : Fin (n + 1) → F) :
    (∃! f : Polynomial F, f.degree < (n + 1 : ℕ) ∧ ∀ i, f.eval (a i) = b i) ∧
      Lagrange.interpolate Finset.univ a b =
        ∑ i, Polynomial.C (b i) * ∏ j ∈ Finset.univ.erase i,
          Polynomial.C (a i - a j)⁻¹ * (Polynomial.X - Polynomial.C (a j)) := by
  have hinj : Set.InjOn a (Finset.univ : Finset (Fin (n + 1))) := ha.injOn
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  refine ⟨⟨Lagrange.interpolate Finset.univ a b, ⟨?_, fun i => ?_⟩, ?_⟩, ?_⟩
  · have := (Lagrange.degree_interpolate_lt b hinj :
      (Lagrange.interpolate Finset.univ a b).degree < _)
    rwa [hcard] at this
  · exact Lagrange.eval_interpolate_at_node b hinj (Finset.mem_univ i)
  · rintro f ⟨hf, hev⟩
    exact Lagrange.eq_interpolate_of_eval_eq b hinj (by rwa [hcard]) fun i _ => hev i
  · rw [Lagrange.interpolate_apply]
    rfl

end Math3.A4
