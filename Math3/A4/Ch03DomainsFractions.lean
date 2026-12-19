/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Math3.A4.Ch02QuotientRings

/-!
# A4 Chapter 3: Domains and Fractions

The statements of Chapter 3 of A4 Rings. A domain of the book is a commutative ring with
`IsDomain`. The ring `ℤ[√d]` of the book is `ℤ√d` (`Zsqrtd d`) of Mathlib, the pairs `(a, b)`
read as `a + b√d`; its conjugate is `star` and its norm is `Zsqrtd.norm`. The field of fractions
`Frac R` is `FractionRing R`, and the class `a/b` is `algebraMap a / algebraMap b`. The
Frobenius map is `frobenius R p`. The local ring `ℤ_(p)` is the localization of `ℤ` at the
prime ideal `(p)`.
-/

namespace Math3.A4

open Polynomial

section Domain

variable {A : Type*} [CommRing A]

/-- An integral domain is a commutative ring with `1 ≠ 0` and no zero divisors. -/
@[book "def:idom-domain"]
def IsIntegralDomain (A : Type*) [CommRing A] : Prop :=
  (1 : A) ≠ 0 ∧ ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0

/-- A domain of the book is `IsDomain A` of Mathlib. -/
theorem isIntegralDomain_iff : IsIntegralDomain A ↔ IsDomain A := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, nontrivial_iff, noZeroDivisors_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun {a b} h => h2 a b h, ⟨1, 0, h1⟩⟩
  · rintro ⟨h2, x, y, hxy⟩
    refine ⟨fun h => hxy ?_, fun a b h => h2 h⟩
    rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero]

/-- A commutative ring with `1 ≠ 0` is a domain exactly when cancellation holds: `ac = bc`
with `c ≠ 0` gives `a = b`. -/
@[book "prop:idom-cancellation"]
theorem isIntegralDomain_iff_cancel [Nontrivial A] :
    IsIntegralDomain A ↔ ∀ a b c : A, c ≠ 0 → a * c = b * c → a = b := by
  constructor
  · rintro ⟨-, h⟩ a b c hc habc
    have : (a - b) * c = 0 := by rw [sub_mul, habc, sub_self]
    rcases h _ _ this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hc
  · intro h
    refine ⟨one_ne_zero, fun a b hab => ?_⟩
    by_cases hb : b = 0
    · exact Or.inr hb
    · exact Or.inl (h a 0 b hb (by rw [hab, zero_mul]))

/-- For `n ≥ 2`, `ℤ/n` is a domain exactly when `n` is prime. -/
@[book "prop:idom-zn-domain"]
theorem zmod_isDomain_iff {n : ℕ} (hn : 2 ≤ n) : IsDomain (ZMod n) ↔ n.Prime :=
  (zmod_field_iff hn).2

/-- Every finite integral domain is a field. -/
@[book "thm:idom-finite-domain-field"]
theorem finite_domain_isField [IsDomain A] [Finite A] : IsField A :=
  Finite.isDomain_to_isField A

/-- A nonzero polynomial of degree `n` over a domain has at most `n` roots. -/
@[book "prop:idom-roots"]
theorem card_roots_le [IsDomain A] (f : A[X]) (hf : f ≠ 0) (s : Finset A)
    (hs : ∀ x ∈ s, f.IsRoot x) : s.card ≤ f.natDegree :=
  Polynomial.card_le_degree_of_subset_roots fun x hx => (Polynomial.mem_roots hf).mpr (hs x hx)

/-- The characteristic of a domain is `0` or a prime. -/
@[book "thm:idom-characteristic"]
theorem ringChar_eq_zero_or_prime [IsDomain A] : ringChar A = 0 ∨ (ringChar A).Prime :=
  (CharP.char_is_prime_or_zero A (ringChar A)).symm

/-- A finite domain is a field of characteristic `p` for a prime `p`, with `p ^ k` elements
for some `k ≥ 1`. -/
@[book "cor:idom-finite-domain-size"]
theorem finite_domain_card [IsDomain A] [Finite A] :
    IsField A ∧ ∃ p : ℕ, p.Prime ∧ CharP A p ∧ ∃ k : ℕ, 1 ≤ k ∧ Nat.card A = p ^ k := by
  have hp : (ringChar A).Prime :=
    (CharP.char_is_prime_or_zero A (ringChar A)).resolve_right
      (CharP.char_ne_zero_of_finite A (ringChar A))
  refine ⟨finite_domain_isField, ringChar A, hp, inferInstance, ?_⟩
  let _ : Field A := (finite_domain_isField (A := A)).toField
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨k, -, hk⟩ := FiniteField.card A (ringChar A)
  exact ⟨k, k.pos, by rw [Nat.card_eq_fintype_card, hk]⟩

end Domain

/-- For a prime `p` and `0 < k < p`, `p` divides `C(p, k)`. -/
@[book "lem:idom-binomial-mod-p"]
theorem prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    p ∣ p.choose k :=
  Nat.Prime.dvd_choose_self hp hk.ne' hkp

section Quadratic

/-- The quadratic integer ring `ℤ[√d]`: the numbers `a + b√d` with integers `a` and `b`. -/
@[book "def:idom-quadratic-ring"]
abbrev QuadInt (d : ℤ) : Type :=
  ℤ√d

variable {d : ℤ}

/-- The conjugate `a - b√d` of `a + b√d`. -/
@[book "def:idom-norm"]
def conj (x : ℤ√d) : ℤ√d :=
  ⟨x.re, -x.im⟩

/-- The norm `N(a + b√d) = a² - d b²`. -/
@[book "def:idom-norm"]
def qnorm (x : ℤ√d) : ℤ :=
  x.re ^ 2 - d * x.im ^ 2

/-- The conjugate of the book is `star` of Mathlib. -/
theorem conj_eq_star (x : ℤ√d) : conj x = star x := by
  ext <;> simp [conj]

/-- The norm of the book is `Zsqrtd.norm` of Mathlib, and `N(x) = x x̄`. -/
theorem qnorm_eq (x : ℤ√d) : qnorm x = x.norm ∧ ((qnorm x : ℤ) : ℤ√d) = x * conj x := by
  have h : qnorm x = x.norm := by
    rw [qnorm, Zsqrtd.norm_def]
    ring
  exact ⟨h, by rw [h, conj_eq_star, Zsqrtd.norm_eq_mul_conj]⟩

/-- The conjugate and the norm are multiplicative. -/
@[book "prop:idom-norm-multiplicative"]
theorem conj_mul_qnorm_mul (x y : ℤ√d) :
    conj (x * y) = conj x * conj y ∧ qnorm (x * y) = qnorm x * qnorm y := by
  simp only [conj_eq_star, (qnorm_eq _).1]
  exact ⟨star_mul' x y, Zsqrtd.norm_mul x y⟩

/-- An element `x` of `ℤ[√d]` is a unit exactly when `N(x) = ±1`, and then
`x⁻¹ = N(x) x̄`. -/
@[book "prop:idom-units-norm"]
theorem isUnit_iff_qnorm (x : ℤ√d) :
    (IsUnit x ↔ qnorm x = 1 ∨ qnorm x = -1) ∧
      (qnorm x = 1 ∨ qnorm x = -1 → x * ((qnorm x : ℤ√d) * conj x) = 1) := by
  refine ⟨by rw [Zsqrtd.isUnit_iff_norm_isUnit, ← (qnorm_eq x).1, Int.isUnit_iff], fun h => ?_⟩
  rw [mul_left_comm, ← (qnorm_eq x).2, ← Int.cast_mul]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- The unit `1 + √2` of `ℤ[√2]`, with inverse `-1 + √2`. -/
def unitSqrt2 : (ℤ√2)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨-1, 1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- Each `a + b√2` with `a ≥ 1`, `b ≥ 0` and norm `±1` is a power `(1 + √2)^n`. -/
theorem eq_pow_of_norm (b : ℕ) :
    ∀ a : ℤ, 1 ≤ a → (a ^ 2 - 2 * (b : ℤ) ^ 2 = 1 ∨ a ^ 2 - 2 * (b : ℤ) ^ 2 = -1) →
      ∃ n : ℕ, (⟨a, b⟩ : ℤ√2) = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a ha hn
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have : a = 1 := by
        push_cast at hn
        rcases hn with h | h <;> nlinarith
      subst this
      exact ⟨0, by ext <;> simp⟩
    · have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
      have h2b : a < 2 * b := by rcases hn with h | h <;> nlinarith
      have hab : (b : ℤ) ≤ a := by rcases hn with h | h <;> nlinarith
      obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = a - b := ⟨(a - b).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hcb : c < b := by omega
      obtain ⟨m, hm⟩ := ih c hcb (2 * b - a) (by omega) (by
        rw [hc]
        rcases hn with h | h
        · right; nlinarith
        · left; nlinarith)
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, Units.val_mul, ← hm]
      change _ = (⟨2 * b - a, c⟩ : ℤ√2) * ⟨1, 1⟩
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> rw [hc] <;> ring

/-- A unit `a + b√2` with `a ≥ 1` is `±(1 + √2)^n` for an integer `n`. -/
theorem eq_zpow_of_pos (a b : ℤ) (ha : 1 ≤ a)
    (hn : a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1) :
    ∃ n : ℤ, (⟨a, b⟩ : ℤ√2) = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) ∨
      (⟨a, b⟩ : ℤ√2) = -((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  rcases le_or_gt 0 b with hb | hb
  · obtain ⟨m, hm⟩ := eq_pow_of_norm b.toNat a ha (by rwa [Int.toNat_of_nonneg hb])
    rw [Int.toNat_of_nonneg hb] at hm
    exact ⟨m, Or.inl (by rw [hm, zpow_natCast])⟩
  · obtain ⟨m, hm⟩ := eq_pow_of_norm (-b).toNat a ha (by rwa [Int.toNat_of_nonneg (by omega),
      neg_sq])
    rw [Int.toNat_of_nonneg (by omega)] at hm
    have hprod : (⟨a, b⟩ : ℤ√2) * ⟨a, -b⟩ = ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℤ√2) := by
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;>
        ring
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast]
    rcases hn with h | h
    · left
      rw [h, Int.cast_one, hm] at hprod
      exact Units.eq_inv_of_mul_eq_one_right hprod
    · right
      rw [h, Int.cast_neg, Int.cast_one, hm] at hprod
      rw [← Units.eq_inv_of_mul_eq_one_right (a := -(⟨a, b⟩ : ℤ√2))
        (by rw [neg_mul, hprod, neg_neg]), neg_neg]

/-- The units of `ℤ[√2]` are the numbers `±(1 + √2)^n` with `n ∈ ℤ`. -/
@[book "prop:idom-sqrt2-units"]
theorem sqrt2_units (x : ℤ√2) :
    IsUnit x ↔ ∃ n : ℤ, x = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) ∨
      x = -((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  constructor
  · intro hx
    have hn := ((isUnit_iff_qnorm x).1.mp hx)
    simp only [qnorm] at hn
    rcases lt_trichotomy x.re 0 with ha | ha | ha
    · obtain ⟨n, hn'⟩ := eq_zpow_of_pos (-x.re) (-x.im) (by omega) (by rwa [neg_sq, neg_sq])
      refine ⟨n, ?_⟩
      have hx' : x = -(⟨-x.re, -x.im⟩ : ℤ√2) := by ext <;> simp
      rcases hn' with h | h
      · exact Or.inr (by rw [hx', h])
      · exact Or.inl (by rw [hx', h, neg_neg])
    · exfalso
      rw [ha] at hn
      rcases hn with h | h
      · nlinarith
      · have : 2 * (x.im * x.im) = 1 := by nlinarith
        omega
    · obtain ⟨n, hn'⟩ := eq_zpow_of_pos x.re x.im (by omega) hn
      exact ⟨n, by rwa [show (⟨x.re, x.im⟩ : ℤ√2) = x from rfl] at hn'⟩
  · rintro ⟨n, h | h⟩ <;> rw [h]
    · exact Units.isUnit _
    · exact (Units.isUnit _).neg

end Quadratic

section Frobenius

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- The Frobenius map `x ↦ x ^ p` of a ring of prime characteristic `p`. -/
@[book "def:idom-frobenius"]
def frob : A → A :=
  fun x => x ^ p

/-- The Frobenius map of the book is `frobenius A p` of Mathlib. -/
theorem frob_eq : frob A p = frobenius A p := by
  ext x
  rw [frob, frobenius_def]

/-- The Frobenius map is a ring homomorphism. -/
@[book "prop:idom-frobenius-hom"]
theorem frob_isRingHom : IsRingHom (frob A p) := by
  rw [isRingHom_iff, frob_eq]
  exact ⟨frobenius A p, rfl⟩

/-- On a domain the Frobenius map is one to one. -/
@[book "prop:idom-frobenius-hom"]
theorem frob_injective [IsDomain A] : Function.Injective (frob A p) := by
  rw [frob_eq]
  exact frobenius_inj A p

/-- On a finite field the Frobenius map is a bijection, an automorphism. -/
@[book "prop:idom-frobenius-hom"]
theorem frob_bijective (K : Type*) [Field K] [Finite K] [CharP K p] :
    Function.Bijective (frob K p) :=
  Finite.injective_iff_bijective.mp (frob_injective K p)

end Frobenius

/-- Fermat: `a ^ p = a` in `𝔽_p`, so `a ^ p ≡ a (mod p)` for every integer `a`. -/
@[book "cor:idom-fermat"]
theorem fermat (p : ℕ) [Fact p.Prime] :
    (∀ a : ZMod p, a ^ p = a) ∧ ∀ a : ℤ, a ^ p ≡ a [ZMOD p] := by
  refine ⟨ZMod.pow_card, fun a => ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow]
  exact ZMod.pow_card _

section Fractions

variable {A : Type*} [CommRing A] [IsDomain A]

/-- The relation `(a, b) ~ (c, d)` when `ad = bc`, on the pairs with `b ≠ 0`. -/
def pairRel (x y : A × {b : A // b ≠ 0}) : Prop :=
  x.1 * y.2 = x.2 * y.1

/-- The relation `~` on the pairs is an equivalence relation. -/
@[book "prop:idom-pairs-relation"]
theorem pairRel_equivalence : Equivalence (pairRel (A := A)) := by
  refine ⟨fun x => mul_comm _ _, fun {x y} h => ?_, fun {x y z} hxy hyz => ?_⟩
  · simp only [pairRel] at h ⊢
    rw [mul_comm, ← h, mul_comm]
  · simp only [pairRel] at hxy hyz ⊢
    have hy : (y.2 : A) ≠ 0 := y.2.2
    apply mul_left_cancel₀ hy
    calc (y.2 : A) * (x.1 * z.2) = (x.1 * y.2) * z.2 := by ring
      _ = (x.2 * y.1) * z.2 := by rw [hxy]
      _ = x.2 * (y.1 * z.2) := by ring
      _ = x.2 * (y.2 * z.1) := by rw [hyz]
      _ = (y.2 : A) * (x.2 * z.1) := by ring

/-- The field of fractions `Frac A`. -/
@[book "def:idom-field-of-fractions"]
abbrev Frac (A : Type*) [CommRing A] [IsDomain A] : Type _ :=
  FractionRing A

/-- The class `a/b` in `Frac A`. -/
@[book "def:idom-field-of-fractions"]
noncomputable def frac (a b : A) : Frac A :=
  algebraMap A (Frac A) a / algebraMap A (Frac A) b

/-- `Frac A` is a field, `a ↦ a/1` is a one to one ring homomorphism, and each element is
`ι(a) ι(b)⁻¹` with `b ≠ 0`. -/
@[book "thm:idom-fraction-field"]
theorem fraction_field :
    IsField (Frac A) ∧ Function.Injective (algebraMap A (Frac A)) ∧
      ∀ z : Frac A, ∃ a b : A, b ≠ 0 ∧ z = algebraMap A _ a * (algebraMap A _ b)⁻¹ := by
  refine ⟨Field.toIsField _, IsFractionRing.injective A (Frac A), fun z => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, div_eq_mul_inv _ _⟩

/-- The universal property: a one to one ring homomorphism `φ : A → K` to a field comes from
exactly one ring homomorphism `Φ : Frac A → K` with `Φ(a/1) = φ(a)`. -/
@[book "thm:idom-universal"]
theorem fraction_universal {K : Type*} [Field K] (φ : A →+* K) (hφ : Function.Injective φ) :
    ∃! Φ : Frac A →+* K, ∀ a : A, Φ (algebraMap A _ a) = φ a := by
  refine ⟨IsFractionRing.lift hφ, IsFractionRing.lift_algebraMap hφ, fun Ψ hΨ => ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors A)
  ext a
  simp [hΨ a, IsFractionRing.lift_algebraMap hφ]

/-- The map `Φ` sends `a/b` to `φ(a) φ(b)⁻¹`, and it is one to one. -/
@[book "thm:idom-universal"]
theorem fraction_lift_spec {K : Type*} [Field K] (φ : A →+* K) (hφ : Function.Injective φ) :
    (∀ a b : A, IsFractionRing.lift hφ (frac a b) = φ a * (φ b)⁻¹) ∧
      Function.Injective (IsFractionRing.lift (K := Frac A) hφ) := by
  refine ⟨fun a b => ?_, (IsFractionRing.lift (K := Frac A) hφ).injective⟩
  rw [frac, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
    div_eq_mul_inv]

end Fractions

/-- For a subring `R` of a field `K`, the set `L` of the quotients `a b⁻¹` is a subfield, it is
the image of a one to one map from `Frac R`, and each subfield that contains `R` contains
`L`. -/
@[book "cor:idom-smallest-field"]
theorem smallest_field {K : Type*} [Field K] (R : Subring K) :
    let L : Set K := {x | ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a * b⁻¹}
    (∃ F : Subfield K, (F : Set K) = L) ∧ (∀ F : Subfield K, (R : Set K) ⊆ F → L ⊆ F) ∧
      ∃ Φ : FractionRing R →+* K, Function.Injective Φ ∧ Set.range Φ = L := by
  intro L
  refine ⟨⟨Subfield.closure R, ?_⟩, fun F hF => ?_, ?_⟩
  · ext x
    rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      by_cases h0 : z = 0
      · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [h0]⟩
      · exact ⟨y, hy, z, hz, h0, div_eq_mul_inv y z⟩
    · rintro ⟨a, ha, b, hb, -, rfl⟩
      exact ⟨a, ha, b, hb, div_eq_mul_inv a b⟩
  · rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact F.mul_mem (hF ha) (F.inv_mem (hF hb))
  · have hinj : Function.Injective R.subtype := Subtype.val_injective
    refine ⟨IsFractionRing.lift hinj,
      (IsFractionRing.lift (K := FractionRing R) hinj).injective, ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      refine ⟨a, a.2, b, b.2, ?_, ?_⟩
      · exact fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
      · rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
          div_eq_mul_inv]
        rfl
    · rintro ⟨a, ha, b, hb, -, rfl⟩
      refine ⟨algebraMap R _ ⟨a, ha⟩ / algebraMap R _ ⟨b, hb⟩, ?_⟩
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
        div_eq_mul_inv]
      rfl

section Localization

variable {A : Type*} [CommRing A]

/-- A multiplicative set is a subset `S` with `1 ∈ S` and `st ∈ S` for all `s, t ∈ S`. -/
@[book "def:idom-multiplicative-set"]
def IsMultiplicativeSet (S : Set A) : Prop :=
  1 ∈ S ∧ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S

/-- A multiplicative set of the book is the carrier of a `Submonoid A` of Mathlib. -/
theorem isMultiplicativeSet_iff (S : Set A) :
    IsMultiplicativeSet S ↔ ∃ M : Submonoid A, (M : Set A) = S := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨{ carrier := S, one_mem' := h1, mul_mem' := fun ha hb => h2 _ ha _ hb }, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨M.one_mem, fun s hs t ht => M.mul_mem hs ht⟩

variable [IsDomain A]

/-- The ring of fractions `S⁻¹A`: the classes `a/s` in `Frac A` with `s ∈ S`. -/
@[book "def:idom-ring-of-fractions"]
def ringOfFractions (S : Set A) : Set (Frac A) :=
  {x | ∃ a : A, ∃ s ∈ S, x = frac a s}

/-- For a multiplicative set `S` with `0 ∉ S`, `S⁻¹A` is a subring of `Frac A` that contains
`A`, and each element of `S` is a unit of `S⁻¹A`. -/
@[book "prop:idom-ring-of-fractions"]
theorem ringOfFractions_spec (S : Set A) (hS : IsMultiplicativeSet S) (h0 : (0 : A) ∉ S) :
    IsSubring (ringOfFractions S) ∧ Set.range (algebraMap A (Frac A)) ⊆ ringOfFractions S ∧
      ∀ s ∈ S, ∃ y ∈ ringOfFractions S, algebraMap A (Frac A) s * y = 1 := by
  have hinj := IsFractionRing.injective A (Frac A)
  have hne : ∀ s ∈ S, algebraMap A (Frac A) s ≠ 0 := fun s hs =>
    (map_ne_zero_iff _ hinj).mpr (fun h => h0 (h ▸ hs))
  refine ⟨(isSubring_iff _).mpr ⟨⟨1, 1, hS.1, by simp [frac]⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, s, hs, rfl⟩ _ ⟨b, t, ht, rfl⟩
    refine ⟨a * t - s * b, s * t, hS.2 s hs t ht, ?_⟩
    simp only [frac, map_sub, map_mul]
    rw [div_sub_div _ _ (hne s hs) (hne t ht)]
  · rintro _ ⟨a, s, hs, rfl⟩ _ ⟨b, t, ht, rfl⟩
    refine ⟨a * b, s * t, hS.2 s hs t ht, ?_⟩
    simp only [frac, map_mul]
    rw [div_mul_div_comm]
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, 1, hS.1, by simp [frac]⟩
  · intro s hs
    refine ⟨frac 1 s, ⟨1, s, hs, rfl⟩, ?_⟩
    rw [frac, map_one, mul_one_div, div_self (hne s hs)]

end Localization

/-- The prime ideal `(p)` of `ℤ`. -/
instance span_prime_isPrime (p : ℕ) [Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

/-- The local ring `ℤ_(p)`: the fractions `a/b` with `p ∤ b`. -/
abbrev LocalZ (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- In `ℤ_(p)`, a fraction `a/b` is a unit exactly when `p ∤ a`. The non-units form the ideal
`p ℤ_(p)`, and it is the only maximal ideal. -/
@[book "prop:idom-local"]
theorem localZ_spec (p : ℕ) [Fact p.Prime] :
    (∀ (a : ℤ) (b : (Ideal.span {(p : ℤ)}).primeCompl),
        IsUnit (IsLocalization.mk' (LocalZ p) a b) ↔ ¬(p : ℤ) ∣ a) ∧
      (∀ x : LocalZ p, x ∈ IsLocalRing.maximalIdeal (LocalZ p) ↔ ¬IsUnit x) ∧
      IsLocalRing.maximalIdeal (LocalZ p) = Ideal.span {algebraMap ℤ (LocalZ p) p} ∧
      ∀ M : Ideal (LocalZ p), M.IsMaximal → M = IsLocalRing.maximalIdeal (LocalZ p) := by
  refine ⟨fun a b => ?_, fun x => IsLocalRing.mem_maximalIdeal x, ?_,
    fun M hM => IsLocalRing.eq_maximalIdeal hM⟩
  · rw [IsLocalization.AtPrime.isUnit_mk'_iff, Ideal.primeCompl, Submonoid.mem_mk,
      Subsemigroup.mem_mk, Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}), Ideal.map_span,
      Set.image_singleton]

end Math3.A4
