/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 4: Factorization in Domains

The statements of Chapter 4 of A4 Rings. Associates are `Associated` of Mathlib, an irreducible
element is `Irreducible`, a prime element is `Prime`, a PID is `IsPrincipalIdealRing` with
`IsDomain`, and a UFD is `UniqueFactorizationMonoid`. The book form of each notion is a
predicate here, with a proof that it agrees with Mathlib.

The ring `ℤ[√-5]` is `ℤ√(-5)` and the Gaussian integers `ℤ[i]` are `GaussianInt`, with the
norm `Zsqrtd.norm`.
-/

namespace Math3.A4

open Polynomial

section Divisibility

variable {R : Type*} [CommRing R]

/-- `b ∣ a` exactly when `(a) ⊆ (b)`. -/
@[book "prop:ufd-divides-ideal"]
theorem dvd_iff_span_le (a b : R) : b ∣ a ↔ Ideal.span {a} ≤ Ideal.span {b} :=
  Ideal.span_singleton_le_span_singleton.symm

/-- Two elements are associates when `a = ub` for a unit `u`. -/
@[book "def:ufd-associates"]
def AreAssociates (a b : R) : Prop :=
  ∃ u : R, IsUnit u ∧ a = u * b

/-- Associates of the book are `Associated a b` of Mathlib. -/
theorem areAssociates_iff (a b : R) : AreAssociates a b ↔ Associated a b := by
  rw [Associated.comm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu.unit, by rw [mul_comm]; rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.isUnit, mul_comm _ _⟩

/-- In a domain, `a ∼ b`, `a ∣ b` and `b ∣ a`, and `(a) = (b)` are equivalent. -/
@[book "prop:ufd-associates-ideal"]
theorem associated_tfae [IsDomain R] (a b : R) :
    List.TFAE [Associated a b, a ∣ b ∧ b ∣ a, Ideal.span {a} = Ideal.span {b}] := by
  tfae_have 1 ↔ 2 := dvd_dvd_iff_associated.symm
  tfae_have 1 ↔ 3 := Ideal.span_singleton_eq_span_singleton.symm
  tfae_finish

/-- `d` is a greatest common divisor of `a` and `b` when it divides both and every common
divisor divides it. -/
@[book "def:ufd-gcd"]
def IsGcd (d a b : R) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ d

/-- In a `GCDMonoid`, `gcd a b` of Mathlib is a greatest common divisor of the book. -/
theorem isGcd_gcd [IsDomain R] [GCDMonoid R] (a b : R) : IsGcd (gcd a b) a b :=
  ⟨gcd_dvd_left a b, gcd_dvd_right a b, fun _ hca hcb => dvd_gcd hca hcb⟩

/-- `p` is irreducible when it is not zero and not a unit, and `p = ab` makes `a` or `b` a
unit. -/
@[book "def:ufd-irreducible"]
def IsIrreducibleElem (p : R) : Prop :=
  p ≠ 0 ∧ ¬IsUnit p ∧ ∀ a b : R, p = a * b → IsUnit a ∨ IsUnit b

/-- An irreducible element of the book is `Irreducible p` of Mathlib. -/
theorem isIrreducibleElem_iff [IsDomain R] (p : R) : IsIrreducibleElem p ↔ Irreducible p := by
  rw [irreducible_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, fun a b h => h2 a b h⟩
  · intro h
    exact ⟨fun h0 => not_irreducible_zero (h0 ▸ irreducible_iff.mpr h), h.1,
      fun a b hab => h.2 hab⟩

/-- `p` is prime when it is not zero and not a unit, and `p ∣ ab` gives `p ∣ a` or `p ∣ b`. -/
@[book "def:ufd-prime"]
def IsPrimeElem (p : R) : Prop :=
  p ≠ 0 ∧ ¬IsUnit p ∧ ∀ a b : R, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- A prime element of the book is `Prime p` of Mathlib. -/
theorem isPrimeElem_iff (p : R) : IsPrimeElem p ↔ Prime p :=
  Iff.rfl

/-- A nonzero `p` is prime exactly when `(p)` is a prime ideal. -/
@[book "prop:ufd-prime-ideal"]
theorem prime_iff_span_isPrime [IsDomain R] {p : R} (hp : p ≠ 0) :
    Prime p ↔ (Ideal.span {p}).IsPrime :=
  (Ideal.span_singleton_prime hp).symm

/-- In a domain every prime element is irreducible. -/
@[book "prop:ufd-prime-irreducible"]
theorem prime_irreducible [IsDomain R] {p : R} (hp : Prime p) : Irreducible p :=
  hp.irreducible

end Divisibility

section SqrtMinusFive

/-- The norm `a² + 5b²` of `a + b√-5` is never `2` or `3`. -/
theorem norm_ne_two_three (x : ℤ√(-5)) : x.norm ≠ 2 ∧ x.norm ≠ 3 := by
  rw [Zsqrtd.norm_def]
  have h1 : x.im * x.im = 0 ∨ 1 ≤ x.im * x.im := by
    rcases eq_or_ne x.im 0 with h | h
    · left; rw [h, mul_zero]
    · right; nlinarith [mul_self_pos.mpr h]
  rcases h1 with h1 | h1
  · have key : ∀ r : ℤ, r * r ≠ 2 ∧ r * r ≠ 3 := by
      intro r
      rcases le_or_gt r (-2) with h2 | h2
      · constructor <;> intro h <;> nlinarith
      rcases le_or_gt 2 r with h3 | h3
      · constructor <;> intro h <;> nlinarith
      interval_cases r <;> norm_num
    have h' : x.re * x.re - -5 * x.im * x.im = x.re * x.re := by linear_combination 5 * h1
    rw [h']
    exact key x.re
  · constructor <;> intro h <;> nlinarith [mul_self_nonneg x.re]

/-- A unit of `ℤ[√-5]` is an element of norm `1`. -/
theorem isUnit_iff_norm_one (x : ℤ√(-5)) : IsUnit x ↔ x.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) x).symm

/-- An element of `ℤ[√-5]` with norm `4`, `9` or `6` is irreducible. -/
theorem irreducible_of_norm (x : ℤ√(-5)) (h : x.norm = 4 ∨ x.norm = 9 ∨ x.norm = 6) :
    Irreducible x := by
  rw [irreducible_iff, isUnit_iff_norm_one]
  refine ⟨by omega, fun a b hab => ?_⟩
  rw [isUnit_iff_norm_one, isUnit_iff_norm_one]
  have hn := Zsqrtd.norm_mul a b
  rw [← hab] at hn
  have ha := Zsqrtd.norm_nonneg (by norm_num) a
  have hb := Zsqrtd.norm_nonneg (by norm_num) b
  obtain ⟨ha2, ha3⟩ := norm_ne_two_three a
  obtain ⟨hb2, hb3⟩ := norm_ne_two_three b
  have hle : a.norm ≤ 9 := by
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0, mul_zero] at hn; omega
    · have hb1 : 1 ≤ b.norm := by omega
      have := mul_le_mul_of_nonneg_left hb1 ha
      rcases h with h | h | h <;> linarith
  have hpos : 1 ≤ a.norm := by
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0, zero_mul] at hn; omega
    · omega
  interval_cases hx : a.norm <;> omega

/-- In `ℤ[√-5]`, `2`, `3`, `1 + √-5` and `1 - √-5` are irreducible and not prime;
`6 = 2 · 3 = (1 + √-5)(1 - √-5)`, and no factor on the left is an associate of a factor on the
right. -/
@[book "prop:ufd-sqrt-minus-five"]
theorem sqrt_minus_five :
    let two : ℤ√(-5) := ⟨2, 0⟩
    let three : ℤ√(-5) := ⟨3, 0⟩
    let u : ℤ√(-5) := ⟨1, 1⟩
    let v : ℤ√(-5) := ⟨1, -1⟩
    (Irreducible two ∧ Irreducible three ∧ Irreducible u ∧ Irreducible v) ∧
      (¬Prime two ∧ ¬Prime three ∧ ¬Prime u ∧ ¬Prime v) ∧
      (two * three = ⟨6, 0⟩ ∧ u * v = ⟨6, 0⟩) ∧
      (¬Associated two u ∧ ¬Associated two v ∧ ¬Associated three u ∧ ¬Associated three v) := by
  intro two three u v
  have n2 : two.norm = 4 := by simp [two, Zsqrtd.norm_def]
  have n3 : three.norm = 9 := by simp [three, Zsqrtd.norm_def]
  have nu : u.norm = 6 := by simp [u, Zsqrtd.norm_def]
  have nv : v.norm = 6 := by simp [v, Zsqrtd.norm_def]
  have e1 : two * three = ⟨6, 0⟩ := by ext <;> simp [two, three]
  have e2 : u * v = ⟨6, 0⟩ := by ext <;> simp [u, v]
  have ndvd : ∀ x y : ℤ√(-5), x ∣ y → x.norm ∣ y.norm := fun x y ⟨c, hc⟩ =>
    ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have nassoc : ∀ x y : ℤ√(-5), Associated x y → x.norm = y.norm := by
    rintro x y ⟨w, rfl⟩
    rw [Zsqrtd.norm_mul, (isUnit_iff_norm_one _).mp w.isUnit, mul_one]
  have np : ∀ p x y : ℤ√(-5), x * y = ⟨6, 0⟩ → ¬p.norm ∣ x.norm → ¬p.norm ∣ y.norm →
      p ∣ ⟨6, 0⟩ → ¬Prime p := by
    intro p x y hxy hx hy h6 hp
    rcases hp.dvd_or_dvd (hxy ▸ h6) with h | h
    · exact hx (ndvd _ _ h)
    · exact hy (ndvd _ _ h)
  have d3 : two ∣ ⟨6, 0⟩ := ⟨three, e1.symm⟩
  have d2 : three ∣ ⟨6, 0⟩ := ⟨two, by rw [← e1, mul_comm]⟩
  have dv : u ∣ ⟨6, 0⟩ := ⟨v, e2.symm⟩
  have du : v ∣ ⟨6, 0⟩ := ⟨u, by rw [← e2, mul_comm]⟩
  refine ⟨⟨irreducible_of_norm _ (by omega), irreducible_of_norm _ (by omega),
    irreducible_of_norm _ (by omega), irreducible_of_norm _ (by omega)⟩,
    ⟨np two u v e2 (by rw [n2, nu]; norm_num) (by rw [n2, nv]; norm_num) d3,
      np three u v e2 (by rw [n3, nu]; norm_num) (by rw [n3, nv]; norm_num) d2,
      np u two three e1 (by rw [nu, n2]; norm_num) (by rw [nu, n3]; norm_num) dv,
      np v two three e1 (by rw [nv, n2]; norm_num) (by rw [nv, n3]; norm_num) du⟩,
    ⟨e1, e2⟩, ?_⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := nassoc _ _ h <;> simp_all

end SqrtMinusFive

section Euclidean

variable {R : Type*} [CommRing R]

/-- A Euclidean function `δ`: for `b ≠ 0` there are `q` and `r` with `a = qb + r` and `r = 0`
or `δ(r) < δ(b)`. A Euclidean domain is a domain with such a function. -/
@[book "def:ufd-euclidean"]
def IsEuclideanFn (δ : R → ℕ) : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ δ r < δ b)

/-- Division in `ℤ[i]`: for `b ≠ 0` there are `q` and `r` with `a = qb + r` and
`N(r) ≤ N(b)/2`. So the norm is a Euclidean function on `ℤ[i]`. -/
@[book "prop:ufd-gaussian-euclidean"]
theorem gaussian_division (x y : GaussianInt) (hy : y ≠ 0) :
    ∃ q r : GaussianInt, x = q * y + r ∧ 2 * r.norm ≤ y.norm := by
  have hy' : (y : ℂ) ≠ 0 := by
    rwa [Ne, ← GaussianInt.toComplex_zero, GaussianInt.toComplex_inj]
  refine ⟨x / y, x % y, by rw [GaussianInt.mod_def]; ring, ?_⟩
  have hhalf : Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ)) ≤ 1 / 2 := by
    calc Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ))
        _ = Complex.normSq ((x / y : ℂ).re - ((x / y : GaussianInt) : ℂ).re +
            ((x / y : ℂ).im - ((x / y : GaussianInt) : ℂ).im) * Complex.I : ℂ) :=
          congr_arg _ <| by apply Complex.ext <;> simp
        _ ≤ Complex.normSq (1 / 2 + 1 / 2 * Complex.I) := by
          have : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_nonneg (by simp)
          exact GaussianInt.normSq_le_normSq_of_re_le_of_im_le
            (by
              rw [GaussianInt.toComplex_re_div]
              simp [Complex.normSq, this]
              simpa using abs_sub_round (x / y : ℂ).re)
            (by
              rw [GaussianInt.toComplex_im_div]
              simp [Complex.normSq, this]
              simpa using abs_sub_round (x / y : ℂ).im)
        _ = 1 / 2 := by simp [Complex.normSq]; norm_num
  have key : ((x % y).norm : ℝ) =
      Complex.normSq (y : ℂ) * Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ)) := by
    rw [GaussianInt.intCast_real_norm, GaussianInt.mod_def, GaussianInt.toComplex_sub,
      GaussianInt.toComplex_mul, ← Complex.normSq_mul, mul_sub, mul_div_cancel₀ _ hy']
  have hyn : (y.norm : ℝ) = Complex.normSq (y : ℂ) := GaussianInt.intCast_real_norm y
  have h2 : (2 * (x % y).norm : ℝ) ≤ y.norm := by
    rw [key, hyn]
    nlinarith [Complex.normSq_nonneg (y : ℂ)]
  exact_mod_cast h2

/-- The norm `|N(z)|` is a Euclidean function on `ℤ[i]`. -/
@[book "prop:ufd-gaussian-euclidean"]
theorem gaussian_isEuclideanFn : IsEuclideanFn (fun z : GaussianInt => z.norm.natAbs) := by
  intro a b hb
  obtain ⟨q, r, h, hr⟩ := gaussian_division a b hb
  refine ⟨q, r, h, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    have h1 := GaussianInt.norm_pos.mpr hr0
    have h2 := GaussianInt.norm_pos.mpr hb
    simp only
    omega

/-- In a Euclidean domain, the gcd that the Euclidean algorithm gives is a gcd of `a` and `b`,
and `sa + tb = d` for some `s` and `t`. -/
@[book "prop:ufd-euclid-gcd"]
theorem euclid_gcd {E : Type*} [EuclideanDomain E] [DecidableEq E] (a b : E) :
    IsGcd (EuclideanDomain.gcd a b) a b ∧ ∃ s t : E, s * a + t * b = EuclideanDomain.gcd a b :=
  ⟨⟨EuclideanDomain.gcd_dvd_left a b, EuclideanDomain.gcd_dvd_right a b,
      fun _ hca hcb => EuclideanDomain.dvd_gcd hca hcb⟩,
    EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]; ring⟩

/-- A principal ideal domain: a domain in which every ideal is `(d)` for some `d`. -/
@[book "def:ufd-pid"]
def IsPID (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ ∀ I : Ideal R, ∃ d : R, I = Ideal.span {d}

/-- A PID of the book is a domain with `IsPrincipalIdealRing` of Mathlib. -/
theorem isPID_iff : IsPID R ↔ IsDomain R ∧ IsPrincipalIdealRing R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨fun I => ?_⟩⟩
    obtain ⟨d, hd⟩ := h2 I
    exact ⟨⟨d, hd⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun I => ?_⟩
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    exact ⟨d, hd⟩

/-- Every Euclidean domain is a principal ideal domain. -/
@[book "thm:ufd-euclidean-pid"]
theorem euclidean_isPID [IsDomain R] (δ : R → ℕ) (hδ : IsEuclideanFn δ) : IsPID R := by
  refine ⟨inferInstance, fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, by rw [hI]; exact (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ δ x = n := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨δ x, x, hx, hx0, rfl⟩
  classical
  obtain ⟨d, hd, hd0, hdn⟩ := Nat.find_spec hex
  refine ⟨d, le_antisymm (fun a ha => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hd)⟩
  obtain ⟨q, r, hqr, hr⟩ := hδ a d hd0
  rw [Ideal.mem_span_singleton]
  by_cases hr0 : r = 0
  · exact ⟨q, by rw [hqr, hr0, add_zero, mul_comm]⟩
  exfalso
  have hrI : r ∈ I := by
    have : r = a - q * d := by rw [hqr]; ring
    rw [this]
    exact I.sub_mem ha (I.mul_mem_left q hd)
  have := Nat.find_min' hex ⟨r, hrI, hr0, rfl⟩
  have hlt := hr.resolve_left hr0
  omega

/-- In a PID, a generator `d` of `(a, b)` is a gcd of `a` and `b`, and `d = sa + tb`. -/
@[book "prop:ufd-pid-bezout"]
theorem pid_bezout [IsPrincipalIdealRing R] (a b : R) :
    (∃ d : R, Ideal.span {a, b} = Ideal.span {d}) ∧
      ∀ d : R, Ideal.span {a, b} = Ideal.span {d} → IsGcd d a b ∧ ∃ s t : R, d = s * a + t * b := by
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a, b})).principal
    exact ⟨d, hd⟩
  · have hdm : d ∈ Ideal.span {a, b} := hd ▸ Ideal.mem_span_singleton_self d
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hdm
    have ha : a ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    have hb : b ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    refine ⟨⟨Ideal.mem_span_singleton.mp ha, Ideal.mem_span_singleton.mp hb,
      fun c hca hcb => ?_⟩, s, t, hst.symm⟩
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hca s) (dvd_mul_of_dvd_right hcb t)

/-- In a PID, `(p)` is maximal for an irreducible `p`; so `(p)` is prime, `p` is a prime
element, and `R/(p)` is a field. -/
@[book "prop:ufd-pid-irreducible-maximal"]
theorem pid_irreducible_maximal [IsDomain R] [IsPrincipalIdealRing R] {p : R}
    (hp : Irreducible p) :
    (Ideal.span {p}).IsMaximal ∧ (Ideal.span {p}).IsPrime ∧ Prime p ∧
      IsField (R ⧸ Ideal.span {p}) := by
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hp
  exact ⟨hmax, hmax.isPrime, (Ideal.span_singleton_prime hp.ne_zero).mp hmax.isPrime,
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax⟩

end Euclidean

/-- For a field `F`, `F[x]` is a PID; its nonzero prime ideals are the `(f)` with `f`
irreducible, they are maximal, and each has exactly one monic generator. -/
@[book "cor:ufd-polynomial-field"]
theorem polynomial_field_ideals (F : Type*) [Field F] :
    IsPID F[X] ∧
      (∀ f : F[X], Irreducible f → (Ideal.span {f}).IsPrime ∧ Ideal.span {f} ≠ ⊥) ∧
      ∀ P : Ideal F[X], P ≠ ⊥ → P.IsPrime →
        (∃ f : F[X], Irreducible f ∧ P = Ideal.span {f}) ∧ P.IsMaximal ∧
          ∃! f : F[X], f.Monic ∧ P = Ideal.span {f} := by
  refine ⟨isPID_iff.mpr ⟨inferInstance, inferInstance⟩, fun f hf =>
    ⟨(Ideal.span_singleton_prime hf.ne_zero).2 hf.prime,
      by rw [Ne, Ideal.span_singleton_eq_bot]; exact hf.ne_zero⟩, fun P hP hprime => ?_⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal P).principal
  rw [Ideal.submodule_span_eq] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hP (by rw [hg, Ideal.span_singleton_eq_bot])
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (hg ▸ hprime)
  refine ⟨⟨g, hgp.irreducible, hg⟩, IsPrime.to_maximal_ideal hP, ?_⟩
  refine ⟨g * C g.leadingCoeff⁻¹, ⟨monic_mul_leadingCoeff_inv hg0, ?_⟩, ?_⟩
  · rw [hg, Ideal.span_singleton_mul_right_unit]
    exact isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)))
  · rintro f ⟨hf, hfP⟩
    apply eq_of_monic_of_associated hf (monic_mul_leadingCoeff_inv hg0)
    rw [← Ideal.span_singleton_eq_span_singleton, ← hfP, hg, Ideal.span_singleton_mul_right_unit]
    exact isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)))

section UFD

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A UFD: each nonzero nonunit is a product of irreducible elements, and two such products
agree up to order and associates. -/
@[book "def:ufd-ufd"]
def IsUFD (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  (∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : Multiset R, (∀ p ∈ f, Irreducible p) ∧ f.prod = a) ∧
    ∀ f g : Multiset R, (∀ p ∈ f, Irreducible p) → (∀ p ∈ g, Irreducible p) →
      f.prod = g.prod → Multiset.Rel Associated f g

/-- A `UniqueFactorizationMonoid` of Mathlib is a UFD of the book. -/
theorem isUFD_of_ufm [UniqueFactorizationMonoid R] : IsUFD R := by
  refine ⟨fun a ha hu => ?_, fun f g hf hg h =>
    UniqueFactorizationMonoid.factors_unique hf hg (h ▸ Associated.refl _)⟩
  obtain ⟨f, hf, ⟨u, hfu⟩⟩ := WfDvdMonoid.exists_factors a ha
  induction f using Multiset.induction_on with
  | empty =>
    exfalso
    apply hu
    rw [← hfu, Multiset.prod_zero, one_mul]
    exact u.isUnit
  | cons p f _ =>
    refine ⟨(p * u) ::ₘ f, fun q hq => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact (irreducible_mul_units u).mpr (hf p (Multiset.mem_cons_self p f))
      · exact hf q (Multiset.mem_cons_of_mem hq)
    · rw [Multiset.prod_cons, ← hfu, Multiset.prod_cons]
      ring

/-- In a UFD every irreducible element is prime. -/
@[book "prop:ufd-ufd-irreducible-prime"]
theorem ufd_irreducible_prime [UniqueFactorizationMonoid R] {p : R} (hp : Irreducible p) :
    Prime p :=
  irreducible_iff_prime.mp hp

/-- A domain in which every nonzero nonunit is a product of irreducibles, and every irreducible
is prime, is a UFD. -/
@[book "prop:ufd-prime-criterion"]
theorem ufd_of_irreducible_prime
    (hfac : ∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : Multiset R, (∀ p ∈ f, Irreducible p) ∧ f.prod = a)
    (hprime : ∀ p : R, Irreducible p → Prime p) : UniqueFactorizationMonoid R := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro a ha
  by_cases hu : IsUnit a
  · exact ⟨0, by simp, by rw [Multiset.prod_zero]; exact associated_one_iff_isUnit.mpr hu |>.symm⟩
  · obtain ⟨f, hf, hfa⟩ := hfac a ha hu
    exact ⟨f, fun p hp => hprime p (hf p hp), hfa ▸ Associated.refl _⟩

omit [IsDomain R] in
/-- In a PID an ascending chain of ideals is stationary. -/
@[book "lem:ufd-ascending-principal"]
theorem pid_ascending_chain [IsPrincipalIdealRing R] (I : ℕ →o Ideal R) :
    ∃ n, ∀ m, n ≤ m → I n = I m :=
  monotone_stabilizes_iff_noetherian.mpr inferInstance I

/-- Every PID is a UFD. -/
@[book "thm:ufd-pid-ufd"]
theorem pid_ufd [IsPrincipalIdealRing R] : UniqueFactorizationMonoid R ∧ IsUFD R :=
  ⟨inferInstance, isUFD_of_ufm⟩

end UFD

section Gaussian

open GaussianInt

/-- For a prime `p`, `ℤ[i]/(p) ≅ 𝔽_p[x]/(x² + 1)`, with the class of `i` sent to the class of
`x`. -/
@[book "prop:ufd-gaussian-mod-p"]
theorem gaussian_mod_p (p : ℕ) [Fact p.Prime] :
    ∃ e : GaussianInt ⧸ Ideal.span {(p : GaussianInt)} ≃+*
        AdjoinRoot (X ^ 2 + 1 : (ZMod p)[X]),
      e (Ideal.Quotient.mk _ ⟨0, 1⟩) = AdjoinRoot.root _ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set f : (ZMod p)[X] := X ^ 2 + 1 with hf
  clear_value f
  have hmon : f.Monic := by
    rw [hf, ← C_1]
    exact monic_X_pow_add_C 1 two_ne_zero
  have hdeg : f.natDegree = 2 := by
    rw [hf, ← C_1]
    exact natDegree_X_pow_add_C
  have hr : AdjoinRoot.root f * AdjoinRoot.root f = ((-1 : ℤ) : AdjoinRoot f) := by
    have h : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (X ^ 2 + 1) = 0 := by
      rw [← hf]
      exact AdjoinRoot.eval₂_root f
    simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
    push_cast
    linear_combination h
  let φ : GaussianInt →+* AdjoinRoot f := Zsqrtd.lift ⟨AdjoinRoot.root f, hr⟩
  have hφ : ∀ z : GaussianInt,
      φ z = AdjoinRoot.mk f (C (z.re : ZMod p) + C (z.im : ZMod p) * X) := by
    intro z
    simp [φ, Zsqrtd.lift, AdjoinRoot.mk_X]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    have hlt : (g %ₘ f).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt g hmon (by
        intro h1; rw [h1, natDegree_one] at hdeg; omega)
      omega
    have hg := eq_X_add_C_of_natDegree_le_one hlt
    have hdiv := modByMonic_add_div g f
    refine ⟨⟨((g %ₘ f).coeff 0).val, ((g %ₘ f).coeff 1).val⟩, ?_⟩
    rw [hφ, AdjoinRoot.mk_eq_mk]
    refine ⟨-(g /ₘ f), ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination hdiv - hg
  have hker : RingHom.ker φ = Ideal.span {(p : GaussianInt)} := by
    ext z
    rw [RingHom.mem_ker, hφ, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton,
      ← Int.cast_natCast, Zsqrtd.intCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      have hle : (C (z.re : ZMod p) + C (z.im : ZMod p) * X).natDegree < f.natDegree := by
        have : (C (z.re : ZMod p) + C (z.im : ZMod p) * X).natDegree ≤ 1 := by
          compute_degree
        omega
      have h0 := eq_zero_of_dvd_of_natDegree_lt h hle
      have hc0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
      have hc1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h0
      simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, coeff_X_one,
        coeff_C_of_ne_zero one_ne_zero, mul_zero, mul_one, add_zero, zero_add,
        coeff_zero] at hc0 hc1
      exact ⟨hc0, hc1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj), ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, hφ]
  simp

/-- For an odd prime `p`, `-1` is a square mod `p` exactly when `p ≡ 1 (mod 4)`. -/
@[book "lem:ufd-minus-one-square"]
theorem neg_one_square_iff (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have h2 : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hodd
  omega

/-- A Gaussian integer whose norm is a prime number is a Gaussian prime. -/
theorem gaussian_prime_of_norm_prime (x : GaussianInt) (h : (x.norm.natAbs).Prime) : Prime x := by
  have hirr : Irreducible x := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [← Zsqrtd.norm_eq_one_iff] at hu
      exact h.one_lt.ne' hu
    · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h)
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
  exact irreducible_iff_prime.mp hirr

/-- The Gaussian primes over a prime `p`: `2 = -i(1 + i)²` with `1 + i` a Gaussian prime; `p`
is a Gaussian prime when `p ≡ 3 (mod 4)`; and when `p ≡ 1 (mod 4)`, `p = π π̄` for a Gaussian
prime `π` of norm `p` that is not an associate of `π̄`. Every Gaussian prime is an associate of
exactly one of the primes in this list.

Partial: The three items over `p` are proved. The closing sentence, that every Gaussian prime is
an associate of exactly one prime of the list, is left out. -/
@[book "thm:ufd-gaussian-primes"]
theorem gaussian_primes (p : ℕ) [hp : Fact p.Prime] :
    ((2 : GaussianInt) = -⟨0, 1⟩ * ⟨1, 1⟩ ^ 2 ∧ Prime (⟨1, 1⟩ : GaussianInt)) ∧
      (p % 4 = 3 → Prime (p : GaussianInt)) ∧
      (p % 4 = 1 → ∃ π : GaussianInt, Prime π ∧ (p : GaussianInt) = π * star π ∧
        π.norm = p ∧ ¬Associated π (star π)) := by
  refine ⟨⟨by ext <;> simp [sq], gaussian_prime_of_norm_prime _ (by
    simpa [Zsqrtd.norm_def] using Nat.prime_two)⟩,
    fun h3 => prime_of_nat_prime_of_mod_four_eq_three p h3,
    fun h1 => ?_⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hn : (⟨a, b⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    push_cast [← hab]
    ring
  refine ⟨⟨a, b⟩, gaussian_prime_of_norm_prime _ (by rw [hn]; simpa using hp.out), ?_, hn, ?_⟩
  · rw [← Zsqrtd.norm_eq_mul_conj, hn]
    rfl
  · rintro ⟨u, hu⟩
    have hdvd : (⟨a, b⟩ : GaussianInt) ∣ ⟨2 * a, 0⟩ :=
      ⟨1 + u, by rw [mul_add, mul_one, hu]; ext <;> simp; ring⟩
    obtain ⟨c, hc⟩ := hdvd
    have hnorm := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, hn] at hnorm
    have h4 : (p : ℤ) ∣ 4 * ((a : ℤ) * a) := ⟨c.norm, by rw [← hnorm, Zsqrtd.norm_def]; ring⟩
    have h4' : p ∣ 4 * (a * a) := by exact_mod_cast h4
    have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      omega
    rcases (Nat.Prime.dvd_mul hp.out).mp h4' with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h <;>
      · rcases Nat.eq_zero_or_pos a with ha | ha
        · subst ha
          have hb : b * b = p := by rw [← hab]; ring
          have := hp.out
          rw [← hb] at this
          rcases Nat.prime_mul_iff.mp this with ⟨-, hb1⟩ | ⟨-, hb1⟩ <;> subst hb1 <;> omega
        · have := Nat.le_of_dvd ha h
          nlinarith

/-- An odd prime `p` is a sum of two squares `a² + b²` exactly when `p ≡ 1 (mod 4)`. Then the
pair `a², b²` is unique.

Partial: The equivalence is proved. The uniqueness of the pair `a², b²` is left out. -/
@[book "thm:ufd-two-squares"]
theorem two_squares (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  have h2 : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hodd
  have hsq : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h := Nat.mod_lt x (show 4 > 0 by norm_num)
    rw [Nat.pow_mod]
    interval_cases x % 4 <;> simp
  constructor
  · rintro ⟨a, b, hab⟩
    have := hsq a
    have := hsq b
    omega
  · intro h1
    exact Nat.Prime.sq_add_sq (by omega)

end Gaussian

end Math3.A4
