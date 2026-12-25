/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 5: Polynomial Rings

The statements of Chapter 5 of A4 Rings. The ring `R[x]` is `Polynomial R`, written `R[X]`,
and `R[x₁, …, xₙ]` is `MvPolynomial (Fin n) R`. The content of a polynomial over a GCD domain
is `Polynomial.content`, and a primitive polynomial is `Polynomial.IsPrimitive`. The field of
fractions of `R` is any field `K` with `IsFractionRing R K`.
-/

namespace Math3.A4

open Polynomial

section Basic

variable {R : Type*} [CommRing R]

/-- The polynomial ring `R[x]`: finitely supported sequences of coefficients, with the
convolution product. -/
@[book "def:pring-polynomial-ring"]
abbrev PolyRing (R : Type*) [CommRing R] : Type _ :=
  R[X]

/-- The coefficient of `x^k` in `fg` is `∑_{i+j=k} a_i b_j`. -/
theorem coeff_mul_eq (f g : PolyRing R) (k : ℕ) :
    (f * g).coeff k = ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * g.coeff x.2 :=
  Polynomial.coeff_mul f g k

/-- The degree of a sum and of a product. -/
@[book "prop:pring-degree"]
theorem degree_rules (f g : R[X]) :
    (f + g).natDegree ≤ max f.natDegree g.natDegree ∧
      (f * g).natDegree ≤ f.natDegree + g.natDegree ∧
      (f * g).coeff (f.natDegree + g.natDegree) = f.leadingCoeff * g.leadingCoeff ∧
      (f.leadingCoeff * g.leadingCoeff ≠ 0 →
        (f * g).natDegree = f.natDegree + g.natDegree) :=
  ⟨natDegree_add_le f g, natDegree_mul_le, coeff_mul_degree_add_degree f g,
    natDegree_mul'⟩

/-- Over a domain, `deg(fg) = deg f + deg g` for nonzero `f` and `g`, and `R[x]` is a
domain. -/
@[book "prop:pring-degree"]
theorem degree_mul_domain [IsDomain R] {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).natDegree = f.natDegree + g.natDegree ∧ IsDomain R[X] :=
  ⟨natDegree_mul hf hg, inferInstance⟩

/-- Over a domain, the units of `R[x]` are the constants `a` with `a` a unit of `R`. -/
@[book "prop:pring-units"]
theorem poly_units [IsDomain R] (f : R[X]) : IsUnit f ↔ ∃ a : R, IsUnit a ∧ f = C a := by
  rw [Polynomial.isUnit_iff]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- The universal property of `R[x]`: for `φ : R → S` and `s ∈ S` there is exactly one ring
homomorphism `Φ : R[x] → S` with `Φ(a) = φ(a)` and `Φ(x) = s`, and it is
`Φ(∑ aᵢ xⁱ) = ∑ φ(aᵢ) sⁱ`. -/
@[book "prop:pring-universal"]
theorem poly_universal {S : Type*} [CommRing S] (φ : R →+* S) (s : S) :
    (∃! Φ : R[X] →+* S, (∀ a, Φ (C a) = φ a) ∧ Φ X = s) ∧
      ∀ f : R[X], eval₂RingHom φ s f =
        ∑ i ∈ Finset.range (f.natDegree + 1), φ (f.coeff i) * s ^ i := by
  refine ⟨⟨eval₂RingHom φ s, ⟨fun a => eval₂_C φ s, eval₂_X φ s⟩, ?_⟩, fun f => ?_⟩
  · rintro Ψ ⟨h1, h2⟩
    apply Polynomial.ringHom_ext
    · intro a
      rw [h1, coe_eval₂RingHom, eval₂_C]
    · rw [h2, coe_eval₂RingHom, eval₂_X]
  · rw [coe_eval₂RingHom, eval₂_eq_sum_range]

/-- Division by a monic `g`: for each `f` there are unique `q` and `r` with `f = qg + r` and
`r = 0` or `deg r < deg g`. Here `r = 0` is the case `deg r = ⊥`. The same holds when the
leading coefficient of `g` is a unit of `R`.

Partial: The case of a monic `g` is proved. The case where the leading coefficient of `g` is a
unit, which follows by dividing by the monic `g u⁻¹`, is not stated. -/
@[book "thm:pring-division"]
theorem poly_division [Nontrivial R] (f g : R[X]) (hg : g.Monic) :
    ∃! qr : R[X] × R[X], f = qr.1 * g + qr.2 ∧ qr.2.degree < g.degree := by
  refine ⟨(f /ₘ g, f %ₘ g), ⟨?_, degree_modByMonic_lt f hg⟩, ?_⟩
  · conv_lhs => rw [← modByMonic_add_div f g]
    ring
  · rintro ⟨q, r⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨hq, hr⟩ := div_modByMonic_unique (f := f) q r hg ⟨by rw [h1]; ring, h2⟩
    rw [hq, hr]

/-- The factor theorem: `f = (x - c)q + f(c)`; `x - c ∣ f` exactly when `f(c) = 0`; the kernel
of evaluation at `c` is `(x - c)`, and `R[x]/(x - c) ≅ R`. -/
@[book "prop:pring-factor-theorem"]
theorem factor_theorem (f : R[X]) (c : R) :
    (∃ q : R[X], f = (X - C c) * q + C (f.eval c)) ∧ (X - C c ∣ f ↔ f.IsRoot c) ∧
      RingHom.ker (evalRingHom c) = Ideal.span {X - C c} ∧
      Nonempty ((R[X] ⧸ Ideal.span {X - C c}) ≃+* R) := by
  refine ⟨⟨f /ₘ (X - C c), ?_⟩, dvd_iff_isRoot, ker_evalRingHom c,
    ⟨(quotientSpanXSubCAlgEquiv c).toRingEquiv⟩⟩
  conv_lhs => rw [← modByMonic_add_div f (X - C c)]
  rw [modByMonic_X_sub_C_eq_C_eval]
  ring

/-- Over a domain, if `c₁, …, c_k` are distinct roots of `f ≠ 0`, then
`(x - c₁) ⋯ (x - c_k)` divides `f`, and `k ≤ deg f`. -/
@[book "thm:pring-roots"]
theorem roots_dvd [IsDomain R] {f : R[X]} (hf : f ≠ 0) (s : Finset R)
    (hs : ∀ c ∈ s, f.IsRoot c) :
    (∏ c ∈ s, (X - C c)) ∣ f ∧ s.card ≤ f.natDegree := by
  have hsub : s.val ≤ f.roots :=
    (Multiset.le_iff_subset s.nodup).mpr fun c hc => (mem_roots hf).mpr (hs c hc)
  refine ⟨?_, card_le_degree_of_subset_roots (Multiset.subset_of_le hsub)⟩
  calc (∏ c ∈ s, (X - C c)) = (s.val.map fun c => X - C c).prod := rfl
    _ ∣ (f.roots.map fun a => X - C a).prod :=
      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)
    _ ∣ f := prod_multiset_X_sub_C_dvd f

end Basic

section Several

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, `R[x₁, …, xₙ]` is a domain, and its units are the constants `a` with `a` a
unit of `R`. -/
@[book "prop:pring-several-domain"]
theorem several_domain (n : ℕ) :
    IsDomain (MvPolynomial (Fin n) R) ∧
      ∀ p : MvPolynomial (Fin n) R, IsUnit p ↔ ∃ a : R, IsUnit a ∧ p = MvPolynomial.C a := by
  refine ⟨inferInstance, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨q, hq⟩ := hp.exists_right_inv
    have hp0 : p ≠ 0 := by rintro rfl; simp at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hdeg := totalDegree_mul_of_isDomain hp0 hq0
    rw [hq, totalDegree_one] at hdeg
    have hpC := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
    have hqC := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
    refine ⟨p.coeff 0, isUnit_iff_exists_inv.mpr ⟨q.coeff 0, ?_⟩, hpC⟩
    apply MvPolynomial.C_injective (Fin n) R
    rw [MvPolynomial.C_mul, ← hpC, ← hqC, hq, MvPolynomial.C_1]
  · rintro ⟨a, ha, rfl⟩
    exact ha.map MvPolynomial.C

end Several

section TwoVariables

open MvPolynomial

variable {F : Type*} [Field F]

/-- The ideal `(x, y)` of `F[x, y]`. -/
noncomputable abbrev idealXY (F : Type*) [Field F] : Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span {X 0, X 1}

theorem mem_idealXY (p : MvPolynomial (Fin 2) F) :
    p ∈ idealXY F ↔ constantCoeff p = 0 := by
  have hset : ({X 0, X 1} : Set (MvPolynomial (Fin 2) F)) = X '' Set.univ := by
    ext q
    simp [Fin.exists_fin_two, eq_comm]
  rw [idealXY, hset, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  · intro h
    by_contra h0
    obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.mpr h0)
    exact hi rfl
  · intro h m hm
    by_contra hne
    push Not at hne
    have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
    subst hm0
    exact (mem_support_iff.mp hm) h

/-- If `d ∣ x_i` and `d` has constant term `0`, then `x_i = d a` for a nonzero constant `a`. -/
theorem dvd_X_eq (d : MvPolynomial (Fin 2) F) (hd : constantCoeff d = 0) (i : Fin 2)
    (h : d ∣ X i) : ∃ a : F, a ≠ 0 ∧ X i = d * MvPolynomial.C a := by
  obtain ⟨e, he⟩ := h
  have hX : (X i : MvPolynomial (Fin 2) F) ≠ 0 := X_ne_zero i
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact hX he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hX he
  have hdeg := totalDegree_mul_of_isDomain hd0 he0
  rw [← he, totalDegree_X] at hdeg
  have hdpos : d.totalDegree ≠ 0 := by
    intro h0
    apply hd0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← constantCoeff_eq, hd, MvPolynomial.C_0]
  have heC := totalDegree_eq_zero_iff_eq_C.mp (by omega : e.totalDegree = 0)
  refine ⟨e.coeff 0, fun h0 => he0 (by rw [heC, h0, MvPolynomial.C_0]), by rw [he, ← heC]⟩

/-- The ideal `(x, y)` of `F[x, y]` is the set of the polynomials with constant term `0`; it is
maximal and not principal. -/
@[book "prop:pring-not-principal"]
theorem idealXY_spec :
    (∀ p : MvPolynomial (Fin 2) F, p ∈ idealXY F ↔ constantCoeff p = 0) ∧
      (idealXY F).IsMaximal ∧ ¬(idealXY F).IsPrincipal := by
  refine ⟨mem_idealXY, ?_, ?_⟩
  · have hker : idealXY F = RingHom.ker (constantCoeff : MvPolynomial (Fin 2) F →+* F) := by
      ext p
      rw [mem_idealXY, RingHom.mem_ker]
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective _
      fun a => ⟨MvPolynomial.C a, constantCoeff_C (Fin 2) a⟩
  · rintro ⟨d, hd⟩
    have hspan : idealXY F = Ideal.span {d} := hd
    have hdm : d ∈ idealXY F := hspan ▸ Ideal.mem_span_singleton_self d
    have hd0 : constantCoeff d = 0 := (mem_idealXY d).mp hdm
    have hdvd : ∀ i : Fin 2, d ∣ X i := fun i => by
      rw [← Ideal.mem_span_singleton, ← hspan]
      exact Ideal.subset_span (by fin_cases i <;> simp)
    obtain ⟨a, ha, h0⟩ := dvd_X_eq d hd0 0 (hdvd 0)
    obtain ⟨b, hb, h1⟩ := dvd_X_eq d hd0 1 (hdvd 1)
    have hkey : (X 0 : MvPolynomial (Fin 2) F) * MvPolynomial.C b = X 1 * MvPolynomial.C a := by
      rw [h0, h1]
      ring
    have hev := congrArg (MvPolynomial.eval ![(1 : F), 0]) hkey
    exact hb (by simpa using hev)

end TwoVariables

section Content

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]

/-- The content of `f`: a gcd of its coefficients. -/
@[book "def:pring-content"]
def cont (f : R[X]) : R :=
  f.content

omit [IsDomain R] in
/-- The content divides each coefficient, and each common divisor of the coefficients divides
the content. -/
theorem cont_isGcd (f : R[X]) :
    (∀ n, cont f ∣ f.coeff n) ∧ ∀ r : R, (∀ n, r ∣ f.coeff n) → r ∣ cont f := by
  refine ⟨fun n => content_dvd_coeff n, fun r hr => ?_⟩
  rw [cont, dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
  exact hr

/-- A nonzero `f` is primitive when its content is a unit. -/
@[book "def:pring-primitive"]
def IsPrimitivePoly (f : R[X]) : Prop :=
  f ≠ 0 ∧ IsUnit (cont f)

/-- A primitive polynomial of the book is `IsPrimitive` of Mathlib. -/
theorem isPrimitivePoly_iff (f : R[X]) : IsPrimitivePoly f ↔ f.IsPrimitive := by
  rw [isPrimitive_iff_content_eq_one, IsPrimitivePoly, cont, ← normalize_eq_one,
    normalize_content]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun h0 => ?_, h⟩
    rw [h0, content_zero] at h
    exact zero_ne_one h

/-- Each nonzero `f` is `cont(f) f₁` with `f₁` primitive, and this is unique up to a unit. -/
@[book "prop:pring-content-primitive"]
theorem content_primitive (f : R[X]) (hf : f ≠ 0) :
    (f = C f.content * f.primPart ∧ f.primPart.IsPrimitive) ∧
      ∀ (d : R) (g : R[X]), g.IsPrimitive → f = C d * g →
        ∃ u : Rˣ, d = f.content * u ∧ g = C (↑u⁻¹ : R) * f.primPart := by
  refine ⟨⟨eq_C_content_mul_primPart f, isPrimitive_primPart f⟩, fun d g hg hfd => ?_⟩
  have hassoc : Associated f.content d := by
    have h1 := associated_content_mul (C d) g
    rw [← hfd, content_C, hg.content_eq_one, mul_one] at h1
    exact h1.trans (normalize_associated d)
  obtain ⟨u, hu⟩ := hassoc
  refine ⟨u, hu.symm, ?_⟩
  have hc : f.content ≠ 0 := by rwa [Ne, content_eq_zero_iff]
  have key : f.primPart = C (u : R) * g := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hc)
    rw [← eq_C_content_mul_primPart, ← mul_assoc, ← C_mul, hu]
    exact hfd
  rw [key, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Each nonzero `h` in `K[x]` is `c f₁` with `c ∈ K` nonzero and `f₁` primitive in `R[x]`. -/
@[book "prop:pring-content-fraction"]
theorem content_fraction_exists (h : K[X]) (hh : h ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ f₁ : R[X], f₁.IsPrimitive ∧ h = C c * f₁.map (algebraMap R K) := by
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
  set P := IsLocalization.integerNormalization (nonZeroDivisors R) h
  have hb0 : algebraMap R K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hP0 : P ≠ 0 := by
    rw [Ne, IsLocalization.integerNormalization_eq_zero_iff le_rfl]
    exact hh
  have hc0 : algebraMap R K P.content ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K), content_eq_zero_iff]
    exact hP0
  refine ⟨(algebraMap R K b)⁻¹ * algebraMap R K P.content,
    mul_ne_zero (inv_ne_zero hb0) hc0, P.primPart, isPrimitive_primPart P, ?_⟩
  have hPm : P.map (algebraMap R K) = C (algebraMap R K b) * h := by
    rw [hP, ← IsScalarTower.algebraMap_smul K b h, smul_eq_C_mul]
  have hsplit : P.map (algebraMap R K) =
      C (algebraMap R K P.content) * P.primPart.map (algebraMap R K) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    rw [Polynomial.map_mul, map_C]
  rw [C_mul, mul_assoc, ← hsplit, hPm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0, C_1,
    one_mul]

/-- The form `c f₁` is unique: `c f₁ = d g₁` with `f₁`, `g₁` primitive gives `d = uc` and
`g₁ = u⁻¹ f₁` for a unit `u` of `R`. -/
@[book "prop:pring-content-fraction"]
theorem content_fraction_unique {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) {f g : R[X]}
    (hf : f.IsPrimitive) (hg : g.IsPrimitive)
    (h : C c * f.map (algebraMap R K) = C d * g.map (algebraMap R K)) :
    ∃ u : Rˣ, d = c * algebraMap R K u ∧ g = C (↑u⁻¹ : R) * f := by
  have h1 : f.map (algebraMap R K) ∣ g.map (algebraMap R K) := by
    refine ⟨C (c / d), mul_left_cancel₀ (C_ne_zero.mpr hd) ?_⟩
    rw [← h, mul_comm (f.map _), ← mul_assoc, ← C_mul,
      show d * (c / d) = c by field_simp]
  have h2 : g.map (algebraMap R K) ∣ f.map (algebraMap R K) := by
    refine ⟨C (d / c), mul_left_cancel₀ (C_ne_zero.mpr hc) ?_⟩
    rw [h, mul_comm (g.map _), ← mul_assoc, ← C_mul,
      show c * (d / c) = d by field_simp]
  obtain ⟨U, hU⟩ := associated_of_dvd_dvd (hf.dvd_of_fraction_map_dvd_fraction_map h1)
    (hg.dvd_of_fraction_map_dvd_fraction_map h2)
  obtain ⟨u, hu, hCu⟩ := Polynomial.isUnit_iff.mp U.isUnit
  rw [← hCu] at hU
  have hfK : f.map (algebraMap R K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hf.ne_zero
  refine ⟨hu.unit⁻¹, ?_, ?_⟩
  · rw [← hU, Polynomial.map_mul, map_C, mul_comm (f.map _), ← mul_assoc, ← C_mul] at h
    have hcd := C_injective (mul_right_cancel₀ hfK h)
    rw [hcd, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  · rw [inv_inv, IsUnit.unit_spec, ← hU, mul_comm]

omit [IsDomain R] in
/-- Gauss's lemma: over a UFD the product of two primitive polynomials is primitive. -/
@[book "thm:pring-gauss-lemma"]
theorem gauss_lemma {f g : R[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) :
    (f * g).IsPrimitive :=
  hf.mul hg

omit [IsDomain R] in
/-- `cont(fg) ∼ cont(f) cont(g)`. -/
@[book "prop:pring-content-product"]
theorem content_product (f g : R[X]) : Associated (f * g).content (f.content * g.content) :=
  associated_content_mul f g

/-- If a primitive `f` divides `g` in `K[x]`, then `f` divides `g` in `R[x]`. -/
@[book "lem:pring-divides-primitive"]
theorem dvd_of_dvd_fraction {f g : R[X]} (hf : f.IsPrimitive)
    (h : f.map (algebraMap R K) ∣ g.map (algebraMap R K)) : f ∣ g :=
  hf.dvd_of_fraction_map_dvd_fraction_map h

/-- A factorization `f = GH` in `K[x]` of a primitive `f` gives `f = gh` in `R[x]` with
`deg g = deg G` and `deg h = deg H`, in fact with `g = aG` and `h = a⁻¹H` for some `a ∈ K`; and
`f` is irreducible in `R[x]` exactly when it is irreducible in `K[x]`.

Partial: The factorization with the degrees and the equivalence of irreducibility are proved.
The form `g = aG` and `h = a⁻¹H` of the factors is left out. -/
@[book "prop:pring-irreducible-over-fraction-field"]
theorem irreducible_over_fraction {f : R[X]} (hf : f.IsPrimitive) :
    (∀ G H : K[X], f.map (algebraMap R K) = G * H →
      ∃ g h : R[X], f = g * h ∧ g.natDegree = G.natDegree ∧ h.natDegree = H.natDegree) ∧
      (Irreducible f ↔ Irreducible (f.map (algebraMap R K))) := by
  refine ⟨fun G H hGH => ?_, hf.irreducible_iff_irreducible_map_fraction_map⟩
  have hinj := IsFractionRing.injective R K
  have hfK : f.map (algebraMap R K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hf.ne_zero
  have hG : G ≠ 0 := by rintro rfl; rw [zero_mul] at hGH; exact hfK hGH
  have hH : H ≠ 0 := by rintro rfl; rw [mul_zero] at hGH; exact hfK hGH
  obtain ⟨c, hc, g₁, hg₁, rfl⟩ := content_fraction_exists (R := R) G hG
  obtain ⟨d, hd, h₁, hh₁, rfl⟩ := content_fraction_exists (R := R) H hH
  have heq : C 1 * f.map (algebraMap R K) = C (c * d) * (g₁ * h₁).map (algebraMap R K) := by
    rw [C_1, one_mul, hGH, Polynomial.map_mul, C_mul]
    ring
  obtain ⟨u, -, hu⟩ := content_fraction_unique one_ne_zero (mul_ne_zero hc hd) hf
    (hg₁.mul hh₁) heq
  refine ⟨C (u : R) * g₁, h₁, ?_, ?_, ?_⟩
  · rw [mul_assoc, hu, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  · rw [natDegree_C_mul u.ne_zero, natDegree_C_mul hc, natDegree_map_eq_of_injective hinj]
  · rw [natDegree_C_mul hd, natDegree_map_eq_of_injective hinj]

omit [NormalizedGCDMonoid R] in
/-- Over a domain, a constant `C a` is irreducible in `R[x]` exactly when `a` is irreducible
in `R`. -/
theorem irreducible_C_iff' (a : R) : Irreducible (C a) ↔ Irreducible a := by
  simp only [irreducible_iff, Polynomial.isUnit_C]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x y hxy => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun f g hfg => ?_⟩⟩
  · have := h2 (show C a = C x * C y by rw [hxy, C_mul])
    simpa only [Polynomial.isUnit_C] using this
  · have ha : a ≠ 0 := by
      rintro rfl
      rcases h2 (show (0 : R) = 0 * 0 by simp) with h | h <;> exact not_isUnit_zero h
    have hf : f ≠ 0 := by rintro rfl; rw [zero_mul, C_eq_zero] at hfg; exact ha hfg
    have hg : g ≠ 0 := by rintro rfl; rw [mul_zero, C_eq_zero] at hfg; exact ha hfg
    have hdeg := congrArg natDegree hfg
    rw [natDegree_C, natDegree_mul hf hg] at hdeg
    rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0),
      eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0), ← C_mul, C_inj] at hfg
    rcases h2 hfg with h | h
    · left
      rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)]
      exact h.map C
    · right
      rw [eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)]
      exact h.map C

variable [UniqueFactorizationMonoid R]

omit [NormalizedGCDMonoid R] in
/-- The irreducible elements of `R[x]` over a UFD: the irreducible constants of `R`, and the
primitive polynomials of degree at least `1` that are irreducible in `K[x]`. Each is prime. -/
@[book "prop:pring-irreducibles"]
theorem poly_irreducibles (p : R[X]) :
    (Irreducible p ↔ (∃ a : R, Irreducible a ∧ p = C a) ∨
      (p.IsPrimitive ∧ 1 ≤ p.natDegree ∧ Irreducible (p.map (algebraMap R K)))) ∧
      (Irreducible p → Prime p) := by
  refine ⟨⟨fun hp => ?_, ?_⟩, fun hp => irreducible_iff_prime.mp hp⟩
  · by_cases hd : p.natDegree = 0
    · left
      have hpC := eq_C_of_natDegree_eq_zero hd
      refine ⟨p.coeff 0, (irreducible_C_iff' _).mp (hpC ▸ hp), hpC⟩
    · right
      have hprim := hp.isPrimitive hd
      exact ⟨hprim, by omega, hprim.irreducible_iff_irreducible_map_fraction_map.mp hp⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨hprim, -, hirr⟩)
    · exact (irreducible_C_iff' a).mpr ha
    · exact hprim.irreducible_iff_irreducible_map_fraction_map.mpr hirr

end Content

/-- If `R` is a UFD, so is `R[x]`. -/
@[book "thm:pring-ufd"]
theorem poly_ufd (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid R[X] :=
  inferInstance

/-- If `R` is a UFD, so is `R[x₁, …, xₙ]`; so `ℤ[x₁, …, xₙ]` and `F[x₁, …, xₙ]` are UFDs. The
rings `ℤ[x]` and `F[x, y]` are not PIDs. -/
@[book "cor:pring-z-ufd"]
theorem mvpoly_ufd (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (F : Type*) [Field F] (n : ℕ) :
    UniqueFactorizationMonoid (MvPolynomial (Fin n) R) ∧
      UniqueFactorizationMonoid (MvPolynomial (Fin n) ℤ) ∧
      UniqueFactorizationMonoid (MvPolynomial (Fin n) F) ∧
      ¬IsPrincipalIdealRing ℤ[X] ∧ ¬IsPrincipalIdealRing (MvPolynomial (Fin 2) F) :=
  ⟨inferInstance, inferInstance, inferInstance,
    fun _ => Int.not_isField Ideal.IsField.of_isPrincipalIdealRing_polynomial,
    fun h => idealXY_spec.2.2 (h.principal _)⟩

section RationalRoots

variable {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field K]
  [Algebra A K] [IsFractionRing A K]

open IsFractionRing

/-- The rational root test over a UFD `A` with fraction field `K`. A root `r = a/b` of `f`, in
lowest terms `a = num r` and `b = den r`, has `a ∣ a₀` and `b ∣ aₙ`; and a root of a monic `f`
lies in `A`. -/
@[book "cor:pring-rational-roots"]
theorem rational_roots {f : A[X]} {r : K} (hr : aeval r f = 0) :
    num A r ∣ f.coeff 0 ∧ (den A r : A) ∣ f.leadingCoeff ∧
      (f.Monic → ∃ a : A, r = algebraMap A K a) := by
  refine ⟨num_dvd_of_is_root hr, den_dvd_of_is_root hr, fun hm => ?_⟩
  obtain ⟨a, ha⟩ := isInteger_of_is_root_of_monic hm hr
  exact ⟨a, ha.symm⟩

end RationalRoots

end Math3.A4
