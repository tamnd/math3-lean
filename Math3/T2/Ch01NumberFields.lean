/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.AdjoinRoot
import Math3.Core

/-!
# Number fields

This file states the first chapter on number fields. A number field is a field of characteristic
zero of finite dimension over `ℚ`, and its ring of integers is the integral closure of `ℤ`.
Arithmetic in `ℚ[x]/(f)` is done by remainders and by the extended Euclidean algorithm. An
element is an integer exactly when its minimal polynomial has integer coefficients; integers
and fractions, the embeddings into `ℂ`, the signature, integral bases and their existence, the
rank of ideals, power integral bases, the house and its rules, the finiteness of integers with
bounded conjugates, Kronecker's theorem and the group of roots of unity follow.

Not stated here: the exact test for a disc and the algorithm that lists all integers of bounded
degree and house, which rests on it. The test counts roots in a disc through the polynomial of
the products of two roots, and Mathlib has no such resultant calculus. Within the stated results
the following parts are left out: the minimal polynomial step of the inverse in the arithmetic
algorithm, the integral primitive element, part 2 on characteristic polynomials of embeddings,
the bound on the degree in the theorem on bounded conjugates (all integers lie in one fixed
field), and parts 2 and 3 on roots of unity.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial Module NumberField
open scoped nonZeroDivisors

namespace Math3.T2

section Definition

/-- A **number field** is a field $K$ that contains $\mathbb{Q}$ and has finite dimension as a
vector space over $\mathbb{Q}$. The dimension $n = [K : \mathbb{Q}]$ is the degree of $K$.

In Lean: a field of characteristic zero (so that it contains `ℚ`) whose dimension over `ℚ` is
finite. The theorem `isNumberFieldBook_iff` shows that this is the class `NumberField`. -/
@[book "def:nfld-number-field"]
def IsNumberFieldBook (K : Type*) [Field K] [CharZero K] : Prop :=
  FiniteDimensional ℚ K

theorem isNumberFieldBook_iff (K : Type*) [Field K] [CharZero K] :
    IsNumberFieldBook K ↔ NumberField K :=
  ⟨fun h => { to_charZero := ‹_›, to_finiteDimensional := h },
    fun h => h.to_finiteDimensional⟩

end Definition

section Arithmetic

open scoped Classical in
/-- Product in `ℚ[x]/(f)`: the remainder of `u v` on division by `f`. -/
noncomputable def mulModBook (f u v : ℚ[X]) : ℚ[X] :=
  (u * v) %ₘ f

open scoped Classical in
/-- Inverse in `ℚ[x]/(f)` by the extended Euclidean algorithm: the Bezout coefficient of `u`,
divided by the constant `gcd(f, u)` and reduced modulo `f`. -/
noncomputable def invModBook (f u : ℚ[X]) : ℚ[X] :=
  (C ((EuclideanDomain.gcd f u).coeff 0)⁻¹ * EuclideanDomain.gcdB f u) %ₘ f

theorem mk_modByMonic_book {f : ℚ[X]} (hf : f.Monic) (p : ℚ[X]) :
    AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p := by
  have h := AdjoinRoot.mk_leftInverse hf (AdjoinRoot.mk f p)
  rwa [AdjoinRoot.modByMonicHom_mk] at h

open scoped Classical in
/-- Arithmetic in $\mathbb{Q}(\theta) = \mathbb{Q}[x]/(f)$. Input: $f$ monic and irreducible of
degree $n$, and $u, v \in \mathbb{Q}[x]$ of degree less than $n$. 1. product: multiply $u$ and
$v$, and return the remainder of $uv$ on division by $f$ 2. inverse, for $u \neq 0$: run the
extended Euclidean algorithm on $f$ and $u$.

In Lean: the product is `mulModBook`, and the inverse is `invModBook`, which takes the Bezout
coefficient `EuclideanDomain.gcdB f u` and divides by the constant `gcd(f, u)`. The theorem
`arithmeticBook_spec` shows that both compute in `AdjoinRoot f`. -/
@[book "alg:nfld-arithmetic"]
noncomputable def arithmeticBook (f : ℚ[X]) : (ℚ[X] → ℚ[X] → ℚ[X]) × (ℚ[X] → ℚ[X]) :=
  (mulModBook f, invModBook f)

open scoped Classical in
/-- Arithmetic in $\mathbb{Q}(\theta) = \mathbb{Q}[x]/(f)$: the product and the inverse of the
algorithm are the product and the inverse in $\mathbb{Q}[x]/(f)$.

In Lean: for `f` monic, the image of `mulModBook f u v` in `AdjoinRoot f` is the product of the
images; for `f` monic and irreducible and `u ≠ 0` of degree less than `f`, the image of
`invModBook f u` is the inverse of the image of `u`. Partial: the step that finds the minimal
polynomial of an element is left out. -/
@[book "alg:nfld-arithmetic"]
theorem arithmeticBook_spec {f : ℚ[X]} (hf : f.Monic) (hirr : Irreducible f) :
    (∀ u v : ℚ[X], AdjoinRoot.mk f ((arithmeticBook f).1 u v) =
        AdjoinRoot.mk f u * AdjoinRoot.mk f v) ∧
    ∀ u : ℚ[X], u ≠ 0 → u.degree < f.degree →
      AdjoinRoot.mk f ((arithmeticBook f).2 u) * AdjoinRoot.mk f u = 1 := by
  refine ⟨fun u v => ?_, fun u hu0 hdeg => ?_⟩
  · change AdjoinRoot.mk f ((u * v) %ₘ f) = _
    rw [mk_modByMonic_book hf, map_mul]
  · change AdjoinRoot.mk f
      ((C ((EuclideanDomain.gcd f u).coeff 0)⁻¹ * EuclideanDomain.gcdB f u) %ₘ f) *
        AdjoinRoot.mk f u = 1
    have hgu : IsUnit (EuclideanDomain.gcd f u) := by
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left f u
      rcases hirr.isUnit_or_isUnit hk with h | h
      · exact h
      · exfalso
        have hfg : f ∣ EuclideanDomain.gcd f u := h.dvd_mul_right.mp (by rw [← hk])
        have hfu : f ∣ u := hfg.trans (EuclideanDomain.gcd_dvd_right f u)
        exact absurd (Polynomial.degree_le_of_dvd hfu hu0) (not_le.mpr hdeg)
    obtain ⟨r, hr, hgr⟩ := Polynomial.isUnit_iff.mp hgu
    have hc : (EuclideanDomain.gcd f u).coeff 0 = r := by rw [← hgr, coeff_C_zero]
    have key : AdjoinRoot.mk f (EuclideanDomain.gcdB f u) * AdjoinRoot.mk f u =
        AdjoinRoot.mk f (C r) := by
      rw [hgr, ← map_mul, AdjoinRoot.mk_eq_mk, EuclideanDomain.gcd_eq_gcd_ab f u]
      exact ⟨-EuclideanDomain.gcdA f u, by ring⟩
    rw [hc, mk_modByMonic_book hf, map_mul, mul_assoc, key, ← map_mul, ← C_mul,
      inv_mul_cancel₀ hr.ne_zero, C_1, map_one]

end Arithmetic

variable (K : Type*) [Field K] [NumberField K]

/-- Let $K$ be a number field. The **ring of integers** $\mathcal{O}_K$ of $K$ is the integral
closure of $\mathbb{Z}$ in $K$.

In Lean: `integralClosure ℤ K`, the subalgebra under the type `𝓞 K` of Mathlib. -/
@[book "def:nfld-ring-of-integers"]
abbrev ringOfIntegersBook : Subalgebra ℤ K :=
  integralClosure ℤ K

/-- An element $\alpha$ of a number field $K$ is in $\mathcal{O}_K$ exactly when its minimal
polynomial over $\mathbb{Q}$ has integer coefficients.

In Lean: `x` is integral over `ℤ` exactly when `minpoly ℚ x` is the image of a polynomial with
integer coefficients. -/
@[book "prop:nfld-minimal-polynomial"]
theorem isIntegral_iff_minpoly_int (x : K) :
    IsIntegral ℤ x ↔ ∃ p : ℤ[X], minpoly ℚ x = p.map (algebraMap ℤ ℚ) := by
  refine ⟨fun hx => ⟨minpoly ℤ x, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx⟩, ?_⟩
  rintro ⟨p, hp⟩
  have hm : p.Monic := Polynomial.monic_of_injective (algebraMap ℤ ℚ).injective_int
    (hp ▸ minpoly.monic (Algebra.IsIntegral.isIntegral x))
  refine ⟨p, hm, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, ← hp, minpoly.aeval]

/-- Let $K$ be a number field. 1. $\mathcal{O}_K \cap \mathbb{Q} = \mathbb{Z}$. 2. Each
$\alpha \in K$ is $\beta/m$ with $\beta \in \mathcal{O}_K$ and a positive integer $m$. 3. An
element of $K$ that is integral over $\mathcal{O}_K$ is in $\mathcal{O}_K$. 4. Every nonzero
ideal of $\mathcal{O}_K$ contains a positive integer.

In Lean: the four parts, with `𝓞 K` for the ring of integers. Partial: the consequences that
$K$ is the field of fractions and that $K = \mathbb{Q}(\theta)$ with $\theta \in \mathcal{O}_K$
are left out. -/
@[book "prop:nfld-fractions"]
theorem integers_and_fractions :
    (∀ q : ℚ, IsIntegral ℤ (algebraMap ℚ K q) ↔ ∃ n : ℤ, (n : ℚ) = q) ∧
    (∀ α : K, ∃ β : 𝓞 K, ∃ m : ℕ, 0 < m ∧ α = algebraMap (𝓞 K) K β / m) ∧
    (∀ x : K, IsIntegral (𝓞 K) x → ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x) ∧
    (∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ m : ℕ, 0 < m ∧ (m : 𝓞 K) ∈ I) := by
  refine ⟨fun q => ?_, fun α => ?_, fun x hx => IsIntegrallyClosed.isIntegral_iff.mp hx,
    fun I hI => ⟨Ideal.absNorm I, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI),
      Ideal.absNorm_mem I⟩⟩
  · rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
    simp only [eq_intCast]
  · obtain ⟨⟨a, s⟩, h⟩ :=
      IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) α
    change IsLocalization.mk' K a s = α at h
    obtain ⟨d, hd, hds⟩ := Submonoid.mem_map.mp s.2
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← hds] at h
    have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd0
    have hd' : algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) d) = (d : K) := by
      rw [← IsScalarTower.algebraMap_apply, eq_intCast]
    rw [hd'] at h
    refine ⟨a * (d : 𝓞 K), d.natAbs ^ 2, by positivity, ?_⟩
    have hm : ((d.natAbs ^ 2 : ℕ) : K) = (d : K) ^ 2 := by
      have h2 : ((d.natAbs : ℤ) : K) ^ 2 = (d : K) ^ 2 := by
        rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [Nat.cast_pow, ← Int.cast_natCast, h2]
    rw [hm, map_mul, map_intCast, h]
    rw [eq_div_iff (pow_ne_zero 2 hdK)]
    ring

/-- Let $K = \mathbb{Q}(\theta)$ be a number field of degree $n$, and let $f$ be the minimal
polynomial of $\theta$. 1. $f$ has $n$ distinct roots $\theta_1, \dots, \theta_n$ in
$\mathbb{C}$. For each $i$ there is exactly one embedding $\sigma_i$ of $K$ with
$\sigma_i(\theta) = \theta_i$, and $\sigma_1, \dots, \sigma_n$ are all embeddings of $K$.

In Lean: there are exactly `n` embeddings `K →+* ℂ`, and the values `σ θ` are the roots of the
minimal polynomial of `θ` in `ℂ`. Partial: the distinctness of the roots and part 2 on the
characteristic polynomial are left out. -/
@[book "prop:nfld-embeddings"]
theorem embeddings_card_and_roots (θ : K) :
    Fintype.card (K →+* ℂ) = finrank ℚ K ∧
      (Set.range fun σ : K →+* ℂ => σ θ) = (minpoly ℚ θ).rootSet ℂ :=
  ⟨Embeddings.card K ℂ, Embeddings.range_eval_eq_rootSet_minpoly K ℂ θ⟩

/-- Let $r_1$ be the number of real embeddings of $K$, and let $r_2$ be the number of pairs of
complex embeddings. The pair $(r_1, r_2)$ is the **signature of a number field** $K$, and
$r_1 + 2r_2 = n$.

In Lean: the pair of the numbers of real and of complex places; the identity
$r_1 + 2 r_2 = n$ is `signatureBook_add`. -/
@[book "def:nfld-signature"]
noncomputable def signatureBook : ℕ × ℕ :=
  (InfinitePlace.nrRealPlaces K, InfinitePlace.nrComplexPlaces K)

theorem signatureBook_add :
    (signatureBook K).1 + 2 * (signatureBook K).2 = finrank ℚ K :=
  InfinitePlace.card_add_two_mul_card_eq_rank K

/-- An **integral basis** of a number field $K$ is a list $\omega_1, \dots, \omega_n$ of
integers of $K$ such that each $\alpha \in \mathcal{O}_K$ is
$a_1\omega_1 + \dots + a_n\omega_n$ for exactly one choice of $a_1, \dots, a_n \in \mathbb{Z}$.

In Lean: a family `ω` of elements of `𝓞 K` with unique integer coordinates for every integer.
The theorem `isIntegralBasisBook_of_basis` shows that every `ℤ` basis is one. -/
@[book "def:nfld-integral-basis"]
def IsIntegralBasisBook {ι : Type*} [Fintype ι] (ω : ι → 𝓞 K) : Prop :=
  ∀ α : 𝓞 K, ∃! a : ι → ℤ, ∑ i, a i • ω i = α

omit [NumberField K] in
theorem isIntegralBasisBook_of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℤ (𝓞 K)) :
    IsIntegralBasisBook K b := fun α =>
  ⟨b.repr α, b.sum_repr α, fun a ha => by rw [← ha]; exact (b.repr_sum_self a).symm⟩

/-- Let $K$ be a number field of degree $n$. Then $\mathcal{O}_K$ is a free abelian group of
rank $n$. Every integral basis of $K$ is also a basis of $K$ over $\mathbb{Q}$.

In Lean: `𝓞 K` is free over `ℤ` of rank `finrank ℚ K`, and the image in `K` of a `ℤ` basis of
`𝓞 K` is a `ℚ` basis of `K`. -/
@[book "thm:nfld-integral-basis"]
theorem integral_basis_exists :
    Module.Free ℤ (𝓞 K) ∧ finrank ℤ (𝓞 K) = finrank ℚ K ∧
      ∀ {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 K)),
        ∃ c : Basis ι ℚ K, ∀ i, c i = algebraMap (𝓞 K) K (b i) :=
  ⟨inferInstance, RingOfIntegers.rank K, fun b =>
    ⟨b.localizationLocalization ℚ ℤ⁰ K, fun i => b.localizationLocalization_apply ℚ ℤ⁰ K i⟩⟩

/-- Let $I$ be a nonzero ideal of $\mathcal{O}_K$. Then $I$ is a free abelian group of rank
$n$, and the ring $\mathcal{O}_K/I$ is finite.

In Lean: the ideal, as a `ℤ` module, is free of rank `finrank ℚ K`, and `𝓞 K ⧸ I` is finite. -/
@[book "cor:nfld-ideal-rank"]
theorem ideal_free_rank (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Module.Free ℤ (I.restrictScalars ℤ) ∧ finrank ℤ (I.restrictScalars ℤ) = finrank ℚ K ∧
      Finite (𝓞 K ⧸ I) := by
  obtain ⟨_, _, bI, _, _, _⟩ := (I.restrictScalars ℤ).smithNormalForm (RingOfIntegers.basis K)
  exact ⟨Module.Free.of_basis bI,
    (Ideal.finrank_eq_finrank (RingOfIntegers.basis K) I hI).trans (RingOfIntegers.rank K),
    Ideal.finiteQuotientOfFreeOfNeBot I hI⟩

/-- A **power integral basis** of $K$ is an integral basis of the form
$1, \alpha, \dots, \alpha^{n-1}$.

In Lean: the powers `θ ^ i` for `i < finrank ℚ K` form an integral basis in the sense of
`IsIntegralBasisBook`. -/
@[book "def:nfld-power-basis"]
def IsPowerIntegralBasisBook (θ : 𝓞 K) : Prop :=
  IsIntegralBasisBook K fun i : Fin (finrank ℚ K) => θ ^ (i : ℕ)

/-- Let $\alpha$ be an element of a number field, with the conjugates
$\alpha_1, \dots, \alpha_d$ in $\mathbb{C}$. The **house of an algebraic integer** $\alpha$,
and of any algebraic number, is $\operatorname{house}(\alpha) = \max_i \lvert \alpha_i \rvert$.

In Lean: the largest absolute value of `σ α` over the embeddings `σ : K →+* ℂ`. The theorem
`houseBook_eq_house` identifies it with `NumberField.house`. -/
@[book "def:nfld-house"]
noncomputable def houseBook (α : K) : ℝ :=
  ((Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℂ => ‖σ α‖₊ : NNReal) : ℝ)

theorem houseBook_eq_house (α : K) : houseBook K α = house α :=
  (house_eq_sup' α).symm

/-- Let $\alpha$ and $\beta$ be elements of a number field $K$. 1.
$\operatorname{house}(\alpha + \beta) \leq \operatorname{house}(\alpha) +
\operatorname{house}(\beta)$, and $\operatorname{house}(\alpha\beta) \leq
\operatorname{house}(\alpha)\operatorname{house}(\beta)$. 2. $\operatorname{house}(\alpha^k) =
\operatorname{house}(\alpha)^k$ for $k \geq 1$. 3. If $\alpha$ is a nonzero algebraic integer,
then $\operatorname{house}(\alpha) \geq 1$.

In Lean: the three parts for `NumberField.house`. -/
@[book "prop:nfld-house"]
theorem house_rules (α β : K) :
    house (α + β) ≤ house α + house β ∧ house (α * β) ≤ house α * house β ∧
      (∀ k : ℕ, house (α ^ k) = house α ^ k) ∧
      (IsIntegral ℤ α → α ≠ 0 → 1 ≤ house α) :=
  ⟨house_add_le α β, house_mul_le α β, house_pow α, one_le_house_of_isIntegral⟩

/-- Let $n \geq 1$ be an integer and $B \geq 0$ a real number. There are finitely many algebraic
integers of degree at most $n$ whose conjugates all have absolute value at most $B$.

In Lean: finitely many integers of `K` have all their conjugates of absolute value at most `B`.
Partial: the integers lie in one fixed number field `K`, not among all algebraic integers of
degree at most `n`. -/
@[book "thm:nfld-bounded"]
theorem finite_of_conjugates_le (B : ℝ) :
    {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B}.Finite :=
  Embeddings.finite_of_norm_le K ℂ B

/-- **Kronecker.** Let $\alpha \neq 0$ be an algebraic integer whose conjugates all have
absolute value at most $1$. Then $\alpha$ is a root of unity.

In Lean: for `α` in a number field `K`, which holds every algebraic number. -/
@[book "thm:nfld-kronecker"]
theorem kronecker {α : K} (h0 : α ≠ 0) (hα : IsIntegral ℤ α)
    (h1 : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ 1) : ∃ m : ℕ, 0 < m ∧ α ^ m = 1 := by
  obtain ⟨m, hm, h⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ h0 hα h1
  exact ⟨m, hm, h⟩

/-- Let $K$ be a number field of degree $n$, and let $\mu_K$ be the set of all roots of unity in
$K$. 1. $\mu_K$ is a finite cyclic group under multiplication. Its order $w_K$ is even.

In Lean: `μ_K` is the torsion subgroup of the units of `𝓞 K`, finite and cyclic, and its order
`torsionOrder K` is even. Partial: part 2 on primitive roots and `φ(w_K) ∣ n`, and part 3 on
real embeddings, are left out. -/
@[book "prop:nfld-roots-of-unity"]
theorem roots_of_unity :
    Finite (Units.torsion K) ∧ IsCyclic (Units.torsion K) ∧ Even (Units.torsionOrder K) :=
  ⟨inferInstance, inferInstance, Units.even_torsionOrder K⟩

end Math3.T2
