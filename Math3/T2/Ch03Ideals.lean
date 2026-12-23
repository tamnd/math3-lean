/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.ClassGroup.Basic
import Math3.Core

/-!
# Ideals and their factorization

This file states the third chapter on the ideals of a ring of integers. The primes of a number
field are its nonzero prime ideals; each one is maximal with a finite residue field and lies over
one prime number. Containing is dividing, a product of coprime ideals that is a power has
powers as factors, and the norm of an ideal is the order of its quotient ring. The norm is the
determinant of a basis, the norm of a principal ideal is the norm of a generator, the norm is
multiplicative, and only finitely many ideals have bounded norm. The exact sequence of units,
elements, ideals and classes, powers that are principal, half factorial domains, the extension of
ideals to a larger field and ideal numbers follow.

Not stated here: the Hermite normal form of an ideal and the algorithm for sums, products and
norms that uses it, the ideals of a quadratic field, the algorithm for a generator in the
imaginary quadratic case, the product of an ideal and its conjugate, the bound for small ideals in
an imaginary quadratic field, the class groups for `-26` and `-13`, Carlitz's theorem on class
number two, the theorem that ideals become numbers, and the two equations. Mathlib has no
Hermite normal form and no conjugation of ideals of quadratic fields, and the concrete class
groups and the Carlitz count are not in Mathlib. Within the stated results the following parts
are left out: the bound `f ≤ n` and part 3 on primes over `p`, the fractional ideals and the
element form in containing is dividing, the adapted bases with `d₁ ∣ ⋯ ∣ dₙ` in the norm from a
basis, and the fractional ideals in the extension of ideals.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Module NumberField
open scoped nonZeroDivisors

namespace Math3.T2

variable (K : Type*) [Field K] [NumberField K]

/-- A **prime of a number field** $K$ is a nonzero prime ideal of $\mathcal{O}_K$.

In Lean: an ideal of `𝓞 K` that is nonzero and prime. -/
@[book "def:idfn-prime"]
def IsPrimeOfBook (P : Ideal (𝓞 K)) : Prop :=
  P ≠ ⊥ ∧ P.IsPrime

/-- Let $\mathfrak{p}$ be a prime of $K$. 1. $\mathfrak{p}$ contains exactly one prime number
$p$, and $\mathfrak{p} \cap \mathbb{Z} = p\mathbb{Z}$. 2. $\mathfrak{p}$ is maximal, and
$\mathcal{O}_K/\mathfrak{p}$ is a finite field with $p^f$ elements, where $1 \leq f \leq n$.

In Lean: `P` is maximal, `𝓞 K ⧸ P` is finite, and there is a prime number `p` in `P` such that no
other prime number is in `P`, and the norm of `P` is `p ^ f` with `f ≥ 1`.

Partial: The bound `f ≤ n`, the form `𝔭 ∩ ℤ = pℤ`, and part 3 on the primes over `p` are left
out. -/
@[book "prop:idfn-primes"]
theorem prime_facts (P : Ideal (𝓞 K)) (hP0 : P ≠ ⊥) [hP : P.IsPrime] :
    P.IsMaximal ∧ Finite (𝓞 K ⧸ P) ∧
      ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧ (∀ q : ℕ, q.Prime → (q : 𝓞 K) ∈ P → q = p) ∧
        ∃ f : ℕ, 0 < f ∧ Ideal.absNorm P = p ^ f := by
  have hM : P.IsMaximal := hP.isMaximal hP0
  obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  refine ⟨hM, Ring.HasFiniteQuotients.finiteQuotient hP0, p, hp, hpP, fun q hq hqP => ?_,
    f, hf, hN⟩
  by_contra hne
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr (Ne.symm hne))
  obtain ⟨u, v, huv⟩ := hcop
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have h : ((u * p + v * q : ℤ) : 𝓞 K) ∈ P := by
    push_cast
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)
  rwa [huv, Int.cast_one] at h

open scoped Classical in
/-- For nonzero fractional ideals $\mathfrak{a}$ and $\mathfrak{b}$ of $\mathcal{O}_K$ the
following are equivalent: 1. $\mathfrak{a} \subseteq \mathfrak{b}$; 2.
$\mathfrak{a} = \mathfrak{b}\mathfrak{c}$ for an ideal $\mathfrak{c}$ of $\mathcal{O}_K$; 3.
$v_{\mathfrak{p}}(\mathfrak{a}) \geq v_{\mathfrak{p}}(\mathfrak{b})$ for all primes
$\mathfrak{p}$ of $K$.

In Lean: for nonzero integral ideals, with `v_𝔭` the number of times `𝔭` occurs among the prime
factors.

Partial: Fractional ideals are left out, and so is the form for elements `α ∈ 𝔟`. The statement
is for nonzero integral ideals. -/
@[book "prop:idfn-divides"]
theorem le_iff_dvd_iff_count {a b : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (a ≤ b ↔ ∃ c : Ideal (𝓞 K), a = b * c) ∧
      (a ≤ b ↔ ∀ P : Ideal (𝓞 K), (UniqueFactorizationMonoid.normalizedFactors b).count P ≤
        (UniqueFactorizationMonoid.normalizedFactors a).count P) := by
  refine ⟨Ideal.dvd_iff_le.symm, ?_⟩
  rw [← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hb ha,
    Multiset.le_iff_count]

/-- Let $\mathfrak{a}$ and $\mathfrak{b}$ be coprime nonzero ideals of $\mathcal{O}_K$, and let
$\mathfrak{a}\mathfrak{b} = \mathfrak{c}^m$ for an ideal $\mathfrak{c}$ and $m \geq 1$. Then
$\mathfrak{a}$ and $\mathfrak{b}$ are $m$-th powers of ideals.

In Lean: coprime means `a ⊔ b = ⊤`. The hypotheses that the ideals are nonzero and `m ≥ 1`
are not needed. -/
@[book "prop:idfn-product-power"]
theorem eq_pow_of_mul_eq_pow {a b c : Ideal (𝓞 K)} (hab : IsCoprime a b) {m : ℕ}
    (h : a * b = c ^ m) : (∃ d : Ideal (𝓞 K), a = d ^ m) ∧ ∃ d : Ideal (𝓞 K), b = d ^ m := by
  have hg : ∀ x y : Ideal (𝓞 K), IsCoprime x y → IsUnit (gcd x y) := fun x y hxy => by
    rw [Ideal.isUnit_iff, eq_top_iff, ← Ideal.isCoprime_iff_sup_eq.mp hxy]
    exact sup_le (Ideal.dvd_iff_le.mp (gcd_dvd_left x y))
      (Ideal.dvd_iff_le.mp (gcd_dvd_right x y))
  exact ⟨exists_eq_pow_of_mul_eq_pow (hg a b hab) h,
    exists_eq_pow_of_mul_eq_pow (hg b a hab.symm) (by rw [mul_comm, h])⟩

/-- The **norm of an ideal** $\mathfrak{a} \neq 0$ of $\mathcal{O}_K$ is the number
$\operatorname{N}\mathfrak{a}$ of elements of $\mathcal{O}_K/\mathfrak{a}$.

In Lean: `Ideal.absNorm a`; the theorem `idealNormBook_eq_card` shows that it is the number of
elements of `𝓞 K ⧸ a`. -/
@[book "def:idfn-norm"]
noncomputable abbrev idealNormBook (a : Ideal (𝓞 K)) : ℕ :=
  Ideal.absNorm a

theorem idealNormBook_eq_card (a : Ideal (𝓞 K)) : idealNormBook K a = Nat.card (𝓞 K ⧸ a) := by
  rw [idealNormBook, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- Let $\omega_1, \dots, \omega_n$ be an integral basis of $K$, let
$\alpha_1, \dots, \alpha_n$ be a basis of the ideal $\mathfrak{a} \neq 0$ as an abelian group,
and let $\alpha_i = \sum_j a_{ij}\omega_j$. Then
$\operatorname{N}\mathfrak{a} = \lvert \det(a_{ij}) \rvert$.

In Lean: `b.det` of the basis of `a` is the determinant of the coordinates.

Partial: The adapted bases `d₁η₁, …, dₙηₙ` with `d₁ ∣ ⋯ ∣ dₙ`, the quotient as a sum of cyclic
groups, and `N 𝔞 = d₁ ⋯ dₙ` are left out. -/
@[book "prop:idfn-norm-determinant"]
theorem norm_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 K))
    (a : Ideal (𝓞 K)) (ba : Basis ι ℤ a) :
    idealNormBook K a = (b.det ((↑) ∘ ba)).natAbs :=
  (Ideal.natAbs_det_basis_change b a ba).symm

/-- For every nonzero $\alpha \in \mathcal{O}_K$,
$\operatorname{N}(\alpha\mathcal{O}_K) = \lvert \operatorname{N}(\alpha) \rvert$.

In Lean: with the norm from `K` to `ℚ`; the hypothesis `α ≠ 0` is not needed. -/
@[book "prop:idfn-norm-principal"]
theorem norm_span_singleton (α : 𝓞 K) :
    (idealNormBook K (Ideal.span {α}) : ℚ) = |Algebra.norm ℚ (α : K)| := by
  rw [idealNormBook, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs,
    Int.cast_abs]

/-- For all nonzero ideals $\mathfrak{a}$ and $\mathfrak{b}$ of $\mathcal{O}_K$,
$\operatorname{N}(\mathfrak{a}\mathfrak{b}) = \operatorname{N}\mathfrak{a} \cdot
\operatorname{N}\mathfrak{b}$.

In Lean: for all ideals; the hypothesis that they are nonzero is not needed. -/
@[book "thm:idfn-norm-multiplicative"]
theorem norm_mul (a b : Ideal (𝓞 K)) :
    idealNormBook K (a * b) = idealNormBook K a * idealNormBook K b :=
  map_mul Ideal.absNorm a b

/-- For every $X > 0$ only finitely many ideals $\mathfrak{a}$ of $\mathcal{O}_K$ have
$\operatorname{N}\mathfrak{a} \leq X$.

In Lean: for every real `X`. -/
@[book "prop:idfn-finite"]
theorem finite_norm_le (X : ℝ) :
    {a : Ideal (𝓞 K) | (idealNormBook K a : ℝ) ≤ X}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊).subset fun _ ha => Nat.le_floor ha

/-- Let $\mathcal{I}_K$ be the group of nonzero fractional ideals of $\mathcal{O}_K$. The
sequence of groups $1 \to \mathcal{O}_K^\times \to K^\times \to \mathcal{I}_K \to
\operatorname{Cl}(K) \to 1$ is exact, where the maps are the inclusion,
$\alpha \mapsto \alpha\mathcal{O}_K$ and $\mathfrak{a} \mapsto [\mathfrak{a}]$.

In Lean: the four exactness conditions. The units of `𝓞 K` map injectively to `Kˣ`; the
kernel of `toPrincipalIdeal` is the image of the units; the kernel of `ClassGroup.mk` is the
image of `toPrincipalIdeal`; and `ClassGroup.mk` is surjective. -/
@[book "prop:idfn-exact"]
theorem exact_sequence :
    Function.Injective (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) ∧
      (∀ x : Kˣ, toPrincipalIdeal (𝓞 K) K x = 1 ↔
        ∃ u : (𝓞 K)ˣ, algebraMap (𝓞 K) K u = x) ∧
      (∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
        ClassGroup.mk K I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 K) K).range) ∧
      Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) := by
  refine ⟨Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K), fun x => ?_,
    fun I => ?_, fun c => ?_⟩
  · have h1 : (1 : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) :=
      (map_one _).symm
    rw [toPrincipalIdeal_eq_iff, Units.val_one, h1,
      FractionalIdeal.spanSingleton_eq_spanSingleton]
    constructor
    · rintro ⟨z, hz⟩
      have h1 : algebraMap (𝓞 K) K (z : 𝓞 K) * (x : K) = 1 := by
        rwa [Units.smul_def, Algebra.smul_def] at hz
      refine ⟨z⁻¹, ?_⟩
      calc algebraMap (𝓞 K) K ((z⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
          = algebraMap (𝓞 K) K ((z⁻¹ : (𝓞 K)ˣ) : 𝓞 K) *
              (algebraMap (𝓞 K) K (z : 𝓞 K) * (x : K)) := by rw [h1, mul_one]
        _ = x := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    · rintro ⟨u, hu⟩
      refine ⟨u⁻¹, ?_⟩
      rw [Units.smul_def, Algebra.smul_def, ← hu, ← map_mul, Units.inv_mul, map_one]
  · rw [ClassGroup.mk_eq_one_iff, mem_principal_ideals_iff]
    constructor
    · intro h
      obtain ⟨⟨x, hx⟩⟩ := h
      exact ⟨x, by rw [← FractionalIdeal.coeToSubmodule_inj,
        FractionalIdeal.coeToSubmodule_spanSingleton, hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, by rw [← hx, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩
  · obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective c
    exact ⟨FractionalIdeal.mk0 K I, by rw [ClassGroup.mk_mk0, hI]⟩

/-- Let $\mathfrak{a}$ be a nonzero fractional ideal and let $\mathfrak{a}^m$ be principal,
$m \geq 1$. Then the order of $[\mathfrak{a}]$ is finite and divides $m$. If
$\operatorname{Cl}(K)$ is finite and its order is prime to $m$, then $\mathfrak{a}$ is
principal.

In Lean: `I` is a unit fractional ideal; the order of its class divides `m`, and `I` is
principal when `m` is prime to the class number. The class group of a number field is always
finite, and the hypothesis `m ≥ 1` is not needed. -/
@[book "lem:idfn-power-principal"]
theorem power_principal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {m : ℕ}
    (hm : ((I ^ m : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Submodule (𝓞 K) K).IsPrincipal) :
    orderOf (ClassGroup.mk K I) ∣ m ∧
      (m.Coprime (Fintype.card (ClassGroup (𝓞 K))) → (I : Submodule (𝓞 K) K).IsPrincipal) := by
  refine ⟨orderOf_dvd_of_pow_eq_one ?_, fun h => ?_⟩
  · rw [← map_pow, ClassGroup.mk_eq_one_iff]
    exact hm
  · refine FractionalIdeal.isPrincipal.of_isPrincipal_pow_of_coprime h _ ?_
    rw [← Units.val_pow_eq_pow_val]
    exact hm

/-- A **half-factorial domain** is a domain with two properties. Every nonzero element that is
not a unit is a product of irreducible elements. Any two such factorizations of one element
have the same number of factors.

In Lean: factorizations are multisets of irreducible elements. -/
@[book "def:idfn-half-factorial"]
def IsHalfFactorialBook (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  (∀ x : R, x ≠ 0 → ¬IsUnit x → ∃ s : Multiset R, (∀ y ∈ s, Irreducible y) ∧ s.prod = x) ∧
    ∀ s t : Multiset R, (∀ y ∈ s, Irreducible y) → (∀ y ∈ t, Irreducible y) →
      s.prod = t.prod → Multiset.card s = Multiset.card t

/-- Let $K \subseteq L$ be number fields and $\mathfrak{a}$ a nonzero fractional ideal of
$\mathcal{O}_K$. Then $\mathfrak{a}\mathcal{O}_L \cap K = \mathfrak{a}$. So different ideals of
$\mathcal{O}_K$ generate different ideals of $\mathcal{O}_L$.

In Lean: for every ideal `a` of `𝓞 K`, the ideal of `𝓞 K` under `a 𝓞 L` is `a`, and the map of
ideals is injective.

Partial: Fractional ideals are left out. The statement is for integral ideals. -/
@[book "lem:idfn-extension"]
theorem comap_map_extension (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (a : Ideal (𝓞 K)) :
    (a.map (algebraMap (𝓞 K) (𝓞 L))).comap (algebraMap (𝓞 K) (𝓞 L)) = a ∧
      Function.Injective (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) : Ideal (𝓞 K) → Ideal (𝓞 L)) :=
  ⟨Ideal.comap_map_eq_self_of_faithfullyFlat a, fun x y hxy => by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 L) x, hxy,
      Ideal.comap_map_eq_self_of_faithfullyFlat]⟩

/-- Let $\mathfrak{a}$ be a nonzero ideal of $\mathcal{O}_K$. An **ideal number** for
$\mathfrak{a}$ is an integer $\beta$ of a number field $L$ that contains $K$, such that
$\mathfrak{a}\mathcal{O}_L = \beta\mathcal{O}_L$.

In Lean: `β : 𝓞 L` with `a 𝓞 L = β 𝓞 L`, for a number field `L` over `K`. -/
@[book "def:idfn-ideal-number"]
def IsIdealNumberBook (L : Type*) [Field L] [NumberField L] [Algebra K L] (a : Ideal (𝓞 K))
    (β : 𝓞 L) : Prop :=
  a.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {β}

end Math3.T2
