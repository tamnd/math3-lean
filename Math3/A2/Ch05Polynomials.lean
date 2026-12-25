/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

/-!
# A2 Chapter 5: polynomials of operators

This module states and proves the results of Chapter 5 of the volume A2.

* Division with remainder, the greatest common divisor, Bezout's identity, Euclid's lemma and
  the unique factorization of polynomials over a field.
* The polynomial of an operator, its rules, the kernels of polynomials in `T` and the action of
  `p(T)` on an eigenvector.
* The polynomials that kill an operator, the minimal polynomial and its roots, and nilpotent
  operators.
* The Cayley-Hamilton theorem for matrices and operators.
* The kernel of a product of two coprime polynomials in `T`.
* Repeated roots and the greatest common divisor of a polynomial and its derivative.
* Semisimple operators.

The algorithms of the chapter, the spectral mapping theorem, the minimal polynomial from the
vectors of a basis, the primary decomposition, the test for diagonalizability and its
corollary, and the Jordan-Chevalley decomposition are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Polynomial Module UniqueFactorizationMonoid

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### Polynomials over a field -/

/-- Let `a` and `b` be polynomials over `F`, with `b ≠ 0`. There are unique polynomials `q` and
`r` with `a = q b + r` and `deg r < deg b`.

In Lean: `q = a / b` and `r = a % b` work, and each other pair with these properties is this
one. -/
@[book "prop:minp-division"]
theorem minp_division (a b : F[X]) (hb : b ≠ 0) :
    (a = a / b * b + a % b ∧ (a % b).degree < b.degree) ∧
      ∀ q r : F[X], a = q * b + r → r.degree < b.degree → q = a / b ∧ r = a % b := by
  have hdm : a = a / b * b + a % b := by
    rw [mul_comm]
    exact (EuclideanDomain.div_add_mod a b).symm
  refine ⟨⟨hdm, degree_mod_lt a hb⟩, fun q r h hr => ?_⟩
  have hq : q = a / b := by
    by_contra hne
    have hsub : (q - a / b) * b = a % b - r := by linear_combination hdm - h
    have hne' : q - a / b ≠ 0 := sub_ne_zero.2 hne
    have h1 : b.degree ≤ ((q - a / b) * b).degree := by
      rw [degree_mul, add_comm]
      exact le_add_of_nonneg_right (zero_le_degree_iff.2 hne')
    have h2 : (a % b - r).degree < b.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt a hb) hr)
    rw [hsub] at h1
    exact absurd h1 (not_le.2 h2)
  refine ⟨hq, ?_⟩
  subst hq
  linear_combination hdm - h

/-- Let `a` and `b` be polynomials over `F`, not both zero. A greatest common divisor of `a` and
`b` is a monic polynomial `g` that divides `a` and `b` and is divisible by each common divisor
of `a` and `b`. We write `g = gcd(a, b)`. When `gcd(a, b) = 1`, the polynomials `a` and `b` are
coprime.

In Lean: `MinpGcd a b g` says that `g` is a greatest common divisor of `a` and `b`. By
`minp_bezout`, Mathlib's `gcd a b` is one. -/
@[book "def:minp-gcd"]
def MinpGcd (a b g : F[X]) : Prop :=
  g.Monic ∧ g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g

/-- Let `a` and `b` be polynomials over `F`, not both zero. Then `gcd(a, b)` exists, and there
are polynomials `s` and `t` with `s a + t b = gcd(a, b)`.

In Lean: Mathlib's `gcd a b` is a greatest common divisor in the sense of `MinpGcd`.

Partial: The part on the least degree is left out. -/
@[book "prop:minp-bezout"]
theorem minp_bezout [DecidableEq F] (a b : F[X]) (hab : a ≠ 0 ∨ b ≠ 0) :
    MinpGcd a b (gcd a b) ∧ ∃ s t : F[X], s * a + t * b = gcd a b := by
  have hg : gcd a b ≠ 0 := by
    intro h
    rw [gcd_eq_zero_iff] at h
    rcases hab with ha | hb
    · exact ha h.1
    · exact hb h.2
  refine ⟨⟨?_, gcd_dvd_left a b, gcd_dvd_right a b, fun d hda hdb => dvd_gcd hda hdb⟩, ?_⟩
  · rw [← normalize_gcd]
    exact monic_normalize hg
  · obtain ⟨x, y, h⟩ := _root_.exists_gcd_eq_mul_add_mul a b
    exact ⟨x, y, by rw [h]; ring⟩

/-- A polynomial `p` over `F` of degree at least `1` is an irreducible polynomial over `F` when
it is not a product of two polynomials over `F` of smaller degree.

In Lean: this is Mathlib's `Irreducible p`: `p` is not a unit, and in each product `p = a b`
one of `a` and `b` is a unit. The units of `F[X]` are the nonzero constants, so the two forms
agree. -/
@[book "def:minp-irreducible"]
abbrev MinpIrreducible (p : F[X]) : Prop :=
  Irreducible p

/-- Let `p` be irreducible. If `p` divides `a b`, then `p` divides `a` or `p` divides `b`. -/
@[book "lem:minp-euclid"]
theorem minp_euclid {p a b : F[X]} (hp : MinpIrreducible p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  hp.prime.dvd_or_dvd h

/-- Each monic polynomial `a` over `F` of degree at least `1` is a product `a = p_1 ... p_k` of
monic irreducible polynomials. The factors are unique up to their order.

In Lean: the factors form a multiset, so their order does not count. The case `a = 1` is the
empty product. -/
@[book "prop:minp-unique-factorization"]
theorem minp_unique_factorization (a : F[X]) (ha : a.Monic) :
    (∃ s : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) ∧ s.prod = a) ∧
      ∀ s t : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) →
        (∀ p ∈ t, p.Monic ∧ MinpIrreducible p) → s.prod = a → t.prod = a → s = t := by
  classical
  have hnorm : ∀ s : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) →
      normalizedFactors s.prod = s := by
    intro s hs
    rw [normalizedFactors_prod_eq s fun p hp => (hs p hp).2]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl fun p hp => (hs p hp).1.normalize_eq_self
  refine ⟨⟨normalizedFactors a, fun p hp => ?_, ?_⟩, ?_⟩
  · have hirr := irreducible_of_normalized_factor p hp
    refine ⟨?_, hirr⟩
    rw [← normalize_normalized_factor p hp]
    exact monic_normalize hirr.ne_zero
  · have hmon : (normalizedFactors a).prod.Monic := by
      rw [← Multiset.map_id (normalizedFactors a)]
      refine monic_multiset_prod_of_monic _ _ fun p hp => ?_
      rw [← normalize_normalized_factor p hp]
      exact monic_normalize (irreducible_of_normalized_factor p hp).ne_zero
    exact eq_of_monic_of_associated hmon ha
      (prod_normalizedFactors ha.ne_zero)
  · intro s t hs ht hsa hta
    rw [← hnorm s hs, ← hnorm t ht, hsa, hta]

/-! ### The polynomial of an operator -/

/-- Let `p(x) = a_0 + a_1 x + ... + a_m x^m` be a polynomial over `F`. The operator
`p(T) = a_0 I + a_1 T + a_2 T^2 + ... + a_m T^m` is the polynomial of the operator `T` given by
`p`. Here `T^k` is `T` composed with itself `k` times, and `T^0 = I`. For an `n × n` matrix `A`,
the matrix `p(A)` is defined in the same way.

In Lean: this is Mathlib's `aeval T p`, which works for each algebra over `F`, the operators
and the square matrices among them. -/
@[book "def:minp-evaluation"]
noncomputable abbrev minpEval (T : Module.End F V) (p : F[X]) : Module.End F V :=
  aeval T p

/-- For polynomials `p` and `q` over `F` and a scalar `c`: `(p + q)(T) = p(T) + q(T)`,
`(c p)(T) = c p(T)` and `(p q)(T) = p(T) q(T)`. In particular, `p(T)` and `q(T)` commute. -/
@[book "prop:minp-evaluation"]
theorem minp_evaluation (T : Module.End F V) (p q : F[X]) (c : F) :
    minpEval T (p + q) = minpEval T p + minpEval T q ∧
      minpEval T (c • p) = c • minpEval T p ∧
        minpEval T (p * q) = minpEval T p * minpEval T q ∧
          minpEval T p * minpEval T q = minpEval T q * minpEval T p :=
  ⟨map_add _ p q, map_smul _ c p, map_mul _ p q, ((Commute.all p q).map (aeval T)).eq⟩

/-- An operator that commutes with `T` commutes with each `p(T)`. -/
theorem minp_commute_aeval {S T : Module.End F V} (h : Commute S T) (p : F[X]) :
    Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a S).symm.mul_right (h.pow_right n)

/-- For each polynomial `p`, the subspaces `ker p(T)` and `im p(T)` are invariant under `T`,
and under each operator that commutes with `T`.

In Lean: `S` is an operator that commutes with `T`; take `S = T` for the first claim. -/
@[book "cor:minp-kernel-invariant"]
theorem minp_kernel_invariant {S T : Module.End F V} (h : Commute S T) (p : F[X]) :
    (∀ v ∈ LinearMap.ker (aeval T p), S v ∈ LinearMap.ker (aeval T p)) ∧
      ∀ v ∈ LinearMap.range (aeval T p), S v ∈ LinearMap.range (aeval T p) := by
  have hc : ∀ v, S (aeval T p v) = aeval T p (S v) := fun v =>
    LinearMap.congr_fun (minp_commute_aeval h p).eq v
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨S w, ?_⟩⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [← hc, hv, map_zero]
  · rw [← hw, hc]

/-- If `T v = λ v`, then `p(T) v = p(λ) v` for each polynomial `p`. -/
@[book "prop:minp-eigen-poly"]
theorem minp_eigen_poly {T : Module.End F V} {v : V} {μ : F} (hv : T v = μ • v) (p : F[X]) :
    aeval T p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩)

/-! ### The minimal polynomial -/

/-- Let `m` be a monic polynomial of least degree among the nonzero polynomials that kill `T`.
Then a polynomial `p` kills `T` exactly when `m` divides `p`. In particular, `m` is unique.

In Lean: `m` is Mathlib's `minpoly F T`, and the polynomials that kill `T` are its
multiples. -/
@[book "lem:minp-killing"]
theorem minp_killing {T : Module.End F V} {m : F[X]} (hm : m.Monic) (hmT : aeval T m = 0)
    (hmin : ∀ q : F[X], q ≠ 0 → aeval T q = 0 → m.degree ≤ q.degree) :
    m = minpoly F T ∧ ∀ p : F[X], aeval T p = 0 ↔ m ∣ p := by
  have hmp : m = minpoly F T :=
    minpoly.unique (A := F) (x := T) hm hmT fun q hq hqT => hmin q hq.ne_zero hqT
  refine ⟨hmp, fun p => ?_⟩
  rw [hmp]
  exact minpoly.dvd_iff.symm

/-- The minimal polynomial `m_T` of `T` is the monic polynomial of least degree with
`m_T(T) = 0`. The minimal polynomial `m_A` of a square matrix `A` is defined in the same way.

In Lean: this is Mathlib's `minpoly F T`, for each element `T` of an algebra over `F`. It is the
monic polynomial of least degree that kills `T` when there is one, and `0` otherwise. By
`minp_minimal_polynomial`, there is one on a finite-dimensional space. -/
@[book "def:minp-minimal-polynomial"]
noncomputable abbrev minpOf (T : Module.End F V) : F[X] :=
  minpoly F T

/-- Let `T` be an operator on a finite-dimensional space `V ≠ {0}` over `F`.

1. The minimal polynomial `m_T` exists, and a polynomial `p` kills `T` exactly when `m_T ∣ p`.
2. A scalar `λ` in `F` is an eigenvalue of `T` exactly when `m_T(λ) = 0`.

In Lean: the claims hold also for `V = {0}`, where `m_T = 1`. -/
@[book "thm:minp-minimal-polynomial"]
theorem minp_minimal_polynomial [FiniteDimensional F V] (T : Module.End F V) :
    ((minpOf T).Monic ∧ aeval T (minpOf T) = 0 ∧
        ∀ p : F[X], aeval T p = 0 ↔ minpOf T ∣ p) ∧
      ∀ μ : F, T.HasEigenvalue μ ↔ (minpOf T).eval μ = 0 :=
  ⟨⟨minpoly.monic (Algebra.IsIntegral.isIntegral T), minpoly.aeval F T,
      fun _ => minpoly.dvd_iff.symm⟩, fun _ => Module.End.hasEigenvalue_iff_isRoot⟩

/-- An operator `N` is a nilpotent operator when `N^k = 0` for some `k ≥ 1`.

In Lean: by `minp_nilpotent`, this is Mathlib's `IsNilpotent N`. -/
@[book "def:minp-nilpotent"]
def MinpNilpotent (N : Module.End F V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ N ^ k = 0

/-- A nilpotent operator is Mathlib's `IsNilpotent N`. -/
theorem minp_nilpotent (N : Module.End F V) : IsNilpotent N ↔ MinpNilpotent N := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, Nat.le_add_left 1 k, by rw [pow_succ, hk, zero_mul]⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-! ### The Cayley-Hamilton theorem -/

/-- For each `n × n` matrix `A` over a field `F`, `χ_A(A) = 0`. So `m_A` divides `χ_A`, and
`deg m_A ≤ n`. The same holds for an operator `T` on a space of dimension `n`. -/
@[book "thm:minp-cayley-hamilton"]
theorem minp_cayley_hamilton {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    [FiniteDimensional F V] (T : Module.End F V) :
    (aeval A A.charpoly = 0 ∧ minpoly F A ∣ A.charpoly ∧
        (minpoly F A).natDegree ≤ Fintype.card n) ∧
      aeval T T.charpoly = 0 ∧ minpoly F T ∣ T.charpoly ∧
        (minpoly F T).natDegree ≤ finrank F V := by
  refine ⟨⟨A.aeval_self_charpoly, A.minpoly_dvd_charpoly, ?_⟩,
    T.aeval_self_charpoly, T.minpoly_dvd_charpoly, ?_⟩
  · rw [← A.charpoly_natDegree_eq_dim]
    exact natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero
  · rw [← T.charpoly_natDegree]
    exact natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero

/-! ### Coprime factors -/

/-- Let `p` and `q` be coprime polynomials, with `s p + t q = 1`. Then
`ker (p q)(T) = ker p(T) ⊕ ker q(T)`, and on `ker (p q)(T)` the operator `(t q)(T)` is the
projection onto `ker p(T)` along `ker q(T)`.

In Lean: the sum is direct, it is `ker (p q)(T)`, and each `v` in `ker (p q)(T)` is
`(t q)(T) v + (s p)(T) v`, with the first part in `ker p(T)` and the second in `ker q(T)`. -/
@[book "lem:minp-coprime-kernels"]
theorem minp_coprime_kernels (T : Module.End F V) {p q s t : F[X]} (hst : s * p + t * q = 1) :
    (Disjoint (LinearMap.ker (aeval T p)) (LinearMap.ker (aeval T q)) ∧
        LinearMap.ker (aeval T p) ⊔ LinearMap.ker (aeval T q) =
          LinearMap.ker (aeval T (p * q))) ∧
      ∀ v ∈ LinearMap.ker (aeval T (p * q)), v = aeval T (t * q) v + aeval T (s * p) v ∧
        aeval T (t * q) v ∈ LinearMap.ker (aeval T p) ∧
          aeval T (s * p) v ∈ LinearMap.ker (aeval T q) := by
  have hpq : IsCoprime p q := ⟨s, t, hst⟩
  refine ⟨⟨Polynomial.disjoint_ker_aeval_of_isCoprime T hpq,
    Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hpq⟩, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · have h1 : aeval T (s * p + t * q) v = v := by rw [hst, map_one, one_apply_eq_self]
    rw [map_add, LinearMap.add_apply] at h1
    rw [add_comm]
    exact h1.symm
  · rw [LinearMap.mem_ker] at hv ⊢
    change (aeval T p * aeval T (t * q)) v = 0
    rw [← map_mul, show p * (t * q) = t * (p * q) by ring, map_mul]
    change aeval T t (aeval T (p * q) v) = 0
    rw [hv, map_zero]
  · rw [LinearMap.mem_ker] at hv ⊢
    change (aeval T q * aeval T (s * p)) v = 0
    rw [← map_mul, show q * (s * p) = s * (p * q) by ring, map_mul]
    change aeval T s (aeval T (p * q) v) = 0
    rw [hv, map_zero]

/-! ### Repeated roots -/

/-- Let `F` be `ℚ`, `ℝ` or `ℂ`. A nonzero polynomial `m` over `F` has a repeated root in `ℂ`
exactly when `gcd(m, m') ≠ 1`.

In Lean: `F` is a field with a map into `ℂ`, and `m` has a repeated root in `ℂ` when the
roots of `m` in `ℂ`, counted with their multiplicity, are not all distinct. -/
@[book "prop:minp-squarefree"]
theorem minp_squarefree {K : Type*} [Field K] [DecidableEq K] [Algebra K ℂ] {m : K[X]}
    (hm : m ≠ 0) :
    ¬(m.map (algebraMap K ℂ)).roots.Nodup ↔ gcd m (derivative m) ≠ 1 := by
  have hm' : m.map (algebraMap K ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap K ℂ).injective).2 hm
  rw [nodup_roots_iff_of_splits hm' (IsAlgClosed.splits _), separable_map, separable_def,
    ← gcd_isUnit_iff, ← normalize_eq_one, normalize_gcd]

/-! ### Semisimple operators -/

/-- An operator `S` on a finite-dimensional space over `F` is a semisimple operator when its
minimal polynomial is a product of distinct monic irreducible polynomials over `F`.

In Lean: the minimal polynomial is monic, so it is a product of distinct monic irreducible
polynomials exactly when it is squarefree. By `minp_semisimple`, a semisimple operator is
semisimple in the sense of Mathlib's `Module.End.IsSemisimple`. -/
@[book "def:minp-semisimple"]
def MinpSemisimple (S : Module.End F V) : Prop :=
  Squarefree (minpoly F S)

/-- A semisimple operator is semisimple in the sense of Mathlib, and the converse holds. -/
theorem minp_semisimple [FiniteDimensional F V] (S : Module.End F V) :
    MinpSemisimple S ↔ S.IsSemisimple :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval F S),
    fun h => h.minpoly_squarefree⟩

end Math3.A2
