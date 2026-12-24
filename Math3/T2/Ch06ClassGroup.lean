/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SInteger
import Math3.T2.Ch05GeometryOfNumbers
import Math3.Core

/-!
# Finiteness of the class group

This file states the chapter on the finiteness of the class group. Each ideal class contains an
ideal of norm at most the Minkowski bound `M_K`, so the class group is finite, and its order is
the class number. A relation matrix records the relations among the classes of chosen primes.
The `S`-integers allow denominators at the primes of `S`. The last part gives the second proof
of finiteness through Hurwitz's division lemma.

Not stated here: the generators and the relation lattice of `Cl(K)` from the primes of norm at
most `M_K` and the search for relations (they need the factorization of the small ideals and a
reduction of the relation matrix in the style of Hermite, which Mathlib does not have), the
algorithm for the class group built on them, the bound for a generator of a principal ideal in a
real quadratic field (Mathlib has no such statement), the theorem and the algorithm for the
equation `x² + d = y³` (a case analysis on the cube in `ℚ(√-d)`), the description of the
`S`-integers as a localization and its class group (a long argument), and the corollary that all
ideals become principal in a larger ring, which rests on the ideal numbers of Chapter 3. Within
the stated results the following parts are left out: the sign of the multiplier `t` in Hurwitz's
lemma, and the ideal `(T!)` in the proposition on divisors, where Mathlib gives the product of
its finite set of multipliers.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors Real

namespace Math3.T2

variable (K : Type*) [Field K] [NumberField K]

/-- **The class group is finite.** Let $K$ be a number field. Every class of
$\operatorname{Cl}(K)$ contains an ideal $\mathfrak{c}$ of $\mathcal{O}_K$ with
$\operatorname{N}\mathfrak{c} \leq M_K$. So $\operatorname{Cl}(K)$ is a finite group.

In Lean: a class is `ClassGroup.mk0 c` for a nonzero ideal `c`, and `M_K` is
`minkowskiBoundBook` of Chapter 5. -/
@[book "thm:fcls-finite"]
theorem classGroup_finite :
    (∀ C : ClassGroup (𝓞 K), ∃ c : (Ideal (𝓞 K))⁰, ClassGroup.mk0 c = C ∧
      (Ideal.absNorm (c : Ideal (𝓞 K)) : ℝ) ≤
        minkowskiBoundBook (finrank ℚ K) (nrComplexPlaces K) (discr K)) ∧
      Finite (ClassGroup (𝓞 K)) := by
  refine ⟨fun C => ?_, inferInstance⟩
  obtain ⟨c, hc, h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨c, hc, h.trans_eq ?_⟩
  rw [minkowskiBoundBook]
  ring

/-- **Class number.** The order of $\operatorname{Cl}(K)$ is the class number of $K$, written
$h_K$.

In Lean: `NumberField.classNumber K`. The theorem `classNumberBook_spec` shows that it is the
order of the class group, and that it is `1` exactly when `𝓞 K` is a principal ideal ring. -/
@[book "def:fcls-class-number"]
noncomputable abbrev classNumberBook : ℕ :=
  NumberField.classNumber K

theorem classNumberBook_spec :
    classNumberBook K = Nat.card (ClassGroup (𝓞 K)) ∧
      (classNumberBook K = 1 ↔ IsPrincipalIdealRing (𝓞 K)) :=
  ⟨(Nat.card_eq_fintype_card).symm, classNumber_eq_one_iff⟩

/-- **Relation matrix.** A relation matrix of a class group $\operatorname{Cl}(K)$ is an
integer matrix with $k$ columns whose rows generate the group $\Lambda$ of all relations among
generators $[\mathfrak{p}_1], \dots, [\mathfrak{p}_k]$.

In Lean: the ideals `p i` are nonzero ideals, a relation is a vector `v` of integers with
`∏ [p i] ^ v i = 1`, and the rows of `A` span the relations as a `ℤ` module. -/
@[book "def:fcls-relation-matrix"]
def IsRelationMatrixBook {k m : ℕ} (p : Fin k → (Ideal (𝓞 K))⁰)
    (A : Matrix (Fin m) (Fin k) ℤ) : Prop :=
  ∀ v : Fin k → ℤ,
    ∏ i, ClassGroup.mk0 (p i) ^ v i = 1 ↔ v ∈ Submodule.span ℤ (Set.range A)

/-- **S-integers.** Let $S$ be a finite set of nonzero primes of $K$. An element
$\alpha \in K$ is an S-integer if $\alpha = 0$ or $v_{\mathfrak{p}}(\alpha) \geq 0$ for every
nonzero prime $\mathfrak{p} \notin S$. The set of all S-integers of $K$ is written
$\mathcal{O}_{K,S}$.

In Lean: `S.integer K`, for a set `S` of nonzero primes of `𝓞 K`. Mathlib's valuations are
multiplicative, so `v_𝔭(α) ≥ 0` reads `𝔭.valuation K α ≤ 1`, which also holds for `α = 0`.
The hypothesis that `S` is finite is dropped. -/
@[book "def:fcls-s-integers"]
noncomputable abbrev sIntegersBook (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Subalgebra (𝓞 K) K :=
  S.integer K

theorem mem_sIntegersBook_iff (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : K) :
    x ∈ sIntegersBook K S ↔ ∀ v ∉ S, v.valuation K x ≤ 1 :=
  Iff.rfl

/-- **Hurwitz's division lemma.** Let $K$ be a number field. There is a positive integer $T$
such that for all $a, b \in \mathcal{O}_K$ with $b \neq 0$ there are an integer $t$ with
$1 \leq t \leq T$ and a $w \in \mathcal{O}_K$ with
$\lvert\operatorname{N}(ta - wb)\rvert < \lvert\operatorname{N}(b)\rvert$.

In Lean: `T` comes from Mathlib's finite set of multipliers for the admissible absolute value on
`ℤ`.

Partial: That `t` is positive is left out. The statement gives a nonzero integer `t` with
`|t| ≤ T`. -/
@[book "lem:fcls-hurwitz"]
theorem hurwitz :
    ∃ T : ℤ, 0 < T ∧ ∀ a b : 𝓞 K, b ≠ 0 → ∃ t : ℤ, t ≠ 0 ∧ |t| ≤ T ∧
      ∃ w : 𝓞 K, |Algebra.norm ℤ (t • a - w * b)| < |Algebra.norm ℤ b| := by
  classical
  let A := ClassGroup.finsetApprox (RingOfIntegers.basis K) AbsoluteValue.absIsAdmissible
  refine ⟨1 + ∑ r ∈ A, |r|, by positivity, fun a b hb => ?_⟩
  obtain ⟨q, r, hr, h⟩ := ClassGroup.exists_mem_finset_approx' (RingOfIntegers.basis K)
    AbsoluteValue.absIsAdmissible a hb
  refine ⟨r, fun h0 => ClassGroup.finsetApprox.zero_notMem (RingOfIntegers.basis K)
    AbsoluteValue.absIsAdmissible (by subst h0; exact hr), ?_, q, h⟩
  have : |r| ≤ ∑ r ∈ A, |r| := Finset.single_le_sum (fun i _ => abs_nonneg i) hr
  linarith

/-- **Classes of divisors of one ideal.** Let $T$ be a number as in Hurwitz's division lemma.
Then every class of $\operatorname{Cl}(K)$ contains an ideal of $\mathcal{O}_K$ that divides the
ideal $(T!)$. So $\operatorname{Cl}(K)$ is finite.

In Lean: the integer `M` is the product of Mathlib's finite set of multipliers.

Partial: The number `T!` is left out. The ideal `(M)` stands in place of `(T!)`. -/
@[book "prop:fcls-divisors"]
theorem exists_dvd_in_class :
    ∃ M : ℤ, algebraMap ℤ (𝓞 K) M ≠ 0 ∧
      (∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
        (J : Ideal (𝓞 K)) ∣ Ideal.span {algebraMap ℤ (𝓞 K) M}) ∧
      Finite (ClassGroup (𝓞 K)) := by
  classical
  let bS := RingOfIntegers.basis K
  let adm := AbsoluteValue.absIsAdmissible
  refine ⟨∏ m ∈ ClassGroup.finsetApprox bS adm, m, ClassGroup.prod_finsetApprox_ne_zero bS adm,
    fun C => ?_, inferInstance⟩
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  obtain ⟨J, hIJ, hJ⟩ := ClassGroup.exists_mk0_eq_mk0 bS adm I
  exact ⟨J, hIJ.symm, Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hJ)⟩

end Math3.T2
