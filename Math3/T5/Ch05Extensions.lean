/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.GroupTheory.Index
import Math3.Core

/-!
# T5 Local Fields, Chapter 5: Extensions of local fields

This file states the chapter on extensions of local fields. It covers:

* norms on a vector space of finite dimension over a complete field;
* the extension of an absolute value to an algebraic extension, by the spectral norm;
* conjugate elements have the same absolute value;
* the ramification index and the defect;
* the Newton polygon;
* Krasner's lemma;
* the completion of an algebraically closed field, and the field `ℂ_p`.

Not stated here: the closed subfields, the theorem `n = ef` and the normalized absolute values,
the towers, the sides of the Newton polygon and their roots, the factors for each slope, the
polygon of a product, the roots on one side, the continuity of the roots, the near polynomials,
the number fields that are dense in a local field, the places over a place, the local degrees
and norms, the Galois group and the places, and the series without a limit in the algebraic
closure of `ℚ_p`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial IntermediateField

namespace Math3.T5

/-- **Norms in finite dimension.** Let $K$ be a complete valued field and $V$ a vector space
over $K$ of finite dimension. Then every two norms on $V$ are equivalent, and $V$ is complete
for each norm.

In Lean: two norms on the same space are two normed spaces `E` and `F` with a linear
isomorphism `e`, and the norms are equivalent when `e` is continuous both ways. From Mathlib's
`LinearMap.continuous_of_finiteDimensional` and `FiniteDimensional.completeSpace`.

Partial: The case of a trivial absolute value on `K` is left out, since Lean asks that `K` is a
nontrivially normed field. -/
@[book "thm:lext-norms"]
theorem lext_norms {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] (e : E ≃ₗ[K] F) :
    Continuous e ∧ Continuous e.symm ∧ CompleteSpace E :=
  ⟨e.toLinearMap.continuous_of_finiteDimensional,
    e.symm.toLinearMap.continuous_of_finiteDimensional, FiniteDimensional.completeSpace K E⟩

/-- **Extension of an absolute value.** Let $K$ be complete with a nonarchimedean absolute
value, and let $L$ be an extension of $K$ of finite degree $n$. Then
$\lvert a \rvert = \lvert N_{L/K}(a) \rvert^{1/n}$ for $a \in L$ is the only absolute value
on $L$ that extends the one of $K$. It is nonarchimedean, and $L$ is complete. The valuation
ring $\mathcal{O}_L$ is the integral closure of $\mathcal{O}_K$ in $L$.

In Lean: for an algebraic extension `L`, the absolute value is Mathlib's `spectralNorm K L`. Stated:
each absolute value on `L` that extends the one of `K` is the spectral norm, the spectral norm
extends the one of `K`, it is multiplicative and nonarchimedean, and it is the root of the norm of
the constant coefficient of the minimal polynomial. From Mathlib's
`spectralNorm_unique_field_norm_ext`, `spectralNorm_extends`, `spectralAlgNorm_mul`,
`isNonarchimedean_spectralNorm` and `spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow`.

Partial: The completeness of `L` and the integral closure are left out. -/
@[book "thm:lext-extension"]
theorem lext_extension {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    (∀ f : AbsoluteValue L ℝ, (∀ x : K, f (algebraMap K L x) = ‖x‖) →
        ∀ y, f y = spectralNorm K L y) ∧
      (∀ x : K, spectralNorm K L (algebraMap K L x) = ‖x‖) ∧
      (∀ x y : L, spectralNorm K L (x * y) = spectralNorm K L x * spectralNorm K L y) ∧
      IsNonarchimedean (spectralNorm K L) ∧
      ∀ y : L, spectralNorm K L y =
        ‖(minpoly K y).coeff 0‖ ^ (1 / (minpoly K y).natDegree : ℝ) :=
  ⟨fun _ hf y => spectralNorm_unique_field_norm_ext hf y, fun x => spectralNorm_extends x,
    fun x y => spectralAlgNorm_mul x y, isNonarchimedean_spectralNorm,
    fun y => spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := L) y⟩

/-- **The algebraic closure.** Let $K$ be complete and nonarchimedean, and let $\bar K$ be an
algebraic closure of $K$. (1) There is exactly one absolute value on $\bar K$ that extends the
one of $K$. (2) Let $M$ and $M'$ be fields between $K$ and $\bar K$, and let
$\sigma \colon M \to M'$ be a homomorphism that is the identity on $K$. Then
$\lvert \sigma(x) \rvert = \lvert x \rvert$ for all $x \in M$. In particular, conjugate
elements over $K$ have the same absolute value. (3) If the valuation of $K$ is discrete and
$v = v_K$ on $K$, then $v(\bar K^\times) = \mathbb{Q}$.

In Lean: for algebraic extensions `L` and `L'` with the spectral norms. Part 1 from Mathlib's
`spectralNorm_unique_field_norm_ext`, part 2 from `minpoly.algHom_eq`.

Partial: Part 3 is left out. -/
@[book "cor:lext-conjugates"]
theorem lext_conjugates {K L L' : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Field L']
    [Algebra K L'] :
    (∀ f : AbsoluteValue L ℝ, (∀ x : K, f (algebraMap K L x) = ‖x‖) →
        ∀ y, f y = spectralNorm K L y) ∧
      ∀ (σ : L →ₐ[K] L') (x : L), spectralNorm K L' (σ x) = spectralNorm K L x := by
  refine ⟨fun _ hf y => spectralNorm_unique_field_norm_ext hf y, fun σ x => ?_⟩
  unfold spectralNorm
  rw [minpoly.algHom_eq σ σ.toRingHom.injective x]

/-- The absolute values of the units of `K` in an extension `L`, as a homomorphism to the
units of `ℝ`. -/
noncomputable def absUnitsHomBook {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue L ℝ) : Kˣ →* ℝˣ where
  toFun x := Units.mk0 (v (algebraMap K L x)) (v.pos (by simp)).ne'
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

/-- **Ramification index and residue degree.** Let $L$ be an extension of a nonarchimedean
valued field $K$, with an absolute value that extends the one of $K$. The **ramification
index of an extension** $L/K$ is the index $e = e(L/K)$ of the group $\lvert K^\times \rvert$
in $\lvert L^\times \rvert$. The **residue degree of an extension** $L/K$ is
$f = f(L/K) = [\ell : k]$, the degree of the residue fields.

In Lean: the index of the image of `Kˣ` in the image of `Lˣ` under `v`, as a relative index of
subgroups of `ℝˣ`.

Partial: The residue degree is left out. -/
@[book "def:lext-ef"]
noncomputable def ramificationIndexBook (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (v : AbsoluteValue L ℝ) : ℕ :=
  (absUnitsHomBook (K := K) v).range.relIndex (absUnitsHomBook (K := L) v).range

/-- **Defect.** Let $K$ be a nonarchimedean valued field, and let $L$ be an extension of finite
degree $n$ such that the absolute value of $K$ has exactly one extension to $L$. The **defect
of an extension** $L/K$ is the number $\frac{n}{ef}$. The extension has no defect if this
number is $1$.

In Lean: the number `n / (e * f)` for the degree `n`, the ramification index `e` and the
residue degree `f`. -/
@[book "def:lext-defect"]
def defectBook (n e f : ℕ) : ℚ :=
  n / (e * f)

/-- **Newton polygon.** The **Newton polygon** of $g(x)$ is the lower border of the convex
hull of the points $(i, v(a_i))$ with $a_i \neq 0$. It is the graph of the largest convex
function $h$ on $[0, n]$ with $h(i) \leq v(a_i)$ for all $i$. Its *sides* are the maximal
segments of the graph. A side has a *slope* and a *length*, which is the length of its
projection to the horizontal axis.

In Lean: the function `h`, for a valuation `v : K → ℝ`. A point of the convex hull over `t` is on a
segment between two of the points, so `h t` is the infimum of the heights over `t` of these
segments.

Partial: The sides, the slopes and the lengths are left out. -/
@[book "def:lext-newton-polygon"]
noncomputable def newtonPolygonBook {K : Type*} [Field K] (v : K → ℝ) (g : K[X]) (t : ℝ) : ℝ :=
  sInf {y | ∃ i ∈ g.support, ∃ j ∈ g.support, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    t = s * i + (1 - s) * j ∧ y = s * v (g.coeff i) + (1 - s) * v (g.coeff j)}

/-- **Krasner's lemma.** Let $K$ be complete and nonarchimedean, and let $a, b \in \bar K$
with $a$ separable over $K$. Suppose that $\lvert b - a \rvert < \lvert a' - a \rvert$ for
all conjugates $a' \neq a$ of $a$ over $K$. Then $K(a) \subseteq K(b)$.

In Lean: in an algebraic extension `L` of `K` with a norm that extends the one of `K`, in
which the minimal polynomial of `a` splits. The conclusion is `a ∈ K⟮b⟯`. From Mathlib's
`IsKrasner.krasner` and the instance `IsKrasner.of_completeSpace`. -/
@[book "thm:lext-krasner"]
theorem lext_krasner {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
    {a b : L} (ha : (minpoly K a).Separable) (hs : ((minpoly K a).map (algebraMap K L)).Splits)
    (h : ∀ a' : L, IsConjRoot K a a' → a ≠ a' → ‖a - b‖ < ‖a - a'‖) : a ∈ K⟮b⟯ :=
  IsKrasner.krasner ha hs (Algebra.IsAlgebraic.isAlgebraic b).isIntegral h

/-- **Completion of an algebraically closed field.** Let $M$ be an algebraically closed field
with a nonarchimedean absolute value. Then its completion $\hat M$ is algebraically closed.

In Lean: for a complete field `L` with an ultrametric norm and a dense algebraically closed
subfield `M`, from Mathlib's `IsAlgClosed.of_denseRange`. Partial: only in characteristic
`0`. -/
theorem lext_complex {M L : Type*} [Field M] [IsAlgClosed M] [NontriviallyNormedField L]
    [CompleteSpace L] [CharZero L] [IsUltrametricDist L] [Algebra M L]
    (h : DenseRange (algebraMap M L)) : IsAlgClosed L :=
  IsAlgClosed.of_denseRange h

/-- **The field $\mathbb{C}_p$.** The field $\mathbb{C}_p$ of **p-adic complex numbers** is the
completion of $\bar{\mathbb{Q}}_p$ for its absolute value.

In Lean: Mathlib's `PadicComplex p`, the completion of `PadicAlgCl p`. -/
@[book "def:lext-complex"]
abbrev PadicComplexBook (p : ℕ) [Fact p.Prime] : Type :=
  PadicComplex p

/-- The field `ℂ_p` is algebraically closed, from Mathlib's `PadicComplex.isAlgClosed`. -/
theorem padicComplexBook_isAlgClosed (p : ℕ) [Fact p.Prime] :
    IsAlgClosed (PadicComplexBook p) :=
  inferInstance

end Math3.T5
