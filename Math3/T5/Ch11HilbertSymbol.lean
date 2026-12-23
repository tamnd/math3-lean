/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Math3.Core

/-!
# T5 Local Fields, Chapter 11: Quadratic forms over $\mathbb{Q}_p$ and the Hilbert symbol

This file states the chapter on quadratic forms over $\mathbb{Q}_p$ and the Hilbert symbol.
It covers:

* the isotropic forms;
* the Hilbert symbol;
* the Hasse invariant.

Not stated here: the hyperbolic part of an isotropic form, the values as zeros, Witt's
cancellation and decomposition, the chain lemma, the forms over a finite field and the unit
forms, the symbol as a norm condition, the bimultiplicativity and the formulas for the symbol,
the prescribed symbols, the product of the symbols, the rules for the Hasse invariant, the
values of a binary form, the isotropy and the classification of forms, the invariants that
occur, the anisotropic forms, the quaternion algebras, and the lifting of a congruence. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.T5

/-- **Isotropic, universal, hyperbolic.** Let $Q$ be a nondegenerate quadratic form on $V$.
(1) A *zero* of $Q$ is a vector $x \neq 0$ with $Q(x) = 0$. An **isotropic form** is a form
with a zero. A form with no zero is *anisotropic*. (2) $Q$ *represents* $a \in K^\times$ if
$Q(x) = a$ for some $x \in V$. A **universal form** is a form that represents every element of
$K^\times$. (3) Let $H$ be the form $xy$ on $K^2$. A **hyperbolic form** is a form that is
equivalent to an orthogonal sum $H^m = H \perp \dots \perp H$ of $m \geq 0$ copies of $H$.

In Lean: for a quadratic form `Q` on a vector space `V` over a field `K`. The form is
isotropic if and only if it is not `QuadraticMap.Anisotropic`, see `isIsotropicBook_iff`.

Partial: The universal forms of (2) and the hyperbolic forms of (3) are left out. -/
@[book "def:lqfm-isotropic"]
def IsIsotropicBook {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : Prop :=
  ∃ x : V, x ≠ 0 ∧ Q x = 0

/-- A form is isotropic if and only if it is not anisotropic. -/
theorem isIsotropicBook_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : IsIsotropicBook Q ↔ ¬ Q.Anisotropic :=
  (QuadraticMap.not_anisotropic_iff_exists Q).symm

/-- **Hilbert symbol.** Let $K$ be a local field of characteristic not $2$, or
$K = \mathbb{R}$, or $K = \mathbb{C}$. For $a, b \in K^\times$ the **Hilbert symbol** is
$(a, b) = 1$ if $z^2 = ax^2 + by^2$ has a solution $(x, y, z) \neq (0, 0, 0)$ in $K^3$, and
$(a, b) = -1$ if not. For a place $v$ of $\mathbb{Q}$ and $a, b \in \mathbb{Q}^\times$ we
write $(a, b)_v$ for the symbol in $\mathbb{Q}_v$, where $\mathbb{Q}_\infty = \mathbb{R}$.

In Lean: for any field `K`; the symbol $(a, b)_v$ is the symbol in the completion. -/
@[book "def:lqfm-symbol"]
noncomputable def hilbertSymbolBook {K : Type*} [Field K] (a b : K) : ℤ := by
  classical
  exact if ∃ x y z : K, (x, y, z) ≠ 0 ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 then 1 else -1

/-- **Hasse invariant.** Let $Q \cong \langle a_1, \dots, a_n \rangle$ be a nondegenerate
quadratic form over a local field $K$ of characteristic not $2$. The **Hasse invariant** of
$Q$ is the sign $\varepsilon(Q) = \prod_{i < j}(a_i, a_j)$. For $n = 1$ the product is empty,
and $\varepsilon(Q) = 1$.

In Lean: in terms of the diagonal entries $a_1, \dots, a_n$ of the form. -/
@[book "def:lqfm-hasse"]
noncomputable def hasseInvariantBook {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) : ℤ :=
  ∏ i, ∏ j, if i < j then hilbertSymbolBook (a i) (a j) else 1

end Math3.T5
