/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Math3.Core

/-!
# T5 Local Fields, Chapter 3: Hensel's lemma

This file states the chapter on Hensel's lemma. It covers:

* Newton's method over `ℤ_p`: a root near an approximate root, and its uniqueness;
* elements near `1` are `m`-th powers in `ℤ_p`;
* primitive zeros of forms;
* henselian local rings.

Not stated here: Hensel's lemma for factorizations, coprime reductions and resultants, the
uniqueness of the lift, the largest coefficient of an irreducible polynomial, the roots of
unity of order prime to `p`, Hensel's lemma in several unknowns and with a resultant, the
compactness argument for congruences, the lifting of smooth zeros, the forms of the henselian
property, the algebraic `p`-adic integers and the bound for the coefficients of a factor. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial

namespace Math3.T5

/-- **Newton's method.** Let $K$ be complete, $f \in \mathcal{O}[x]$ and $a \in \mathcal{O}$
with $\lvert f(a) \rvert < \lvert f'(a) \rvert^2$. Then $f(x)$ has exactly one root
$\xi \in \mathcal{O}$ with $\lvert \xi - a \rvert < \lvert f'(a) \rvert$. It satisfies
$\lvert f'(\xi) \rvert = \lvert f'(a) \rvert$.

In Lean: for `K = ℚ_p` and `𝒪 = ℤ_[p]`, from Mathlib's `hensels_lemma`. Partial: the value of
$\lvert \xi - a \rvert$, the general complete field and the bound for Newton's sequence are
left out. -/
@[book "prop:lhen-newton"]
theorem lhen_newton {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (a : ℤ_[p])
    (h : ‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2) :
    ∃ ξ : ℤ_[p], f.eval ξ = 0 ∧ ‖ξ - a‖ < ‖f.derivative.eval a‖ ∧
      ‖f.derivative.eval ξ‖ = ‖f.derivative.eval a‖ ∧
      ∀ z, f.eval z = 0 → ‖z - a‖ < ‖f.derivative.eval a‖ → z = ξ := by
  simpa only [coe_aeval_eq_eval] using
    hensels_lemma (F := f) (a := a) (by simpa only [coe_aeval_eq_eval] using h)

/-- **Elements near $1$ are powers.** Let $K$ be complete, and let $m \geq 1$ be an integer
that is not $0$ in $K$. If $\lvert u - 1 \rvert < \lvert m \rvert^2$, then there is exactly
one $v \in K$ with $v^m = u$ and $\lvert v - 1 \rvert < \lvert m \rvert$.

In Lean: for `u` in `ℤ_[p]`, with `v` in `ℤ_[p]`, from `hensels_lemma` for `x^m - u` at `1`.
Partial: the value of $\lvert v - 1 \rvert$ and the openness of the group of `m`-th powers
are left out. -/
@[book "prop:lhen-powers"]
theorem lhen_powers {p : ℕ} [Fact p.Prime] (m : ℕ) (u : ℤ_[p])
    (h : ‖u - 1‖ < ‖(m : ℤ_[p])‖ ^ 2) :
    ∃ v : ℤ_[p], v ^ m = u ∧ ‖v - 1‖ < ‖(m : ℤ_[p])‖ ∧
      ∀ w : ℤ_[p], w ^ m = u → ‖w - 1‖ < ‖(m : ℤ_[p])‖ → w = v := by
  have he : (X ^ m - C u : ℤ_[p][X]).eval 1 = 1 - u := by simp
  have hd : (X ^ m - C u : ℤ_[p][X]).derivative.eval 1 = m := by simp [derivative_X_pow]
  obtain ⟨z, hz, hzd, -, hu⟩ := lhen_newton (X ^ m - C u) 1 (by rwa [he, hd, norm_sub_rev])
  rw [hd] at hzd hu
  refine ⟨z, ?_, hzd, fun w hw hw1 => hu w (by simp [hw]) hw1⟩
  simpa [sub_eq_zero] using hz

/-- **Primitive zeros.** A point $a = (a_1, \dots, a_n) \in \mathcal{O}^n$ is primitive if
some $a_i$ is a unit. Let $f \in \mathcal{O}[x_1, \dots, x_n]$ be a form, that is, a
homogeneous polynomial of degree at least $1$. A **primitive zero of a form** is a primitive
point $a$ with $f(a) = 0$.

In Lean: for any commutative ring `A` in place of `𝒪`. -/
@[book "def:lhen-primitive"]
def IsPrimitiveZeroBook {A : Type*} [CommRing A] {n : ℕ} (f : MvPolynomial (Fin n) A)
    (a : Fin n → A) : Prop :=
  (∃ d, 1 ≤ d ∧ f.IsHomogeneous d) ∧ (∃ i, IsUnit (a i)) ∧ MvPolynomial.eval a f = 0

/-- **Henselian rings.** Let $A$ be a commutative local ring with maximal ideal $\mathfrak{m}$
and residue field $k$. It is a **henselian ring** if for every monic $f \in A[x]$ each simple
root of $\bar f$ in $k$ is the reduction of a root of $f$ in $A$.

In Lean: Mathlib's `HenselianLocalRing A`, which asks this for a root `a₀` of `f` modulo
`𝔪` with `f'(a₀)` a unit. By `HenselianLocalRing.TFAE` this is the form of the book with roots
in the residue field. Partial: the henselian absolute values are left out. -/
@[book "def:lhen-henselian"]
abbrev IsHenselianBook (A : Type*) [CommRing A] : Prop :=
  HenselianLocalRing A

/-- A complete ring is henselian: Mathlib's instance `IsAdicComplete.henselianRing`, here for
`ℤ_[p]` and its maximal ideal. -/
theorem padicInt_henselian (p : ℕ) [Fact p.Prime] :
    HenselianRing ℤ_[p] (IsLocalRing.maximalIdeal ℤ_[p]) :=
  inferInstance

end Math3.T5
