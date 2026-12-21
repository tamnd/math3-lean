/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Math3.T1.Ch08Pell

/-!
# T1 Chapter 9: Diophantine Equations

The statements of Chapter 9 of T1 Elementary Number Theory. A polynomial in `n` unknowns with
integer coefficients is Mathlib's `MvPolynomial (Fin n) ℤ`. Mathlib's `PythagoreanTriple x y z`
is the equation `x * x + y * y = z * z` in integers of any sign, and Fermat's last theorem is
Mathlib's `FermatLastTheorem`.

These statements are not stated here: the part of `thm:dio-pythagorean` on different pairs,
`prop:dio-rational-circle`, `lem:dio-four-minus`, Fermat's right triangle theorem
`thm:dio-right-triangle`, `prop:dio-conic-line`, Legendre's theorem `thm:dio-legendre`,
`prop:dio-mordell-minus-two` and `prop:dio-lebesgue`.
-/

namespace Math3.T1

/-! ### Diophantine equations and Pythagorean triples -/

/-- A solution in integers of the Diophantine equation `f(x₁, …, xₙ) = 0`, for a polynomial `f`
with integer coefficients. -/
@[book "def:dio-diophantine"]
def IsDiophantineSolutionBook {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  MvPolynomial.eval x f = 0

/-- A Pythagorean triple is a triple `(a, b, c)` of positive integers with `a^2 + b^2 = c^2`. -/
@[book "def:dio-pythagorean-triple"]
def IsPythagoreanTripleBook (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2

/-- A Pythagorean triple `(a, b, c)` is primitive if `gcd(a, b) = 1`. -/
@[book "def:dio-primitive"]
def IsPrimitiveTripleBook (a b c : ℕ) : Prop :=
  IsPythagoreanTripleBook a b c ∧ Nat.gcd a b = 1

/-- **Theorem (the primitive triples).** If `x^2 + y^2 = z^2` with `gcd(x, y) = 1`, `x` odd and
`z > 0`, then `x = m^2 - n^2`, `y = 2mn` and `z = m^2 + n^2` for coprime `m ≥ 0` and `n` of
opposite parity.

In Lean: Mathlib's `PythagoreanTriple.coprime_classification'`. -/
@[book "thm:dio-pythagorean"]
theorem primitive_triples {x y z : ℤ} (h : PythagoreanTriple x y z) (hc : Int.gcd x y = 1)
    (hx : x % 2 = 1) (hz : 0 < z) :
    ∃ m n, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧ 0 ≤ m :=
  PythagoreanTriple.coprime_classification' h hc hx hz

/-! ### Descent -/

/-- **Proposition (the principle of descent).** Let `h` assign a natural number to each solution
in `S`. If for every `s ∈ S` there is `s' ∈ S` with `h(s') < h(s)`, then `S` is empty. -/
@[book "prop:dio-descent"]
theorem descent {α : Type*} {S : Set α} (h : α → ℕ) (hS : ∀ s ∈ S, ∃ s' ∈ S, h s' < h s) :
    S = ∅ :=
  Set.eq_empty_of_forall_notMem fun s =>
    (InvImage.wf h wellFounded_lt).induction (C := fun s => s ∉ S) s fun s ih hs => by
      obtain ⟨s', hs', hlt⟩ := hS s hs
      exact ih s' hlt hs'

/-- **Theorem (Fermat).** `x^4 + y^4 = z^2` has no solution with `x` and `y` not zero.

In Lean: Mathlib's `not_fermat_42`. -/
@[book "thm:dio-fermat-four"]
theorem fermat_four {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 4 + y ^ 4 ≠ z ^ 2 :=
  not_fermat_42 hx hy

/-- **Proposition (Fermat's last theorem for `n = 4`).** `x^n + y^n = z^n` has no solution in
positive integers when `4 ∣ n`.

In Lean: Mathlib's `fermatLastTheoremFour` and `FermatLastTheoremFor.mono`. -/
@[book "prop:dio-flt4"]
theorem flt_four_dvd {n : ℕ} (hn : 4 ∣ n) : FermatLastTheoremFor n :=
  fermatLastTheoremFour.mono hn

/-- Fermat's last theorem: for every `n ≥ 3`, `x^n + y^n = z^n` has no solution in positive
integers.

In Lean: Mathlib's `FermatLastTheorem`, a statement and not a theorem. -/
@[book "def:dio-flt"]
abbrev FermatLastTheoremBook : Prop :=
  FermatLastTheorem

end Math3.T1
