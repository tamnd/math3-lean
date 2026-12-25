/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.MvPolynomial.Groebner
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch13GroebnerBases`.
-/

namespace Math3.Exercises.A7

open scoped MonomialOrder

universe w

/-- **Exercise (the division algorithm in Lean).** Prove `thm:grob-division` in Lean with Mathlib.
There `m.degree f` is the exponent of the leading monomial of `f` for the monomial order `m`, and it
is `0` for `f = 0`. The symbol `≼[m]` compares exponents in the order `m`, and `≤` on exponents
means that one monomial divides the other. -/
@[book "exr:grob-lean"]
def GrobLean : Prop :=
  ∀ (F σ : Type*) [Field F] (m : MonomialOrder.{_, w} σ) (s : ℕ)
    (b : Fin s → MvPolynomial σ F), (∀ i, b i ≠ 0) → ∀ f : MvPolynomial σ F,
      ∃ (q : Fin s → MvPolynomial σ F) (r : MvPolynomial σ F),
        f = ∑ i, q i * b i + r ∧
        (∀ i, m.degree (b i * q i) ≼[m] m.degree f) ∧
        ∀ c ∈ r.support, ∀ i, ¬ m.degree (b i) ≤ c

/-- Replace `sorry` by your proof. -/
theorem grobLean : GrobLean := by
  sorry

end Math3.Exercises.A7
