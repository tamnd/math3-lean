/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 15: exercises

The Lean form of the exercises of Chapter 15 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch15Probability`.
-/

namespace Math3.Exercises.D1

/-- The expectation `∑ ω, p ω * X ω` of a random variable `X` for the weights `p`, as in the
exercise. -/
def dpExpect {Ω : Type} [Fintype Ω] (p : Ω → ℚ) (X : Ω → ℚ) : ℚ :=
  ∑ ω, p ω * X ω

/-- **Exercise (linearity in Lean).** Model a finite probability space in Lean as a type `Ω` with
`[Fintype Ω]` and a weight function `p : Ω → ℚ`, and define
`expect p X = ∑ ω, p ω * X ω`.

1. Prove `expect p (X + Y) = expect p X + expect p Y`.
2. Prove `expect p (fun ω => c * X ω) = c * expect p X`.
3. For `A : Finset Ω`, prove that the expectation of the indicator
   `fun ω => if ω ∈ A then 1 else 0` is `∑ ω ∈ A, p ω`.
4. Which of the three proofs uses the conditions `p ≥ 0` and `∑ p = 1`?

In Lean: the expectation is `dpExpect`. Part 4 is a question in words. The statement below has no
condition on `p`, and that is its answer: none of the three proofs uses them. -/
@[book "exr:dp-lean-linearity"]
def DpLeanLinearity : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (p X Y : Ω → ℚ) (c : ℚ) (A : Finset Ω),
    dpExpect p (X + Y) = dpExpect p X + dpExpect p Y ∧
    dpExpect p (fun ω => c * X ω) = c * dpExpect p X ∧
    dpExpect p (fun ω => if ω ∈ A then 1 else 0) = ∑ ω ∈ A, p ω

/-- Replace `sorry` by your proof. -/
theorem dpLeanLinearity : DpLeanLinearity := by
  sorry

end Math3.Exercises.D1
