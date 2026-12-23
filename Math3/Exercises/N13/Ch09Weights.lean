/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch09Weights`.
-/

universe u

namespace Math3.Exercises.N13

/-- **Exercise (the means of a weight and of its inverse in Lean).** Let $w_1, \dots, w_n > 0$
with $n \ge 1$. Prove in Lean that the product of the means of $w_i$ and of $\frac{1}{w_i}$ is at
least $1$, and that it is $1$ if and only if all $w_i$ are equal. -/
@[book "exr:hwt-lean"]
def HwtLean : Prop :=
  ∀ (ι : Type u) (s : Finset ι), s.Nonempty → ∀ w : ι → ℝ, (∀ i ∈ s, 0 < w i) →
    1 ≤ (∑ i ∈ s, w i) / s.card * ((∑ i ∈ s, (w i)⁻¹) / s.card) ∧
      ((∑ i ∈ s, w i) / s.card * ((∑ i ∈ s, (w i)⁻¹) / s.card) = 1 ↔
        ∀ i ∈ s, ∀ j ∈ s, w i = w j)

/-- Replace `sorry` by your proof. -/
theorem hwtLean : HwtLean.{u} := by
  sorry

end Math3.Exercises.N13
