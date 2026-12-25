/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.WeakDual
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch07WeakTopologies`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the theorem of Banach and Alaoglu in Lean).** In Lean with Mathlib, let `E` be a
real normed space. Prove that the closed unit ball of the dual is compact in the weak-star topology,
as in `thm:wtop-alaoglu`. Use `WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 1`. -/
@[book "exr:wtop-lean"]
def WtopLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)

/-- Replace `sorry` by your proof. -/
theorem wtopLean : WtopLean := by
  sorry

end Math3.Exercises.N7
