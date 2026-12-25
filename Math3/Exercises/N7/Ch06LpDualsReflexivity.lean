/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.DoubleDual
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch06LpDualsReflexivity`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the embedding into the bidual in Lean).** In Lean with Mathlib, let `E` be a real
normed space. The canonical embedding into the bidual is `NormedSpace.inclusionInDoubleDual ℝ E`.
Prove that it keeps the norm of each `x : E`, as in `prop:hahn-bidual-isometry`, and that it is one
to one. -/
@[book "exr:refl-lean"]
def ReflLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (∀ x : E, ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ = ‖x‖) ∧
      Function.Injective (NormedSpace.inclusionInDoubleDual ℝ E)

/-- Replace `sorry` by your proof. -/
theorem reflLean : ReflLean := by
  sorry

end Math3.Exercises.N7
