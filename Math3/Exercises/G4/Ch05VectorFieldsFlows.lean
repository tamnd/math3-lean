/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.VectorField
import Math3.Core

/-!
# G4 Manifolds, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch05VectorFieldsFlows`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (the bracket is antisymmetric).** In Mathlib, `VectorField.lieBracket ℝ V W x` is the
bracket of two vector fields `V` and `W` on a normed space. Prove in Lean that the bracket on
`ℝ × ℝ` is antisymmetric. -/
@[book "exr:vff-lean"]
def VffLean : Prop :=
  ∀ (V W : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ),
    VectorField.lieBracket ℝ V W x = -VectorField.lieBracket ℝ W V x

/-- Replace `sorry` by your proof. -/
theorem vffLean : VffLean := by
  sorry

end Math3.Exercises.G4
