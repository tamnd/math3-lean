/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Math3.Core

/-!
# G4 Manifolds, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch02TangentSpaces`.
-/

namespace Math3.Exercises.G4

open scoped Manifold

/-- **Exercise (the differential of the identity in Lean).** Prove in Lean that the differential
`mfderiv` of the identity of `ℝ` at `0` is the identity. -/
@[book "exr:tgt-lean"]
def TgtLean : Prop :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 = ContinuousLinearMap.id ℝ ℝ

/-- Replace `sorry` by your proof. -/
theorem tgtLean : TgtLean := by
  sorry

end Math3.Exercises.G4
