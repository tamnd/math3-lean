/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch01NewtonTwoBody`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (a central force has no torque, in Lean).** In Mathlib, `crossProduct x y` is the
cross product of `x y : Fin 3 → ℝ`, bilinear in `x` and `y`, and `cross_self` says `crossProduct x x
= 0`. Prove the step `x × (c x) = 0` of `prop:nwtn-central-planar`. -/
@[book "exr:nwtn-lean-torque"]
def NwtnLeanTorque : Prop :=
  ∀ (x : Fin 3 → ℝ) (c : ℝ), crossProduct x (c • x) = 0

/-- Replace `sorry` by your proof. -/
theorem nwtnLeanTorque : NwtnLeanTorque := by
  sorry

end Math3.Exercises.C8
