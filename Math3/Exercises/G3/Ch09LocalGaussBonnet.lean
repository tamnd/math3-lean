/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch09LocalGaussBonnet`.
-/

namespace Math3.Exercises.G3

open EuclideanGeometry

/-- **Exercise (the exterior angles in Lean).** In the plane, the exterior angles of a triangle add
up to `2π`, which is the turning formula for a triangle. Complete the proof. The lemma
`EuclideanGeometry.angle_add_angle_add_angle_eq_pi` helps. -/
@[book "exr:lgb-lean"]
def LgbLean : Prop :=
  ∀ A B C : EuclideanSpace ℝ (Fin 2), A ≠ B → B ≠ C → C ≠ A →
    (Real.pi - ∠ C A B) + (Real.pi - ∠ A B C) + (Real.pi - ∠ B C A) = 2 * Real.pi

/-- Replace `sorry` by your proof. -/
theorem lgbLean : LgbLean := by
  sorry

end Math3.Exercises.G3
