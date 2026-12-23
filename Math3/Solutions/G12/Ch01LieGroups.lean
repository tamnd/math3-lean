/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Math3.Exercises.G12.Ch01LieGroups

/-!
# G12 Lie Groups, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch01LieGroups`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:gliea-lean`.
Both sides expand into two products, and the factors `g⁻¹ * g` in the middle cancel. For matrix
groups this is the statement that `Ad(g)` respects brackets. -/
@[book "exr:gliea-lean"]
theorem glieaLean : GlieaLean.{u} := by
  delta GlieaLean
  intro n _ _ g X Y
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]

end Math3.Solutions.G12
