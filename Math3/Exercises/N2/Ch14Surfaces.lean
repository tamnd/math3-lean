/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 14: exercises

The Lean form of the exercises of Chapter 14 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch14Surfaces`.
-/

namespace Math3.Exercises.N2

open Matrix

/-- **Exercise (the cross product in Lean).** Prove, for vectors `u v : Fin 3 → ℝ`:
1. `v × u = -(u × v)` and `u · (u × v) = 0`;
2. `(u × v) · (u × v) = (u · u)(v · v) - (u · v)^2`;
3. `u × v ≠ 0` exactly when `u` and `v` are linearly independent.

Use `cross_anticomm`, `dot_self_cross`, `cross_dot_cross` and
`crossProduct_ne_zero_iff_linearIndependent`. -/
@[book "exr:surf-cross-lean"]
def SurfCrossLean : Prop :=
  (∀ u v : Fin 3 → ℝ, v ⨯₃ u = -(u ⨯₃ v) ∧ u ⬝ᵥ (u ⨯₃ v) = 0) ∧
  (∀ u v : Fin 3 → ℝ, (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) ∧
  (∀ u v : Fin 3 → ℝ, u ⨯₃ v ≠ 0 ↔ LinearIndependent ℝ ![u, v])

/-- Replace `sorry` by your proof. -/
theorem surfCrossLean : SurfCrossLean := by
  sorry

end Math3.Exercises.N2
