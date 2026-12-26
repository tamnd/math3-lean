/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of C3 Numerical Linear Algebra. Each exercise is
a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch10ArnoldiLanczos`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (the Ritz values of two Lanczos steps).** In Lean with Mathlib, prove that
$\det(T - \theta I) = 0$ for $T = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and
$\theta \in \{1, 3\}$. These are the Ritz values of two Lanczos steps. -/
@[book "exr:arn-lean-det"]
def ArnLeanDet : Prop :=
  ∀ θ : ℝ, θ = 1 ∨ θ = 3 → (!![(2 : ℝ), 1; 1, 2] - θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0

/-- Replace `sorry` by your proof. -/
theorem arnLeanDet : ArnLeanDet := by
  sorry

end Math3.Exercises.C3
