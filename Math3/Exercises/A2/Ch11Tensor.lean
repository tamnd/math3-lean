/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch11Tensor`.
-/

namespace Math3.Exercises.A2

open scoped TensorProduct Kronecker

/-- **Exercise (the dimension of `ℚ² ⊗ ℚ³`).** State and prove in Lean that
`Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6`. This is part 1 of the exercise in the
book. -/
@[book "exr:tp-lean-finrank"]
def TpLeanFinrank : Prop :=
  Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6

/-- Replace `sorry` by your proof. -/
theorem tpLeanFinrank : TpLeanFinrank := by
  sorry

/-- **Exercise (the trace of a Kronecker product).** Prove
`Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B` for square matrices over a commutative
ring without `Matrix.trace_kronecker`. This is part 2 of the exercise in the book. -/
@[book "exr:tp-lean-trace"]
def TpLeanTrace : Prop :=
  ∀ (R m n : Type) [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix n n R),
    Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B

/-- Replace `sorry` by your proof. -/
theorem tpLeanTrace : TpLeanTrace := by
  sorry

end Math3.Exercises.A2
