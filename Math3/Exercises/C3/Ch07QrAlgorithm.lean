/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch07QrAlgorithm`.
-/

namespace Math3.Exercises.C3

open Matrix

/-- **Exercise (the QR algorithm keeps the trace).** Prove in Lean that
$\operatorname{tr}(Q^{\mathsf T} A Q) = \operatorname{tr} A$ for $Q$ in `Matrix.orthogonalGroup`,
using `Matrix.trace_mul_comm` and `Matrix.mem_orthogonalGroup_iff'`. So the QR algorithm keeps
the trace. -/
@[book "exr:qra-lean-trace"]
def QraLeanTrace : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (Q : Matrix.orthogonalGroup n ℝ),
    ((Q : Matrix n n ℝ)ᵀ * A * Q).trace = A.trace

/-- Replace `sorry` by your proof. -/
theorem qraLeanTrace : QraLeanTrace := by
  sorry

end Math3.Exercises.C3
