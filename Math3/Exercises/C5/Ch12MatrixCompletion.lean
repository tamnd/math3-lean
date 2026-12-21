/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Math3.Core

/-!
# C5 Data Analysis, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch12MatrixCompletion`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the rank of the Gram matrix in Lean).** In Lean with Mathlib, prove that the Gram
matrix `XᵀX` of a real matrix `X` has the rank of `X`. This is why the eigenvalues of `AᵀA` count
the singular values that are not zero. Mathlib has the fact as `Matrix.rank_transpose_mul_self`. -/
@[book "exr:mcp-lean-rank"]
def McpLeanRank : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (X : Matrix m n ℝ), (X.transpose * X).rank = X.rank

/-- Replace `sorry` by your proof. -/
theorem mcpLeanRank : McpLeanRank := by
  sorry

end Math3.Exercises.C5
