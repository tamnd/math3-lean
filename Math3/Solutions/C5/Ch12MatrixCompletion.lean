/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch12MatrixCompletion

/-!
# C5 Data Analysis, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch12MatrixCompletion`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:mcp-lean-rank`. The Mathlib theorem holds over each ordered field,
so it applies to `ℝ`. -/
@[book "exr:mcp-lean-rank"]
theorem mcpLeanRank : McpLeanRank :=
  by
    delta McpLeanRank
    intro m n _ _ X
    exact Matrix.rank_transpose_mul_self X

end Math3.Solutions.C5
