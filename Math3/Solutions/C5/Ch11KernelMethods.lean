/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch11KernelMethods

/-!
# C5 Data Analysis, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch11KernelMethods`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:krn-lean-gram`. The matrix is the Gram matrix of the vectors
`φ(xᵢ)`, so `Matrix.posSemidef_gram` applies to the composite map `φ ∘ x`. -/
@[book "exr:krn-lean-gram"]
theorem krnLeanGram : KrnLeanGram :=
  by
    delta KrnLeanGram
    intro X E _ _ φ n x
    exact Matrix.posSemidef_gram ℝ (φ ∘ x)

end Math3.Solutions.C5
