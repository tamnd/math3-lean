/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch02LinearModels

/-!
# C5 Data Analysis, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch02LinearModels`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open scoped InnerProductSpace

/-- Solution of the exercise `exr:linm-lean`. The lemma
`Submodule.sub_starProjection_mem_orthogonal` gives the first part, and applied to `w ∈ K` it gives
the second. -/
@[book "exr:linm-lean"]
theorem linmLean : LinmLean :=
  by
    delta LinmLean
    intro E _ _ K _ y
    exact ⟨K.sub_starProjection_mem_orthogonal y,
      fun w hw => K.sub_starProjection_mem_orthogonal y w hw⟩

end Math3.Solutions.C5
