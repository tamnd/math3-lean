/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch09CompactFredholm

/-!
# N7 Functional Analysis, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch09CompactFredholm`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:fred-lean`.
`HasEigenvalue` is stated for the linear map underlying `T`, which the coercion `(T : End ℂ X)`
produces. A point of the resolvent set is a point outside the spectrum, so this is part 1 of
`thm:fred-spectrum`. -/
@[book "exr:fred-lean"]
theorem fredLean : FredLean := by
  delta FredLean
  intro X _ _ _ T hT c hc
  exact hT.hasEigenvalue_or_mem_resolventSet hc

end Math3.Solutions.N7
