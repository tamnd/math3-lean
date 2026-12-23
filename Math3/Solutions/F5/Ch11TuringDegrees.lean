/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch11TuringDegrees

/-!
# F5 Computability, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of F5 Computability, stated in
`Math3.Exercises.F5.Ch11TuringDegrees`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

open scoped Computability

/-- Solution of the exercise `exr:tdeg-lean`. A partial recursive function is reducible to every
function, by `partrec_iff_forall_turingReducible`, so `f ≤ᵀ g` and `g ≤ᵀ f`. -/
@[book "exr:tdeg-lean"]
theorem tdegLean : TdegLean := by
  delta TdegLean
  intro f g hf hg
  exact And.intro (partrec_iff_forall_turingReducible.1 hf g)
    (partrec_iff_forall_turingReducible.1 hg f)

end Math3.Solutions.F5
