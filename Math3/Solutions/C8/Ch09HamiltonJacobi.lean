/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch09HamiltonJacobi

/-!
# C8 Classical Mechanics, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch09HamiltonJacobi`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:hjac-lean`.
The lemma needs three facts: `f` is integrable on the interval, `f` is measurable near `x`, and `f`
is continuous at `x`. All follow from the continuity of `f`. -/
@[book "exr:hjac-lean"]
theorem hjacLean : HjacLean := by
  delta HjacLean
  intro f hf x
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

end Math3.Solutions.C8
