/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch03CompleteSpaces

/-!
# N3 Real Analysis, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch03CompleteSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:cmpl-closed-lean`. The interval is closed, by `isClosed_Icc`, and
`ℝ` is complete. -/
@[book "exr:cmpl-closed-lean"]
theorem cmplClosedLean : CmplClosedLean :=
  ⟨fun _ _ _ _ hs => ⟨hs.isComplete, hs.completeSpace_coe⟩, isClosed_Icc.isComplete⟩

end Math3.Solutions.N3
