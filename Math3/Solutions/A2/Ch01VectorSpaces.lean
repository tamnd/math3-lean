/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch01VectorSpaces

/-!
# A2 Advanced Linear Algebra, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch01VectorSpaces`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- Solution of the exercise `exr:fld-lean-zmod5`: each part is a finite check, done by
`decide`. -/
@[book "exr:fld-lean-zmod5"]
theorem fldLeanZmod5 : FldLeanZmod5 := by
  unfold FldLeanZmod5
  decide

end Math3.Solutions.A2
