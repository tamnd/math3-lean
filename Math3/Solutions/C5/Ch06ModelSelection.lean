/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch06ModelSelection

/-!
# C5 Data Analysis, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch06ModelSelection`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:msel-lean`. The identity is a polynomial identity in three real
variables, so `ring` proves it. -/
@[book "exr:msel-lean"]
theorem mselLean : MselLean :=
  by
    delta MselLean
    intro y c m
    ring

end Math3.Solutions.C5
