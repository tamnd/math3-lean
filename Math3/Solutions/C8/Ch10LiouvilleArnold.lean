/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch10LiouvilleArnold

/-!
# C8 Classical Mechanics, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch10LiouvilleArnold`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:larn-lean`.
Mathlib has the alternative: a subgroup of `ℝ` is dense or cyclic. The hypothesis excludes the
second case. -/
@[book "exr:larn-lean"]
theorem larnLean : LarnLean := by
  delta LarnLean
  intro G h
  exact G.dense_or_isCyclic.resolve_right h

end Math3.Solutions.C8
