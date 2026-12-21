/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Iso
import Math3.Exercises.F6.Ch01Categories

/-!
# F6 Category Theory, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch01Categories`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:cat-lean-iso-mono`. Compose both sides of `g ≫ f = h ≫ f` with
`inv f` on the right. Then `f ≫ inv f = 𝟙 X` gives `g = h`. -/
@[book "exr:cat-lean-iso-mono"]
theorem catLeanIsoMono : CatLeanIsoMono := by
  intro C _ X Y Z f _ g h w
  simpa using congrArg (· ≫ inv f) w

end Math3.Solutions.F6
