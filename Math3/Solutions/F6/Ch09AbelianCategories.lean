/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Math3.Exercises.F6.Ch09AbelianCategories

/-!
# F6 Category Theory, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch09AbelianCategories`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:abc-lean`. For `a b : Z ⟶ X` with `a ≫ f = b ≫ f`, the
difference `a - b` has `(a - b) ≫ f = a ≫ f - b ≫ f = 0`, so `a - b = 0` and `a = b`. Mathlib
has this result as `Preadditive.mono_of_cancel_zero`. -/
@[book "exr:abc-lean"]
theorem abcLean : AbcLean := by
  intro C _ _ X Y f h
  constructor
  intro Z a b w
  have hz : (a - b) ≫ f = 0 := by rw [Preadditive.sub_comp, w, sub_self]
  exact sub_eq_zero.mp (h _ hz)

end Math3.Solutions.F6
