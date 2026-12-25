/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch12Distributions

/-!
# N7 Functional Analysis, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch12Distributions`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:lcvx-lean`.
The lemmas `map_add_le_add` and `map_zero` hold for each class of subadditive maps that send `0` to
`0`, and `Seminorm` is such a class. -/
@[book "exr:lcvx-lean"]
theorem lcvxLean : LcvxLean := by
  delta LcvxLean
  intro E _ _ p
  exact ⟨fun x y => map_add_le_add p x y, map_zero p⟩

end Math3.Solutions.N7
