/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFounded
import Math3.Exercises.D11.Ch04Extremal

/-!
# D11 Olympiad Combinatorics, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of D11 Olympiad Combinatorics, stated in
`Math3.Exercises.D11.Ch04Extremal`. Each proof here is complete.
-/

namespace Math3.Solutions.D11

open Math3.Exercises.D11

/-- Solution of the exercise `exr:xtr-lean`: `Finset.exists_max_image` with the identity gives
the largest element, and `WellFounded.min` of `<` on `ℕ` gives the least element. -/
@[book "exr:xtr-lean"]
theorem xtrLean : XtrLean := by
  refine ⟨fun s hs => s.exists_max_image id hs, fun s hs => ?_⟩
  refine ⟨wellFounded_lt.min s hs, wellFounded_lt.min_mem s hs, fun n hn => ?_⟩
  exact not_lt.1 (wellFounded_lt.not_lt_min s hs hn)

end Math3.Solutions.D11
