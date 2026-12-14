/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S11 Chapter 1: Letters for numbers

The trick of the chapter: think of a number, double it, add 6, halve the result and take away the
number. A letter stands for the number, and one computation shows the answer for every number.
-/

namespace Math3.S11

/-- **Proposition (The trick gives 3).** Think of a number, double it, add 6, halve the result,
and take away the number you thought of. The answer is 3 for every starting number. -/
@[book "prop:let-trick"]
theorem trick_gives_three (x : ℝ) : (2 * x + 6) / 2 - x = 3 := by
  ring

end Math3.S11
