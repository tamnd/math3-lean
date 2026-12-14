/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S1 Chapter 9: How many is a hundred?

The hundred chart has ten rows of ten numbers. Row `r` (from 0, at the top) and column `c`
(from 0, at the left) hold the number `10 * r + c + 1`.
-/

namespace Math3.S1

/-- The number in row `r` and column `c` of the hundred chart, counting the rows and the columns
from 0: row 0 holds 1 to 10, row 1 holds 11 to 20, and so on. -/
def hundredChart (r c : ℕ) : ℕ :=
  10 * r + c + 1

/-- **Proposition (Ten more on the chart).** On the hundred chart, the number right below a
number is ten more. The number right above a number is ten less. -/
@[book "prop:add-ten"]
theorem add_ten (r c : ℕ) :
    hundredChart (r + 1) c = hundredChart r c + 10 ∧
      hundredChart r c = hundredChart (r + 1) c - 10 := by
  unfold hundredChart
  omega

end Math3.S1
