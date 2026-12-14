/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# S11 Chapter 9: Word problems into equations

The meeting time of two people who move toward each other. At the time `t` the first one has
gone `v * t` from its start, and the second one is at `d - w * t`. They meet when the two
places are the same.
-/

namespace Math3.S11

/-- **Proposition (Meeting time).** Two people start at the same time, a distance $d$ apart, and
move toward each other at the steady speeds $v$ and $w$, with $v + w > 0$. Then they meet after
the time $t = \frac{d}{v + w}$. -/
@[book "prop:wor-meet"]
theorem meet_time {d v w : ℝ} (h : 0 < v + w) (t : ℝ) :
    v * t = d - w * t ↔ t = d / (v + w) := by
  rw [eq_div_iff h.ne']
  constructor <;> intro h' <;> linear_combination h'

end Math3.S11
