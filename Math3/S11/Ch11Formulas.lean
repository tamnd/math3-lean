/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# S11 Chapter 11: Formulas: solving for one letter

To change the subject of a formula is to solve it for another letter. Both forms are true for
the same numbers, as long as no step divides by 0.
-/

namespace Math3.S11

/-- **Proposition (Change the subject of y = ax + b).** Let $a$, $b$, $x$, $y$ be numbers with
$a \ne 0$. Then $y = ax + b$ is true exactly when $x = \frac{y - b}{a}$ is true. -/
@[book "prop:for-linear-subject"]
theorem eq_mul_add_iff {a b x y : ℝ} (ha : a ≠ 0) : y = a * x + b ↔ x = (y - b) / a := by
  rw [eq_div_iff ha]
  constructor <;> intro h <;> linear_combination -h

/-- **Proposition (Change the subject of v = d/t).** Let $d$, $v$, $t$ be numbers with
$t \ne 0$ and $v \ne 0$. Then $v = \frac{d}{t}$ is true exactly when $t = \frac{d}{v}$ is
true. -/
@[book "prop:for-divide-subject"]
theorem eq_div_iff_eq_div {d v t : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) : v = d / t ↔ t = d / v := by
  rw [eq_div_iff ht, eq_div_iff hv, mul_comm]

end Math3.S11
