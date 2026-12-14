/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# S11 Chapter 8: Equations with fractions and brackets

Cross-multiplication: two fractions with denominators other than 0 are equal exactly when the
cross products are equal.
-/

namespace Math3.S11

/-- **Proposition (Cross-multiplication).** Let $a$, $b$, $c$ and $d$ be numbers with $b \ne 0$
and $d \ne 0$. Then $\frac{a}{b} = \frac{c}{d}$ is true exactly when $ad = bc$ is true. -/
@[book "prop:fra-cross"]
theorem div_eq_div_iff_cross {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c := by
  rw [div_eq_div_iff hb hd, mul_comm c b]

end Math3.S11
