/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Math3.Exercises.C3.Ch11Gmres

/-!
# C3 Numerical Linear Algebra, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch11Gmres`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:gmr-lean`.
Write `1 - z / 2 = -(z - 2) / 2`, so that its norm is `‖z - 2‖ / 2 ≤ 1 / 2`, and take the
`k`-th power of both sides. -/
@[book "exr:gmr-lean"]
theorem gmrLean : GmrLean := by
  delta GmrLean
  intro z k hz
  have h1 : (1 : ℂ) - z / 2 = -(z - 2) / 2 := by ring
  have h2 : ‖(1 : ℂ) - z / 2‖ ≤ 1 / 2 := by
    rw [h1, Complex.norm_div, Complex.norm_neg', Complex.norm_two]
    linarith
  rw [Complex.norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 k

end Math3.Solutions.C3
