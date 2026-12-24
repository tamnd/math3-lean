/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Math3.Exercises.C4.Ch04LagrangeDuality

/-!
# C4 Optimization, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch04LagrangeDuality`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:ldual-lean-weak`.
`ciInf_le` bounds the infimum by the value at `x`, and
`λ g(x) ≤ 0` because `λ ≥ 0` and `g(x) ≤ 0`. -/
@[book "exr:ldual-lean-weak"]
theorem ldualLeanWeak : LdualLeanWeak := by
  delta LdualLeanWeak
  intro f g lam x hlam hx hb
  exact (ciInf_le hb x).trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hlam hx])

end Math3.Solutions.C4
