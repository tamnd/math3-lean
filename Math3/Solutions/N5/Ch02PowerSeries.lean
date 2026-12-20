/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Math3.Exercises.N5.Ch02PowerSeries

/-!
# N5 Complex Analysis, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch02PowerSeries`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:cps-lean`. The period `2πi` gives the period `n 2πi` by
`Function.Periodic.int_mul`. The other two parts are `Complex.exp_eq_one_iff` and
`Complex.log_exp`; the hypotheses of `Complex.log_exp` are the two bounds of the strip. -/
@[book "exr:cps-lean"]
theorem cpsLean : CpsLean :=
  ⟨fun z n => (Complex.exp_periodic.int_mul n) z, fun _ => Complex.exp_eq_one_iff,
    fun _ h1 h2 => Complex.log_exp h1 h2⟩

end Math3.Solutions.N5
