/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch01PrimeSpectrum

/-!
# A7 Commutative Algebra, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch01PrimeSpectrum`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:prsp-lean`.
The term `nilradical_eq_sInf R` is `thm:prsp-nilradical` in Mathlib. -/
@[book "exr:prsp-lean"]
theorem prspLean : PrspLean := by
  delta PrspLean
  intro R _
  exact nilradical_eq_sInf R

end Math3.Solutions.A7
