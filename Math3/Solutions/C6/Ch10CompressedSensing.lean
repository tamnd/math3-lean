/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch10CompressedSensing

/-!
# C6 Signal Processing, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch10CompressedSensing`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:cpsr-lean`. Mathlib knows when the determinant of a Vandermonde
matrix is not `0`. So any `4` of the columns `(1, t i, t i^2, t i^3)` are independent, different
`2`-sparse vectors have different data, and Prony's method finds them from these `4` numbers. -/
@[book "exr:cpsr-lean"]
theorem cpsrLean : CpsrLean := by
  delta CpsrLean
  intro t ht
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ht

end Math3.Solutions.C6
