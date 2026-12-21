/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# C5 Data Analysis, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch07KMeans`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the midpoint in Lean).** In Lean with Mathlib, prove the identity behind the mean
property of the sum of squares for two numbers `a` and `b` with the midpoint `m = (a + b)/2`: `(a -
c)² + (b - c)² = (a - m)² + (b - m)² + 2 (m - c)²`. So the midpoint gives the least sum of squared
distances to `a` and `b`. The tactic `ring` proves identities of commutative rings. -/
@[book "exr:kmc-lean-midpoint"]
def KmcLeanMidpoint : Prop :=
  ∀ a b c : ℝ, (a - c) ^ 2 + (b - c) ^ 2 =
    (a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2 + 2 * ((a + b) / 2 - c) ^ 2

/-- Replace `sorry` by your proof. -/
theorem kmcLeanMidpoint : KmcLeanMidpoint := by
  sorry

end Math3.Exercises.C5
