/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Math3.Exercises.G12.Ch02ExponentialMap

/-!
# G12 Lie Groups, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch02ExponentialMap`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:gexp-lean`.
For commuting matrices the binomial theorem holds, and the double series of `e^A e^B` converges
absolutely. In Mathlib this is `Matrix.exp_add_of_commute`; the hypothesis `A * B = B * A` is a
term of the type `Commute A B`. -/
@[book "exr:gexp-lean"]
theorem gexpLean : GexpLean.{u} := by
  delta GexpLean
  intro n _ _ A B h
  exact Matrix.exp_add_of_commute A B h

end Math3.Solutions.G12
