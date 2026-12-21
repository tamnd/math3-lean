/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Math3.Exercises.N5.Ch08Harmonic

/-!
# N5 Complex Analysis, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch08Harmonic`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:harm-lean`. The difference `u - w` is harmonic by
`InnerProductSpace.HarmonicOnNhd.sub`, so its circle average is its value `u c - w c` at the
centre. -/
@[book "exr:harm-lean"]
theorem harmLean : HarmLean :=
  fun _ _ _ _ hu hw => (hu.sub hw).circleAverage_eq

end Math3.Solutions.N5
