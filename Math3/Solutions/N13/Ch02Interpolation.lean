/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.MeanInequalities
import Math3.Exercises.N13.Ch02Interpolation

/-!
# N13 Harmonic Analysis, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch02Interpolation`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- Solution of the exercise `exr:hip-lean`.
This is the inequality of the weighted geometric and arithmetic means for two numbers, with the
weights `1 - θ` and `θ`, which is Mathlib's `Real.geom_mean_le_arith_mean2_weighted`. The chapter
uses it through Hölder's inequality, whose proof adds this inequality over all points. It also
shows that the bound `M₀ ^ (1 - θ) * M₁ ^ θ` of the Riesz-Thorin theorem is never larger than
`(1 - θ) M₀ + θ M₁`. -/
@[book "exr:hip-lean"]
theorem hipLean : HipLean := by
  delta HipLean
  intro a b θ ha hb h0 h1
  exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0 ha hb (sub_add_cancel 1 θ)

end Math3.Solutions.N13
