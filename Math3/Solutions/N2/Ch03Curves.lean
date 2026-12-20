/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch03Curves

/-!
# N2 Multivariable Calculus, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch03Curves`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:cur-circle-lean`: the derivatives of the two coordinates are
`Real.hasDerivAt_cos` and `Real.hasDerivAt_sin`, and `HasDerivAt.prodMk` puts them together. The
speed is `1` by `Real.sin_sq_add_cos_sq`. -/
@[book "exr:cur-circle-lean"]
theorem curCircleLean : CurCircleLean := fun t =>
  ⟨(Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t), by
    rw [neg_sq]
    exact Real.sin_sq_add_cos_sq t⟩

end Math3.Solutions.N2
