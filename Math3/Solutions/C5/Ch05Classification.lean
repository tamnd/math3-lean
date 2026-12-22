/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch05Classification

/-!
# C5 Data Analysis, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch05Classification`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:clf-lean-sigmoid`. Mathlib has the identity as `Real.sigmoid_neg`.
-/
@[book "exr:clf-lean-sigmoid"]
theorem clfLeanSigmoid : ClfLeanSigmoid :=
  by
    delta ClfLeanSigmoid
    intro x
    exact Real.sigmoid_neg x

end Math3.Solutions.C5
