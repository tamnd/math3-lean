/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch08ImageProcessing

/-!
# C6 Signal Processing, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch08ImageProcessing`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:imgp-lean`. The lemma `Real.exp_add` turns the product into one
exponential. This belongs to the converse, which is easy: the Gaussian is a product, and it
depends only on `x^2 + y^2`. The theorem says that nothing else has both properties. -/
@[book "exr:imgp-lean"]
theorem imgpLean : ImgpLean := by
  delta ImgpLean
  intro x y
  rw [← Real.exp_add]
  congr 1
  ring

end Math3.Solutions.C6
