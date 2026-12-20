/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Exercises.N4.Ch08SturmLiouville

/-!
# N4 Ordinary Differential Equations, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch08SturmLiouville`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Real Math3.Exercises.N4

/-- Solution of the exercise `exr:strm-lean`. The derivative of `t ↦ nπt` is `nπ`, from
`hasDerivAt_id'` and `HasDerivAt.const_mul`. The chain rule in the form `HasDerivAt.sin` and
`HasDerivAt.cos` gives the two derivatives, and `ring` matches the forms. The values at `0` and
`1` follow from `Real.sin_zero` and `Real.sin_nat_mul_pi`. -/
@[book "exr:strm-lean"]
theorem strmLean : StrmLean := by
  have h : ∀ n t : ℝ, HasDerivAt (fun t => n * π * t) (n * π) t := fun n t => by
    convert (hasDerivAt_id' t).const_mul (n * π) using 1
    ring
  refine ⟨fun n t => ?_, fun n t => ?_, fun n => ⟨?_, ?_⟩⟩
  · convert (h n t).sin using 1
    ring
  · convert (h n t).cos.const_mul (n * π) using 1
    ring
  · rw [mul_zero, sin_zero]
  · rw [mul_one, sin_nat_mul_pi]

end Math3.Solutions.N4
