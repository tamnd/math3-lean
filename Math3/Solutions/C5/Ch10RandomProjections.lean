/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch10RandomProjections

/-!
# C5 Data Analysis, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch10RandomProjections`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open ProbabilityTheory

/-- Solution of the exercise `exr:jll-lean-mgf`. The lemma `mgf_id_gaussianReal` of Mathlib states
the moment generating function of `gaussianReal μ v` as the function `fun t => Real.exp (μ * t + v *
t ^ 2 / 2)`. So a rewrite closes the first goal. For the standard normal law the rewrite leaves
`Real.exp (0 * t + 1 * t ^ 2 / 2) = Real.exp (t ^ 2 / 2)`, up to the cast of `v` to the real
numbers. Then `simp` removes the factors `0` and `1`. -/
@[book "exr:jll-lean-mgf"]
theorem jllLeanMgf : JllLeanMgf :=
  by
    delta JllLeanMgf
    refine ⟨fun μ v t => ?_, fun t => ?_⟩
    · rw [mgf_id_gaussianReal]
    · rw [mgf_id_gaussianReal]
      simp

end Math3.Solutions.C5
