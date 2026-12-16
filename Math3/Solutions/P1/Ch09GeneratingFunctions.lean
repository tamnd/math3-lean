/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch09GeneratingFunctions

/-!
# P1 Probability, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:gf-lean-mgf-normal`. The theorem
`ProbabilityTheory.mgf_gaussianReal` is the statement. The variance `v` is in `NNReal`. -/
@[book "exr:gf-lean-mgf-normal"]
theorem gfLeanMgfNormal : Math3.Exercises.P1.GfLeanMgfNormal.{u} :=
  fun _ _ _ _ _ _ hX t => mgf_gaussianReal hX t

end Math3.Solutions.P1
