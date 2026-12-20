/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch12ConstantCurvature

/-!
# G3 Curves and Surfaces, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch12ConstantCurvature`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Math3.Exercises.G3

/-- Solution of the exercise `exr:ccs-lean`: the upper bound uses the upper bounds of `a` and `d`
and the lower bounds of `b` and `c`, and the lower bound uses the other four hypotheses, so
`linarith` gives both. The half-angle formula is `Real.sin_two_mul` at `x/2`. -/
@[book "exr:ccs-lean"]
theorem ccsLean : CcsLean := by
  intro a b c d ha ha' hb hb' hc hc' hd hd'
  refine ⟨by linarith, by linarith, fun x => ?_⟩
  rw [← Real.sin_two_mul]
  ring_nf

end Math3.Solutions.G3
