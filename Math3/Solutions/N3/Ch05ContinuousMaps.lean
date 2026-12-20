/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch05ContinuousMaps

/-!
# N3 Real Analysis, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch05ContinuousMaps`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:mcont-lean`. The last part is one direction of
`Metric.continuous_iff`. -/
@[book "exr:mcont-lean"]
theorem mcontLean : McontLean :=
  fun _ _ _ _ => ⟨fun _ => continuous_id.dist continuous_const, continuous_dist,
    fun _ _ hf => hf.continuous, fun _ hf => Metric.continuous_iff.mp hf⟩

end Math3.Solutions.N3
