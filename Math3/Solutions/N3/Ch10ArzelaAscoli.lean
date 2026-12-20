/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Math3.Exercises.N3.Ch10ArzelaAscoli

/-!
# N3 Real Analysis, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch10ArzelaAscoli`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:asc-lean`. The parts are `LipschitzWith.uniformEquicontinuous`,
`Real.lipschitzWith_sin` and `BoundedContinuousFunction.arzela_ascoli`. -/
@[book "exr:asc-lean"]
theorem ascLean : AscLean :=
  ⟨fun _ f K h => LipschitzWith.uniformEquicontinuous f K h,
    LipschitzWith.uniformEquicontinuous _ 1 fun _ => Real.lipschitzWith_sin,
    fun _ _ _ _ _ s hs A h hA => BoundedContinuousFunction.arzela_ascoli s hs A h hA⟩

end Math3.Solutions.N3
