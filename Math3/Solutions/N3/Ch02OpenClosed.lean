/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Math3.Exercises.N3.Ch02OpenClosed

/-!
# N3 Real Analysis, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch02OpenClosed`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:mtop-closed-lean`. The ball is closed by
`Metric.isClosed_closedBall`, and the limit lies in `s` by `IsClosed.mem_of_tendsto`. -/
@[book "exr:mtop-closed-lean"]
theorem mtopClosedLean : MtopClosedLean :=
  fun _ _ => ⟨fun _ _ => Metric.isClosed_closedBall,
    fun _ _ _ hs hx ha => hs.mem_of_tendsto ha (Filter.Eventually.of_forall hx)⟩

end Math3.Solutions.N3
