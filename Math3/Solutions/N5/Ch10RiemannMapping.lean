/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Math3.Exercises.N5.Ch10RiemannMapping

/-!
# N5 Complex Analysis, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch10RiemannMapping`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Filter BoundedContinuousFunction Math3.Exercises.N5

/-- Solution of the exercise `exr:rmt-lean`. The values of the functions in `A` lie in the
compact disc `closedBall 0 R`, so `BoundedContinuousFunction.arzela_ascoli` applies. The second
part is `TendstoLocallyUniformlyOn.differentiableOn`. -/
@[book "exr:rmt-lean"]
theorem rmtLean : RmtLean :=
  ⟨fun _ _ _ A R hR H => BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 R)
      (isCompact_closedBall 0 R) A (fun f x hf => mem_closedBall_zero_iff.2 (hR f hf x)) H,
    fun _ _ _ hU hu hg => hg.differentiableOn (Eventually.of_forall hu) hU⟩

end Math3.Solutions.N5
