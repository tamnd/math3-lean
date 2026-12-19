/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch02OpenSets

/-!
# N2 Multivariable Calculus, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch02OpenSets`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:top-compact-lean`: the space is proper, so closed balls are
compact by `isCompact_closedBall`, and a closed and bounded set is compact by
`Metric.isCompact_of_isClosed_isBounded`. -/
@[book "exr:top-compact-lean"]
theorem topCompactLean : TopCompactLean :=
  ⟨fun a r => isCompact_closedBall a r, fun _ hK hb => Metric.isCompact_of_isClosed_isBounded hK hb⟩

end Math3.Solutions.N2
