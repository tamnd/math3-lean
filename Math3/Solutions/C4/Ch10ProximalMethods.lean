/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.UnitInterval
import Math3.Exercises.C4.Ch10ProximalMethods

/-!
# C4 Optimization, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch10ProximalMethods`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:prox-lean-projicc`.
Mathlib has this bound as `Set.abs_projIcc_sub_projIcc`;
it is proved there from `Set.coe_projIcc` and the bounds of `max` and `min`. -/
@[book "exr:prox-lean-projicc"]
theorem proxLeanProjicc : ProxLeanProjicc := by
  delta ProxLeanProjicc
  intro a b h x y
  exact Set.abs_projIcc_sub_projIcc h

end Math3.Solutions.C4
