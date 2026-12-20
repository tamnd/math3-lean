/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch14Surfaces

/-!
# N2 Multivariable Calculus, Chapter 14: solutions

The solutions of the Lean exercises of Chapter 14 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch14Surfaces`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Matrix Math3.Exercises.N2

/-- Solution of the exercise `exr:surf-cross-lean`: the first part is `cross_anticomm` and
`dot_self_cross`. The second part is `cross_dot_cross` with `v · u = u · v`. The third part is
`crossProduct_ne_zero_iff_linearIndependent`. -/
@[book "exr:surf-cross-lean"]
theorem surfCrossLean : SurfCrossLean := by
  refine ⟨fun u v => ⟨(cross_anticomm u v).symm, dot_self_cross u v⟩, fun u v => ?_,
    fun u v => crossProduct_ne_zero_iff_linearIndependent⟩
  rw [cross_dot_cross, dotProduct_comm v u, sq]

end Math3.Solutions.N2
