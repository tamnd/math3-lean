/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch07LieHochschild

/-!
# A10 Homological Algebra, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch07LieHochschild`. The proof here is complete.
-/

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:lieh-lean`.
An element of the submodule `maxTrivSubmodule` is an invariant element. For
$x \in \mathfrak{g}$ we have $x f(m) = f(xm) = f(0) = 0$. -/
@[book "exr:lieh-lean"]
theorem liehLean : LiehLean := by
  delta LiehLean
  intro R L M N _ _ _ _ _ _ _ _ _ _ _ f m hm
  rw [LieModule.mem_maxTrivSubmodule] at hm ⊢
  intro x
  rw [← LieModuleHom.map_lie, hm x, map_zero]

end Math3.Solutions.A10
