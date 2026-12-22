/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Math3.Exercises.F6.Ch12Sheaves

/-!
# F6 Category Theory, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch12Sheaves`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory TopologicalSpace Opposite Math3.Exercises.F6

/-- Solution of the exercise `exr:shv-lean`. Mathlib's `TopCat.Sheaf.eq_of_locally_eq` has
this statement. -/
@[book "exr:shv-lean"]
theorem shvLean : ShvLean :=
  fun F _ U s t h => F.eq_of_locally_eq U s t h

end Math3.Solutions.F6
