/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Algebra.OpenSubgroup
import Math3.Exercises.G12.Ch03ClosedSubgroups

/-!
# G12 Lie Groups, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch03ClosedSubgroups`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:gsub-lean`.
Each point `g` outside `H` has the open neighborhood `g H`, and `g H` does not meet `H`. So the
complement of `H` is open. In Mathlib this is `Subgroup.isClosed_of_isOpen`. -/
@[book "exr:gsub-lean"]
theorem gsubLean : GsubLean.{u} := by
  delta GsubLean
  intro G _ _ _ H h
  exact H.isClosed_of_isOpen h

end Math3.Solutions.G12
