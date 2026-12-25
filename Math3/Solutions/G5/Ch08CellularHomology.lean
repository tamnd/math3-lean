/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch08CellularHomology

/-!
# G5 Algebraic Topology, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch08CellularHomology`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

open Module

/-- Solution of the exercise `exr:cell-lean-rank-nullity`.
The first part is Mathlib's `LinearMap.finrank_range_add_finrank_ker`. For the second part, the
dimension of `W` is the dimension of the quotient plus the dimension of the image, and `omega`
does the arithmetic. -/
@[book "exr:cell-lean-rank-nullity"]
theorem cellLeanRankNullity : CellLeanRankNullity := by
  delta CellLeanRankNullity
  refine ⟨fun V W _ _ _ _ _ f => LinearMap.finrank_range_add_finrank_ker f, ?_⟩
  intro V W _ _ _ _ _ _ f
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  omega

end Math3.Solutions.G5
