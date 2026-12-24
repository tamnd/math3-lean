/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch01ConvexSets

/-!
# C4 Optimization, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch01ConvexSets`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:cvxs-lean-inter`.
`Set.ext` and `simp` give the equality. Each half-plane is convex by
`convex_halfSpace_ge` or `convex_halfSpace_le`, and `Convex.inter` gives the second part. -/
@[book "exr:cvxs-lean-inter"]
theorem cvxsLeanInter : CvxsLeanInter := by
  delta CvxsLeanInter
  have e : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
    ext p
    simp [and_assoc]
  refine ⟨e, ?_⟩
  rw [e]
  refine Convex.inter (Convex.inter ?_ ?_) ?_
  · exact convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0
  · exact convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  · exact convex_halfSpace_le ((LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ)).isLinear 1

end Math3.Solutions.C4
