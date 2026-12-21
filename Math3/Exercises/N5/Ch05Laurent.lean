/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Trigonometric
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch05Laurent`.
-/

namespace Math3.Exercises.N5

open Filter Topology

/-- **Exercise (a removable singularity in Lean).** Mathlib's
`Complex.differentiableOn_update_limUnder_of_bddAbove` is Riemann's theorem: if `f` is complex
differentiable on `s \ {c}`, `s` is a neighbourhood of `c` and `‖f‖` is bounded there, then `f`,
with its limit as the value at `c`, is complex differentiable on `s`. Use it, with the bound
`Complex.sin_bound`, to prove that `sin z / z`, with this value at `0`, is complex
differentiable on the unit disc. -/
@[book "exr:laur-lean"]
def LaurLean : Prop :=
  DifferentiableOn ℂ
    (Function.update (fun z : ℂ => Complex.sin z / z) 0
      (limUnder (𝓝[≠] 0) fun z : ℂ => Complex.sin z / z))
    (Metric.ball 0 1)

/-- Replace `sorry` by your proof. -/
theorem laurLean : LaurLean := by
  sorry

end Math3.Exercises.N5
