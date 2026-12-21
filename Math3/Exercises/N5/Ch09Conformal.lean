/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch09Conformal`.
-/

namespace Math3.Exercises.N5

open Metric Set

/-- **Exercise (the Schwarz lemma in Lean).** Mathlib states the Schwarz lemma as
`Complex.norm_le_norm_of_mapsTo_ball`. State the Schwarz lemma for the unit disc: if `f` is
complex differentiable on `ball 0 1`, maps it into `closedBall 0 1`, and `f 0 = 0`, then
`‖f z‖ ≤ ‖z‖` for `‖z‖ < 1`, and `‖f'(0)‖ ≤ 1`. Prove it with this lemma and with
`Complex.norm_deriv_le_one_of_mapsTo_ball`. -/
@[book "exr:conf-lean"]
def ConfLean : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (closedBall 0 1) →
    f 0 = 0 → (∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1

/-- Replace `sorry` by your proof. -/
theorem confLean : ConfLean := by
  sorry

end Math3.Exercises.N5
