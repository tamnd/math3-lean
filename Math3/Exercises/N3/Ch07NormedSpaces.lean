/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Basic
import Math3.Core

/-!
# N3 Real Analysis, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch07NormedSpaces`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (normed spaces in Lean).** Mathlib writes `E →L[ℝ] F` for the bounded linear maps,
which it calls continuous linear maps, and `‖T‖` for the operator norm. Prove in Lean the bound
`‖T x‖ ≤ ‖T‖ ‖x‖`, the bound `‖T‖ ≤ M` when `‖T x‖ ≤ M ‖x‖` for all `x` and `M ≥ 0`, the bound
`‖S T‖ ≤ ‖S‖ ‖T‖`, and that an absolutely convergent series in a Banach space converges. -/
@[book "exr:nsp-lean"]
def NspLean : Prop :=
  ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G],
    (∀ (T : E →L[ℝ] F) (x : E), ‖T x‖ ≤ ‖T‖ * ‖x‖) ∧
    (∀ (T : E →L[ℝ] F) (M : ℝ), 0 ≤ M → (∀ x, ‖T x‖ ≤ M * ‖x‖) → ‖T‖ ≤ M) ∧
    (∀ (S : F →L[ℝ] G) (T : E →L[ℝ] F), ‖S.comp T‖ ≤ ‖S‖ * ‖T‖) ∧
    (CompleteSpace E → ∀ x : ℕ → E, Summable (fun k => ‖x k‖) → Summable x)

/-- Replace `sorry` by your proof. -/
theorem nspLean : NspLean := by
  sorry

end Math3.Exercises.N3
