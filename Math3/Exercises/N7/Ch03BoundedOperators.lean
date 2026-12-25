/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch03BoundedOperators`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the bound of the operator norm in Lean).** In Lean with Mathlib, let `E` and `F` be
real normed spaces and `T : E →L[ℝ] F`. Prove `‖T x‖ ≤ ‖T‖ * ‖x‖`, the defining bound of the
operator norm. Then prove the same bound for a functional `f : StrongDual ℝ E` of `def:bop-dual`. -/
@[book "exr:bop-lean"]
def BopLean : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F],
    (∀ (T : E →L[ℝ] F) (x : E), ‖T x‖ ≤ ‖T‖ * ‖x‖) ∧
      ∀ (f : StrongDual ℝ E) (x : E), ‖f x‖ ≤ ‖f‖ * ‖x‖

/-- Replace `sorry` by your proof. -/
theorem bopLean : BopLean := by
  sorry

end Math3.Exercises.N7
