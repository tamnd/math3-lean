/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch09ClassicalIteration`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (the optimal SOR parameter lies in `[1, 2)`).** In Lean with Mathlib, prove that
$1 \le 2/(1 + \sqrt{1 - \rho^{2}}) < 2$ for every real $\rho$ with $0 \le \rho < 1$. So
$\omega_{\mathrm{opt}}$ lies in the range where SOR can converge. -/
@[book "exr:cit-lean-omega"]
def CitLeanOmega : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → 1 ≤ 2 / (1 + √(1 - ρ ^ 2)) ∧ 2 / (1 + √(1 - ρ ^ 2)) < 2

/-- Replace `sorry` by your proof. -/
theorem citLeanOmega : CitLeanOmega := by
  sorry

end Math3.Exercises.C3
