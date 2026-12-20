/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch04IntegralFormula`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (Liouville and the fundamental theorem of algebra in Lean).** Prove that an entire
function `f : ℂ → ℂ` with `‖f z‖ ≤ M` for all `z` is constant. Then prove that each complex
polynomial of positive degree has a root, with the Mathlib lemma `Complex.exists_root`. -/
@[book "exr:cif-lean"]
def CifLean : Prop :=
  (∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ M : ℝ, (∀ z, ‖f z‖ ≤ M) → ∀ z w, f z = f w) ∧
    ∀ p : Polynomial ℂ, 0 < p.degree → ∃ z, p.IsRoot z

/-- Replace `sorry` by your proof. -/
theorem cifLean : CifLean := by
  sorry

end Math3.Exercises.N5
