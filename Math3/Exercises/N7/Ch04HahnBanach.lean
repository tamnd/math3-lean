/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch04HahnBanach`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (norming functionals in Lean).** In Lean with Mathlib, let `E` be a real normed
space. Prove that each `x : E` with `x ≠ 0` has a functional `g : StrongDual ℝ E` with `‖g‖ = 1` and
`g x = ‖x‖`, as in `thm:hahn-norming`. Then prove that two different points `x ≠ y` have a
functional `g` with `g x ≠ g y`, as in `cor:hahn-separates-points`. -/
@[book "exr:hahn-lean"]
def HahnLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (∀ x : E, x ≠ 0 → ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ g x = ‖x‖) ∧
      ∀ x y : E, x ≠ y → ∃ g : StrongDual ℝ E, g x ≠ g y

/-- Replace `sorry` by your proof. -/
theorem hahnLean : HahnLean := by
  sorry

end Math3.Exercises.N7
