/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch02LagrangianMechanics`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (the conservation of energy in Lean).** Prove the conservation of energy for `x'' =
-U'(x)` in Lean. Useful facts are `HasDerivAt.add`, `HasDerivAt.pow` and `HasDerivAt.comp`. -/
@[book "exr:lagm-lean"]
def LagmLean : Prop :=
  ∀ (U U' x v : ℝ → ℝ), (∀ q, HasDerivAt U (U' q) q) → (∀ t, HasDerivAt x (v t) t) →
    (∀ t, HasDerivAt v (-U' (x t)) t) →
      ∀ t : ℝ, HasDerivAt (fun s => v s ^ 2 / 2 + U (x s)) 0 t

/-- Replace `sorry` by your proof. -/
theorem lagmLean : LagmLean := by
  sorry

end Math3.Exercises.C8
