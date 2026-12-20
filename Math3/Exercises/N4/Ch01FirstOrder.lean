/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch01FirstOrder`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (first-order equations in Lean).** `HasDerivAt g a t` says that `g` has the
derivative `a` at `t`. Prove in Lean that `t ↦ e^{2t}` has the derivative `2 e^{2t}` at each `t`,
that it has the value `1` at `0`, that `t ↦ c e^{2t}` solves `y' = 2y` for each constant `c`, and
that the product `e^{-t} e^t` has the derivative `0` at each `t`. -/
@[book "exr:foe-lean"]
def FoeLean : Prop :=
  (∀ t : ℝ, HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t) ∧
    Real.exp (2 * 0) = 1 ∧
    (∀ c t : ℝ, HasDerivAt (fun s => c * Real.exp (2 * s)) (2 * (c * Real.exp (2 * t))) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s) * Real.exp s) 0 t)

/-- Replace `sorry` by your proof. -/
theorem foeLean : FoeLean := by
  sorry

end Math3.Exercises.N4
