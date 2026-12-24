/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Math3.Core

/-!
# G4 Manifolds, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch10DeRham`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (`H⁰` in Lean).** A function with derivative `0` on a connected open set is
constant. In Mathlib this is `IsOpen.is_const_of_deriv_eq_zero`. Prove with it that `f x = f y` for
two points `x` and `y` of an open preconnected set `s` on which `f` is differentiable with the
derivative `0`. -/
@[book "exr:drc-lean"]
def DrcLean : Prop :=
  ∀ (f : ℝ → ℝ) (s : Set ℝ), IsOpen s → IsPreconnected s → DifferentiableOn ℝ f s →
    (∀ x ∈ s, deriv f x = 0) → ∀ x y, x ∈ s → y ∈ s → f x = f y

/-- Replace `sorry` by your proof. -/
theorem drcLean : DrcLean := by
  sorry

end Math3.Exercises.G4
