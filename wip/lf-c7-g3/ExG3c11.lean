/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch11MinimalSurfaces`.
-/

namespace Math3.Exercises.G3

open Real

/-- **Exercise (the catenary in Lean).** The proof that the catenoid is minimal checks that the
catenary solves `ρρ'' = 1 + ρ'^2` with the identity `cosh^2 - sinh^2 = 1`, which is
`Real.cosh_sq_sub_sinh_sq` in Mathlib. Complete the proof of the identity and of the formula for
`ρ'`. The first part is `ρρ''` written out, since `ρ'' = cosh(z/a)/a`. -/
@[book "exr:msf-lean"]
def MsfLean : Prop :=
  ∀ a z : ℝ, a ≠ 0 →
    a * Real.cosh (z / a) * (Real.cosh (z / a) / a) = 1 + Real.sinh (z / a) ^ 2 ∧
      deriv (fun t => a * Real.cosh (t / a)) z = Real.sinh (z / a)

/-- Replace `sorry` by your proof. -/
theorem msfLean : MsfLean := by
  sorry

end Math3.Exercises.G3
