/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Norm
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch01Holomorphic`.
-/

namespace Math3.Exercises.N5

open ComplexConjugate

/-- **Exercise (complex numbers in Lean).** In Mathlib a complex number `z` has the norm `‖z‖`,
the modulus, and the conjugate `conj z`. Prove in Lean that `‖z * w‖ = ‖z‖ * ‖w‖`, that
`‖z + w‖ ≤ ‖z‖ + ‖w‖`, that `z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ)`, and the parallelogram law
`‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2`. -/
@[book "exr:hol-lean"]
def HolLean : Prop :=
  ∀ z w : ℂ, ‖z * w‖ = ‖z‖ * ‖w‖ ∧ ‖z + w‖ ≤ ‖z‖ + ‖w‖ ∧ z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) ∧
    ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2

/-- Replace `sorry` by your proof. -/
theorem holLean : HolLean := by
  sorry

end Math3.Exercises.N5
