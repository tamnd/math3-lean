/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch03HilbertTransform`.
-/

namespace Math3.Exercises.N13

/-- **Exercise (an identity of three fractions in Lean).** Prove in Lean that for distinct real
$x, y, z$
$\frac{1}{(x - y)(y - z)} + \frac{1}{(y - z)(z - x)} + \frac{1}{(z - x)(x - y)} = 0$.
How does this identity lead to the term $2 H(f \, Hf)$ of the square of a Hilbert transform? -/
@[book "exr:hht-lean"]
def HhtLean : Prop :=
  ∀ x y z : ℝ, x ≠ y → y ≠ z → z ≠ x →
    1 / ((x - y) * (y - z)) + 1 / ((y - z) * (z - x)) + 1 / ((z - x) * (x - y)) = 0

/-- Replace `sorry` by your proof. -/
theorem hhtLean : HhtLean := by
  sorry

end Math3.Exercises.N13
