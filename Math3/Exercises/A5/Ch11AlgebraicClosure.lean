/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Math3.Core

/-!
# A5 Galois Theory, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch11AlgebraicClosure`.
-/

namespace Math3.Exercises.A5

/-- **Exercise (a Liouville number is transcendental in Lean).** In Mathlib,
`liouvilleNumber m` is $\sum_{i \geq 0} m^{-i!}$. Prove in Lean that `liouvilleNumber 10` is
transcendental over $\mathbb{Z}$. -/
@[book "exr:aclo-lean"]
def AcloLean : Prop :=
  Transcendental ℤ (liouvilleNumber 10)

/-- Replace `sorry` by your proof. -/
theorem acloLean : AcloLean := by
  sorry

end Math3.Exercises.A5
