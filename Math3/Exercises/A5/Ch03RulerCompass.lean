/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Prime.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch03RulerCompass`.
-/

namespace Math3.Exercises.A5

/-- **Exercise (3 does not divide a power of 2 in Lean).** Prove in Lean that $3$ does not
divide $2^n$. -/
@[book "exr:rcc-lean-power-of-two"]
def RccLeanPowerOfTwo : Prop :=
  ∀ n : ℕ, ¬3 ∣ 2 ^ n

/-- Replace `sorry` by your proof. -/
theorem rccLeanPowerOfTwo : RccLeanPowerOfTwo := by
  sorry

end Math3.Exercises.A5
