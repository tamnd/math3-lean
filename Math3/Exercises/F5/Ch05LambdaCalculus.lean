/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Iterate
import Math3.Core

/-!
# F5 Computability, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch05LambdaCalculus`.
-/

namespace Math3.Exercises.F5

/-- The typed Church numerals over `α`. -/
def Church (α : Type) : Type := (α → α) → α → α

/-- The sum of two Church numerals. -/
def Church.add {α : Type} (m n : Church α) : Church α := fun f x => m f (n f x)

/-- The product of two Church numerals. -/
def Church.mul {α : Type} (m n : Church α) : Church α := fun f => m (n f)

/-- The Church numeral of a natural number. -/
def Church.ofNat {α : Type} : ℕ → Church α
  | 0 => fun _ x => x
  | n + 1 => fun f x => f (Church.ofNat n f x)

/-- **Exercise (Church numerals in Lean).** With `Church α := (α → α) → α → α`, check `2 · 3 = 6`
for the product of two numerals by `rfl`, and prove that
`Church.add (ofNat m) (ofNat n) = ofNat (m + n)`. -/
@[book "exr:lcalc-lean"]
def LcalcLean : Prop :=
  (∀ α : Type, Church.mul (Church.ofNat 2 : Church α) (Church.ofNat 3) = Church.ofNat 6) ∧
    ∀ (α : Type) (m n : ℕ),
      Church.add (Church.ofNat m : Church α) (Church.ofNat n) = Church.ofNat (m + n)

/-- Replace `sorry` by your proof. -/
theorem lcalcLean : LcalcLean := by
  sorry

end Math3.Exercises.F5
