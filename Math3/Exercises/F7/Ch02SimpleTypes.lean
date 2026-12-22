/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch02SimpleTypes
import Math3.Core

/-!
# F7 Type Theory, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch02SimpleTypes`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (Church numerals in Lean).** In Lean the type `NumStlc α` is `(α → α) → α → α`, the
numerals `2` and `4` with an implicit type are `twoStlc` and `fourStlc`, and `numStlc n` is the
numeral of the natural number `n`. The function `powStlc m n` is `m n`, for `m` at the type `α → α`
and `n` at the type `α`. Prove by `rfl` that `2` at the type `ℕ → ℕ` applied to `2` is `4`, that
`powStlc` sends the numerals `3` and `2` to `8` and the numerals `2` and `3` to `9`, and that
`twoStlc` is the numeral of `2`. Then try `twoStlc (α := ℕ) twoStlc`, and explain the error with the
section on weak normalization. -/
@[book "exr:stlc-lean-numerals"]
def StlcLeanNumerals : Prop :=
  twoStlc (α := ℕ → ℕ) twoStlc = (fourStlc : NumStlc ℕ) ∧
    powStlc (numStlc 3) (numStlc 2) = (numStlc 8 : NumStlc ℕ) ∧
    powStlc (numStlc 2) (numStlc 3) = (numStlc 9 : NumStlc ℕ) ∧
    (twoStlc : NumStlc ℕ) = numStlc 2

/-- Replace `sorry` by your proof. -/
theorem stlcLeanNumerals : StlcLeanNumerals := by
  sorry

end Math3.Exercises.F7
