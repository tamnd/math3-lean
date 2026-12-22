/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch02SimpleTypes

/-!
# F7 Type Theory, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch02SimpleTypes`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:stlc-lean-numerals`. Each equation holds by unfolding the
definitions, so `rfl` closes it. The function `powStlc` computes `n^m` from numerals at two types.
The term `twoStlc (α := ℕ) twoStlc` has no type: the first numeral expects an argument of the type
`ℕ → ℕ`, and the numeral `twoStlc` has the type `NumStlc ?α`, which is never `ℕ → ℕ`. This is the
fact that `2_o 2_o` has no type. -/
@[book "exr:stlc-lean-numerals"]
theorem stlcLeanNumerals : StlcLeanNumerals :=
  by
    delta StlcLeanNumerals
    exact ⟨rfl, rfl, rfl, rfl⟩

end Math3.Solutions.F7
