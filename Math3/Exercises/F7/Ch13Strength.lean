/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch13Strength
import Math3.Core

/-!
# F7 Type Theory, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch13Strength`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (ZFSet and the inaccessible universe).** In Lean with Mathlib, run `#check ZFSet` and
`#check @Cardinal.IsInaccessible.univ`. Read the universe levels in the output: in which universe
does `ZFSet.{u}` live, and which cardinal does the theorem say is inaccessible? Prove with Mathlib
that `Cardinal.univ.{0, 1}` is inaccessible and is the cardinal of `Cardinal.{0}`, and relate it to
`κ₀`.

In Lean: the commands `#check` are left out; the universe of `ZFSet.{0}` is stated as a type `T :
Type 1` equal to it, and the relation to `κ₀` is left out. -/
@[book "exr:tstr-lean-zfset"]
def TstrLeanZfset : Prop :=
  (∃ T : Type 1, T = ZFSet.{0}) ∧ Cardinal.IsInaccessible Cardinal.univ.{0, 1} ∧
    Cardinal.mk Cardinal.{0} = Cardinal.univ.{0, 1}

/-- Replace `sorry` by your proof. -/
theorem tstrLeanZfset : TstrLeanZfset := by
  sorry

end Math3.Exercises.F7
