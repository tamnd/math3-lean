/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.TuringMachine.Tape
import Math3.Core

/-!
# F5 Computability, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch02TuringMachines`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (tapes in Lean).** Mathlib defines tapes as `Turing.Tape Γ` and moves as
`Turing.Tape.move`. Prove that moving left and then right gives back the same tape, with
`Turing.Tape.move_left_right`, and that moving right and then left does too. -/
@[book "exr:turm-lean"]
def TurmLean : Prop :=
  ∀ {Γ : Type} [Inhabited Γ] (T : Turing.Tape Γ),
    (T.move .left).move .right = T ∧ (T.move .right).move .left = T

/-- Replace `sorry` by your proof. -/
theorem turmLean : TurmLean := by
  sorry

end Math3.Exercises.F5
