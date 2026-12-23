/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.TuringMachine.Computable
import Math3.Core

/-!
# F5 Computability, Chapter 14: exercises

The Lean form of the Lean exercise of Chapter 14 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch14Time`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (polynomial time in Lean).** Show that the identity on `Bool` is computable in
polynomial time with `Turing.idComputableInPolyTime`, and that its time bound is the constant
polynomial `1`. -/
@[book "exr:pnp-lean"]
def PnpLean : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime Computability.encodeBool Computability.encodeBool id) ∧
    (Turing.idComputableInPolyTime Computability.encodeBool).time = 1

/-- Replace `sorry` by your proof. -/
theorem pnpLean : PnpLean := by
  sorry

end Math3.Exercises.F5
