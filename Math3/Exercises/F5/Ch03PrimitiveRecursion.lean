/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Ackermann
import Math3.Core

/-!
# F5 Computability, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch03PrimitiveRecursion`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (the Ackermann-Péter function in Lean).** Mathlib defines the Ackermann-Péter
function as `ack`, with the lemma `ack_three` for the row `m = 3`. Prove `ack 3 2 = 29` from
`ack_three`. -/
@[book "exr:prec-lean"]
def PrecLean : Prop :=
  ack 3 2 = 29

/-- Replace `sorry` by your proof. -/
theorem precLean : PrecLean := by
  sorry

end Math3.Exercises.F5
