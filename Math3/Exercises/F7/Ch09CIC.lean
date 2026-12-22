/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch09CIC
import Math3.Core

/-!
# F7 Type Theory, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch09CIC`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (addition in the kernel of Lean).** In Lean, run `#print Nat.rec` and `#check
@Nat.add`, and read the type of the recursor. Prove `Nat.add n 0 = n` by `rfl`. Then prove `Nat.add
0 n = n` with `Nat.rec`, and say why `rfl` does not work there.

In Lean: the commands `#print` and `#check` are left out, and the exercise is the two equations for
all `n`. -/
@[book "exr:cic-lean"]
def CicLean : Prop :=
  (∀ n : ℕ, Nat.add n 0 = n) ∧ ∀ n : ℕ, Nat.add 0 n = n

/-- Replace `sorry` by your proof. -/
theorem cicLean : CicLean := by
  sorry

end Math3.Exercises.F7
