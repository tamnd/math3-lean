/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D11.Ch02Invariants

/-!
# D11 Olympiad Combinatorics, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of D11 Olympiad Combinatorics. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.D11.Ch02Invariants`.
-/

namespace Math3.Exercises.D11

open Equiv Equiv.Perm Math3.D11

/-- **Exercise (MIU and swaps in Lean).** In Lean 4 with Mathlib, define the strings of the MIU
puzzle as lists over a type with the three letters M, I and U, and the four rules as a relation.
Prove that the number of letters I in a derivable string is not divisible by 3, and conclude that
MU cannot be made. Then state that a swap changes the parity of the inversions with
`Equiv.Perm.sign` and `Equiv.swap`.

In Lean: the letters and the rules are `MiuLetter` and `MiuRule` of the library. The statement
on swaps says that the sign of `p * swap i j` is the opposite of the sign of `p`. -/
@[book "exr:ivt-lean"]
def IvtLean : Prop :=
  (∀ s, Relation.ReflTransGen MiuRule [.M, .I] s → s.count .I % 3 ≠ 0) ∧
    ¬Relation.ReflTransGen MiuRule [.M, .I] [.M, .U] ∧
    ∀ (n : ℕ) (p : Perm (Fin n)) (i j : Fin n), i ≠ j → sign (p * swap i j) = -sign p

/-- Replace `sorry` by your proof. -/
theorem ivtLean : IvtLean := by
  sorry

end Math3.Exercises.D11
