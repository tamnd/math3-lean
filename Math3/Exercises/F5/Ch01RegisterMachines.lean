/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Pairing
import Math3.Core

/-!
# F5 Computability, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch01RegisterMachines`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (pairs in Lean).** Mathlib codes pairs by `Nat.pair` and `Nat.unpair`. Prove that
`Nat.unpair (Nat.pair 3 5) = (3, 5)`, with `Nat.unpair_pair`, that `Nat.pair 3 5 = 28`, with
`decide`, and that `Nat.pair` is a bijection, from `Nat.unpair_pair` and `Nat.pair_unpair`. -/
@[book "exr:rgm-lean"]
def RgmLean : Prop :=
  Nat.unpair (Nat.pair 3 5) = (3, 5) ∧ Nat.pair 3 5 = 28 ∧
    Function.Bijective fun p : ℕ × ℕ => Nat.pair p.1 p.2

/-- Replace `sorry` by your proof. -/
theorem rgmLean : RgmLean := by
  sorry

end Math3.Exercises.F5
