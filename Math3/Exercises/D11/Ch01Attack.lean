/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Choose.Basic
import Math3.Core

/-!
# D11 Olympiad Combinatorics, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of D11 Olympiad Combinatorics. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.D11.Ch01Attack`.
-/

namespace Math3.Exercises.D11

/-- **Exercise (the survivor in Lean).** In Lean 4 with Mathlib, define the survivor function by
the recursion of the halving lemma and state the closed form as `J (2 ^ m + l) = 2 * l + 1` for
`l < 2 ^ m`. Prove it by induction on `m`. Then check the values `R(n) = 1 + C(n, 2) + C(n, 4)`
of the regions of a circle for `n ≤ 10` with `decide`, using `Nat.choose`, and state the balance
problem with the double factorial `Nat.doubleFactorial`, written `(2 * n - 1)‼`.

In Lean: the first part holds for each function `J` with the recursion, and the second part lists
the values `R(0), …, R(10)`. The balance problem has no Lean form here, since its count is not
defined in the library. -/
@[book "exr:atk-lean"]
def AtkLean : Prop :=
  (∀ J : ℕ → ℕ, J 1 = 1 →
      (∀ n, 1 ≤ n → J (2 * n) = 2 * J n - 1 ∧ J (2 * n + 1) = 2 * J n + 1) →
      ∀ m l, l < 2 ^ m → J (2 ^ m + l) = 2 * l + 1) ∧
    (List.range 11).map (fun n => 1 + n.choose 2 + n.choose 4) =
      [1, 1, 2, 4, 8, 16, 31, 57, 99, 163, 256]

/-- Replace `sorry` by your proof. -/
theorem atkLean : AtkLean := by
  sorry

end Math3.Exercises.D11
