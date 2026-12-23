/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# T5 Local Fields, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch12HasseMinkowski`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (a conic without points in Lean).** Prove in Lean that $x^2 + y^2 = 3z^2$ has no
solution in integers other than $0$. Use residues modulo $3$ and induction on $\lvert z \rvert$.
Why is there then no rational solution either?

In Lean: the question on rational solutions is not part of the statement. -/
@[book "exr:lhmk-lean"]
def LhmkLean : Prop :=
  ∀ x y z : ℤ, x ^ 2 + y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0

/-- Replace `sorry` by your proof. -/
theorem lhmkLean : LhmkLean := by
  sorry

end Math3.Exercises.T5
