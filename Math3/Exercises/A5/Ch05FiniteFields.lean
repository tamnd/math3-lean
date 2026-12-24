/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch05FiniteFields`.
-/

namespace Math3.Exercises.A5

/-- **Exercise (a generator of $\mathbb{F}_7^\times$ in Lean).** Prove in Lean that $3^6 = 1$,
$3^{6/2} \neq 1$ and $3^{6/3} \neq 1$ in $\mathbb{F}_7$, so that $3$ generates
$\mathbb{F}_7^\times$. -/
@[book "exr:ffld-lean-generator"]
def FfldLeanGenerator : Prop :=
  (3 : ZMod 7) ^ 6 = 1 ∧ (3 : ZMod 7) ^ 2 ≠ 1 ∧ (3 : ZMod 7) ^ 3 ≠ 1

/-- Replace `sorry` by your proof. -/
theorem ffldLeanGenerator : FfldLeanGenerator := by
  sorry

end Math3.Exercises.A5
