/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core

/-!
# F1 Proofs, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch01Statements`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (read four lines of Lean).** The statements of the two theorems `t1` and `t2`:
from `p` and `q`, conclude `p ∧ q`; and from `p ∧ q ∧ r`, which Lean reads as `p ∧ (q ∧ r)`,
conclude `r`. -/
@[book "exr:stmt-lean-read"]
def StmtLeanRead : Prop :=
  (∀ p q : Prop, p → q → p ∧ q) ∧ ∀ p q r : Prop, p ∧ q ∧ r → r

/-- Replace `sorry` by your proof. -/
theorem stmtLeanRead : StmtLeanRead := by
  sorry

/-- **Exercise (write lines of Lean).** For statements `p`, `q` and `r`:

1. if `p ∧ q`, then `p`;
2. the chain rule: from `p → q`, `q → r` and `p`, conclude `r`;
3. from `p → q` and `p → r`, conclude `p → q ∧ r`. -/
@[book "exr:stmt-lean-change"]
def StmtLeanChange : Prop :=
  (∀ p q : Prop, p ∧ q → p) ∧
  (∀ p q r : Prop, (p → q) → (q → r) → p → r) ∧
  (∀ p q r : Prop, (p → q) → (p → r) → p → q ∧ r)

/-- Replace `sorry` by your proof. -/
theorem stmtLeanChange : StmtLeanChange := by
  sorry

end Math3.Exercises.F1
