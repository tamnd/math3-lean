/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F1.Ch11NToQ

/-!
# F1 Proofs, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch11NToQ`. The exercises use the type `Math3.F1.MyNat` of
the last section of the chapter, with its `add` and `mul`.
-/

namespace Math3.Exercises.F1

open Math3.F1 Math3.F1.MyNat

/-- **Exercise (associativity in Lean).** Complete the proof that addition on `MyNat` is
associative: `add (add a b) c = add a (add b c)`. -/
@[book "exr:nq-lean-add-assoc"]
def NqLeanAddAssoc : Prop :=
  ∀ a b c : MyNat, add (add a b) c = add a (add b c)

/-- Replace `sorry` by your proof. -/
theorem nqLeanAddAssoc : NqLeanAddAssoc := by
  sorry

/-- **Exercise (successor times n in Lean).** With `mul` as defined in the chapter, prove
`mul (succ m) n = add (mul m n) n`. Use `ih`, `add_succ`, `add_assoc` and `add_comm`. -/
@[book "exr:nq-lean-succ-mul"]
def NqLeanSuccMul : Prop :=
  ∀ m n : MyNat, mul (succ m) n = add (mul m n) n

/-- Replace `sorry` by your proof. -/
theorem nqLeanSuccMul : NqLeanSuccMul := by
  sorry

/-- **Exercise (cancellation in Lean).** Prove cancellation on the right: if
`add m k = add n k`, then `m = n`. Use induction on `k` and the lemma `MyNat.succ.inj`. -/
@[book "exr:nq-lean-add-cancel"]
def NqLeanAddCancel : Prop :=
  ∀ m n k : MyNat, add m k = add n k → m = n

/-- Replace `sorry` by your proof. -/
theorem nqLeanAddCancel : NqLeanAddCancel := by
  sorry

end Math3.Exercises.F1
