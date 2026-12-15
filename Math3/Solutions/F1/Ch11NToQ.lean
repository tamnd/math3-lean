/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch11NToQ

/-!
# F1 Proofs, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

open Math3.F1 Math3.F1.MyNat

/-- Solution of the exercise `exr:nq-lean-add-assoc`. Induction on `c`: for `zero` both sides
reduce to `add a b`; for `succ k` the three rewrites by `add_succ` move each `succ` outside, and
`ih` closes the goal. -/
@[book "exr:nq-lean-add-assoc"]
theorem nqLeanAddAssoc : Math3.Exercises.F1.NqLeanAddAssoc := by
  intro a b c
  induction c with
  | zero => rfl
  | succ k ih => rw [MyNat.add_succ, MyNat.add_succ, MyNat.add_succ, ih]

/-- Solution of the exercise `exr:nq-lean-succ-mul`. Induction on `n`. In the step, after `ih`
and two uses of `add_succ`, associativity regroups both sides and `add_comm k m` makes them
equal. This is the second rule of part 1 of `prop:nq-mul-rules`. -/
@[book "exr:nq-lean-succ-mul"]
theorem nqLeanSuccMul : Math3.Exercises.F1.NqLeanSuccMul := by
  intro m n
  induction n with
  | zero => rfl
  | succ k ih =>
    change add (mul (succ m) k) (succ m) = add (add (mul m k) m) (succ k)
    rw [ih, MyNat.add_succ, MyNat.add_succ, nqLeanAddAssoc, nqLeanAddAssoc, MyNat.add_comm k m]

/-- Solution of the exercise `exr:nq-lean-add-cancel`. Induction on `k`. For `zero` the
hypothesis is the goal. For `succ k` the hypothesis reads `succ (add m k) = succ (add n k)`, and
`MyNat.succ.inj`, the injectivity axiom of a Peano system, removes the `succ`. -/
@[book "exr:nq-lean-add-cancel"]
theorem nqLeanAddCancel : Math3.Exercises.F1.NqLeanAddCancel := by
  intro m n k h
  induction k with
  | zero => exact h
  | succ k ih => exact ih (MyNat.succ.inj h)

end Math3.Solutions.F1
