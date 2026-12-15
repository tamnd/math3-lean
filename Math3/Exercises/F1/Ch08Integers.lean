/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.GCD.Basic
import Math3.Core

/-!
# F1 Proofs, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch08Integers`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (division in Lean).** In Lean the quotient and the remainder of integers are
`a / b` and `a % b`. Use `Int.mul_ediv_add_emod`, `Int.emod_nonneg` and `Int.emod_lt_of_pos` to
prove the existence half of the division algorithm: for `b > 0` there are `q` and `r` with
`a = qb + r` and `0 ≤ r < b`. -/
@[book "exr:div-lean-division"]
def DivLeanDivision : Prop :=
  ∀ a b : ℤ, 0 < b → ∃ q r : ℤ, a = q * b + r ∧ 0 ≤ r ∧ r < b

/-- Replace `sorry` by your proof. -/
theorem divLeanDivision : DivLeanDivision := by
  sorry

/-- Euclid's algorithm in Lean, with the proof that it stops: the second argument decreases at
each call. -/
def euclidGcd (a b : ℕ) : ℕ :=
  if b = 0 then a else euclidGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (by omega)

/-- **Exercise (Euclid's algorithm in Lean).** Prove that `euclidGcd a b = Nat.gcd a b`, by the
induction that follows the definition, `induction a, b using euclidGcd.induct`. In the second
case use `Nat.gcd_rec` and `Nat.gcd_comm`. Which part of the correctness theorem of Euclid's
algorithm does the `decreasing_by` line prove? -/
@[book "exr:div-lean-gcd"]
def DivLeanGcd : Prop :=
  ∀ a b : ℕ, euclidGcd a b = Nat.gcd a b

/-- Replace `sorry` by your proof. -/
theorem divLeanGcd : DivLeanGcd := by
  sorry

end Math3.Exercises.F1
