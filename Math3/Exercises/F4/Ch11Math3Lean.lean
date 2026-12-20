/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch11Math3Lean`.
-/

namespace Math3.Exercises.F4

/-- **Exercise (an extra axiom).** Write a file with an axiom of your own, a theorem that uses it,
and a theorem proved by `native_decide`. Run `#print axioms` on both theorems. Which of them would
`checkaxioms` reject in a main library, and why? Prove the second one again so that it passes.

In Lean: the statement is the fact `2 ^ 10 = 1024` of the theorems, to prove in a form that
`checkaxioms` accepts. -/
@[book "exr:m3l-extra-axiom"]
def M3lExtraAxiom : Prop :=
  (2 : ℕ) ^ 10 = 1024

/-- Replace `sorry` by your proof. -/
theorem m3lExtraAxiom : M3lExtraAxiom := by
  sorry

/-- **Exercise (a stub).** Write, in the form of math3-lean, an exercise that says that
`n * (n + 1)` is even for each natural number `n`: a statement of type `Prop` with a label, a stub
with `sorry`, and a solution. Prove the solution with `Nat.even_mul_succ_self`. Give the namespace
and the file of each part, as if the exercise belonged to Chapter 1 of F1.

In Lean: the statement is the fact, with "even" as divisibility by `2`. -/
@[book "exr:m3l-stub"]
def M3lStub : Prop :=
  ∀ n : ℕ, 2 ∣ n * (n + 1)

/-- Replace `sorry` by your proof. -/
theorem m3lStub : M3lStub := by
  sorry

/-- **Exercise (the form of a solution).** State, in the form of the library `Exercises`, that
`tr (A * B) = tr (B * A)` for all real `2 × 2` matrices `A` and `B`, and prove it in the form of
`Solutions` with `Matrix.trace_mul_comm`. Which entries does `book.json` get for the label, with
which kinds and statuses? -/
@[book "exr:m3l-solution-form"]
def M3lSolutionForm : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).trace = (B * A).trace

/-- Replace `sorry` by your proof. -/
theorem m3lSolutionForm : M3lSolutionForm := by
  sorry

/-- **Exercise (renamed lemmas).** At the pin, each of these proofs compiles with a deprecation
warning. Fix both, and check the fixes with `#print axioms`:
`example : ¬ BddAbove {p | Nat.Prime p} := Nat.not_bddAbove_setOf_prime` and
`example (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
Finset.prod_le_prod' h`.

In Lean: the statement holds the two facts. -/
@[book "exr:m3l-renamed"]
def M3lRenamed : Prop :=
  ¬BddAbove {p | Nat.Prime p} ∧
    ∀ (s : Finset ℕ) (f g : ℕ → ℕ), (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i

/-- Replace `sorry` by your proof. -/
theorem m3lRenamed : M3lRenamed := by
  sorry

end Math3.Exercises.F4
