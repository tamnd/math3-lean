/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Prime.Infinite
import Math3.Exercises.F4.Ch11Math3Lean

/-!
# F4 Formal Mathematics, Chapter 11: solutions

The solutions of the exercises in `Math3.Exercises.F4.Ch11Math3Lean`. Each solution is a theorem
that proves the statement of the exercise, and carries the same label of the book.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:m3l-extra-axiom`. A theorem that uses an axiom of its own, or the
compiled evaluation of `decide`, depends on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound`, so `checkaxioms` rejects it. With `decide` the kernel computes `2 ^ 10` itself. -/
@[book "exr:m3l-extra-axiom"]
theorem m3lExtraAxiom : M3lExtraAxiom := by
  unfold M3lExtraAxiom
  decide

/-- Solution of the exercise `exr:m3l-stub`. The statement is in
`Math3/Exercises/F1/Ch01Statements.lean` in the namespace `Math3.Exercises.F1`, with the stub next
to it, and the solution is in `Math3/Solutions/F1/Ch01Statements.lean` in the namespace
`Math3.Solutions.F1`. -/
@[book "exr:m3l-stub"]
theorem m3lStub : M3lStub :=
  fun n => (Nat.even_mul_succ_self n).two_dvd

/-- Solution of the exercise `exr:m3l-solution-form`. `book.json` gets two entries for the label:
the statement with the kind `exercise` and the status `stated`, and the solution with the kind
`solution` and the status `proved`. -/
@[book "exr:m3l-solution-form"]
theorem m3lSolutionForm : M3lSolutionForm :=
  fun A B => Matrix.trace_mul_comm A B

/-- Solution of the exercise `exr:m3l-renamed`. The new names are
`Nat.not_bddAbove_setOfPred_prime` and `Finset.prod_le_prod`. -/
@[book "exr:m3l-renamed"]
theorem m3lRenamed : M3lRenamed :=
  ⟨Nat.not_bddAbove_setOfPred_prime, fun _ _ _ h => Finset.prod_le_prod h⟩

end Math3.Solutions.F4
