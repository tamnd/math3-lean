/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.SetTheory.Cardinal.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch09Quintic`.
-/

namespace Math3.Exercises.A5

/-- **Exercise ($S_n$ is not solvable in Lean).** Prove in Lean that the symmetric group $S_n$
is not solvable for $n \geq 5$. -/
@[book "exr:quin-lean-s5"]
def QuinLeanS5 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬Group.IsSolvable (Equiv.Perm (Fin n))

/-- Replace `sorry` by your proof. -/
theorem quinLeanS5 : QuinLeanS5 := by
  sorry

end Math3.Exercises.A5
