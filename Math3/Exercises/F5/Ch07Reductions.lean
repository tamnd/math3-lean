/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Halting
import Math3.Core

/-!
# F5 Computability, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch07Reductions`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (Rice's theorem in Lean).** Prove that the property "the code returns `0` on the
input `0`" is not computable, with `ComputablePred.rice₂` and the codes `Code.zero` and `Code.succ`.
-/
@[book "exr:rice-lean"]
def RiceLean : Prop :=
  ¬ComputablePred fun c : Nat.Partrec.Code => (0 : ℕ) ∈ c.eval 0

/-- Replace `sorry` by your proof. -/
theorem riceLean : RiceLean := by
  sorry

end Math3.Exercises.F5
