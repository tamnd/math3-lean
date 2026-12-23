/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Godel.GodelBetaFunction
import Math3.Core

/-!
# F5 Computability, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch09Incompleteness`.
-/

namespace Math3.Exercises.F5

/-- **Exercise (the beta function in Lean).** Prove `Nat.beta (Nat.unbeta [2, 7, 1]) 1 = 7` from
`Nat.beta_unbeta_coe`. -/
@[book "exr:ginc-lean-beta"]
def GincLeanBeta : Prop :=
  Nat.beta (Nat.unbeta [2, 7, 1]) 1 = 7

/-- Replace `sorry` by your proof. -/
theorem gincLeanBeta : GincLeanBeta := by
  sorry

end Math3.Exercises.F5
