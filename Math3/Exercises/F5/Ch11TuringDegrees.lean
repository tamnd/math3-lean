/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.TuringDegree
import Math3.Core

/-!
# F5 Computability, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of F5 Computability. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F5.Ch11TuringDegrees`.
-/

namespace Math3.Exercises.F5

open scoped Computability

/-- **Exercise (partial recursive functions are Turing equivalent, in Lean).** Prove that two
partial recursive functions `f, g : ℕ →. ℕ` are Turing equivalent, `f ≡ᵀ g`, with
`partrec_iff_forall_turingReducible`. -/
@[book "exr:tdeg-lean"]
def TdegLean : Prop :=
  ∀ f g : ℕ →. ℕ, Partrec f → Partrec g → f ≡ᵀ g

/-- Replace `sorry` by your proof. -/
theorem tdegLean : TdegLean := by
  sorry

end Math3.Exercises.F5
