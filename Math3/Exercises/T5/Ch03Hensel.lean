/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Padics.Hensel
import Math3.Core

/-!
# T5 Local Fields, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch03Hensel`.
-/

open Polynomial

namespace Math3.Exercises.T5

/-- **Exercise (a simple root in Lean).** In Lean with Mathlib, let `f : Polynomial ℤ_[p]` and
`a : ℤ_[p]` with `‖f.eval a‖ < 1` and `‖f.derivative.eval a‖ = 1`. Prove that there is a
`z : ℤ_[p]` with `f.eval z = 0` and `‖z - a‖ < 1`. Use `hensels_lemma`. -/
@[book "exr:lhen-lean-simple-root"]
def LhenLeanSimpleRoot : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ℤ_[p][X]) (a : ℤ_[p]),
    ‖f.eval a‖ < 1 → ‖f.derivative.eval a‖ = 1 → ∃ z : ℤ_[p], f.eval z = 0 ∧ ‖z - a‖ < 1

/-- Replace `sorry` by your proof. -/
theorem lhenLeanSimpleRoot : LhenLeanSimpleRoot := by
  sorry

end Math3.Exercises.T5
