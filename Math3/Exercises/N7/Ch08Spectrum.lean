/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Mul
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch08Spectrum`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the spectrum is not empty, in Lean).** In Mathlib, `spectrum ℂ a` is the spectrum of
an element `a` of a complex algebra, and `spectrum.nonempty a` says that it is not empty for a
nontrivial complex Banach algebra. State in Lean that for each `a` there is a `z : ℂ` such that
`algebraMap ℂ A z - a` is not a unit, and prove it with `spectrum.nonempty a`. Then find the
hypotheses that match `X ≠ {0}` and the completeness of `X` in `thm:sptr-nonempty`, and apply the
result to the algebra of the bounded operators on `X`. -/
@[book "exr:sptr-lean"]
def SptrLean : Prop :=
  (∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A] (a : A),
    ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ A z - a)) ∧
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
      (T : X →L[ℂ] X), (spectrum ℂ T).Nonempty

/-- Replace `sorry` by your proof. -/
theorem sptrLean : SptrLean := by
  sorry

end Math3.Exercises.N7
