/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch11Restriction`.
-/

namespace Math3.Exercises.N13

/-- The integer points on the circle with radius 5 around 0. -/
def circleFive : Finset (ℤ × ℤ) :=
  (Finset.Icc (-5) 5 ×ˢ Finset.Icc (-5) 5).filter fun k => k.1 ^ 2 + k.2 ^ 2 = 25

/-- **Exercise (two circles and a count in Lean).** Show in Lean that two different circles in
$\mathbb{R}^2$ with the same radius have at most two common points, in this form: if $k$ and $l$
lie on both circles and $k \ne l$, then every common point is $k$ or $l$. Then compute the number
$396$ of `ex:hrs-circle-five`: the sum over the sums `m = k + l` of two points of the circle of
radius 5 of the square of the number of pairs with the sum `m`. -/
@[book "exr:hrs-lean"]
def HrsLean : Prop :=
  (∀ (z w k l p : EuclideanSpace ℝ (Fin 2)) (r : ℝ), z ≠ w → k ≠ l → dist k z = r →
      dist l z = r → dist p z = r → dist k w = r → dist l w = r → dist p w = r →
        p = k ∨ p = l) ∧
    ∑ m ∈ (circleFive ×ˢ circleFive).image (fun p => p.1 + p.2),
      ((circleFive ×ˢ circleFive).filter fun p => p.1 + p.2 = m).card ^ 2 = 396

/-- Replace `sorry` by your proof. -/
theorem hrsLean : HrsLean := by
  sorry

end Math3.Exercises.N13
