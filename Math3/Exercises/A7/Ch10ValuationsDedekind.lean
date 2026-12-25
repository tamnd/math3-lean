/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.DedekindDomain.Basic
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch10ValuationsDedekind`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (a principal ideal domain is a Dedekind domain, in Lean).** A principal ideal domain
is a Dedekind domain. Prove it in Lean, and find the three facts about rings that the proof in
Mathlib uses. -/
@[book "exr:dede-lean"]
def DedeLean : Prop :=
  ∀ (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A], IsDedekindDomain A

/-- Replace `sorry` by your proof. -/
theorem dedeLean : DedeLean := by
  sorry

end Math3.Exercises.A7
