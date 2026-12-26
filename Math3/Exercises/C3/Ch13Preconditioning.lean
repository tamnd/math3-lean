/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of C3 Numerical Linear Algebra. Each exercise is
a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch13Preconditioning`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (the golden ratio is an eigenvalue).** In Lean with Mathlib, prove that
$\varphi = (1 + \sqrt{5})/2$ satisfies $\varphi^{2} - \varphi - 1 = 0$, so that it is an
eigenvalue of the preconditioned saddle point matrix. -/
@[book "exr:pcd-lean"]
def PcdLean : Prop :=
  ((1 + √5) / 2) ^ 2 - (1 + √5) / 2 - 1 = 0

/-- Replace `sorry` by your proof. -/
theorem pcdLean : PcdLean := by
  sorry

end Math3.Exercises.C3
