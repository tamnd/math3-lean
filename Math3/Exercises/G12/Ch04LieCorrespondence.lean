/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch04LieCorrespondence`.
-/

namespace Math3.Exercises.G12

open scoped Quaternion

/-- **Exercise (the kernel of the action of the unit quaternions in Lean).** Prove in Lean: a
unit quaternion $q$ with $qx\bar q = x$ for all quaternions $x$ is $1$ or $-1$. -/
@[book "exr:lcor-lean-kernel"]
def LcorLeanKernel : Prop :=
  ∀ q : ℍ[ℝ], Quaternion.normSq q = 1 → (∀ x : ℍ[ℝ], q * x * star q = x) → q = 1 ∨ q = -1

/-- Replace `sorry` by your proof. -/
theorem lcorLeanKernel : LcorLeanKernel := by
  sorry

end Math3.Exercises.G12
