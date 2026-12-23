/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Polynomial.SpecificDegree
import Math3.Core

/-!
# T5 Local Fields, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch06UnramifiedRamified`.
-/

open Polynomial

namespace Math3.Exercises.T5

/-- **Exercise (cube roots of unity in Lean).** Prove in Lean that $x^2 + x + 1$ is irreducible
over $\mathbb{Q}_2$. Then the roots generate the unramified quadratic extension. -/
@[book "exr:lunr-lean-cube-roots"]
def LunrLeanCubeRoots : Prop :=
  Irreducible (X ^ 2 + X + 1 : ℚ_[2][X])

/-- Replace `sorry` by your proof. -/
theorem lunrLeanCubeRoots : LunrLeanCubeRoots := by
  sorry

end Math3.Exercises.T5
