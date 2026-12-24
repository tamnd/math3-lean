/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# A5 Galois Theory, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch10ComputingGaloisGroups`.
-/

namespace Math3.Exercises.A5

/-- **Exercise (the discriminant of a cubic in Lean).** Mathlib has the cubic
$ax^3 + bx^2 + cx + d$ as the structure `Cubic` and its discriminant as `Cubic.discr`. Prove that
the discriminant of $x^3 - 3x + 1$ is $81$. -/
@[book "exr:cgal-lean-cubic-disc"]
def CgalLeanCubicDisc : Prop :=
  (⟨1, 0, -3, 1⟩ : Cubic ℚ).discr = 81

/-- Replace `sorry` by your proof. -/
theorem cgalLeanCubicDisc : CgalLeanCubicDisc := by
  sorry

end Math3.Exercises.A5
