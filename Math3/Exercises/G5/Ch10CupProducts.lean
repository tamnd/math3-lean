/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch10CupProducts`.
-/

namespace Math3.Exercises.G5

universe u

/-- **Exercise (squares in the exterior algebra in Lean).** In the exterior algebra over
$\mathbb{Z}$, the square of a class of degree $1$ is $0$. Prove this with
`ExteriorAlgebra.ι_sq_zero`, and then prove that two classes of degree $1$ anticommute. -/
@[book "exr:cup-lean-square"]
def CupLeanSquare : Prop :=
  (∀ (M : Type u) [AddCommGroup M] [Module ℤ M] (x : M),
      ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ x = 0) ∧
    ∀ (M : Type u) [AddCommGroup M] [Module ℤ M] (x y : M),
      ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y =
        -(ExteriorAlgebra.ι ℤ y * ExteriorAlgebra.ι ℤ x)

/-- Replace `sorry` by your proof. -/
theorem cupLeanSquare : CupLeanSquare := by
  sorry

end Math3.Exercises.G5
