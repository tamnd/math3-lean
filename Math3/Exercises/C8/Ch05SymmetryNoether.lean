/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch05SymmetryNoether`.
-/

namespace Math3.Exercises.C8

attribute [local instance] Cross.lieRing

/-- **Exercise (the Jacobi identity of the cross product in Lean).** Prove in Lean the Jacobi
identity of the cross product, and the bracket formula behind `prop:symn-so3`. Mathlib has
`jacobi_cross`, `lie_lie` and the instance `Cross.lieRing`. -/
@[book "exr:symn-lean"]
def SymnLean : Prop :=
  (∀ a b c : Fin 3 → ℝ,
    crossProduct a (crossProduct b c) + crossProduct b (crossProduct c a)
      + crossProduct c (crossProduct a b) = 0) ∧
  ∀ a b c : Fin 3 → ℝ,
    ⁅⁅a, b⁆, c⁆ = crossProduct a (crossProduct b c) - crossProduct b (crossProduct a c)

/-- Replace `sorry` by your proof. -/
theorem symnLean : SymnLean := by
  sorry

end Math3.Exercises.C8
