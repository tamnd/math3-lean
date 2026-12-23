/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch09Spectral`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (polynomials of a normal operator).** Let `T` be a normal operator on a
finite-dimensional complex inner product space, so `T^* T = T T^*`. Show that `T - c` is normal
for each complex number `c`.

Partial: This is task 1 only for the polynomials `p = X - c`. The other polynomials and tasks 2 and
3 are left out. -/
def SpecNormalPoly : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V), LinearMap.adjoint T * T = T * LinearMap.adjoint T →
    ∀ c : ℂ, LinearMap.adjoint (T - c • 1) * (T - c • 1) =
      (T - c • 1) * LinearMap.adjoint (T - c • 1)

/-- Replace `sorry` by your proof. -/
theorem specNormalPoly : SpecNormalPoly := by
  sorry

end Math3.Exercises.A2
