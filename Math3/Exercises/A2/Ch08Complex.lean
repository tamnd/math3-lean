/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch08Complex`.
-/

namespace Math3.Exercises.A2

open scoped InnerProductSpace

/-- **Exercise (polarization in a real space).** In a real inner product space, prove
`⟨u, v⟩ = (1/4) (‖u + v‖² - ‖u - v‖²)`. This is part 1 of the exercise in the book. -/
@[book "exr:cip-polarization-real"]
def CipPolarizationReal : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4

/-- Replace `sorry` by your proof. -/
theorem cipPolarizationReal : CipPolarizationReal := by
  sorry

/-- **Exercise (the kernel of `T^* T`).** Let `T : V → W` be a linear map between
finite-dimensional complex inner product spaces. Show that `ker T^*T = ker T`. This is the first
half of part 3 of the exercise in the book. -/
@[book "exr:cip-kernel-range"]
def CipKernelRange : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W),
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T

/-- Replace `sorry` by your proof. -/
theorem cipKernelRange : CipKernelRange := by
  sorry

end Math3.Exercises.A2
