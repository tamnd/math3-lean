/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 12: exercises

The Lean form of the exercises of Chapter 12 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch12Exterior`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (the dimension of `Λ² ℚ⁴`).** State and prove in Lean that
`Module.finrank ℚ (⋀[ℚ]^2 (Fin 4 → ℚ)) = 6`. This is part 1 of the exercise in the book. -/
@[book "exr:wedge-lean-finrank"]
def WedgeLeanFinrank : Prop :=
  Module.finrank ℚ (⋀[ℚ]^2 (Fin 4 → ℚ)) = 6

/-- Replace `sorry` by your proof. -/
theorem wedgeLeanFinrank : WedgeLeanFinrank := by
  sorry

/-- **Exercise (dependent vectors).** If `f : M [⋀^Fin 3]→ₗ[ℚ] N` is an alternating map and the
vectors `v` are not linearly independent, then `f v = 0`. -/
@[book "exr:wedge-lean-dependent"]
def WedgeLeanDependent : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M [⋀^Fin 3]→ₗ[ℚ] N) (v : Fin 3 → M), ¬LinearIndependent ℚ v → f v = 0

/-- Replace `sorry` by your proof. -/
theorem wedgeLeanDependent : WedgeLeanDependent := by
  sorry

end Math3.Exercises.A2
