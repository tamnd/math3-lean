/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch01SpaceCurves`.
-/

namespace Math3.Exercises.G3

open Matrix

/-- **Exercise (the binormal in Lean).** In Mathlib, `u ⬝ᵥ v` is the dot product of vectors
`Fin 3 → ℝ`, and `u ⨯₃ v` is their cross product. Prove that the binormal `T × N` of an
orthonormal pair is a unit vector orthogonal to both. -/
@[book "exr:scv-lean"]
def ScvLean : Prop :=
  ∀ T N : Fin 3 → ℝ, T ⬝ᵥ T = 1 → N ⬝ᵥ N = 1 → T ⬝ᵥ N = 0 →
    (T ⨯₃ N) ⬝ᵥ T = 0 ∧ (T ⨯₃ N) ⬝ᵥ N = 0 ∧ (T ⨯₃ N) ⬝ᵥ (T ⨯₃ N) = 1

/-- Replace `sorry` by your proof. -/
theorem scvLean : ScvLean := by
  sorry

end Math3.Exercises.G3
