/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch08CellularHomology`.
-/

namespace Math3.Exercises.G5

universe u

open Module

/-- **Exercise (rank and nullity in Lean).** The proof of the invariance of the Euler
characteristic uses $c_k = z_k + r_k$ at each degree. Prove the rank and nullity theorem over
$\mathbb{Q}$ in Lean, and then the form in which the dimensions are integers and the quotient by
the image appears. -/
@[book "exr:cell-lean-rank-nullity"]
def CellLeanRankNullity : Prop :=
  (∀ (V W : Type u) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      [FiniteDimensional ℚ V] (f : V →ₗ[ℚ] W),
      finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.ker f) = finrank ℚ V) ∧
    ∀ (V W : Type u) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] (f : V →ₗ[ℚ] W),
      (finrank ℚ W : ℤ) - finrank ℚ V =
        (finrank ℚ (W ⧸ LinearMap.range f) : ℤ) - finrank ℚ (LinearMap.ker f)

/-- Replace `sorry` by your proof. -/
theorem cellLeanRankNullity : CellLeanRankNullity := by
  sorry

end Math3.Exercises.G5
