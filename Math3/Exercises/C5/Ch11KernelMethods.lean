/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Math3.Core

/-!
# C5 Data Analysis, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch11KernelMethods`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the Gram matrix in Lean).** In Lean with Mathlib, prove part 1 of the closure
properties of kernels: for a feature map `φ : X → E` into a real inner product space and points `x₁,
..., xₙ`, the Gram matrix `(⟪φ(xᵢ), φ(xⱼ)⟫)ᵢⱼ` is positive semidefinite. Mathlib has the fact for
vectors as `Matrix.posSemidef_gram`. -/
@[book "exr:krn-lean-gram"]
def KrnLeanGram : Prop :=
  ∀ (X E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : X → E) (n : ℕ)
    (x : Fin n → X), (Matrix.of fun i j => inner ℝ (φ (x i)) (φ (x j))).PosSemidef

/-- Replace `sorry` by your proof. -/
theorem krnLeanGram : KrnLeanGram := by
  sorry

end Math3.Exercises.C5
