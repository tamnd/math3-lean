/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Math3.Core

/-!
# G12 Lie Groups, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch01LieGroups`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (conjugation respects the bracket in Lean).** Prove in Lean that conjugation by an
invertible matrix respects the commutator of matrices. -/
@[book "exr:gliea-lean"]
def GlieaLean : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (g : (Matrix n n ℝ)ˣ) (X Y : Matrix n n ℝ),
    (g : Matrix n n ℝ) * ⁅X, Y⁆ * (↑g⁻¹ : Matrix n n ℝ) =
      ⁅(g : Matrix n n ℝ) * X * (↑g⁻¹ : Matrix n n ℝ),
        (g : Matrix n n ℝ) * Y * (↑g⁻¹ : Matrix n n ℝ)⁆

/-- Replace `sorry` by your proof. -/
theorem glieaLean : GlieaLean.{u} := by
  sorry

end Math3.Exercises.G12
