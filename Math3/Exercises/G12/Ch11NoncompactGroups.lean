/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

/-!
# G12 Lie Groups, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch11NoncompactGroups`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (the Bruhat decomposition of `SL(2, F)` in Lean).** Let `F` be a field and
`g ∈ SL(2, F)`. Prove in Lean that `g` is upper triangular, or `g = bwb'` with
`w = !![0, -1; 1, 0]` and upper triangular `b, b'` of determinant `1`. -/
@[book "exr:ncss-lean"]
def NcssLean : Prop :=
  ∀ (F : Type u) [Field F] (g : Matrix (Fin 2) (Fin 2) F), g.det = 1 →
    g 1 0 = 0 ∨ ∃ b b' : Matrix (Fin 2) (Fin 2) F, b.det = 1 ∧ b'.det = 1 ∧
      b 1 0 = 0 ∧ b' 1 0 = 0 ∧ g = b * !![0, -1; 1, 0] * b'

/-- Replace `sorry` by your proof. -/
theorem ncssLean : NcssLean.{u} := by
  sorry

end Math3.Exercises.G12
