/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch04Invariant`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (kernel and image of a commuting operator).** Let `S` and `T` be operators on `V`
with `ST = TS`. Prove that `ker T` and `im T` are invariant under `S`. Give an example of
operators `S` and `T` on `ℝ²` that do not commute and for which `ker T` is not invariant under
`S`.

In Lean: `ℝ²` is `Fin 2 → ℝ`, and an operator is a term of `Module.End`. -/
@[book "exr:inv-lean-kernel"]
def InvLeanKernel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  (∀ S T : Module.End K V, S * T = T * S →
      (∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T) ∧
        ∀ v ∈ LinearMap.range T, S v ∈ LinearMap.range T) ∧
    ∃ S T : Module.End ℝ (Fin 2 → ℝ), S * T ≠ T * S ∧
      ¬∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T

/-- Replace `sorry` by your proof. -/
theorem invLeanKernel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    InvLeanKernel K V := by
  sorry

end Math3.Exercises.A2
