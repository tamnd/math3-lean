/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch03Duality`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (duality in Lean).** In Lean with Mathlib, `Module.Dual K V` is the dual space,
and `b.dualBasis` is the dual basis of a basis `b`. The dual map of a linear map `f` is
`f.dualMap`, and the annihilator of a subspace `U` is `U.dualAnnihilator`. State and prove the
following, for a field `K` and spaces `V`, `W` over it.

1. For a basis `b` indexed by a finite type, `b.dualBasis i (b j)` is `1` when `j = i` and `0`
   otherwise.
2. `f.dualMap ψ v = ψ (f v)`.
3. If `V` is finite-dimensional, then
   `finrank K U + finrank K U.dualAnnihilator = finrank K V`. -/
@[book "exr:dual-lean"]
def DualLean (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (i j : ι),
      b.dualBasis i (b j) = if j = i then 1 else 0) ∧
    (∀ (f : V →ₗ[K] W) (ψ : Module.Dual K W) (v : V), f.dualMap ψ v = ψ (f v)) ∧
    (FiniteDimensional K V → ∀ U : Submodule K V,
      Module.finrank K U + Module.finrank K U.dualAnnihilator = Module.finrank K V)

/-- Replace `sorry` by your proof. -/
theorem dualLean (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : DualLean K V W := by
  sorry

end Math3.Exercises.A2
