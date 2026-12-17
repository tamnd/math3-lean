/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch02Quotients`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (the first isomorphism theorem in Lean).** In Lean with Mathlib,
`f.quotKerEquivRange` is the isomorphism of the first isomorphism theorem for a linear map `f`,
and `Submodule.finrank_quotient_add_finrank` is the formula for the dimension of a quotient. Use
them to state and prove the following, for a field `K` and spaces `V`, `W` over it.

1. `V ⧸ LinearMap.ker f` is isomorphic to `LinearMap.range f`.
2. The isomorphism sends the class of `v` to `f v`.
3. If `V` is finite-dimensional and `U` is a subspace, then
   `finrank K (V ⧸ U) + finrank K U = finrank K V`. -/
@[book "exr:quo-lean-first-iso"]
def QuoLeanFirstIso (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : Prop :=
  (∀ f : V →ₗ[K] W, Nonempty ((V ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f)) ∧
    (∀ (f : V →ₗ[K] W) (v : V),
      f.quotKerEquivRange (Submodule.Quotient.mk v) = ⟨f v, LinearMap.mem_range_self f v⟩) ∧
    (FiniteDimensional K V → ∀ U : Submodule K V,
      Module.finrank K (V ⧸ U) + Module.finrank K U = Module.finrank K V)

/-- Replace `sorry` by your proof. -/
theorem quoLeanFirstIso (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : QuoLeanFirstIso K V W := by
  sorry

end Math3.Exercises.A2
