/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Abelian
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch07LieHochschild`.
-/

namespace Math3.Exercises.A10

/-- **Exercise (invariants of Lie modules in Lean).** Mathlib has the invariants of a Lie module
as `LieModule.maxTrivSubmodule`. Prove in Lean that a homomorphism of Lie modules maps
invariants to invariants. -/
@[book "exr:lieh-lean"]
def LiehLean : Prop :=
  ∀ (R L M N : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [AddCommGroup N] [Module R N] [LieRingModule L N]
    [LieModule R L N] (f : M →ₗ⁅R,L⁆ N) (m : M),
    m ∈ LieModule.maxTrivSubmodule R L M → f m ∈ LieModule.maxTrivSubmodule R L N

/-- Replace `sorry` by your proof. -/
theorem liehLean : LiehLean := by
  sorry

end Math3.Exercises.A10
