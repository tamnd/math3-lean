/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Basic
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch01RepresentationsModules`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (the inverse of a matrix in Lean).** Mathlib writes `Representation k G V` for a
representation, a monoid homomorphism from `G` to the linear maps of `V`. Prove
$\rho(g^{-1})\rho(g) = 1$ with `map_mul`, `inv_mul_cancel` and `map_one`. -/
@[book "exr:rgal-lean-inverse"]
def RgalLeanInverse : Prop :=
  ∀ (k G V : Type u) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G), ρ g⁻¹ * ρ g = 1

/-- Replace `sorry` by your proof. -/
theorem rgalLeanInverse : RgalLeanInverse.{u} := by
  sorry

end Math3.Exercises.A8
