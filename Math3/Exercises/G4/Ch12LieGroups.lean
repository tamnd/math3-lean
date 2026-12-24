/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Math3.Core

/-!
# G4 Manifolds, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch12LieGroups`.
-/

namespace Math3.Exercises.G4

open scoped Manifold ContDiff

/-- **Exercise (the circle is a Lie group in Lean).** In Mathlib the unit circle `Circle` is a
Lie group, an instance of `LieGroup (𝓡 1) ω Circle`, where `ω` asks for analytic operations. Prove
the instance itself, that the inversion is analytic, and that each left translation is analytic.
Use `contMDiff_inv` and `ContMDiff.mul`. -/
@[book "exr:lgp-lean"]
def LgpLean : Prop :=
  LieGroup (𝓡 1) ω Circle ∧ ContMDiff (𝓡 1) (𝓡 1) ω (fun z : Circle ↦ z⁻¹) ∧
    ∀ w : Circle, ContMDiff (𝓡 1) (𝓡 1) ω (fun z : Circle ↦ w * z)

/-- Replace `sorry` by your proof. -/
theorem lgpLean : LgpLean := by
  sorry

end Math3.Exercises.G4
