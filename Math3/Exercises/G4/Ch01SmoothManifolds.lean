/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Math3.Core

/-!
# G4 Manifolds, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch01SmoothManifolds`.
-/

namespace Math3.Exercises.G4

open scoped Manifold

/-- **Exercise (the sphere as a smooth manifold in Lean).** Prove in Lean that the unit sphere of
`ℝ³` is a smooth manifold modelled on `ℝ²`, and that each point lies in the domain of its chart
`chartAt`. -/
@[book "exr:smf-lean"]
def SmfLean : Prop :=
  IsManifold (𝓡 2) ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      p ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source

/-- Replace `sorry` by your proof. -/
theorem smfLean : SmfLean := by
  sorry

end Math3.Exercises.G4
