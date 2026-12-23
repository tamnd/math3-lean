/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Math3.Core

/-!
# G4 Manifolds, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch03SubmersionsImmersions`.
-/

namespace Math3.Exercises.G4

open Metric Module
open scoped Manifold ContDiff

/-- **Exercise (the inclusion of the sphere in Lean).** Prove in Lean that the inclusion of the unit
sphere of a real inner product space `E` of dimension `n + 1` into `E` is smooth. -/
@[book "exr:sie-lean"]
def SieLean : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    [Fact (finrank ℝ E = n + 1)], ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : sphere (0 : E) 1 → E)

/-- Replace `sorry` by your proof. -/
theorem sieLean : SieLean := by
  sorry

end Math3.Exercises.G4
