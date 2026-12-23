/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.VectorBundle.Constructions
import Math3.Core

/-!
# G4 Manifolds, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch06VectorBundles`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (the product bundle is a vector bundle).** In Mathlib, `Bundle.Trivial B F` is
the product bundle `B × F` over `B` with the fibre `F`. Prove in Lean that it is a vector bundle. -/
@[book "exr:vbd-lean"]
def VbdLean : Prop :=
  ∀ (B F : Type) [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F],
    VectorBundle ℝ F (Bundle.Trivial B F)

/-- Replace `sorry` by your proof. -/
theorem vbdLean : VbdLean := by
  sorry

end Math3.Exercises.G4
