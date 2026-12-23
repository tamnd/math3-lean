/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# G4 Manifolds, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch07TensorsLieDerivative`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (twice a Riemannian metric).** In Mathlib, `Bundle.RiemannianMetric E` is a
family of inner products `g.inner b` on the fibres of a vector bundle `E`. Prove in Lean that
twice a Riemannian metric is a Riemannian metric. -/
@[book "exr:tlie-lean"]
def TlieLean : Prop :=
  ∀ (B : Type) [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] (g : Bundle.RiemannianMetric E),
    ∃ g' : Bundle.RiemannianMetric E, ∀ b (v w : E b), g'.inner b v w = 2 * g.inner b v w

/-- Replace `sorry` by your proof. -/
theorem tlieLean : TlieLean := by
  sorry

end Math3.Exercises.G4
