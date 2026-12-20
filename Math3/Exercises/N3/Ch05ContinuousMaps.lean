/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Math3.Core

/-!
# N3 Real Analysis, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch05ContinuousMaps`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (continuous maps in Lean).** In Mathlib, `Continuous f` says that `f` is continuous,
and `LipschitzWith K f` says that `f` is a Lipschitz map with the constant `K`. Prove in Lean that
`x ↦ d(x, p)` is continuous on a metric space, with `Continuous.dist`, and that the distance is
continuous on `X × X`, with `continuous_dist`. Show that a Lipschitz map is continuous, with
`LipschitzWith.continuous`. Then derive the `ε` and `δ` form of continuity from
`Metric.continuous_iff`. -/
@[book "exr:mcont-lean"]
def McontLean : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y],
    (∀ p : X, Continuous fun x => dist x p) ∧
    Continuous (fun q : X × X => dist q.1 q.2) ∧
    (∀ (K : NNReal) (f : X → Y), LipschitzWith K f → Continuous f) ∧
    ∀ f : X → Y, Continuous f →
      ∀ b : X, ∀ ε > 0, ∃ δ > 0, ∀ a, dist a b < δ → dist (f a) (f b) < ε

/-- Replace `sorry` by your proof. -/
theorem mcontLean : McontLean := by
  sorry

end Math3.Exercises.N3
