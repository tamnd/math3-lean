/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Math3.Core

/-!
# N3 Real Analysis, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of N3 Real Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.N3.Ch12BoundedVariation`.
-/

namespace Math3.Exercises.N3

open Set

/-- **Exercise (bounded variation in Lean).** Mathlib writes `eVariationOn f s` for the variation
of `f` on a set `s`, with values in `[0, ∞]`, and `BoundedVariationOn f s` for
`eVariationOn f s ≠ ∞`. Prove in Lean that a function that is monotone on `[a, b]` has bounded
variation on `[a, b]`, that its variation is `ENNReal.ofReal (f b - f a)`, and that a function that
is Lipschitz on `[a, b]` has bounded variation on `[a, b]`. -/
@[book "exr:bv-lean"]
def BvLean : Prop :=
  (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → MonotoneOn f (Icc a b) → BoundedVariationOn f (Icc a b)) ∧
    (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → MonotoneOn f (Icc a b) →
      eVariationOn f (Icc a b) = ENNReal.ofReal (f b - f a)) ∧
    ∀ (f : ℝ → ℝ) (a b : ℝ) (L : NNReal), LipschitzOnWith L f (Icc a b) →
      BoundedVariationOn f (Icc a b)

/-- Replace `sorry` by your proof. -/
theorem bvLean : BvLean := by
  sorry

end Math3.Exercises.N3
