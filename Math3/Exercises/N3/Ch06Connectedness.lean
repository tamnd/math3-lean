/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Math3.Core

/-!
# N3 Real Analysis, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch06Connectedness`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (connectedness in Lean).** Mathlib calls a set preconnected when it has no
separation, and connected when it is also not empty. Prove in Lean that the image of `[a, b]` under
a continuous `f : ℝ → ℝ` is preconnected, the intermediate value theorem on a preconnected space,
and that a path-connected set is connected. -/
@[book "exr:mcon-lean"]
def MconLean : Prop :=
  (∀ (a b : ℝ) (f : ℝ → ℝ), Continuous f → IsPreconnected (f '' Set.Icc a b)) ∧
    (∀ (X : Type) [TopologicalSpace X] [PreconnectedSpace X] (a b : X) (f : X → ℝ),
      Continuous f → Set.Icc (f a) (f b) ⊆ Set.range f) ∧
    ∀ (X : Type) [TopologicalSpace X] (s : Set X), IsPathConnected s → IsConnected s

/-- Replace `sorry` by your proof. -/
theorem mconLean : MconLean := by
  sorry

end Math3.Exercises.N3
