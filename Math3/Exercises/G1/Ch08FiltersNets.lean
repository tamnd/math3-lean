/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Math3.Core

/-!
# G1 Topology, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch08FiltersNets`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (filters in Lean).** In Mathlib, `Filter.Tendsto u Filter.atTop (nhds a)` says
that the sequence `u` converges to `a`, and an `Ultrafilter X` converges to `x` when it is at most
`nhds x`. Prove in Lean that a sequence in a Hausdorff space has at most one limit, with
`tendsto_nhds_unique`. Then prove that a set `s` is compact when each ultrafilter `U` with `s ∈ U`
converges to a point of `s`, with `isCompact_iff_ultrafilter_le_nhds`. -/
@[book "exr:fil-lean"]
def FilLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [T2Space X] (u : ℕ → X) (a b : X),
      Filter.Tendsto u Filter.atTop (nhds a) → Filter.Tendsto u Filter.atTop (nhds b) → a = b) ∧
    ∀ (X : Type) [TopologicalSpace X] (s : Set X),
      (∀ U : Ultrafilter X, s ∈ U → ∃ x ∈ s, (U : Filter X) ≤ nhds x) → IsCompact s

/-- Replace `sorry` by your proof. -/
theorem filLean : FilLean := by
  sorry

end Math3.Exercises.G1
