/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Math3.Core

/-!
# T5 Local Fields, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch02Completions`.
-/

open Filter Topology

namespace Math3.Exercises.T5

/-- **Exercise (series in Lean).** Prove the first part of the proposition on series in Lean: in
a complete field with a nonarchimedean absolute value the partial sums converge if the terms go
to 0. In Mathlib the hypothesis on the absolute value is `IsUltrametricDist`. -/
@[book "exr:lcmp-lean"]
def LcmpLean : Prop :=
  ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (a : ℕ → K),
    Tendsto a atTop (𝓝 0) → ∃ s, Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 s)

/-- Replace `sorry` by your proof. -/
theorem lcmpLean : LcmpLean := by
  sorry

end Math3.Exercises.T5
