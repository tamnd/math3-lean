/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Equicontinuity
import Math3.Core

/-!
# N3 Real Analysis, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of N3 Real Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in.
The solution is in `Math3.Solutions.N3.Ch10ArzelaAscoli`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (equicontinuity in Lean).** In Mathlib the family `F : ι → (β → α)` is uniformly
equicontinuous when `UniformEquicontinuous F` holds. Prove in Lean that a family of functions
`ℝ → ℝ` with one Lipschitz constant `K` is uniformly equicontinuous, and apply it to the constant
family `n ↦ sin`. Then prove the theorem of Arzelà and Ascoli in the form of
`BoundedContinuousFunction.arzela_ascoli`. -/
@[book "exr:asc-lean"]
def AscLean : Prop :=
  (∀ (ι : Type) (f : ι → ℝ → ℝ) (K : NNReal), (∀ i, LipschitzWith K (f i)) →
      UniformEquicontinuous f) ∧
    UniformEquicontinuous (fun (_ : ℕ) => Real.sin) ∧
    ∀ (α β : Type) [TopologicalSpace α] [CompactSpace α] [MetricSpace β] (s : Set β), IsCompact s →
      ∀ A : Set (BoundedContinuousFunction α β), (∀ f x, f ∈ A → f x ∈ s) →
        Equicontinuous ((↑) : A → α → β) → IsCompact (closure A)

/-- Replace `sorry` by your proof. -/
theorem ascLean : AscLean := by
  sorry

end Math3.Exercises.N3
