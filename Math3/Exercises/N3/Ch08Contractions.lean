/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Math3.Core

/-!
# N3 Real Analysis, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch08Contractions`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (contractions in Lean).** Mathlib writes `ContractingWith K f` for a contraction
`f` with the constant `K`, where `K : NNReal`. Prove in Lean that a contraction of a nonempty
complete metric space has the fixed point `ContractingWith.fixedPoint f hf`, and that it is the
only fixed point; the a priori bound; that `cos p = p` for exactly one `p ∈ [0, 1]`, given a map
`g` of `[0, 1]` into itself with the values `cos x` and a proof of `ContractingWith K g`; and that
`(1 - x) ∑ x^k = 1` in a complete normed ring when `‖x‖ < 1`. -/
@[book "exr:cmap-lean"]
def CmapLean : Prop :=
  (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] (K : NNReal) (f : X → X)
      (hf : ContractingWith K f), Function.IsFixedPt f (ContractingWith.fixedPoint f hf) ∧
        ∀ x, Function.IsFixedPt f x → x = ContractingWith.fixedPoint f hf) ∧
    (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] (K : NNReal) (f : X → X)
      (hf : ContractingWith K f) (x : X) (n : ℕ),
        dist (f^[n] x) (ContractingWith.fixedPoint f hf) ≤ dist x (f x) * (K : ℝ) ^ n / (1 - K)) ∧
    (∀ (K : NNReal) (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1), (∀ x, (g x : ℝ) = Real.cos x) →
      ContractingWith K g → ∃! p : Set.Icc (0 : ℝ) 1, Real.cos p = p) ∧
    ∀ (R : Type) [NormedRing R] [CompleteSpace R] (x : R), ‖x‖ < 1 →
      (1 - x) * ∑' k : ℕ, x ^ k = 1

/-- Replace `sorry` by your proof. -/
theorem cmapLean : CmapLean := by
  sorry

end Math3.Exercises.N3
