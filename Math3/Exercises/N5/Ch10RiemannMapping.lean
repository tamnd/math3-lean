/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of N5 Complex Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch10RiemannMapping`.
-/

namespace Math3.Exercises.N5

open Filter BoundedContinuousFunction

/-- **Exercise (Arzelà-Ascoli and limits in Lean).** First, on a compact space `α`, a set `A` of
bounded continuous functions with values in `ℂ` that are bounded by `R` at each point and that
are equicontinuous has a compact closure. Use `BoundedContinuousFunction.arzela_ascoli`. Second,
a locally uniform limit on an open set `U` of holomorphic functions on `U` is holomorphic on
`U`. Use `TendstoLocallyUniformlyOn.differentiableOn`. -/
@[book "exr:rmt-lean"]
def RmtLean : Prop :=
  (∀ (α : Type) [TopologicalSpace α] [CompactSpace α] (A : Set (α →ᵇ ℂ)) (R : ℝ),
      (∀ f ∈ A, ∀ x, ‖f x‖ ≤ R) → Equicontinuous ((↑) : A → α → ℂ) → IsCompact (closure A)) ∧
    ∀ (u : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ n, DifferentiableOn ℂ (u n) U) →
      TendstoLocallyUniformlyOn u g atTop U → DifferentiableOn ℂ g U

/-- Replace `sorry` by your proof. -/
theorem rmtLean : RmtLean := by
  sorry

end Math3.Exercises.N5
