/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of N5 Complex Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch11Entire`.
-/

namespace Math3.Exercises.N5

open Filter Topology

/-- **Exercise (the sine product in Lean).** Mathlib states the sine product as
`Complex.tendsto_euler_sin_prod`: for each complex `z` the partial products
`πz ∏_{j < n} (1 - z²/(j + 1)²)` tend to `sin πz`. State this for a general `z`, and deduce that
at `z = 1/2` the partial products tend to `1`. -/
@[book "exr:ent-lean-euler"]
def EntLeanEuler : Prop :=
  (∀ z : ℂ, Tendsto
      (fun n : ℕ => Real.pi * z * ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * z)))) ∧
    Tendsto (fun n : ℕ => Real.pi * (1 / 2 : ℂ) *
      ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2)) atTop (𝓝 1)

/-- Replace `sorry` by your proof. -/
theorem entLeanEuler : EntLeanEuler := by
  sorry

end Math3.Exercises.N5
