/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math3.N8.Ch02Summability

/-!
# N8 Chapter 4: Fourier series at work

The statements of Chapter 4 of N8 Fourier Analysis: uniform distribution modulo `1`, the heat
kernel on the circle and the kernel of de la Vallée Poussin.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex Filter Topology
open scoped Real

/-- A sequence `x_1, x_2, …` is uniformly distributed modulo `1` if for all `0 ≤ a < b ≤ 1` the
proportion of the `n ≤ N` with `x_n - ⌊x_n⌋ ∈ [a, b)` tends to `b - a`. The term `x 0` is not
used. -/
@[book "def:fwrk-uniform-distribution"]
def FwrkUniformlyDistributed (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Tendsto (fun N : ℕ =>
        ((Finset.Icc 1 N).filter (fun n => Int.fract (x n) ∈ Set.Ico a b)).card / (N : ℝ))
      atTop (𝓝 (b - a))

/-- The heat kernel on the circle, `H_t(θ) = ∑_{n ∈ ℤ} e^{-n²t} e^{inθ}`. -/
@[book "def:fwrk-heat-kernel"]
noncomputable def fwrkHeatKernel (t θ : ℝ) : ℂ :=
  ∑' n : ℤ, (Real.exp (-(n ^ 2 * t)) : ℂ) * exp (n * θ * I)

/-- The kernel of de la Vallée Poussin, `T_N = 2 F_{2N+1} - F_N`. -/
@[book "def:fwrk-vallee-poussin"]
noncomputable def fwrkValleePoussin (N : ℕ) (t : ℝ) : ℂ :=
  2 * fejrFejerKernel (2 * N + 1) t - fejrFejerKernel N t

end Math3.N8
