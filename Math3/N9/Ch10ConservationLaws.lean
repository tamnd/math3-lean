/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Math3.Core

/-!
# N9 Chapter 10: Conservation laws

The statements of Chapter 10 of N9 Partial Differential Equations, for the law
`u_t + f(u)_x = 0` on `ℝ × (0, ∞)` with `u(x, 0) = g(x)`. A function of `(x, t)` is a function on
`ℝ × ℝ`, and the partial derivatives `ψ_x` and `ψ_t` of a test function are `fderiv ℝ ψ p (1, 0)`
and `fderiv ℝ ψ p (0, 1)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Set MeasureTheory Filter
open scoped Topology ContDiff

/-- The upper half plane `ℝ × (0, ∞)` of the points `(x, t)` with `t > 0`. -/
def pcsHalfPlane : Set (ℝ × ℝ) :=
  univ ×ˢ Ioi 0

/-- A bounded measurable function `u` on `ℝ × (0, ∞)` is an integral solution of
`u_t + f(u)_x = 0`, `u(x, 0) = g(x)`, if
`∬ (u ψ_t + f(u) ψ_x) dx dt + ∫ g(x) ψ(x, 0) dx = 0` for every `C¹` function `ψ` with compact
support.

In Lean: the test functions are the `C¹` functions with compact support on `ℝ²`; their
restrictions to `ℝ × [0, ∞)` are the test functions of the book. The conditions on `f` and `g`
are hypotheses of the results that use the definition. -/
@[book "def:pcs-integral-solution"]
def PcsIntegralSolution (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ (∃ B, ∀ p ∈ pcsHalfPlane, |u p| ≤ B) ∧
    ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ p in pcsHalfPlane, (u p * fderiv ℝ ψ p (0, 1) + f (u p) * fderiv ℝ ψ p (1, 0))) +
        ∫ x, g x * ψ (x, 0) = 0

/-- The entropy flux of Kruzkov, `Q(u, k) = sgn(u - k) (f(u) - f(k))`. -/
noncomputable def pcsKruzkovFlux (f : ℝ → ℝ) (u k : ℝ) : ℝ :=
  Real.sign (u - k) * (f u - f k)

/-- A bounded measurable function `u` on `ℝ × (0, ∞)` is an entropy solution of
`u_t + f(u)_x = 0`, `u(x, 0) = g(x)`, if

1. `∬ (|u - k| ψ_t + Q(u, k) ψ_x) dx dt ≥ 0` for each `k` and each test function `ψ ≥ 0` on
   `ℝ × (0, ∞)`;
2. for each `R > 0`, `∫_{-R}^R |u(x, t) - g(x)| dx → 0` as `t → 0` for almost all `t`.

In Lean: a test function on `ℝ × (0, ∞)` is a `C¹` function on `ℝ²` with compact support in
`ℝ × (0, ∞)`, and the exceptional null set of times may depend on `R`. The conditions on `f`
and `g` are hypotheses of the results that use the definition. -/
@[book "def:pcs-entropy-solution"]
def PcsEntropySolution (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ (∃ B, ∀ p ∈ pcsHalfPlane, |u p| ≤ B) ∧
    (∀ k : ℝ, ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ pcsHalfPlane → (∀ p, 0 ≤ ψ p) →
        0 ≤ ∫ p in pcsHalfPlane,
          (|u p - k| * fderiv ℝ ψ p (0, 1) + pcsKruzkovFlux f (u p) k * fderiv ℝ ψ p (1, 0))) ∧
    ∀ R > 0, ∃ N ⊆ Ioi (0 : ℝ), volume N = 0 ∧
      Tendsto (fun t => ∫ x in -R..R, |u (x, t) - g x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0)

end Math3.N9
