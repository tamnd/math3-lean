/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# N8 Chapter 11: Uncertainty principles

The definitions of Chapter 11 of N8 Fourier Analysis. A function on the line is a function
`f : ℝ → ℂ`, its `L²` norm is `(∫ |f|²)^{1/2}`, and the condition `xf ∈ L²` is Mathlib's
`MemLp (fun x => x * f x) 2`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

/-! ### Mean and spread -/

/-- The mean `μ(f) = ‖f‖⁻² ∫ x |f(x)|² dx` of a function on the line. -/
noncomputable def uncpMean (f : ℝ → ℂ) : ℝ :=
  (∫ x, x * ‖f x‖ ^ 2) / ∫ x, ‖f x‖ ^ 2

open Classical in
/-- The spread `Δ(f) = ‖(x - μ(f)) f‖ / ‖f‖`, with the value `∞` when `xf` is not in `L²`. The
mean `μ(f)` of the same definition is `uncpMean f`.

The definition takes every function `f`; the book's conditions `f ∈ L²` and `f ≠ 0` are
hypotheses of the statements that use it. -/
@[book "def:uncp-spread"]
noncomputable def uncpSpread (f : ℝ → ℂ) : ℝ≥0∞ :=
  if MemLp (fun x : ℝ => (x : ℂ) * f x) 2 then
    ENNReal.ofReal (Real.sqrt ((∫ x : ℝ, (x - uncpMean f) ^ 2 * ‖f x‖ ^ 2) / ∫ x, ‖f x‖ ^ 2))
  else ∞

/-! ### Exponential type -/

/-- An entire function of exponential type `τ`: `F` is entire, and for every `ε > 0` there is a
constant `K` with `|F(z)| ≤ K e^{(τ + ε)|z|}` on `ℂ`. -/
@[book "def:uncp-exponential-type"]
def UncpExponentialType (τ : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ ε > 0, ∃ K : ℝ, ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp ((τ + ε) * ‖z‖)

/-! ### The short-time Fourier transform -/

/-- The short-time Fourier transform `V_g f(x, ξ) = ∫ f(t) conj(g(t - x)) e^{-2πitξ} dt` of `f`
with the window `g`. The definition takes all functions `f` and `g`; the integral is `0` when the
integrand is not integrable. -/
@[book "def:uncp-stft"]
noncomputable def uncpStft (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * conj (g (t - x)) * cexp (-2 * π * I * t * ξ)

end Math3.N8
