/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Matrix.Mul
import Math3.C6.Ch01LtiSystems

/-!
# C6 Chapter 4: Filter design

The statements of Chapter 4 of C6 Signal Processing. A filter is given by its impulse response
`h : ℤ → ℂ`, and its response is the transform `ltisTransform h` of Chapter 1. A random sequence
is a family `x : ℤ → Ω → ℂ` of random variables on a measure space `Ω`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate MeasureTheory

/-- A filter with a real impulse response `h ∈ ℓ¹` meets the specification of a low-pass filter
with the passband `[0, ωp]` and the stopband `[ωs, π]`: `||ĥ ω| - 1| ≤ δp` on the passband and
`|ĥ ω| ≤ δs` on the stopband. -/
@[book "def:fltr-specification"]
def FltrSpecification (ωp ωs δp δs : ℝ) (h : LtisSignal) : Prop :=
  (∀ n, conj (h n) = h n) ∧ Summable (fun n => ‖h n‖) ∧
    (∀ ω, 0 ≤ ω → ω ≤ ωp → |‖ltisTransform h ω‖ - 1| ≤ δp) ∧
    ∀ ω, ωs ≤ ω → ω ≤ Real.pi → ‖ltisTransform h ω‖ ≤ δs

/-- The response of the ideal low-pass filter with the cutoff `ωc`: the function `m` of period
`2π` with `m ω = 1` for `|ω| ≤ ωc` and `m ω = 0` for `ωc < |ω| ≤ π`.

In Lean: the function `m`. The system on `ℓ²` that multiplies `x̂` by `m` is not stated. -/
@[book "def:fltr-ideal"]
noncomputable def fltrIdealResponse (ωc ω : ℝ) : ℝ :=
  if |toIocMod Real.two_pi_pos (-Real.pi) ω| ≤ ωc then 1 else 0

/-- A linear-phase filter with `M + 1` taps: a real `h` with `h n = 0` outside `0 ≤ n ≤ M`, which
is symmetric, `h (M - n) = h n`, or antisymmetric, `h (M - n) = -h n`. -/
@[book "def:fltr-linear-phase"]
def FltrLinearPhase (M : ℕ) (h : ℤ → ℝ) : Prop :=
  (∀ n, (n < 0 ∨ M < n) → h n = 0) ∧ ((∀ n, h (M - n) = h n) ∨ ∀ n, h (M - n) = -h n)

/-- A wide-sense stationary sequence: square integrable random variables `x n` with a mean
`m = E x n` and an autocovariance `c k = E ((x (n + k) - m) conj (x n - m))` that do not depend
on `n`. -/
@[book "def:fltr-wide-sense"]
def FltrWideSense {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : ℤ → Ω → ℂ) : Prop :=
  (∀ n, MemLp (x n) 2 P) ∧ ∃ (m : ℂ) (c : ℤ → ℂ), (∀ n, ∫ ω, x n ω ∂P = m) ∧
    ∀ n k, ∫ ω, (x (n + k) ω - m) * conj (x n ω - m) ∂P = c k

/-- The power spectral density `S_x ω = ∑ k, c_x k e^{-ikω}` of a wide-sense stationary sequence
with the autocovariance `c_x ∈ ℓ¹`. -/
@[book "def:fltr-power-spectrum"]
noncomputable def fltrPowerSpectrum (c : LtisSignal) (ω : ℝ) : ℂ :=
  ltisTransform c ω

/-- The least mean squares algorithm with the step `μ`, the start `h₀ ∈ ℝ^L`, the inputs `x n`
and the wanted outputs `d n`: `e n = d n - hₙᵀ xₙ` and `hₙ₊₁ = hₙ + μ e n xₙ`. -/
@[book "def:fltr-lms"]
def fltrLMS {L : ℕ} (μ : ℝ) (h₀ : Fin L → ℝ) (x : ℕ → Fin L → ℝ) (d : ℕ → ℝ) :
    ℕ → Fin L → ℝ
  | 0 => h₀
  | n + 1 => fltrLMS μ h₀ x d n + (μ * (d n - fltrLMS μ h₀ x d n ⬝ᵥ x n)) • x n

end Math3.C6
