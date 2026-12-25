/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# C6 Chapter 2: Sampling

The statements of Chapter 2 of C6 Signal Processing. A function of time is a function `ℝ → ℂ`,
with the Fourier transform `𝓕 f ξ = ∫ t, e^{-2πitξ} f t` of Mathlib. The sigma-delta rule is a
relation between the input `x`, the bits `q` and the states `u`, and its first lemma is proved by
induction.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Real MeasureTheory ProbabilityTheory FourierTransform

/-- The folding of a tone: for all integers `j` and `n`,
`cos (2πν n/F) = cos (2π |ν - jF| n/F)`.

In Lean: part 1.

Partial: Parts 2, 3 and 4, on the number `ν₀`, on the sine, and on two different frequencies, are
left out. -/
theorem smpl_folding (F ν : ℝ) (hF : F ≠ 0) (j n : ℤ) :
    cos (2 * π * ν * n / F) = cos (2 * π * |ν - j * F| * n / F) := by
  have h : cos (2 * π * (ν - j * F) * n / F) = cos (2 * π * ν * n / F) := by
    have : 2 * π * (ν - j * F) * n / F = 2 * π * ν * n / F - ((j * n : ℤ) : ℝ) * (2 * π) := by
      push_cast
      field_simp
    rw [this, cos_sub_int_mul_two_pi]
  rcases abs_choice (ν - j * F) with h1 | h1
  · rw [h1, h]
  · rw [h1, ← h, ← cos_neg]
    congr 1
    ring

/-- The signal `f` is band-limited to `[-W/2, W/2]`: its Fourier transform `𝓕 f ξ` is `0` for
`|ξ| > W/2`. -/
def SmplBandLimited (W : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ, W / 2 < |ξ| → 𝓕 f ξ = 0

/-- To sample a function band-limited to `[-W/2, W/2]` at the rate `F = λ W` with `λ > 1` is
oversampling by the factor `λ`. -/
@[book "def:smpl-oversampling"]
def SmplOversampling (W F lam : ℝ) (f : ℝ → ℂ) : Prop :=
  SmplBandLimited W f ∧ 1 < lam ∧ F = lam * W

/-- The zero-order hold `H x t = x n` for `n/F ≤ t < (n+1)/F`. The function `L x` of the
definition is `smplLinear`. -/
@[book "def:smpl-hold"]
noncomputable def smplHold (F : ℝ) (x : ℤ → ℂ) (t : ℝ) : ℂ :=
  x ⌊t * F⌋

/-- The function `L x`: it has the value `x n` at `n/F` and is linear between these times. -/
noncomputable def smplLinear (F : ℝ) (x : ℤ → ℂ) (t : ℝ) : ℂ :=
  x ⌊t * F⌋ + (t * F - ⌊t * F⌋ : ℝ) * (x (⌊t * F⌋ + 1) - x ⌊t * F⌋)

/-- The uniform quantizer `Q x = Δ ⌊x/Δ + 1/2⌋` with the step `Δ`. Its quantization error is
`Q x - x`, of size at most `Δ/2` (`smplQuantize_error`). -/
@[book "def:smpl-quantizer"]
noncomputable def smplQuantize (Δ x : ℝ) : ℝ :=
  Δ * ⌊x / Δ + 1 / 2⌋

/-- The quantization error lies in `(-Δ/2, Δ/2]`, so the quantizer sends `x` to a nearest
multiple of `Δ`. -/
theorem smplQuantize_error {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    -(Δ / 2) < smplQuantize Δ x - x ∧ smplQuantize Δ x - x ≤ Δ / 2 := by
  have h1 := Int.floor_le (x / Δ + 1 / 2)
  have h2 := Int.lt_floor_add_one (x / Δ + 1 / 2)
  have hx : x = Δ * (x / Δ) := by field_simp
  unfold smplQuantize
  constructor <;> nlinarith

/-- Six decibels for each bit: the ratio of the mean square `A²/2` of a sine with the amplitude
`A = 2^{B-1} Δ` to the mean square `Δ²/12` of the error is `3/2 · 4^B`.

In Lean: this ratio of the two mean squares.

Partial: The mean squares themselves and the values `6.02 B + 1.76` in decibels are left out. -/
@[book "prop:smpl-quantization-snr"]
theorem smpl_quantization_snr (B : ℕ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ((2 ^ B * Δ / 2) ^ 2 / 2) / (Δ ^ 2 / 12) = 3 / 2 * 4 ^ B := by
  rw [show (4 : ℝ) ^ B = (2 ^ B) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  field_simp
  ring

/-- The quantizer with subtracted dither: the input `X`, the dither `D`, uniform on
`[-Δ/2, Δ/2)` and independent of `X`, and the output `Y = Q (X + D) - D`. -/
@[book "def:smpl-dither"]
structure SmplDither {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Δ : ℝ)
    (X D Y : Ω → ℝ) : Prop where
  uniform : pdf.IsUniform D (Set.Ico (-(Δ / 2)) (Δ / 2)) P
  indep : IndepFun X D P
  output : ∀ ω, Y ω = smplQuantize Δ (X ω + D ω) - D ω

/-- The rule of sigma-delta modulation at the time `n`: the bit `q n` is `1` if
`u (n-1) + x n ≥ 0` and `-1` otherwise, and the state is `u n = u (n-1) + x n - q n`. -/
@[book "def:smpl-sigma-delta"]
def SmplSigmaDelta (x q u : ℤ → ℝ) (n : ℤ) : Prop :=
  q n = (if 0 ≤ u (n - 1) + x n then 1 else -1) ∧ u n = u (n - 1) + x n - q n

/-- The state of sigma-delta modulation stays small: with `|x n| ≤ 1`, `|u 0| ≤ 1` and the rule
for `n = 1, 2, 3, …`, all states `u n` with `n ≥ 0` have `|u n| ≤ 1`.

In Lean: part 1.

Partial: Part 2, the states for `n ≤ 0`, is left out. -/
@[book "lem:smpl-sigma-delta-state"]
theorem smpl_sigma_delta_state (x q u : ℤ → ℝ) (hx : ∀ n, |x n| ≤ 1) (hu : |u 0| ≤ 1)
    (hrule : ∀ n : ℤ, 1 ≤ n → SmplSigmaDelta x q u n) (n : ℕ) : |u n| ≤ 1 := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    obtain ⟨hq, hun⟩ := hrule (n + 1) (by omega)
    have hn : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
    push_cast at hn ⊢
    rw [hn] at hq hun
    have hxn := abs_le.1 (hx (n + 1))
    have hun' := abs_le.1 ih
    rw [hun, hq, abs_le]
    split_ifs with h <;> constructor <;> linarith

/-- Downsampling by `M`, `(↓_M x) n = x (M n)`. -/
def smplDown (M : ℕ) (x : ℤ → ℂ) : ℤ → ℂ :=
  fun n => x (M * n)

/-- Upsampling by `M`: `(↑_M x) (M n) = x n`, and the value `0` at the times that `M` does not
divide. Downsampling is `smplDown`. -/
@[book "def:smpl-resampling"]
def smplUp (M : ℕ) (x : ℤ → ℂ) : ℤ → ℂ :=
  fun n => if (M : ℤ) ∣ n then x (n / M) else 0

end Math3.C6
