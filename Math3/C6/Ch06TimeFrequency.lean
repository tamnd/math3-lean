/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Math3.Core

/-!
# C6 Chapter 6: Time-frequency analysis

The statements of Chapter 6 of C6 Signal Processing. A function of time is a function `ℝ → ℂ`,
and the short-time Fourier transform `V_g f (x, ξ) = ∫ t, f t conj (g (t - x)) e^{-2πitξ}` is
`tfrqSTFT g f x ξ`, a Bochner integral. For `f, g ∈ L²` the integrand is integrable; for other
functions the integral has the value `0`, and the statements about all functions hold for these
values too.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate MeasureTheory

/-- The short-time Fourier transform `V_g f (x, ξ) = ∫ t, f t conj (g (t - x)) e^{-2πitξ}` of `f`
with the window `g`. -/
noncomputable def tfrqSTFT (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * conj (g (t - x)) * exp (-(2 * Real.pi * I * t * ξ))

/-- The spectrogram `|V_g f|²` of `f` with the window `g`, a function on `ℝ²`.

In Lean: the function for all `f, g : ℝ → ℂ`. The conditions `f, g ∈ L²` and `‖g‖ = 1` are not
part of the definition. -/
@[book "def:tfrq-spectrogram"]
noncomputable def tfrqSpectrogram (g f : ℝ → ℂ) (x ξ : ℝ) : ℝ :=
  ‖tfrqSTFT g f x ξ‖ ^ 2

/-- The short-time transform of a record `x` with the window `w` of length `N` and the hop `H`,
`X m k = ∑_{n < N} x (n + m H) w n e^{-2πikn/N}`. -/
@[book "def:tfrq-discrete-stft"]
noncomputable def tfrqDiscreteSTFT (N H : ℕ) (w : ℕ → ℂ) (x : ℤ → ℂ) (m : ℤ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, x (n + m * H) * w n * exp (-(2 * Real.pi * I * k * n / N))

/-- A frame of a Hilbert space `E`: a family `φ` with frame bounds `0 < A ≤ B` such that
`A ‖f‖² ≤ ∑ n, |⟪φ n, f⟫|² ≤ B ‖f‖²` for all `f`. The frame is tight if `A = B` is possible,
see `TfrqTightFrame`. The book takes a countable index set. -/
@[book "def:tfrq-frame"]
def TfrqFrame {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ι → E) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ f : E, Summable (fun n => ‖inner ℂ (φ n) f‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ ∑' n, ‖inner ℂ (φ n) f‖ ^ 2 ∧ ∑' n, ‖inner ℂ (φ n) f‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- A tight frame: a frame with equal bounds `A = B`. -/
def TfrqTightFrame {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ι → E) :
    Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ f : E, Summable (fun n => ‖inner ℂ (φ n) f‖ ^ 2) ∧
    ∑' n, ‖inner ℂ (φ n) f‖ ^ 2 = A * ‖f‖ ^ 2

/-- The Gabor system of `g` with the steps `a` and `b`, the functions
`g_{na, mb} t = e^{2πimbt} g (t - na)` for `n, m ∈ ℤ`.

In Lean: the functions.

Partial: The condition that the system is a frame of `L²(ℝ)`, a Gabor frame, is left out. -/
@[book "def:tfrq-gabor"]
noncomputable def tfrqGabor (g : ℝ → ℂ) (a b : ℝ) (n m : ℤ) (t : ℝ) : ℂ :=
  exp (2 * Real.pi * I * m * b * t) * g (t - n * a)

/-- The Wigner distribution `W_f (x, ξ) = ∫ s, f (x + s/2) conj (f (x - s/2)) e^{-2πisξ}`. -/
@[book "def:tfrq-wigner"]
noncomputable def tfrqWigner (f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ∫ s : ℝ, f (x + s / 2) * conj (f (x - s / 2)) * exp (-(2 * Real.pi * I * s * ξ))

/-- The ridge of a chirp: for `f t = e^{πict²}` the value `|V_g f (x, ξ)|` depends only on
`ξ - c x`.

In Lean: part 1, for every window `g : ℝ → ℂ`.

Partial: Part 2, the Gaussian window, is left out. -/
@[book "prop:tfrq-chirp"]
theorem tfrq_chirp (c : ℝ) (g : ℝ → ℂ) :
    ∃ F : ℝ → ℝ, ∀ x ξ : ℝ,
      ‖tfrqSTFT g (fun t => exp (Real.pi * I * c * t ^ 2)) x ξ‖ = F (ξ - c * x) := by
  refine ⟨fun u => ‖∫ s : ℝ, exp (Real.pi * I * c * s ^ 2) * conj (g s) *
    exp (-(2 * Real.pi * I * s * u))‖, fun x ξ => ?_⟩
  rw [tfrqSTFT, ← integral_add_right_eq_self _ x]
  have h : ∀ s : ℝ, exp (Real.pi * I * c * ((s + x : ℝ) : ℂ) ^ 2) * conj (g (s + x - x)) *
      exp (-(2 * Real.pi * I * ((s + x : ℝ) : ℂ) * ξ)) =
      exp (((Real.pi * c * x ^ 2 - 2 * Real.pi * x * ξ : ℝ) : ℂ) * I) *
        (exp (Real.pi * I * c * s ^ 2) * conj (g s) *
          exp (-(2 * Real.pi * I * s * ((ξ - c * x : ℝ) : ℂ)))) := by
    intro s
    have he : exp (Real.pi * I * c * ((s + x : ℝ) : ℂ) ^ 2) *
        exp (-(2 * Real.pi * I * ((s + x : ℝ) : ℂ) * ξ)) =
        exp (((Real.pi * c * x ^ 2 - 2 * Real.pi * x * ξ : ℝ) : ℂ) * I) *
          (exp (Real.pi * I * c * s ^ 2) * exp (-(2 * Real.pi * I * s * ((ξ - c * x : ℝ) : ℂ))))
        := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [add_sub_cancel_right]
    calc _ = (exp (Real.pi * I * c * ((s + x : ℝ) : ℂ) ^ 2) *
          exp (-(2 * Real.pi * I * ((s + x : ℝ) : ℂ) * ξ))) * conj (g s) := by ring
      _ = _ := by rw [he]; ring
  simp only [h]
  rw [integral_const_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul]

end Math3.C6
