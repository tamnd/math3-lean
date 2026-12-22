/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# C1 Chapter 5: Trigonometric Interpolation and the FFT

The statements of Chapter 5 of C1 Numerical Analysis. The discrete Fourier transform of length
`N` is Mathlib's `ZMod.dft` on functions `ZMod N → ℂ`, with `(𝓕 f) k = ∑ j, ω^{-jk} f j`, where
`ω^m` is `ZMod.stdAddChar m = exp (2 π i m / N)`. The chapter states the inverse transform, the
trigonometric interpolant, the butterfly and the radix-2 FFT with its cost, the bit-reversal
permutation, the circular convolution and the convolution theorem, and the discrete cosine
transform.

These statements are not stated here: the interpolation theorem `thm:tgi-interpolant`, the
aliasing formula `thm:tgi-aliasing`, the geometric convergence `thm:tgi-geometric`, the
trapezoidal rule for periodic functions `prop:tgi-trapezoid-periodic`, zero padding
`prop:tgi-zero-padding`, the spectral derivative `prop:tgi-spectral-derivative`, and the
Chebyshev coefficients by one FFT `prop:tgi-chebyshev-dct`.
-/

namespace Math3.C1

open Complex Finset ZMod ComplexConjugate

/-! ### The inverse transform and the interpolant -/

/-- The inverse transform (`prop:tgi-inverse`): `f j = (1/N) ∑ k, ω^{jk} F_k`, and the inverse is
also a forward transform, `f = (1/N) conj G`, where `G` is the transform of `conj F`. -/
@[book "prop:tgi-inverse"]
theorem tgi_inverse {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∀ j, f j = (N : ℂ)⁻¹ * ∑ k : ZMod N, stdAddChar (k * j) * 𝓕 f k) ∧
    f = fun j => (N : ℂ)⁻¹ * conj (𝓕 (fun k => conj (𝓕 f k)) j) := by
  have h1 : ∀ j, f j = (N : ℂ)⁻¹ * ∑ k : ZMod N, stdAddChar (k * j) * 𝓕 f k := by
    intro j
    have h := congrFun (LinearEquiv.symm_apply_apply (ZMod.dft (N := N) (E := ℂ)) f) j
    rw [invDFT_apply] at h
    simpa only [smul_eq_mul] using h.symm
  refine ⟨h1, funext fun j => ?_⟩
  rw [h1 j, dft_apply, map_sum]
  refine congrArg (HMul.hMul (N : ℂ)⁻¹) (Finset.sum_congr rfl fun k _ => ?_)
  rw [smul_eq_mul, map_mul (starRingEnd ℂ), Complex.conj_conj, AddChar.map_neg_eq_conj,
    Complex.conj_conj]

/-- The discrete coefficient `c̃_k = F_k / N` for an integer index `k`. -/
noncomputable def tgiCoeff {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * 𝓕 f (k : ZMod N)

/-- The trigonometric interpolant (`def:tgi-interpolant`) of the samples `f` at the points
`x_j = 2 π j / N`. For odd `N = 2n + 1` it is `∑_{|k| ≤ n} c̃_k e^{ikx}`; for even `N = 2n` it is
`∑_{|k| < n} c̃_k e^{ikx} + c̃_n cos nx`. -/
@[book "def:tgi-interpolant"]
noncomputable def tgiInterp (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (x : ℝ) : ℂ :=
  if N % 2 = 1 then
    ∑ k ∈ Icc (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), tgiCoeff f k * exp (k * x * I)
  else
    (∑ k ∈ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), tgiCoeff f k * exp (k * x * I)) +
      tgiCoeff f (N / 2 : ℕ) * (Real.cos ((N / 2 : ℕ) * x) : ℂ)

/-! ### The FFT -/

/-- The butterfly (`def:tgi-butterfly`) with the twiddle factor `w`:
`(a, b) ↦ (a + w b, a - w b)`. -/
@[book "def:tgi-butterfly"]
def tgiButterfly (w : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + w * p.2, p.1 - w * p.2)

/-- The root of unity `ω_N^{-1} = e^{-2 π i / N}` of the forward transform. -/
noncomputable def tgiRoot (N : ℕ) : ℂ :=
  exp (-(2 * Real.pi * I / N))

/-- The root of length `2 M`, squared, is the root of length `M`. -/
theorem tgiRoot_sq (M : ℕ) : tgiRoot (2 * M) ^ 2 = tgiRoot M := by
  rw [tgiRoot, tgiRoot, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The unscaled transform of length `N` of a sequence: `F_k = ∑_{j < N} f_j ω^{-jk}`. -/
noncomputable def tgiDft (N : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range N, f j * tgiRoot N ^ (j * k)

/-- The radix-2 FFT of length `2 ^ p`: the transform of the even samples plus the twiddle factor
`ω^{-k}` times the transform of the odd samples. -/
noncomputable def tgiFft : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, f, _ => f 0
  | p + 1, f, k => tgiFft p (fun m => f (2 * m)) k +
      tgiRoot (2 ^ (p + 1)) ^ k * tgiFft p (fun m => f (2 * m + 1)) k

/-- The number of butterflies of the radix-2 FFT of length `2 ^ p`: two transforms of half the
length and `2 ^ p` butterflies to join them. -/
def tgiFftButterflies : ℕ → ℕ
  | 0 => 0
  | p + 1 => 2 * tgiFftButterflies p + 2 ^ p

theorem tgi_sum_range_two_mul (g : ℕ → ℂ) (M : ℕ) :
    ∑ j ∈ range (2 * M), g j =
      ∑ m ∈ range M, g (2 * m) + ∑ m ∈ range M, g (2 * m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

theorem tgiFft_eq_dft (p : ℕ) (f : ℕ → ℂ) (k : ℕ) : tgiFft p f k = tgiDft (2 ^ p) f k := by
  induction p generalizing f with
  | zero => simp [tgiFft, tgiDft]
  | succ p ih =>
    rw [tgiFft, ih, ih, tgiDft, tgiDft, tgiDft, pow_succ, mul_comm (2 ^ p) 2,
      tgi_sum_range_two_mul, mul_sum, ← tgiRoot_sq (2 ^ p)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun m _ => ?_) (sum_congr rfl fun m _ => ?_)
    · rw [← pow_mul]
      ring
    · rw [← pow_mul]
      ring

theorem tgiFftButterflies_eq (p : ℕ) : 2 * tgiFftButterflies p = 2 ^ p * p := by
  induction p with
  | zero => simp [tgiFftButterflies]
  | succ p ih =>
    rw [tgiFftButterflies, ih]
    ring

/-- The cost of the radix-2 FFT (`thm:tgi-fft-count`): for `N = 2 ^ p` the recursion computes
the transform, and it uses `(N / 2) log₂ N` butterflies, that is, twice the count is
`N log₂ N`. -/
@[book "thm:tgi-fft-count"]
theorem tgi_fft_count (p : ℕ) (f : ℕ → ℂ) :
    (∀ k, tgiFft p f k = tgiDft (2 ^ p) f k) ∧ 2 * tgiFftButterflies p = 2 ^ p * p :=
  ⟨tgiFft_eq_dft p f, tgiFftButterflies_eq p⟩

/-- The bit reversal (`def:tgi-bit-reversal`) of `j` with `p` bits: the lowest bit of `j` becomes
the highest bit of the result. -/
@[book "def:tgi-bit-reversal"]
def tgiBitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, j => j % 2 * 2 ^ p + tgiBitRev p (j / 2)

theorem tgiBitRev_lt (p j : ℕ) : tgiBitRev p j < 2 ^ p := by
  induction p generalizing j with
  | zero => simp [tgiBitRev]
  | succ p ih =>
    rw [tgiBitRev, pow_succ]
    have h1 := ih (j / 2)
    have h2 : j % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j two_pos)
    nlinarith

/-! ### Convolution -/

/-- The circular convolution (`def:tgi-circular-convolution`):
`(a ⊛ b)_j = ∑ m, a_m b_{j - m}`, with the index taken mod `N`. -/
@[book "def:tgi-circular-convolution"]
noncomputable def tgiCircConv {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  ∑ m : ZMod N, a m * b (j - m)

/-- The convolution theorem (`thm:tgi-convolution`): the transform of the circular convolution is
the entrywise product of the transforms. -/
@[book "thm:tgi-convolution"]
theorem tgi_convolution {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (tgiCircConv a b) k = 𝓕 a k * 𝓕 b k := by
  rw [dft_apply, dft_apply, dft_apply, Finset.sum_mul_sum]
  simp only [tgiCircConv, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight m)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

/-! ### The discrete cosine transform -/

/-- The discrete cosine transform (`def:tgi-dct`) of `y_0, ..., y_n`:
`Y_k = ∑'' y_j cos (j k π / n)`, where the terms `j = 0` and `j = n` are halved. -/
@[book "def:tgi-dct"]
noncomputable def tgiDct (n : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1),
    (if j = 0 ∨ j = n then 1 / 2 else 1) * y j * Real.cos (j * k * Real.pi / n)

end Math3.C1
