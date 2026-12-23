/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# C6 Chapter 3: The discrete Fourier transform

The statements of Chapter 3 of C6 Signal Processing. A record of length `N` is a function
`ZMod N → ℂ`, and its transform is `ZMod.dft`, written `𝓕`, with
`𝓕 x k = ∑ n, e^{-2πink/N} x n`. The theorem of Cooley and Tukey is stated with the sums over
`Fin N` and the exponentials written out.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate ZMod
open scoped Real

/-- The frequency `k F / N` of the bin `k`, for `N` samples at the rate `F`. Neighboring bins are
`F / N` apart, and the position of a frequency `ν` in bins is `ν N / F`. -/
@[book "def:fftp-bin"]
noncomputable def fftpBinFrequency (F : ℝ) (N k : ℕ) : ℝ :=
  k * F / N

/-- The bins of a real record have `X (N - k) = conj (X k)`.

In Lean: part (c), with `-k` in `ZMod N` for `N - k`.

Partial: Parts (a) and (b), that the bins are samples of one curve, are left out. -/
theorem fftp_bins {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (hx : ∀ n, conj (x n) = x n)
    (k : ZMod N) : 𝓕 x (-k) = conj (𝓕 x k) := by
  simp only [dft_apply, smul_eq_mul, map_sum, map_mul, hx]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← AddChar.map_neg_eq_conj]
  ring_nf

/-- A window function of length `N`: a real signal with `w n ≥ 0` for `0 ≤ n < N`, `w n = 0` for
all other `n`, and `∑ n, w n > 0`. The windows of the list are `fftpHann`, `fftpHamming`,
`fftpBlackman` and `fftpKaiser`, and the rectangular window is `1` on `0 ≤ n < N`. -/
@[book "def:fftp-window"]
def FftpWindow (N : ℕ) (w : ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ n → n < N → 0 ≤ w n) ∧ (∀ n, (n < 0 ∨ N ≤ n) → w n = 0) ∧
    0 < ∑ n ∈ Finset.range N, w n

/-- The Hann window `1/2 - 1/2 cos (2πn/N)`. -/
noncomputable def fftpHann (N : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n ∧ n < N then 1 / 2 - 1 / 2 * Real.cos (2 * Real.pi * n / N) else 0

/-- The Hamming window `0.54 - 0.46 cos (2πn/N)`. -/
noncomputable def fftpHamming (N : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n ∧ n < N then 0.54 - 0.46 * Real.cos (2 * Real.pi * n / N) else 0

/-- The Blackman window `0.42 - 0.5 cos (2πn/N) + 0.08 cos (4πn/N)`. -/
noncomputable def fftpBlackman (N : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n ∧ n < N then
    0.42 - 0.5 * Real.cos (2 * Real.pi * n / N) + 0.08 * Real.cos (4 * Real.pi * n / N)
  else 0

/-- The Bessel function `I₀ t = ∑ j, (t/2)^{2j} / (j!)²`. -/
noncomputable def fftpBesselI0 (t : ℝ) : ℝ :=
  ∑' j : ℕ, (t / 2) ^ (2 * j) / (j.factorial : ℝ) ^ 2

/-- The Kaiser window `I₀ (β √(1 - (2n/N - 1)²)) / I₀ β` with the parameter `β ≥ 0`. -/
noncomputable def fftpKaiser (β : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n ∧ n < N then
    fftpBesselI0 (β * Real.sqrt (1 - (2 * n / N - 1) ^ 2)) / fftpBesselI0 β
  else 0

/-- The transform of length `N` with the exponentials written out,
`X k = ∑_{n < N} x n e^{-2πink/N}`. -/
noncomputable def fftpDFT (N : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ n : Fin N, x n * exp (-(2 * π * I * ((n : ℕ) * k) / N))

/-- The theorem of Cooley and Tukey: for `N = N₁ N₂`, with the digits `n = n₁ + N₁ n₂` and
`k = k₂ + N₂ k₁`,
`X (k₂ + N₂ k₁) = ∑ n₁, e^{-2πin₁k₁/N₁} (e^{-2πin₁k₂/N} ∑ n₂, x (n₁ + N₁ n₂) e^{-2πin₂k₂/N₂})`.

In Lean: the formula.

Partial: The count of the operations is left out. -/
@[book "thm:fftp-cooley-tukey"]
theorem fftp_cooley_tukey (N₁ N₂ : ℕ) (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) (x : ℕ → ℂ) (k₁ k₂ : ℕ) :
    fftpDFT (N₁ * N₂) x (k₂ + N₂ * k₁) =
      ∑ n₁ : Fin N₁, exp (-(2 * π * I * ((n₁ : ℕ) * k₁) / N₁)) *
        (exp (-(2 * π * I * ((n₁ : ℕ) * k₂) / (N₁ * N₂ : ℕ))) *
          ∑ n₂ : Fin N₂, x (n₁ + N₁ * n₂) * exp (-(2 * π * I * ((n₂ : ℕ) * k₂) / N₂))) := by
  rw [fftpDFT, ← (finProdFinEquiv.trans (finCongr (mul_comm N₂ N₁))).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  simp only [Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
  have hN₁' : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have hN₂' : (N₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN₂
  have h : exp (-(2 * π * I * (((n₁ + N₁ * n₂ : ℕ) : ℂ) * ((k₂ + N₂ * k₁ : ℕ) : ℂ)) /
      ((N₁ * N₂ : ℕ) : ℂ))) =
      exp (-(2 * π * I * ((n₁ : ℕ) * k₁) / N₁)) *
        (exp (-(2 * π * I * ((n₁ : ℕ) * k₂) / (N₁ * N₂ : ℕ))) *
          exp (-(2 * π * I * ((n₂ : ℕ) * k₂) / N₂))) := by
    rw [← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-((n₂ : ℕ) * k₁ : ℕ), ?_⟩
    push_cast
    field_simp
    ring
  rw [h]
  ring

/-- A Toeplitz matrix, with entries `T j k = t (j - k)` that depend only on `j - k`. The circulant
matrix with the first column `c : ZMod N → ℂ` is `Matrix.circulant c`, with the entries
`c (j - k)`, where `j - k` is taken modulo `N`. -/
@[book "def:fftp-toeplitz"]
def FftpToeplitz (N : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ t : ℤ → ℂ, ∀ j k : Fin N, T j k = t ((j : ℤ) - k)

/-- A circulant matrix `C` with the first column `c` has `C x = c ⊛ x`, and the vector with the
entries `e^{2πijk/N}` is an eigenvector of `C` with the eigenvalue `𝓕 c k`.

In Lean: part (a).

Partial: Part (b), the Toeplitz matrix inside a circulant matrix, is left out. -/
theorem fftp_toeplitz_product {N : ℕ} [NeZero N] (c x : ZMod N → ℂ) (k : ZMod N) :
    (∀ j, (Matrix.circulant c).mulVec x j = ∑ m, c (j - m) * x m) ∧
      (Matrix.circulant c).mulVec (fun j => stdAddChar (j * k)) =
        𝓕 c k • fun j => stdAddChar (j * k) := by
  refine ⟨fun j => rfl, funext fun j => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.smul_apply, smul_eq_mul,
    dft_apply, Finset.sum_mul]
  rw [← (Equiv.subLeft j).sum_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, show (j - n) * k = -(n * k) + j * k by ring,
    AddChar.map_add_eq_mul]
  ring

/-- The periodogram `I k = |X k|² / N` of a real record `x` of length `N`, for `0 ≤ k ≤ N/2`.
Its numbers are the ordinates. -/
@[book "def:fftp-periodogram"]
noncomputable def fftpPeriodogram {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  ‖𝓕 x k‖ ^ 2 / N

/-- An orthogonal map keeps the standard normal law: if `Z` has the law `stdGaussian`, so does
`Q Z` for an orthogonal map `Q`.

In Lean: the law of `Q Z` is the law of `Z`, for the standard Gaussian measure on
`EuclideanSpace ℝ (Fin N)`.

Partial: That this measure is the law of `N` independent standard normal entries is left out. -/
@[book "lem:fftp-rotation"]
theorem fftp_rotation (N : ℕ) (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map Q =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N)) :=
  ProbabilityTheory.stdGaussian_map Q

end Math3.C6
