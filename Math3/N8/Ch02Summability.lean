/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.N8.Ch01FourierSeries

/-!
# N8 Chapter 2: Convergence and summability

The statements of Chapter 2 of N8 Fourier Analysis: the kernels of Dirichlet and Fejér, good
kernels, and the means of Cesàro and Abel. A function on the circle is a function `ℝ → ℂ` here,
read on `[-π, π]`, and `∫ t in -π..π` is the integral over a period.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory Filter Topology Set
open scoped Real

/-! ### The Dirichlet and Fejér kernels -/

/-- The Dirichlet kernel `D_N(t) = ∑_{n = -N}^{N} e^{int}`. -/
@[book "def:fejr-dirichlet-kernel"]
noncomputable def fejrDirichletKernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, exp (n * t * I)

/-- The Fejér kernel `F_N = (D_0 + D_1 + ⋯ + D_N) / (N + 1)`. -/
@[book "def:fejr-fejer-kernel"]
noncomputable def fejrFejerKernel (N : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.range (N + 1), fejrDirichletKernel k t) / (N + 1)

/-! ### Good kernels -/

/-- A family `(K_i)` of integrable functions on the circle is a family of good kernels along the
filter `l` if each `K_i` has mean `1`, the means of `|K_i|` are bounded by one number `A`, and for
every `δ ∈ (0, π)` the integral of `|K_i|` over `δ ≤ |t| ≤ π` tends to `0` along `l`. The book's
sequences are the case `l = atTop` on `ℕ`, and its families `(K_r)` the case `l = 𝓝[<] 1`. -/
@[book "def:fejr-good-kernel"]
def FejrGoodKernel {ι : Type*} (l : Filter ι) (K : ι → ℝ → ℂ) : Prop :=
  (∀ i, IntervalIntegrable (K i) volume (-π) π) ∧
  (∀ i, (2 * π : ℂ)⁻¹ * ∫ t in -π..π, K i t = 1) ∧
  (∃ A : ℝ, ∀ i, (2 * π)⁻¹ * ∫ t in -π..π, ‖K i t‖ ≤ A) ∧
  ∀ δ ∈ Ioo 0 π, Tendsto (fun i => ∫ t in {t : ℝ | δ ≤ |t| ∧ |t| ≤ π}, ‖K i t‖) l (𝓝 0)

/-! ### Cesàro and Abel means -/

/-- The Cesàro mean `σ_N = (s_0 + s_1 + ⋯ + s_N) / (N + 1)` of the series `∑ a_n`, where
`s_k = a_0 + ⋯ + a_k`. The series is Cesàro summable to `s` when `σ_N → s`
(`FejrCesaroSummable`), and the Cesàro means of a Fourier series are the Fejér means
`fejrFejerMean`. -/
@[book "def:fejr-cesaro-mean"]
noncomputable def fejrCesaroMean (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (k + 1), a n) / (N + 1)

/-- The series `∑ a_n` is Cesàro summable to `s`. -/
def FejrCesaroSummable (a : ℕ → ℂ) (s : ℂ) : Prop :=
  Tendsto (fejrCesaroMean a) atTop (𝓝 s)

attribute [local instance] fact_two_pi_pos

/-- The Fejér mean `σ_N f = (S_0 f + ⋯ + S_N f) / (N + 1)` of a function on the circle. -/
noncomputable def fejrFejerMean (f : AddCircle (2 * π) → ℂ) (N : ℕ) :
    C(AddCircle (2 * π), ℂ) :=
  ((N + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (N + 1), fserPartialSum f k

/-- The Abel mean `A(r) = ∑ a_n r^n` of the series `∑ a_n`. The series is Abel summable to `s`
when `A(r) → s` as `r → 1-` (`FejrAbelSummable`), and the Abel means of a Fourier series are
`fejrAbelMeanCircle`. -/
@[book "def:fejr-abel-mean"]
noncomputable def fejrAbelMean (a : ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑' n, a n * (r : ℂ) ^ n

/-- The series `∑ a_n` is Abel summable to `s`: its power series converges for `0 ≤ r < 1` and its
Abel means tend to `s` as `r → 1-`. -/
def FejrAbelSummable (a : ℕ → ℂ) (s : ℂ) : Prop :=
  (∀ r ∈ Ico (0 : ℝ) 1, Summable fun n => a n * (r : ℂ) ^ n) ∧
  Tendsto (fejrAbelMean a) (𝓝[<] 1) (𝓝 s)

/-- The Abel mean `A_r f(θ) = ∑_{n ∈ ℤ} r^{|n|} f̂(n) e^{inθ}` of a function on the circle. -/
noncomputable def fejrAbelMeanCircle (f : AddCircle (2 * π) → ℂ) (r : ℝ)
    (θ : AddCircle (2 * π)) : ℂ :=
  ∑' n : ℤ, (r : ℂ) ^ n.natAbs * fourierCoeff f n * fourier n θ

end Math3.N8
