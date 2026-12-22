/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Math3.Core

/-!
# N8 Chapter 12: Fourier analysis and partial differential equations

The statements of Chapter 12 of N8 Fourier Analysis. The space `ℝⁿ` is a finite-dimensional real
inner product space `V` with its Lebesgue measure `volume`, and `n` is `Module.finrank ℝ V`. The
Fourier transform of `f : V → ℂ` is Mathlib's `𝓕 f`, and the tempered distributions are
Mathlib's `𝓢'(V, ℂ)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory
open scoped Real FourierTransform SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The heat kernel -/

variable (V) in
/-- The heat kernel `K_t(x) = (4πt)^{-n/2} e^{-|x|²/(4t)}` on `V`. Its transform
`e^{-4π²t|ξ|²}` is `fpde_heat_kernel_fourier`. -/
@[book "def:fpde-heat-kernel"]
noncomputable def fpdeHeatKernel (t : ℝ) (x : V) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ V / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The transform of the heat kernel `K_t` is `e^{-4π²t|ξ|²}` for `t > 0`. -/
theorem fpde_heat_kernel_fourier {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x => (fpdeHeatKernel V t x : ℂ)) ξ = cexp (-4 * π ^ 2 * t * ‖ξ‖ ^ 2) := by
  have h4 : (0 : ℝ) < 4 * π * t := by positivity
  have hb : 0 < ((1 / (4 * t) : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have e1 : (fun x : V => (fpdeHeatKernel V t x : ℂ)) =
      (((4 * π * t) ^ (-(Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ) •
        fun x : V => cexp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    have e : ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ) = -((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 := by
      push_cast
      ring
    rw [fpdeHeatKernel, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_exp, e]
  have hs := VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ V)
    (fun x : V => cexp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2))
    (((4 * π * t) ^ (-(Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ)
  have hq : (π : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) = ((4 * π * t : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_one, div_div_eq_mul_div, div_one]
    push_cast
    ring
  have hne : ((4 * π * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h4.ne'
  have h1 : (((4 * π * t) ^ (-(Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ) *
      ((π : ℂ) / ((1 / (4 * t) : ℝ) : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) = 1 := by
    rw [hq, ofReal_cpow h4.le]
    push_cast
    rw [cpow_neg]
    refine inv_mul_cancel₀ ?_
    rw [Ne, cpow_eq_zero_iff]
    push_cast at hne
    exact fun h => hne h.1
  have h2 : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((1 / (4 * t) : ℝ) : ℂ) =
      -4 * (π : ℂ) ^ 2 * t * (‖ξ‖ : ℂ) ^ 2 := by
    rw [ofReal_div, ofReal_one, div_div_eq_mul_div, div_one]
    push_cast
    ring
  have hf : 𝓕 (fun x => (fpdeHeatKernel V t x : ℂ)) ξ =
      (((4 * π * t) ^ (-(Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (fun x : V => cexp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ := by
    rw [e1]
    exact congrFun hs ξ
  rw [hf, fourier_gaussian_innerProductSpace hb ξ, ← mul_assoc, h1, one_mul, h2]

/-- The heat kernel is a good kernel, part 1: `K_t > 0` and `∫ K_t = 1` for `t > 0`. The decay
`∫_{|x| ≥ δ} K_t → 0` (part 2), the semigroup law `K_s * K_t = K_{s+t}` (part 3) and the heat
equation `∂_t K_t = Δ K_t` (part 4) are not stated. -/
@[book "prop:fpde-heat-good-kernel"]
theorem fpde_heat_good_kernel {t : ℝ} (ht : 0 < t) :
    (∀ x : V, 0 < fpdeHeatKernel V t x) ∧ ∫ x : V, fpdeHeatKernel V t x = 1 := by
  have h4 : (0 : ℝ) < 4 * π * t := by positivity
  refine ⟨fun x => by unfold fpdeHeatKernel; positivity, ?_⟩
  have e : ∀ x : V, Real.exp (-‖x‖ ^ 2 / (4 * t)) = Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) :=
    fun x => by
      congr 1
      ring
  have hq : π / (1 / (4 * t)) = 4 * π * t := by
    rw [div_div_eq_mul_div, div_one]
    ring
  simp only [fpdeHeatKernel, e]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), hq,
    Real.rpow_neg h4.le]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos h4 _).ne'

/-! ### The half-plane -/

/-- The Poisson kernel for the half-plane, `P_y(x) = y / (π (x² + y²))`. The transform
`e^{-2πy|ξ|}` of the book is not stated. -/
@[book "def:fpde-half-plane-kernel"]
noncomputable def fpdeHalfPlaneKernel (y x : ℝ) : ℝ :=
  y / (π * (x ^ 2 + y ^ 2))

/-! ### Fourier multipliers -/

/-- The operator `T_m u = 𝓕⁻(m 𝓕u)` with the multiplier `m`, on the tempered distributions
(case 1). It is Mathlib's `fourierMultiplierCLM`, whose product of a distribution with `m` is the
product of the book when `m` has temperate growth. That `T_m` maps `𝓢(V, ℂ)` to itself (Mathlib's
`SchwartzMap.fourierMultiplierCLM`) and the operator on `L²` for a bounded measurable `m`
(case 2) are not stated. -/
@[book "def:fpde-multiplier"]
noncomputable def fpdeMultiplier (m : V → ℂ) : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ m

theorem fpde_multiplier_apply (m : V → ℂ) (u : 𝓢'(V, ℂ)) :
    fpdeMultiplier m u = 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ m (𝓕 u)) :=
  rfl

open LineDeriv Laplacian in
/-- The Laplacian is the multiplier `-4π²|ξ|²`, written `-(2π)² T_{|ξ|²}`, and the first
derivative `∂_v` in a direction `v` is the multiplier `2πi ⟨ξ, v⟩`, written `2πi T_{⟨ξ, v⟩}`. The
operators `∑ a_β ∂^β` of higher order in part 2 are not stated. -/
@[book "prop:fpde-laplacian-multiplier"]
theorem fpde_laplacian_multiplier (u : 𝓢'(V, ℂ)) (v : V) :
    Δ u = -(2 * π) ^ 2 • fpdeMultiplier (fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) u ∧
      ∂_{v} u = (2 * π * I) • fpdeMultiplier (fun ξ => ((inner ℝ ξ v : ℝ) : ℂ)) u :=
  ⟨TemperedDistribution.laplacian_eq_fourierMultiplierCLM u,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM v u⟩

end Math3.N8
