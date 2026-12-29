/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# N23 Chapter 6: Laplace's method in several variables

The leading term of `∫ g(t) exp (-x φ(t)) dt` over `ℝ^d` as `x → ∞`, for a function `φ` with one
strict minimum `c` and a positive definite Hessian matrix at `c`.

The substitution `t = c + y / √x` turns the part of the integral near `c` into an integral that
converges to a Gaussian integral, by dominated convergence. The rest is exponentially smaller.
-/

open Filter MeasureTheory Set Topology
open scoped Real MatrixOrder Matrix

namespace Math3.N23

variable {d : ℕ}

/-- The Hessian matrix of `φ : ℝ^d → ℝ` at `c`, the matrix of the second partial derivatives. -/
noncomputable def hessianMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ φ) c (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Taylor's formula of order two at a critical point, uniform in the direction. -/
theorem abs_sub_half_sndFDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {c : E} (hφ : ContDiffAt ℝ 2 φ c) (h0 : fderiv ℝ φ c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : E, ‖y‖ < δ →
      |φ (c + y) - φ c - 1 / 2 * fderiv ℝ (fderiv ℝ φ) c y y| ≤ ε * ‖y‖ ^ 2 := by
  have hd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ φ z := by
    filter_upwards [hφ.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) c :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  set D := fderiv ℝ (fderiv ℝ φ) c with hD
  have h3 := h2.hasFDerivAt.isLittleO.bound hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and h3)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • y ∈ Metric.ball c δ := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => φ (c + t • y) - 1 / 2 * t ^ 2 * D y y)
        (fderiv ℝ φ (c + t • y) y - t * D y y) (Icc 0 1) t := by
    intro t ht
    have e1 : HasDerivAt (fun t : ℝ => c + t • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add c
    have e2 : HasDerivAt (fun t : ℝ => φ (c + t • y)) (fderiv ℝ φ (c + t • y) y) t :=
      (hball _ (hmem t ht)).1.hasFDerivAt.comp_hasDerivAt t e1
    have e3 : HasDerivAt (fun t : ℝ => 1 / 2 * t ^ 2 * D y y) (t * D y y) t := by
      have h := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (D y y)
      refine h.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring
    exact (e2.sub e3).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ φ (c + t • y) y - t * D y y‖ ≤ ε * ‖y‖ ^ 2 := by
    intro t ht
    have hb := (hball _ (hmem t ⟨ht.1, ht.2.le⟩)).2
    rw [h0, sub_zero, add_sub_cancel_left] at hb
    have e1 : fderiv ℝ φ (c + t • y) y - t * D y y = (fderiv ℝ φ (c + t • y) - D (t • y)) y := by
      rw [_root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    have e2 : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2.le
    rw [e1]
    calc ‖(fderiv ℝ φ (c + t • y) - D (t • y)) y‖
        ≤ ‖fderiv ℝ φ (c + t • y) - D (t • y)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖y‖ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_right (hb.trans ?_) (norm_nonneg y)
          exact mul_le_mul_of_nonneg_left e2 hε.le
      _ = ε * ‖y‖ ^ 2 := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  have e : φ (c + y) - φ c - 1 / 2 * D y y =
      φ (c + (1 : ℝ) • y) - 1 / 2 * (1 : ℝ) ^ 2 * D y y -
        (φ (c + (0 : ℝ) • y) - 1 / 2 * (0 : ℝ) ^ 2 * D y y) := by
    rw [one_smul, zero_smul, add_zero]
    ring
  rw [e, ← Real.norm_eq_abs]
  exact h

/-- A bilinear form on `ℝ^d` in terms of its matrix. -/
theorem bilin_apply_eq_dotProduct
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    D y y = WithLp.ofLp y ⬝ᵥ ((Matrix.of fun i j =>
      D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *ᵥ WithLp.ofLp y) := by
  have hy : ∀ v : EuclideanSpace ℝ (Fin d), v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    intro v
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
    exact h.symm
  have h1 : D y = ∑ i, y i • D (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hy y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h2 : ∀ F : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      F y = ∑ j, y j * F (EuclideanSpace.single j 1) := by
    intro F
    conv_lhs => rw [hy y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1, _root_.sum_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, h2]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The square root of a positive definite matrix as a linear map. -/
theorem exists_linearMap_norm_sq_eq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      LinearMap.det L ≠ 0 ∧ |LinearMap.det L| = √H.det ∧
        ∀ y, ‖L y‖ ^ 2 = WithLp.ofLp y ⬝ᵥ (H *ᵥ WithLp.ofLp y) := by
  have hSS : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hSt : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt H
  have hdet : S.det * S.det = H.det := by rw [← Matrix.det_mul, hSS]
  have hdet0 : S.det ≠ 0 := fun h => by
    rw [h, mul_zero] at hdet
    exact hH.det_pos.ne hdet
  refine ⟨Matrix.toLpLin 2 2 S, by rwa [LinearMap.det_toLpLin], ?_, fun y => ?_⟩
  · rw [LinearMap.det_toLpLin, ← hdet, Real.sqrt_mul_self_eq_abs]
  · rw [EuclideanSpace.real_norm_sq_eq, ← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSt]
    exact Finset.sum_congr rfl fun i _ => sq _

/-- The Gaussian integral of a quadratic form `‖L y‖ ^ 2`. -/
theorem integral_exp_neg_half_norm_sq
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hL : LinearMap.det L ≠ 0) :
    ∫ y, Real.exp (-(1 / 2) * ‖L y‖ ^ 2) = (2 * π) ^ ((d : ℝ) / 2) / |LinearMap.det L| := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have h1 : ∫ y, Real.exp (-(1 / 2) * ‖L y‖ ^ 2) =
      ∫ z, Real.exp (-(1 / 2) * ‖z‖ ^ 2) ∂(Measure.map L volume) :=
    (integral_map (f := fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(1 / 2) * ‖z‖ ^ 2))
      hLc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))).symm
  rw [h1, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, div_eq_inv_mul _ (|LinearMap.det L|),
    show π / (1 / 2) = 2 * π by ring]

/-- The integral near the minimum after the substitution `t = c + y / √x`. -/
theorem rpow_mul_setIntegral_ball_eq (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (c : EuclideanSpace ℝ (Fin d)) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ((x ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∫ t in Metric.ball c δ, F t =
      ∫ y, (Metric.ball c δ).indicator F (c + (√x)⁻¹ • y) := by
  have h1 := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => (Metric.ball c δ).indicator F (c + z)) (Real.sqrt_nonneg x)
  have h2 : √x ^ d = x ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [h1, integral_add_left_eq_self (fun z => (Metric.ball c δ).indicator F z) c,
    integral_indicator Metric.isOpen_ball.measurableSet, finrank_euclideanSpace_fin, h2,
    Complex.real_smul]

/-- The part of the integral far from the minimum is exponentially small. -/
theorem tendsto_laplace_tail {φ : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) {x₀ a m : ℝ} (ham : a < m)
    (hint : Integrable fun t => ‖g t‖ * Real.exp (-x₀ * φ t)) (hm : ∀ t ∈ S, m ≤ φ t) (s : ℝ) :
    Tendsto (fun x : ℝ => ((x ^ s : ℝ) : ℂ) *
      ∫ t in S, g t * (Real.exp (-x * (φ t - a)) : ℂ)) atTop (𝓝 0) := by
  set I : ℝ := ∫ t in S, ‖g t‖ * Real.exp (-x₀ * φ t) with hI
  have hlim : Tendsto (fun x : ℝ => x ^ s * Real.exp (-(m - a) * x) * (Real.exp (x₀ * m) * I))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (m - a) (sub_pos.2 ham)).mul_const
      (Real.exp (x₀ * m) * I)
    rwa [zero_mul] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop 0] with x hx hx0
  have hb : ∀ᵐ t ∂(volume.restrict S), ‖g t * (Real.exp (-x * (φ t - a)) : ℂ)‖ ≤
      ‖g t‖ * Real.exp (-x₀ * φ t) * Real.exp (-(m - a) * x + x₀ * m) := by
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hm t ht) (sub_nonneg.2 hx)]
  have h1 := norm_integral_le_of_norm_le ((hint.integrableOn (s := S)).mul_const
    (Real.exp (-(m - a) * x + x₀ * m))) hb
  rw [integral_mul_const, ← hI] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 s)]
  calc x ^ s * ‖∫ t in S, g t * (Real.exp (-x * (φ t - a)) : ℂ)‖
      ≤ x ^ s * (I * Real.exp (-(m - a) * x + x₀ * m)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0 s)
    _ = x ^ s * Real.exp (-(m - a) * x) * (Real.exp (x₀ * m) * I) := by
        rw [Real.exp_add]
        ring

/-- A Gaussian function on `ℝ^d` is integrable. -/
theorem integrable_exp_neg_mul_norm_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-κ * ‖y‖ ^ 2) := by
  have h : ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-κ * ‖y‖ ^ 2) ≠ 0 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hκ]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hκ) _).ne'
  exact Integrable.of_integral_ne_zero h

/-- The scaling of the square of the norm. -/
theorem mul_norm_inv_sqrt_smul_sq {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin d)) :
    x * ‖(√x)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hx.le, ← mul_assoc,
    mul_inv_cancel₀ hx.ne', one_mul]

/-- The points `y / √x` tend to `0`. -/
theorem tendsto_inv_sqrt_smul (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : ℝ => (√x)⁻¹ • y) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul_const y
  rwa [zero_smul] at h

/-- The exponent converges to the quadratic form. -/
theorem tendsto_laplace_exponent {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ y, ‖y‖ < δ →
      |φ (c + y) - φ c - 1 / 2 * ‖L y‖ ^ 2| ≤ ε * ‖y‖ ^ 2) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : ℝ => -x * (φ (c + (√x)⁻¹ • y) - φ c)) atTop
      (𝓝 (-(1 / 2) * ‖L y‖ ^ 2)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hy1 : 0 < ‖y‖ ^ 2 + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := hT (η / (‖y‖ ^ 2 + 1)) (div_pos hη hy1)
  have hr1 : ∀ᶠ x : ℝ in atTop, ‖(√x)⁻¹ • y‖ < δ₁ := by
    have h := (tendsto_inv_sqrt_smul y).eventually (Metric.ball_mem_nhds 0 hδ₁)
    simpa only [Metric.mem_ball, dist_zero_right] using h
  filter_upwards [hr1, eventually_gt_atTop 0] with x hx hx0
  have h2 := h1 _ hx
  have h3 : x * ‖L ((√x)⁻¹ • y)‖ ^ 2 = ‖L y‖ ^ 2 := by
    rw [map_smul, mul_norm_inv_sqrt_smul_sq hx0]
  have h4 : -x * (φ (c + (√x)⁻¹ • y) - φ c) - -(1 / 2) * ‖L y‖ ^ 2 =
      -(x * (φ (c + (√x)⁻¹ • y) - φ c - 1 / 2 * ‖L ((√x)⁻¹ • y)‖ ^ 2)) := by
    rw [← h3]
    ring
  rw [Real.dist_eq, h4, abs_neg, abs_mul, abs_of_pos hx0]
  calc x * |φ (c + (√x)⁻¹ • y) - φ c - 1 / 2 * ‖L ((√x)⁻¹ • y)‖ ^ 2|
      ≤ x * (η / (‖y‖ ^ 2 + 1) * ‖(√x)⁻¹ • y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hx0.le
    _ = η * (‖y‖ ^ 2 / (‖y‖ ^ 2 + 1)) := by
        rw [mul_left_comm, mul_norm_inv_sqrt_smul_sq hx0]
        ring
    _ < η * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hη
        rw [div_lt_one hy1]
        linarith
    _ = η := mul_one η

/-- The bound of the integrand near the minimum. -/
theorem norm_laplace_center_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {c : EuclideanSpace ℝ (Fin d)}
    {κ δ M : ℝ} (hM0 : 0 ≤ M)
    (hlow : ∀ y, ‖y‖ < δ → κ * ‖y‖ ^ 2 ≤ φ (c + y) - φ c)
    (hM : ∀ y, ‖y‖ < δ → ‖g (c + y)‖ ≤ M) {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin d)) :
    ‖(Metric.ball c δ).indicator
        (fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ)) (c + (√x)⁻¹ • y)‖ ≤
      M * Real.exp (-κ * ‖y‖ ^ 2) := by
  have hmem : c + (√x)⁻¹ • y ∈ Metric.ball c δ ↔ ‖(√x)⁻¹ • y‖ < δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
  by_cases hy : ‖(√x)⁻¹ • y‖ < δ
  · rw [indicator_of_mem (hmem.2 hy), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
    refine mul_le_mul (hM _ hy) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hM0
    have h1 := mul_le_mul_of_nonneg_left (hlow _ hy) hx.le
    have h2 : x * (κ * ‖(√x)⁻¹ • y‖ ^ 2) = κ * ‖y‖ ^ 2 := by
      rw [mul_left_comm, mul_norm_inv_sqrt_smul_sq hx]
    linarith
  · rw [indicator_of_notMem (fun h => hy (hmem.1 h)), norm_zero]
    exact mul_nonneg hM0 (Real.exp_pos _).le

/-- The integrand near the minimum converges at each point. -/
theorem tendsto_laplace_integrand {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {c : EuclideanSpace ℝ (Fin d)} (hg : ContinuousAt g c)
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ y, ‖y‖ < δ →
      |φ (c + y) - φ c - 1 / 2 * ‖L y‖ ^ 2| ≤ ε * ‖y‖ ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : ℝ => (Metric.ball c δ).indicator
        (fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ)) (c + (√x)⁻¹ • y)) atTop
      (𝓝 (g c * (Real.exp (-(1 / 2) * ‖L y‖ ^ 2) : ℂ))) := by
  have hgl : Tendsto (fun x : ℝ => g (c + (√x)⁻¹ • y)) atTop (𝓝 (g c)) := by
    have h := (tendsto_const_nhds (x := c) (f := (atTop : Filter ℝ))).add
      (tendsto_inv_sqrt_smul y)
    rw [add_zero] at h
    exact hg.tendsto.comp h
  have hlim := hgl.mul ((Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (tendsto_laplace_exponent hT y)))
  have hr1 : ∀ᶠ x : ℝ in atTop, ‖(√x)⁻¹ • y‖ < δ := by
    have h := (tendsto_inv_sqrt_smul y).eventually (Metric.ball_mem_nhds 0 hδ)
    simpa only [Metric.mem_ball, dist_zero_right] using h
  refine hlim.congr' ?_
  filter_upwards [hr1] with x hx
  have hmem : c + (√x)⁻¹ • y ∈ Metric.ball c δ := by
    rwa [mem_ball_iff_norm, add_sub_cancel_left]
  rw [indicator_of_mem hmem]
  rfl

/-- The part of the integral near the minimum converges to a Gaussian integral. -/
theorem tendsto_laplace_center {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hφm : Measurable φ) (hgm : Measurable g)
    {c : EuclideanSpace ℝ (Fin d)} (hg : ContinuousAt g c)
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ y, ‖y‖ < δ →
      |φ (c + y) - φ c - 1 / 2 * ‖L y‖ ^ 2| ≤ ε * ‖y‖ ^ 2)
    {κ δ M : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hlow : ∀ y, ‖y‖ < δ → κ * ‖y‖ ^ 2 ≤ φ (c + y) - φ c)
    (hM : ∀ y, ‖y‖ < δ → ‖g (c + y)‖ ≤ M) :
    Tendsto (fun x : ℝ => ∫ y, (Metric.ball c δ).indicator
        (fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ)) (c + (√x)⁻¹ • y)) atTop
      (𝓝 (∫ y, g c * (Real.exp (-(1 / 2) * ‖L y‖ ^ 2) : ℂ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by rwa [norm_zero]))
  have hmeas : ∀ᶠ x : ℝ in atTop, AEStronglyMeasurable (fun y => (Metric.ball c δ).indicator
      (fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ)) (c + (√x)⁻¹ • y)) volume := by
    refine Eventually.of_forall fun x => Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ) :=
      hgm.mul (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp ((hφm.sub_const _).const_mul _)))
    have h2 : Measurable fun y : EuclideanSpace ℝ (Fin d) => c + (√x)⁻¹ • y :=
      (continuous_const.add (continuous_const_smul _)).measurable
    exact (h1.indicator Metric.isOpen_ball.measurableSet).comp h2
  have hbd : ∀ᶠ x : ℝ in atTop, ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖(Metric.ball c δ).indicator
      (fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ)) (c + (√x)⁻¹ • y)‖ ≤
        M * Real.exp (-κ * ‖y‖ ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact Eventually.of_forall fun y => norm_laplace_center_le hM0 hlow hM hx y
  exact tendsto_integral_filter_of_dominated_convergence
    (fun y => M * Real.exp (-κ * ‖y‖ ^ 2)) hmeas hbd
    ((integrable_exp_neg_mul_norm_sq hκ).const_mul M)
    (Eventually.of_forall fun y => tendsto_laplace_integrand hg hT hδ y)

/-- *Laplace's method in several variables.* Let `φ : ℝ^d → ℝ` and `g : ℝ^d → ℂ` be measurable with
`∫ |g| exp (-x φ) dt < ∞` for `x ≥ x₀`, and let `c ∈ ℝ^d`. Suppose the following.

1. For each `δ > 0` the infimum of `φ` over `|t - c| ≥ δ` is larger than `φ(c)`.
2. Near `c` the function `φ` is twice continuously differentiable, and its Hessian matrix `H` at `c`
   is positive definite.
3. The function `g` is continuous at `c`.

Then `x ^ (d / 2) exp (x φ(c)) ∫ g(t) exp (-x φ(t)) dt → (2 π) ^ (d / 2) / √(det H) g(c)` as
`x → ∞`.

Condition 1 is written with a lower bound `m > φ(c)` of `φ` for `|t - c| ≥ δ`. -/
@[book "thm:sdpt-laplace-many"]
theorem sdpt_laplace_many {φ : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφm : Measurable φ) (hgm : Measurable g) {x₀ : ℝ}
    (hint : ∀ x, x₀ ≤ x → Integrable fun t => ‖g t‖ * Real.exp (-x * φ t))
    {c : EuclideanSpace ℝ (Fin d)}
    (hinf : ∀ δ > 0, ∃ m, φ c < m ∧ ∀ t, δ ≤ ‖t - c‖ → m ≤ φ t)
    (hφ : ContDiffAt ℝ 2 φ c) (hH : (hessianMatrix φ c).PosDef) (hg : ContinuousAt g c) :
    Tendsto (fun x : ℝ => ((x ^ ((d : ℝ) / 2) * Real.exp (x * φ c) : ℝ) : ℂ) *
        ∫ t, g t * (Real.exp (-x * φ t) : ℂ)) atTop
      (𝓝 (((2 * π) ^ ((d : ℝ) / 2) / √(hessianMatrix φ c).det : ℝ) * g c)) := by
  -- the point `c` is critical
  have hmin : ∀ t, φ c ≤ φ t := fun t => by
    by_cases h : t = c
    · rw [h]
    · obtain ⟨m, hm, h1⟩ := hinf ‖t - c‖ (norm_pos_iff.2 (sub_ne_zero.2 h))
      exact hm.le.trans (h1 t le_rfl)
  have h0 : fderiv ℝ φ c = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall hmin)
  -- the quadratic form is `‖L y‖ ^ 2`
  obtain ⟨L, hL0, hLdet, hLq⟩ := exists_linearMap_norm_sq_eq hH
  have hD : ∀ y, fderiv ℝ (fderiv ℝ φ) c y y = ‖L y‖ ^ 2 := fun y => by
    rw [hLq y]
    exact bilin_apply_eq_dotProduct _ y
  have hT : ∀ ε > 0, ∃ δ > 0, ∀ y, ‖y‖ < δ →
      |φ (c + y) - φ c - 1 / 2 * ‖L y‖ ^ 2| ≤ ε * ‖y‖ ^ 2 := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := abs_sub_half_sndFDeriv_le hφ h0 hε
    exact ⟨δ, hδ, fun y hy => by rw [← hD y]; exact h y hy⟩
  have hker : LinearMap.ker L = ⊥ :=
    (LinearMap.isUnit_iff_ker_eq_bot L).1 ((LinearMap.isUnit_iff_isUnit_det L).2 hL0.isUnit)
  obtain ⟨K, hK, hanti⟩ := L.exists_antilipschitzWith hker
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : ∀ y, ‖y‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖L y‖ ^ 2 := fun y => by
    have h := hanti.le_mul_dist y 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg y) h 2
  set κ : ℝ := 1 / (4 * (K : ℝ) ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hlow' : ∀ y, κ * ‖y‖ ^ 2 ≤ 1 / 4 * ‖L y‖ ^ 2 := fun y => by
    have h := mul_le_mul_of_nonneg_left (hlow y) hκ0.le
    have e : κ * ((K : ℝ) ^ 2 * ‖L y‖ ^ 2) = 1 / 4 * ‖L y‖ ^ 2 := by
      rw [hκ]
      field_simp
    rwa [e] at h
  -- the ball
  obtain ⟨δ₁, hδ₁, h1⟩ := hT κ hκ0
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  set δ : ℝ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm, hmφ⟩ := hinf δ hδ
  have hb1 : ∀ y, ‖y‖ < δ → κ * ‖y‖ ^ 2 ≤ φ (c + y) - φ c := fun y hy => by
    have h3 := (abs_le.1 (h1 y (hy.trans_le (min_le_left _ _)))).1
    linarith [hlow' y]
  have hb2 : ∀ y, ‖y‖ < δ → ‖g (c + y)‖ ≤ ‖g c‖ + 1 := fun y hy => by
    have h3 : dist (g (c + y)) (g c) < 1 := h2 (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hy.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h3
    linarith [norm_sub_norm_le (g (c + y)) (g c)]
  -- the two parts
  have hA := tendsto_laplace_center hφm hgm hg hT hκ0 hδ hb1 hb2
  have hB := tendsto_laplace_tail (φ := φ) (g := g) (S := (Metric.ball c δ)ᶜ)
    Metric.isOpen_ball.measurableSet.compl hm (hint x₀ le_rfl)
    (fun t ht => hmφ t (by simpa [dist_eq_norm] using ht)) ((d : ℝ) / 2)
  have hval : ∫ y, g c * (Real.exp (-(1 / 2) * ‖L y‖ ^ 2) : ℂ) =
      (((2 * π) ^ ((d : ℝ) / 2) / √(hessianMatrix φ c).det : ℝ) : ℂ) * g c := by
    rw [integral_const_mul, integral_complex_ofReal, integral_exp_neg_half_norm_sq hL0, hLdet,
      mul_comm]
  have hAB := hA.add hB
  rw [hval, add_zero] at hAB
  refine hAB.congr' ?_
  filter_upwards [eventually_ge_atTop x₀, eventually_gt_atTop 0] with x hx hx0
  have hi : Integrable fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ) := by
    have h3 : Integrable fun t => ‖g t‖ * Real.exp (-x * φ t) * Real.exp (x * φ c) :=
      (hint x hx).mul_const _
    have h4 : Measurable fun t => g t * (Real.exp (-x * (φ t - φ c)) : ℂ) :=
      hgm.mul (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp ((hφm.sub_const _).const_mul _)))
    refine h3.mono' h4.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add,
      show -x * φ t + x * φ c = -x * (φ t - φ c) by ring]
  have he : ∀ t, g t * (Real.exp (-x * (φ t - φ c)) : ℂ) =
      (Real.exp (x * φ c) : ℂ) * (g t * (Real.exp (-x * φ t) : ℂ)) := fun t => by
    rw [show -x * (φ t - φ c) = x * φ c + -x * φ t by ring, Real.exp_add]
    push_cast
    ring
  rw [← rpow_mul_setIntegral_ball_eq _ c δ hx0, ← mul_add,
    integral_add_compl Metric.isOpen_ball.measurableSet hi]
  simp only [he]
  rw [integral_const_mul, Complex.ofReal_mul, mul_assoc]

end Math3.N23
