/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Math3.N23.Ch01Gamma
import Math3.N23.Ch10Convolution
import Math3.Core

/-!
# N23 Chapter 10: Two transforms from the heat equation

The transform of the kernel `x / (2 √π t^(3/2)) e^(-x² / (4 t))` and of `erfc (x / (2 √t))`. For
real `s` the integrand has an explicit primitive with the complementary error function. The
identity theorem gives the formula in the half-plane `Re s > 0`.
-/

namespace Math3.N23

open Filter MeasureTheory Set Topology

theorem erfc_neg (x : ℝ) : erfc (-x) = 2 - erfc x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => Real.exp (-t ^ 2)
  simp only [neg_sq, neg_zero] at h
  have h1 : ∫ t in (0 : ℝ)..-x, Real.exp (-t ^ 2) = -∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_symm, h]
  rw [erfc, erfc, erf, erf, h1]
  ring

theorem tendsto_erfc_atBot : Tendsto erfc atBot (𝓝 2) := by
  have h := (tendsto_erfc_atTop.comp tendsto_neg_atBot_atTop).const_sub 2
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  change 2 - erfc (-x) = erfc x
  rw [erfc_neg, sub_sub_cancel]

theorem erfc_zero : erfc 0 = 1 := by
  rw [erfc, erf, intervalIntegral.integral_same, mul_zero, sub_zero]

/-- The kernel `x / (2 √π t^(3/2)) e^(-x² / (4 t))`. -/
noncomputable def heatKernel (x t : ℝ) : ℝ :=
  x / (2 * √Real.pi * t ^ (3 / 2 : ℝ)) * Real.exp (-(x ^ 2 / (4 * t)))

/-- A primitive of `e^(-a² t) heatKernel x t` with the limit 0 at `t = 0`. -/
noncomputable def heatPrimitive (x a t : ℝ) : ℝ :=
  if 0 < t then (Real.exp (-(a * x)) * erfc (x / (2 * √t) - a * √t) +
    Real.exp (a * x) * erfc (x / (2 * √t) + a * √t)) / 2 else 0

theorem heatKernel_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 ≤ heatKernel x t := by
  unfold heatKernel
  positivity

theorem rpow_three_halves {t : ℝ} (ht : 0 < t) : t ^ (3 / 2 : ℝ) = √t ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num

private theorem heat_algebra {x a r p E E₁ E₂ X₁ X₂ G : ℝ} (hr : r ≠ 0) (hp : p ≠ 0)
    (q1 : E₁ * X₁ = E * G) (q2 : E₂ * X₂ = E * G) :
    (E₁ * (-(2 / p * X₁) * (-(x / (4 * r ^ 3)) - a * (1 / (2 * r)))) +
      E₂ * (-(2 / p * X₂) * (-(x / (4 * r ^ 3)) + a * (1 / (2 * r))))) / 2 =
      E * (x / (2 * p * r ^ 3) * G) := by
  have h1 : (E₁ * (-(2 / p * X₁) * (-(x / (4 * r ^ 3)) - a * (1 / (2 * r)))) +
      E₂ * (-(2 / p * X₂) * (-(x / (4 * r ^ 3)) + a * (1 / (2 * r))))) / 2 =
      -(1 / p) * ((E₁ * X₁) * (-(x / (4 * r ^ 3)) - a * (1 / (2 * r))) +
        (E₂ * X₂) * (-(x / (4 * r ^ 3)) + a * (1 / (2 * r)))) := by ring
  rw [h1, q1, q2]
  field_simp
  ring

private theorem heat_square (x : ℝ) {r : ℝ} (h : 0 < r) (b : ℝ) :
    b * x + -(x / (2 * r) + b * r) ^ 2 = -(b ^ 2 * r ^ 2) + -(x ^ 2 / (4 * r ^ 2)) := by
  field_simp
  ring

private theorem heat_exp (x b : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (b * x) * Real.exp (-(x / (2 * √t) + b * √t) ^ 2) =
      Real.exp (-(b ^ 2 * t)) * Real.exp (-(x ^ 2 / (4 * t))) := by
  have h := heat_square x (Real.sqrt_pos.2 ht) b
  rw [Real.sq_sqrt ht.le] at h
  rw [← Real.exp_add, ← Real.exp_add, h]

private theorem heat_exp_neg (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(a * x)) * Real.exp (-(x / (2 * √t) - a * √t) ^ 2) =
      Real.exp (-(a ^ 2 * t)) * Real.exp (-(x ^ 2 / (4 * t))) := by
  have h := heat_exp x (-a) ht
  rwa [neg_mul, neg_mul, ← sub_eq_add_neg, neg_sq] at h

private theorem hasDerivAt_div_sqrt (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => x / (2 * √u)) (-(x / (4 * √t ^ 3))) t := by
  have hr : 0 < √t := Real.sqrt_pos.2 ht
  have d0 : HasDerivAt (fun u : ℝ => √u) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  refine ((hasDerivAt_const t x).fun_div (d0.const_mul 2) (mul_pos two_pos hr).ne').congr_deriv ?_
  generalize √t = r at hr
  field_simp
  ring

private theorem hasDerivAt_const_mul_erfc (c : ℝ) {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) : HasDerivAt (fun u : ℝ => c * erfc (g u))
      (c * (-(2 / √Real.pi * Real.exp (-(g t) ^ 2)) * g')) t := by
  have h : HasDerivAt (fun u : ℝ => erfc (g u))
      (-(2 / √Real.pi * Real.exp (-(g t) ^ 2)) * g') t :=
    HasDerivAt.comp (h₂ := erfc) t (hasDerivAt_erfc (g t)) hg
  exact h.const_mul c

theorem hasDerivAt_heatPrimitive (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatPrimitive x a) (Real.exp (-(a ^ 2 * t)) * heatKernel x t) t := by
  have hr : 0 < √t := Real.sqrt_pos.2 ht
  have dA := hasDerivAt_div_sqrt x ht
  have dB : HasDerivAt (fun u : ℝ => a * √u) (a * (1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul a
  have e1 : HasDerivAt (fun u : ℝ => Real.exp (-(a * x)) * erfc (x / (2 * √u) - a * √u))
      (Real.exp (-(a * x)) * (-(2 / √Real.pi * Real.exp (-(x / (2 * √t) - a * √t) ^ 2)) *
        (-(x / (4 * √t ^ 3)) - a * (1 / (2 * √t))))) t :=
    hasDerivAt_const_mul_erfc (Real.exp (-(a * x))) (dA.fun_sub dB)
  have e2 : HasDerivAt (fun u : ℝ => Real.exp (a * x) * erfc (x / (2 * √u) + a * √u))
      (Real.exp (a * x) * (-(2 / √Real.pi * Real.exp (-(x / (2 * √t) + a * √t) ^ 2)) *
        (-(x / (4 * √t ^ 3)) + a * (1 / (2 * √t))))) t :=
    hasDerivAt_const_mul_erfc (Real.exp (a * x)) (dA.fun_add dB)
  have e3 : heatPrimitive x a =ᶠ[𝓝 t] fun u : ℝ =>
      (Real.exp (-(a * x)) * erfc (x / (2 * √u) - a * √u) +
        Real.exp (a * x) * erfc (x / (2 * √u) + a * √u)) / 2 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact ite_eq_left hu
  have h := ((e1.fun_add e2).div_const 2).congr_of_eventuallyEq e3
  rw [heatKernel, rpow_three_halves ht, ← heat_algebra (a := a) hr.ne'
    (Real.sqrt_pos.2 Real.pi_pos).ne' (heat_exp_neg x a ht) (heat_exp x a ht)]
  exact h

theorem continuousWithinAt_heatPrimitive {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ContinuousWithinAt (heatPrimitive x a) (Ici 0) 0 := by
  refine continuousWithinAt_Ioi_iff_Ici.1 ?_
  have s0 : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => Real.sqrt_pos.2 ht⟩
  have sA : Tendsto (fun t : ℝ => x / (2 * √t)) (𝓝[>] 0) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp s0).const_mul_atTop (half_pos hx)).congr fun t => ?_
    change x / 2 * (√t)⁻¹ = x / (2 * √t)
    ring
  have sB : Tendsto (fun t : ℝ => a * √t) (𝓝[>] 0) (𝓝 (a * 0)) :=
    (s0.mono_right nhdsWithin_le_nhds).const_mul a
  have l1 : Tendsto (fun t : ℝ => x / (2 * √t) - a * √t) (𝓝[>] 0) atTop :=
    (sA.atTop_add sB.neg).congr fun t => (sub_eq_add_neg _ _).symm
  have l2 : Tendsto (fun t : ℝ => x / (2 * √t) + a * √t) (𝓝[>] 0) atTop := sA.atTop_add sB
  have h := (((tendsto_erfc_atTop.comp l1).const_mul (Real.exp (-(a * x)))).add
    ((tendsto_erfc_atTop.comp l2).const_mul (Real.exp (a * x)))).div_const 2
  rw [mul_zero, mul_zero, add_zero, zero_div] at h
  have h0 : heatPrimitive x a 0 = 0 := ite_eq_right (lt_irrefl 0)
  rw [ContinuousWithinAt, h0]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ite_eq_left ht).symm

theorem tendsto_heatPrimitive_atTop (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (heatPrimitive x a) atTop (𝓝 (Real.exp (-(a * x)))) := by
  have sA : Tendsto (fun t : ℝ => x / (2 * √t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop two_pos)
  have h : Tendsto (fun t : ℝ => (Real.exp (-(a * x)) * erfc (x / (2 * √t) - a * √t) +
      Real.exp (a * x) * erfc (x / (2 * √t) + a * √t)) / 2) atTop (𝓝 (Real.exp (-(a * x)))) := by
    rcases ha.eq_or_lt with rfl | ha
    · have h1 := (hasDerivAt_erfc 0).continuousAt.tendsto.comp sA
      rw [erfc_zero] at h1
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, sub_zero, add_zero]
      refine h1.congr fun t => ?_
      change erfc (x / (2 * √t)) = _
      ring
    · have sB : Tendsto (fun t : ℝ => a * √t) atTop atTop :=
        Real.tendsto_sqrt_atTop.const_mul_atTop ha
      have l1 : Tendsto (fun t : ℝ => x / (2 * √t) - a * √t) atTop atBot :=
        (sA.add_atBot (tendsto_neg_atTop_atBot.comp sB)).congr fun t =>
          (sub_eq_add_neg _ _).symm
      have l2 : Tendsto (fun t : ℝ => x / (2 * √t) + a * √t) atTop atTop := sA.add_atTop sB
      have h := (((tendsto_erfc_atBot.comp l1).const_mul (Real.exp (-(a * x)))).add
        ((tendsto_erfc_atTop.comp l2).const_mul (Real.exp (a * x)))).div_const 2
      rwa [mul_zero, add_zero, mul_div_cancel_right₀ _ (two_ne_zero' ℝ)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (ite_eq_left ht).symm

theorem heatKernel_laplace_real {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    IntegrableOn (fun t => Real.exp (-(a ^ 2 * t)) * heatKernel x t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(a ^ 2 * t)) * heatKernel x t = Real.exp (-(a * x)) := by
  have h1 := continuousWithinAt_heatPrimitive hx a
  have h2 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (heatPrimitive x a) (Real.exp (-(a ^ 2 * t)) * heatKernel x t) t :=
    fun t ht => hasDerivAt_heatPrimitive x a ht
  have h3 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-(a ^ 2 * t)) * heatKernel x t :=
    fun t ht => mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg hx ht)
  have h4 := tendsto_heatPrimitive_atTop x ha
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h1 h2 h3 h4, ?_⟩
  have h0 : heatPrimitive x a 0 = 0 := ite_eq_right (lt_irrefl 0)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h1 h2 h3 h4, h0, sub_zero]

theorem integrableOn_heatKernel {x : ℝ} (hx : 0 < x) : IntegrableOn (heatKernel x) (Ioi 0) := by
  refine (heatKernel_laplace_real hx le_rfl).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  change Real.exp (-(0 ^ 2 * t)) * heatKernel x t = heatKernel x t
  rw [zero_pow two_ne_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]

/-- `∫_0^t x / (2 √π u^(3/2)) e^(-x² / (4 u)) du = erfc (x / (2 √t))`. -/
theorem integral_heatKernel {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, heatKernel x u = erfc (x / (2 * √t)) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (heatPrimitive x 0) (heatKernel x u) u := by
    intro u hu
    refine (hasDerivAt_heatPrimitive x 0 hu).congr_deriv ?_
    rw [zero_pow two_ne_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
  have hc : ContinuousOn (heatPrimitive x 0) (Icc 0 t) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      exact (continuousWithinAt_heatPrimitive hx 0).mono Icc_subset_Ici_self
    · exact (hd u h).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (heatKernel x) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      ((integrableOn_heatKernel hx).mono_set Ioc_subset_Ioi_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc (fun u hu => hd u hu.1) hi,
    heatPrimitive, heatPrimitive, ite_eq_left ht, ite_eq_right (lt_irrefl 0)]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, sub_zero, add_zero]
  ring

theorem convergesAbsolutely_of_integrableOn {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) {s : ℂ}
    (hs : 0 ≤ s.re) : ConvergesAbsolutely f s := by
  refine Integrable.mono' (g := fun t => ‖f t‖) (Integrable.norm hf)
    ((continuous_cexp_neg_mul s).aestronglyMeasurable.mul (Integrable.aestronglyMeasurable hf))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  rw [norm_mul, norm_cexp_neg_mul_ofReal]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (mul_nonneg hs (le_of_lt ht))

theorem laplaceTransform_heatKernel {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun t => (heatKernel x t : ℂ)) s = Complex.exp (-(x * s ^ (1 / 2 : ℂ))) := by
  have hK : IntegrableOn (fun t => (heatKernel x t : ℂ)) (Ioi 0) :=
    Integrable.ofReal (integrableOn_heatKernel hx)
  have hL : LocallyIntegrableOn (fun t => (heatKernel x t : ℂ)) (Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hK).locallyIntegrableOn
  have h0 := (convergesAbsolutely_of_integrableOn hK (s := 0) le_rfl).hasLaplaceTransform
  have hd := (lopc_abscissa hL h0).2.1
  rw [Complex.zero_re] at hd
  have hsp (z : ℂ) (hz : 0 < z.re) : z ∈ Complex.slitPlane := Or.inl hz
  refine eqOn_of_eventually_ofReal (D := {z : ℂ | 0 < z.re}) (x := 1) (isOpen_re_gt 0)
    (f := laplaceTransform fun t => (heatKernel x t : ℂ))
    (convex_halfSpace_re_gt 0).isPreconnected
    (g := fun z => Complex.exp (-(x * z ^ (1 / 2 : ℂ)))) hd ?_ (by simp) ?_ hs
  · intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) z :=
      differentiableAt_id.cpow (differentiableAt_const _) (hsp z hz)
    exact (h1.const_mul (x : ℂ)).neg.cexp.differentiableWithinAt
  · filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with r hr
    have hr' : (0 : ℝ) < r := hr
    have hre : 0 ≤ (r : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hr'.le
    have hsq : √r ^ 2 = r := Real.sq_sqrt hr'.le
    have e1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(r * t)) * (heatKernel x t : ℂ) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-(√r ^ 2 * t)) * heatKernel x t : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, hsq]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    have e2 : (r : ℂ) ^ (1 / 2 : ℂ) = (√r : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr'.le]
      norm_num
    change laplaceTransform _ (r : ℂ) = Complex.exp (-(x * (r : ℂ) ^ (1 / 2 : ℂ)))
    rw [(convergesAbsolutely_of_integrableOn hK hre).hasLaplaceTransform.eq, e1,
      (heatKernel_laplace_real hx (Real.sqrt_nonneg r)).2, e2, Complex.ofReal_exp]
    push_cast
    rw [mul_comm]

/-- *Two transforms from the heat equation.* Let `x > 0`, and let `√s = s^(1/2)` be the principal
root. For `Re s > 0` the integrals converge absolutely, and

`∫_0^∞ e^(-st) x / (2 √π t^(3/2)) e^(-x² / (4 t)) dt = e^(-x √s)`,
`∫_0^∞ e^(-st) erfc (x / (2 √t)) dt = e^(-x √s) / s`. -/
@[book "prop:lopc-heat"]
theorem lopc_heat {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    (IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * ((x / (2 * √Real.pi * t ^ (3 / 2 : ℝ)) *
        Real.exp (-(x ^ 2 / (4 * t))) : ℝ) : ℂ)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * ((x / (2 * √Real.pi * t ^ (3 / 2 : ℝ)) *
        Real.exp (-(x ^ 2 / (4 * t))) : ℝ) : ℂ) = Complex.exp (-(x * s ^ (1 / 2 : ℂ)))) ∧
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * (erfc (x / (2 * √t)) : ℂ)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * (erfc (x / (2 * √t)) : ℂ) =
        Complex.exp (-(x * s ^ (1 / 2 : ℂ))) / s := by
  have hK : IntegrableOn (fun t => (heatKernel x t : ℂ)) (Ioi 0) :=
    Integrable.ofReal (integrableOn_heatKernel hx)
  have h1 := convergesAbsolutely_of_integrableOn hK hs.le
  refine ⟨⟨h1, h1.hasLaplaceTransform.eq.symm.trans (laplaceTransform_heatKernel hx hs)⟩, ?_⟩
  have h2 := lopc_fractional_transform one_pos hs h1
  have e : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (-(s * t)) *
      fractionalIntegral 1 (fun t => (heatKernel x t : ℂ)) t =
        Complex.exp (-(s * t)) * (erfc (x / (2 * √t)) : ℂ) := by
    intro t ht
    rw [fractionalIntegral_one, intervalIntegral.integral_ofReal, integral_heatKernel hx ht]
  refine ⟨IntegrableOn.congr_fun h2.1 e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, ← h2.1.hasLaplaceTransform.eq, h2.2,
    laplaceTransform_heatKernel hx hs, Complex.ofReal_one, Complex.cpow_neg_one]
  exact (div_eq_inv_mul _ _).symm

end Math3.N23
