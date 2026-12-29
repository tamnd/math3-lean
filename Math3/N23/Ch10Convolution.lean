/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Math3.N23.Ch05Watson
import Math3.N23.Ch10Transform
import Math3.Core

/-!
# N23 Chapter 10: Convolution, fractional integrals and Abel's equation

The transform of a convolution on the half-line, the rules for fractional integrals, and the
solution of Abel's integral equation.
-/

namespace Math3.N23

open Filter MeasureTheory Set Topology

/-! ## The convolution on the half-line -/

/-- The convolution `(f * g)(t) = ∫_0^t f(t - u) g(u) du` of two functions on `[0, ∞)`. -/
noncomputable def laplaceConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, f (t - u) * g u

theorem laplaceConv_comm (f g : ℝ → ℂ) (t : ℝ) : laplaceConv f g t = laplaceConv g f t := by
  have h : ∫ u in (0 : ℝ)..t, g (t - (t - u)) * f (t - u) = ∫ u in (0 : ℝ)..t, g (t - u) * f u := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun u => g (t - u) * f u) t
    rw [sub_self, sub_zero] at h1
    exact h1
  rw [laplaceConv, laplaceConv, ← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [sub_sub_cancel, mul_comm]

/-- The value at `t` depends only on the values on `[0, t]`. -/
theorem laplaceConv_congr {f f' g g' : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ u ∈ Icc 0 t, f u = f' u) (hg : ∀ u ∈ Icc 0 t, g u = g' u) :
    laplaceConv f g t = laplaceConv f' g' t := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  rw [hf (t - u) ⟨sub_nonneg.2 hu.2, sub_le_self t hu.1⟩, hg u hu]

theorem laplaceConv_congr_ae {f g g' : ℝ → ℂ} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (h : ∀ᵐ u : ℝ, u ∈ Icc 0 T → g u = g' u) : laplaceConv f g t = laplaceConv f g' t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h] with u hu hu'
  rw [uIoc_of_le ht.1] at hu'
  rw [hu ⟨hu'.1.le, hu'.2.trans ht.2⟩]

theorem ae_intervalIntegrable_conv {p q : ℝ → ℂ} (hp : IntegrableOn p (Ioi 0))
    (hq : IntegrableOn q (Ioi 0)) :
    ∀ᵐ t : ℝ, 0 < t → IntervalIntegrable (fun u => p (t - u) * q u) volume 0 t := by
  have hp' := (integrable_indicator_iff measurableSet_Ioi).2 hp
  have hq' := (integrable_indicator_iff measurableSet_Ioi).2 hq
  have h := hq'.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ) hp'
  filter_upwards [h] with t ht h0
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le]
  refine IntegrableOn.congr_fun (Integrable.integrableOn ht) (fun u hu => ?_) measurableSet_Ioo
  have h1 : u ∈ Ioi (0 : ℝ) := hu.1
  have h2 : t - u ∈ Ioi (0 : ℝ) := sub_pos.2 hu.2
  change (Ioi (0 : ℝ)).indicator q u * (Ioi (0 : ℝ)).indicator p (t - u) = p (t - u) * q u
  rw [indicator_of_mem h1, indicator_of_mem h2, mul_comm]

theorem integrableOn_laplaceConv {p q : ℝ → ℂ} (hp : IntegrableOn p (Ioi 0))
    (hq : IntegrableOn q (Ioi 0)) : IntegrableOn (laplaceConv p q) (Ioi 0) := by
  have h := (integrable_posConvolution hq hp (ContinuousLinearMap.mul ℝ ℂ)).integrableOn
    (s := Ioi (0 : ℝ))
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  refine (indicator_of_mem ht _).trans ?_
  change ∫ u in (0 : ℝ)..t, q u * p (t - u) = ∫ u in (0 : ℝ)..t, p (t - u) * q u
  exact intervalIntegral.integral_congr fun u _ => mul_comm _ _

theorem integral_laplaceConv {p q : ℝ → ℂ} (hp : IntegrableOn p (Ioi 0))
    (hq : IntegrableOn q (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), laplaceConv p q t =
      (∫ t in Ioi (0 : ℝ), p t) * ∫ t in Ioi (0 : ℝ), q t := by
  have h : ∫ t in Ioi (0 : ℝ), ∫ u in (0 : ℝ)..t, q u * p (t - u) =
      (∫ t in Ioi (0 : ℝ), q t) * ∫ t in Ioi (0 : ℝ), p t :=
    integral_posConvolution hq hp (ContinuousLinearMap.mul ℝ ℂ)
  rw [mul_comm, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  exact intervalIntegral.integral_congr fun u _ => mul_comm _ _

theorem integral_norm_laplaceConv_le {p q : ℝ → ℂ} (hp : IntegrableOn p (Ioi 0))
    (hq : IntegrableOn q (Ioi 0)) : ∫ t in Ioi (0 : ℝ), ‖laplaceConv p q t‖ ≤
      (∫ t in Ioi (0 : ℝ), ‖p t‖) * ∫ t in Ioi (0 : ℝ), ‖q t‖ := by
  have hp' : IntegrableOn (fun t => ‖p t‖) (Ioi 0) := Integrable.norm hp
  have hq' : IntegrableOn (fun t => ‖q t‖) (Ioi 0) := Integrable.norm hq
  have h : ∫ t in Ioi (0 : ℝ), ∫ u in (0 : ℝ)..t, ‖q u‖ * ‖p (t - u)‖ =
      (∫ t in Ioi (0 : ℝ), ‖q t‖) * ∫ t in Ioi (0 : ℝ), ‖p t‖ :=
    integral_posConvolution hq' hp' (ContinuousLinearMap.mul ℝ ℝ)
  have hi : IntegrableOn (fun t => ∫ u in (0 : ℝ)..t, ‖q u‖ * ‖p (t - u)‖) (Ioi 0) :=
    ((integrable_posConvolution hq' hp' (ContinuousLinearMap.mul ℝ ℝ)).integrableOn
      (s := Ioi (0 : ℝ))).congr_fun (fun t ht => indicator_of_mem ht _) measurableSet_Ioi
  rw [mul_comm, ← h]
  refine setIntegral_mono_on (Integrable.norm (integrableOn_laplaceConv hp hq)) hi
    measurableSet_Ioi fun t ht => ?_
  refine (intervalIntegral.norm_integral_le_integral_norm (le_of_lt ht)).trans_eq ?_
  refine intervalIntegral.integral_congr fun u _ => ?_
  change ‖p (t - u) * q u‖ = ‖q u‖ * ‖p (t - u)‖
  rw [norm_mul, mul_comm]

theorem integral_norm_indicator_Icc (T : ℝ) (h : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), ‖(Icc 0 T).indicator h t‖ = ∫ t in Icc 0 T, ‖h t‖ := by
  have h1 : Ioi (0 : ℝ) ∩ Icc 0 T = Ioc 0 T := by
    ext u
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.le, h.2⟩⟩
  simp only [norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator measurableSet_Icc, h1, integral_Icc_eq_integral_Ioc]

/-- The convolution of two integrable functions on `[0, T]`. -/
theorem laplaceConv_Icc {f g : ℝ → ℂ} {T : ℝ} (hf : IntegrableOn f (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T)) :
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → IntervalIntegrable (fun u => f (t - u) * g u) volume 0 t) ∧
      IntegrableOn (laplaceConv f g) (Icc 0 T) ∧
      ∫ t in Icc 0 T, ‖laplaceConv f g t‖ ≤ (∫ t in Icc 0 T, ‖f t‖) * ∫ t in Icc 0 T, ‖g t‖ := by
  have hf' := ((integrable_indicator_iff measurableSet_Icc).2 hf).integrableOn (s := Ioi (0 : ℝ))
  have hg' := ((integrable_indicator_iff measurableSet_Icc).2 hg).integrableOn (s := Ioi (0 : ℝ))
  have hc : ∀ t ∈ Icc 0 T, laplaceConv ((Icc 0 T).indicator f) ((Icc 0 T).indicator g) t =
      laplaceConv f g t := fun t ht =>
    laplaceConv_congr ht.1 (fun u hu => indicator_of_mem (⟨hu.1, hu.2.trans ht.2⟩ : u ∈ Icc 0 T) _)
      fun u hu => indicator_of_mem (⟨hu.1, hu.2.trans ht.2⟩ : u ∈ Icc 0 T) _
  have hi := integrableOn_laplaceConv hf' hg'
  have hi' : IntegrableOn (laplaceConv ((Icc 0 T).indicator f) ((Icc 0 T).indicator g))
      (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 (hi.mono_set Ioc_subset_Ioi_self)
  refine ⟨?_, hi'.congr_fun hc measurableSet_Icc, ?_⟩
  · filter_upwards [ae_intervalIntegrable_conv hf' hg'] with t h ht
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).1 (h h0)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).2
      (h1.congr_fun (fun u hu => ?_) measurableSet_Ioo)
    have h2 : t - u ∈ Icc 0 T := ⟨sub_nonneg.2 hu.2.le, (sub_le_self t hu.1.le).trans ht.2⟩
    have h3 : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.2⟩
    change (Icc 0 T).indicator f (t - u) * (Icc 0 T).indicator g u = f (t - u) * g u
    rw [indicator_of_mem h2, indicator_of_mem h3]
  · have h1 : ∫ t in Icc 0 T, ‖laplaceConv f g t‖ = ∫ t in Icc 0 T,
        ‖laplaceConv ((Icc 0 T).indicator f) ((Icc 0 T).indicator g) t‖ :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg norm (hc t ht).symm
    rw [h1, integral_Icc_eq_integral_Ioc, ← integral_norm_indicator_Icc T f,
      ← integral_norm_indicator_Icc T g]
    exact (setIntegral_mono_set (Integrable.norm hi) (Eventually.of_forall fun t => norm_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset).trans (integral_norm_laplaceConv_le hf' hg')

theorem LocallyIntegrableOn.integrableOn_Icc {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (T : ℝ) : IntegrableOn f (Icc 0 T) :=
  hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc

theorem locallyIntegrableOn_of_Icc {f : ℝ → ℂ} (h : ∀ T : ℝ, 0 ≤ T → IntegrableOn f (Icc 0 T)) :
    LocallyIntegrableOn f (Ici 0) := by
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).2 fun K hK hc => ?_
  obtain ⟨T, hT⟩ := hc.bddAbove
  exact (h (max T 0) (le_max_right _ _)).mono_set
    fun x hx => ⟨hK hx, (hT hx).trans (le_max_left _ _)⟩

theorem locallyIntegrableOn_laplaceConv {f g : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) : LocallyIntegrableOn (laplaceConv f g) (Ici 0) :=
  locallyIntegrableOn_of_Icc fun T _ =>
    (laplaceConv_Icc (LocallyIntegrableOn.integrableOn_Icc hf T)
      (LocallyIntegrableOn.integrableOn_Icc hg T)).2.1

theorem cexp_mul_laplaceConv (f g : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    Complex.exp (-(s * t)) * laplaceConv f g t =
      laplaceConv (fun u : ℝ => Complex.exp (-(s * u)) * f u)
        (fun u : ℝ => Complex.exp (-(s * u)) * g u) t := by
  rw [laplaceConv, laplaceConv, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h : Complex.exp (-(s * t)) =
      Complex.exp (-(s * ((t - u : ℝ) : ℂ))) * Complex.exp (-(s * u)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  change Complex.exp (-(s * t)) * (f (t - u) * g u) =
    Complex.exp (-(s * ((t - u : ℝ) : ℂ))) * f (t - u) * (Complex.exp (-(s * u)) * g u)
  rw [h]
  ring

theorem ConvergesAbsolutely.hasLaplaceTransform' {f : ℝ → ℂ} {s : ℂ}
    (h : ConvergesAbsolutely f s) : HasLaplaceTransform f s (laplaceTransform f s) := by
  rw [h.hasLaplaceTransform.eq]
  exact h.hasLaplaceTransform

theorem convergesAbsolutely_laplaceConv {f g : ℝ → ℂ} {s : ℂ} (hf : ConvergesAbsolutely f s)
    (hg : ConvergesAbsolutely g s) : ConvergesAbsolutely (laplaceConv f g) s ∧
      laplaceTransform (laplaceConv f g) s = laplaceTransform f s * laplaceTransform g s := by
  have h : ConvergesAbsolutely (laplaceConv f g) s :=
    IntegrableOn.congr_fun (integrableOn_laplaceConv hf hg)
      (fun t _ => (cexp_mul_laplaceConv f g s t).symm) measurableSet_Ioi
  refine ⟨h, ?_⟩
  rw [h.hasLaplaceTransform.eq, hf.hasLaplaceTransform.eq, hg.hasLaplaceTransform.eq]
  refine Eq.trans ?_ (integral_laplaceConv hf hg)
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => cexp_mul_laplaceConv f g s t

/-- *The transform of a convolution.* Let `f` and `g` be locally integrable on `[0, ∞)`, and let
`(f * g)(t) = ∫_0^t f(t - u) g(u) du`.

1. The integral converges absolutely for almost every `t ≥ 0`. The function `f * g` is locally
integrable, and `f * g = g * f`. (This equation holds for every `t`, with the convention that an
integral that does not converge absolutely has the value 0.)
2. If the transforms of `f` and `g` converge absolutely at `s`, then so does the transform of
`f * g`, and it is `F(s) G(s)`. -/
@[book "thm:lopc-convolution"]
theorem lopc_convolution {f g : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) :
    ((∀ᵐ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => f (t - u) * g u) volume 0 t) ∧
      LocallyIntegrableOn (laplaceConv f g) (Ici 0) ∧
      ∀ t, laplaceConv f g t = laplaceConv g f t) ∧
    ∀ s : ℂ, ConvergesAbsolutely f s → ConvergesAbsolutely g s →
      ConvergesAbsolutely (laplaceConv f g) s ∧
        laplaceTransform (laplaceConv f g) s = laplaceTransform f s * laplaceTransform g s := by
  refine ⟨⟨?_, locallyIntegrableOn_laplaceConv hf hg, laplaceConv_comm f g⟩,
    fun s h1 h2 => convergesAbsolutely_laplaceConv h1 h2⟩
  have h (n : ℕ) := (laplaceConv_Icc (LocallyIntegrableOn.integrableOn_Icc hf n)
    (LocallyIntegrableOn.integrableOn_Icc hg n)).1
  filter_upwards [ae_all_iff.2 h] with t ht h0
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ht n ⟨h0, hn⟩

/-! ## Fractional integrals -/

/-- The kernel `t^(α - 1) / Γ(α)`. -/
noncomputable def fracKernel (α : ℝ) (t : ℝ) : ℂ := ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)

/-- *Fractional integral.* The fractional integral of `f` of order `α > 0` is
`I^α f(t) = Γ(α)⁻¹ ∫_0^t (t - u)^(α - 1) f(u) du`. The book defines it for the `t` at which the
integral converges absolutely; here it has the value 0 at the other points. -/
@[book "def:lopc-fractional"]
noncomputable def fractionalIntegral (α : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.Gamma α : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, (((t - u) ^ (α - 1) : ℝ) : ℂ) * f u

theorem fractionalIntegral_eq (α : ℝ) (f : ℝ → ℂ) :
    fractionalIntegral α f = laplaceConv (fracKernel α) f := by
  funext t
  rw [fractionalIntegral, laplaceConv, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  change (Real.Gamma α : ℂ)⁻¹ * ((((t - u) ^ (α - 1) : ℝ) : ℂ) * f u) =
    (((t - u) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f u
  rw [Complex.ofReal_div]
  ring

theorem gamma_ofReal_ne_zero {α : ℝ} (hα : 0 < α) : (Real.Gamma α : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hα).ne'

theorem integrableOn_fracKernel {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fracKernel α) (Icc 0 T) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
    (by linarith : -1 < α - 1)).div_const (Real.Gamma α)
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 h
  exact Integrable.ofReal h1

theorem integral_norm_fracKernel {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Icc 0 T, ‖fracKernel α t‖ = T ^ α / Real.Gamma (α + 1) := by
  have h1 : ∫ t in Icc 0 T, ‖fracKernel α t‖ = ∫ t in Icc 0 T, t ^ (α - 1) / Real.Gamma α := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    change ‖((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)‖ = t ^ (α - 1) / Real.Gamma α
    rw [Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg ht.1 _) (Real.Gamma_pos_of_pos hα).le)]
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero, div_div, ← Real.Gamma_add_one hα.ne']

theorem locallyIntegrableOn_fracKernel {α : ℝ} (hα : 0 < α) :
    LocallyIntegrableOn (fracKernel α) (Ici 0) :=
  locallyIntegrableOn_of_Icc fun _ hT => integrableOn_fracKernel hα hT

theorem locallyIntegrableOn_fractionalIntegral {α : ℝ} (hα : 0 < α) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) :
    LocallyIntegrableOn (fractionalIntegral α f) (Ici 0) := by
  rw [fractionalIntegral_eq]
  exact locallyIntegrableOn_laplaceConv (locallyIntegrableOn_fracKernel hα) hf

/-- The transform of `t^(α - 1) / Γ(α)` is `s^(-α)`. -/
theorem convergesAbsolutely_fracKernel {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 0 < s.re) :
    ConvergesAbsolutely (fracKernel α) s ∧
      laplaceTransform (fracKernel α) s = s ^ (-(α : ℂ)) := by
  have e (t : ℝ) : Complex.exp (-(s * t)) * ((t ^ (α - 1) : ℝ) : ℂ) * (Real.Gamma α : ℂ)⁻¹ =
      Complex.exp (-(s * t)) * fracKernel α t := by
    rw [fracKernel, Complex.ofReal_div]
    ring
  have h : ConvergesAbsolutely (fracKernel α) s :=
    IntegrableOn.congr_fun (Integrable.mul_const (integrableOn_cexp_mul_rpow hα hs) _)
      (fun t _ => e t) measurableSet_Ioi
  refine ⟨h, ?_⟩
  have e2 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * fracKernel α t = ∫ t in Ioi (0 : ℝ),
      Complex.exp (-(s * t)) * ((t ^ (α - 1) : ℝ) : ℂ) * (Real.Gamma α : ℂ)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => (e t).symm
  rw [h.hasLaplaceTransform.eq, e2, integral_mul_const, integral_cexp_mul_rpow hα hs,
    Complex.Gamma_ofReal, mul_right_comm, mul_inv_cancel₀ (gamma_ofReal_ne_zero hα), one_mul]

/-- *Rules for fractional integrals*, part 3. Let `α > 0`, and let the transform `F` of `f` converge
absolutely at a point `s` with `Re s > 0`. Then the transform of `I^α f` converges absolutely at
`s`, and it is `s^(-α) F(s)` with the principal branch.

Partial: this is part 3 of the proposition. Parts 1 and 2 are `lopc_fractional`. -/
@[book "prop:lopc-fractional"]
theorem lopc_fractional_transform {α : ℝ} (hα : 0 < α) {f : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (h : ConvergesAbsolutely f s) : ConvergesAbsolutely (fractionalIntegral α f) s ∧
      laplaceTransform (fractionalIntegral α f) s = s ^ (-(α : ℂ)) * laplaceTransform f s := by
  have h1 := convergesAbsolutely_fracKernel hα hs
  have h2 := convergesAbsolutely_laplaceConv h1.1 h
  rw [fractionalIntegral_eq]
  rwa [h1.2] at h2

theorem cpow_neg_add {s : ℝ} (hs : 0 < s) (α β : ℝ) :
    (s : ℂ) ^ (-((α + β : ℝ) : ℂ)) = (s : ℂ) ^ (-(α : ℂ)) * (s : ℂ) ^ (-(β : ℂ)) := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hs.ne'), Complex.ofReal_add, neg_add]

/-- The rule `I^α I^β f = I^(α + β) f` for a function with an absolutely convergent transform. -/
theorem fractionalIntegral_comp_aux {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (h : ∀ s : ℝ, 0 < s → ConvergesAbsolutely f s) :
    ∀ᵐ t : ℝ, 0 ≤ t →
      fractionalIntegral α (fractionalIntegral β f) t = fractionalIntegral (α + β) f t := by
  refine (lopc_unique (a := 0) (locallyIntegrableOn_fractionalIntegral hα
    (locallyIntegrableOn_fractionalIntegral hβ hf))
    (locallyIntegrableOn_fractionalIntegral (add_pos hα hβ) hf) fun s hs => ?_).1
  have hs' : 0 < (s : ℂ).re := by rwa [Complex.ofReal_re]
  have a1 := lopc_fractional_transform hβ hs' (h s hs)
  have a2 := lopc_fractional_transform hα hs' a1.1
  have a3 := lopc_fractional_transform (add_pos hα hβ) hs' (h s hs)
  refine ⟨_, a2.1.hasLaplaceTransform', ?_⟩
  have e : laplaceTransform (fractionalIntegral α (fractionalIntegral β f)) s =
      laplaceTransform (fractionalIntegral (α + β) f) s := by
    rw [a2.2, a1.2, a3.2, cpow_neg_add hs, mul_assoc]
  rw [e]
  exact a3.1.hasLaplaceTransform'

/-- `I^α` of the kernel of order `β` is the kernel of order `α + β`. -/
theorem fractionalIntegral_fracKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ t : ℝ, 0 ≤ t → fractionalIntegral α (fracKernel β) t = fracKernel (α + β) t := by
  refine (lopc_unique (a := 0) (locallyIntegrableOn_fractionalIntegral hα
    (locallyIntegrableOn_fracKernel hβ)) (locallyIntegrableOn_fracKernel (add_pos hα hβ))
    fun s hs => ?_).1
  have hs' : 0 < (s : ℂ).re := by rwa [Complex.ofReal_re]
  have a1 := convergesAbsolutely_fracKernel hβ hs'
  have a2 := lopc_fractional_transform hα hs' a1.1
  have a3 := convergesAbsolutely_fracKernel (add_pos hα hβ) hs'
  refine ⟨_, a2.1.hasLaplaceTransform', ?_⟩
  have e : laplaceTransform (fractionalIntegral α (fracKernel β)) s =
      laplaceTransform (fracKernel (α + β)) s := by
    rw [a2.2, a1.2, a3.2, cpow_neg_add hs]
  rw [e]
  exact a3.1.hasLaplaceTransform'

theorem convergesAbsolutely_of_integrable {f : ℝ → ℂ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) :
    ConvergesAbsolutely f s := by
  refine Integrable.mono' (g := fun t => ‖f t‖) hf.norm.integrableOn
    (((continuous_cexp_neg_mul s).aestronglyMeasurable.mul hf.aestronglyMeasurable).restrict)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (mul_nonneg hs.le (le_of_lt ht))

/-- *Rules for fractional integrals*, parts 1 and 2. Let `α, β > 0`, and let `f` be integrable on
`[0, T]`.

1. `I^α f(t)` exists for almost every `t ∈ [0, T]`, `I^α f` is integrable on `[0, T]`, and the norm
of `I^α f` in `L^1[0, T]` is at most `T^α / Γ(α + 1)` times the norm of `f`.
2. `I^α I^β f = I^(α + β) f` almost everywhere on `[0, T]`.

Partial: these are parts 1 and 2 of the proposition. Part 3 is `lopc_fractional_transform`. -/
@[book "prop:lopc-fractional"]
theorem lopc_fractional {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc 0 T)) :
    ((∀ᵐ t : ℝ, t ∈ Icc 0 T →
        IntervalIntegrable (fun u => (((t - u) ^ (α - 1) : ℝ) : ℂ) * f u) volume 0 t) ∧
      IntegrableOn (fractionalIntegral α f) (Icc 0 T) ∧
      ∫ t in Icc 0 T, ‖fractionalIntegral α f t‖ ≤
        T ^ α / Real.Gamma (α + 1) * ∫ t in Icc 0 T, ‖f t‖) ∧
    ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      fractionalIntegral α (fractionalIntegral β f) t = fractionalIntegral (α + β) f t := by
  have h1 := laplaceConv_Icc (integrableOn_fracKernel hα hT.le) hf
  rw [integral_norm_fracKernel hα hT.le, ← fractionalIntegral_eq] at h1
  refine ⟨⟨?_, h1.2⟩, ?_⟩
  · filter_upwards [h1.1] with t ht h0
    have e : (fun u => (((t - u) ^ (α - 1) : ℝ) : ℂ) * f u) =
        fun u => (Real.Gamma α : ℂ) * (fracKernel α (t - u) * f u) := by
      funext u
      have := gamma_ofReal_ne_zero hα
      rw [fracKernel, Complex.ofReal_div]
      field_simp
    rw [e]
    exact (ht h0).const_mul _
  · have hF := (integrable_indicator_iff measurableSet_Icc).2 hf
    have h2 := fractionalIntegral_comp_aux hα hβ (hF.locallyIntegrable.locallyIntegrableOn _)
      fun s hs => convergesAbsolutely_of_integrable hF hs
    have h3 (γ : ℝ) : ∀ t ∈ Icc 0 T,
        fractionalIntegral γ ((Icc 0 T).indicator f) t = fractionalIntegral γ f t := by
      intro t ht
      rw [fractionalIntegral_eq, fractionalIntegral_eq]
      exact laplaceConv_congr ht.1 (fun _ _ => rfl)
        fun u hu => indicator_of_mem (⟨hu.1, hu.2.trans ht.2⟩ : u ∈ Icc 0 T) _
    filter_upwards [h2] with t ht h0
    rw [← h3 (α + β) t h0, ← ht h0.1, fractionalIntegral_eq α, fractionalIntegral_eq α]
    exact laplaceConv_congr h0.1 (fun _ _ => rfl)
      fun u hu => (h3 β u ⟨hu.1, hu.2.trans h0.2⟩).symm

/-! ## Abel's equation -/

theorem fracKernel_one (t : ℝ) : fracKernel 1 t = 1 := by
  rw [fracKernel, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, Complex.ofReal_one]

theorem fractionalIntegral_one (f : ℝ → ℂ) (t : ℝ) :
    fractionalIntegral 1 f t = ∫ u in (0 : ℝ)..t, f u := by
  rw [fractionalIntegral_eq, laplaceConv]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [fracKernel_one, one_mul]

/-- The convolution of an integrable function and a continuous function is continuous. -/
theorem continuousOn_laplaceConv {k g : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hk : IntegrableOn k (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (laplaceConv k g) (Ioo 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set c : ℝ → ℂ := fun x => g (max 0 (min x T)) with hc
  have hmem (x : ℝ) : max 0 (min x T) ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hcc : Continuous c :=
    hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  set G : ℝ → ℂ := (Ici (0 : ℝ)).indicator c with hG
  have hGm : Measurable G := hcc.measurable.indicator measurableSet_Ici
  have hGM (x : ℝ) : ‖G x‖ ≤ M := (norm_indicator_le_norm_self c x).trans (hM _ (hmem x))
  have hGc (x : ℝ) (hx : x ≠ 0) : ContinuousAt G x := by
    rcases lt_or_gt_of_ne hx with h | h
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (indicator_of_notMem (fun h' : y ∈ Ici 0 => not_le.2 hy h') _).symm
    · refine hcc.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact (indicator_of_mem (mem_Ici.2 (le_of_lt hy)) _).symm
  have key : ∀ t ∈ Icc 0 T, ∫ u in Icc 0 T, G (t - u) * k u = laplaceConv k g t := by
    intro t ht
    rw [laplaceConv_comm, laplaceConv, intervalIntegral.integral_of_le ht.1,
      ← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_right ht.2)]
    · refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have h1 : t - u ∈ Ici (0 : ℝ) := sub_nonneg.2 hu.2
      have h2 : t - u ≤ T := (sub_le_self t hu.1).trans ht.2
      change (Ici (0 : ℝ)).indicator c (t - u) * k u = g (t - u) * k u
      rw [indicator_of_mem h1, hc]
      change g (max 0 (min (t - u) T)) * k u = g (t - u) * k u
      rw [min_eq_left h2, max_eq_right h1]
    · intro u hu
      have h1 : t - u ∉ Ici (0 : ℝ) := fun h => hu.2 ⟨hu.1.1, sub_nonneg.1 h⟩
      rw [hG, indicator_of_notMem h1, zero_mul]
  intro t₀ ht₀
  have h1 : ContinuousAt (fun t => ∫ u in Icc 0 T, G (t - u) * k u) t₀ := by
    refine continuousAt_of_dominated (bound := fun u => M * ‖k u‖)
      (Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => Eventually.of_forall fun u => ?_)
      ((Integrable.norm hk).const_mul M) ?_
    · exact (hGm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hk.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hGM _) (norm_nonneg _)
    · have h2 : ∀ᵐ u : ℝ, u ≠ t₀ := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae h2] with u hu
      have h3 : ContinuousAt (fun t => G (t - u)) t₀ :=
        ContinuousAt.comp (f := fun t => t - u) (g := G) (hGc _ (sub_ne_zero.2 hu.symm))
          (by fun_prop)
      exact h3.mul continuousAt_const
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
  exact key t (Ioo_subset_Icc_self ht)

/-- The fundamental theorem of calculus for an absolutely continuous function with complex
values. -/
theorem integral_deriv_of_absolutelyContinuous {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    IntervalIntegrable (deriv g) volume a b ∧ ∫ x in a..b, deriv g x = g b - g a := by
  have h1 : AbsolutelyContinuousOnInterval (fun x => (g x).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have h2 : AbsolutelyContinuousOnInterval (fun x => (g x).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  set u := deriv fun x => (g x).re with hu
  set v := deriv fun x => (g x).im with hv
  have i1 : IntervalIntegrable (fun x => (u x : ℂ)) volume a b :=
    ⟨Integrable.ofReal h1.intervalIntegrable_deriv.1,
      Integrable.ofReal h1.intervalIntegrable_deriv.2⟩
  have i3 : IntervalIntegrable (fun x => (v x : ℂ)) volume a b :=
    ⟨Integrable.ofReal h2.intervalIntegrable_deriv.1,
      Integrable.ofReal h2.intervalIntegrable_deriv.2⟩
  have i2 : IntervalIntegrable (fun x => (v x : ℂ) * Complex.I) volume a b := i3.mul_const _
  have hd : ∀ᵐ x : ℝ, x ∈ uIoc a b → (u x : ℂ) + (v x : ℂ) * Complex.I = deriv g x := by
    filter_upwards [h1.ae_differentiableAt, h2.ae_differentiableAt] with x x1 x2 hx
    have hx' := uIoc_subset_uIcc hx
    have h3 := (x1 hx').hasDerivAt.ofReal_comp.add
      ((x2 hx').hasDerivAt.ofReal_comp.mul_const Complex.I)
    have h4 : HasDerivAt g ((u x : ℂ) + (v x : ℂ) * Complex.I) x :=
      h3.congr_of_eventuallyEq (Eventually.of_forall fun y => (Complex.re_add_im (g y)).symm)
    exact h4.deriv.symm
  refine ⟨(i1.add i2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hd), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, h1.integral_deriv_eq_sub, h2.integral_deriv_eq_sub]
  apply Complex.ext <;> simp

/-- The solution of Abel's equation `I^α f = g`:
`Γ(1 - α)⁻¹ (g(0) t^(-α) + ∫_0^t (t - u)^(-α) g'(u) du)`. -/
noncomputable def abelSolution (α : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.Gamma (1 - α) : ℂ)⁻¹ * (g 0 * ((t ^ (-α) : ℝ) : ℂ) +
    ∫ u in (0 : ℝ)..t, (((t - u) ^ (-α) : ℝ) : ℂ) * deriv g u)

theorem abelSolution_eq (α : ℝ) (g : ℝ → ℂ) (t : ℝ) : abelSolution α g t =
    g 0 * fracKernel (1 - α) t + fractionalIntegral (1 - α) (deriv g) t := by
  rw [abelSolution, fractionalIntegral, fracKernel, show 1 - α - 1 = -α by ring,
    Complex.ofReal_div]
  ring

/-- Each solution `f` of Abel's equation `I^α f = g` is the derivative of `I^(1 - α) g`. -/
theorem hasDerivAt_of_abel {α T : ℝ} (h0 : 0 < α) (h1 : α < 1) (hT : 0 < T) {f g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T))
    (h : ∀ᵐ t : ℝ, t ∈ Icc 0 T → fractionalIntegral α f t = g t) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt (fractionalIntegral (1 - α) g) (f t) t := by
  have h1' : 0 < 1 - α := sub_pos.2 h1
  have e1 : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      fractionalIntegral (1 - α) g t = ∫ u in (0 : ℝ)..t, f u := by
    filter_upwards [(lopc_fractional h1' h0 hT hf).2] with t ht ht'
    rw [← fractionalIntegral_one, ← sub_add_cancel 1 α, ← ht ht', sub_add_cancel,
      fractionalIntegral_eq (1 - α), fractionalIntegral_eq (1 - α)]
    exact (laplaceConv_congr_ae ht' h).symm
  have c1 : ContinuousOn (fractionalIntegral (1 - α) g) (Ioo 0 T) := by
    rw [fractionalIntegral_eq]
    exact continuousOn_laplaceConv hT (integrableOn_fracKernel h1' hT.le) hg
  have c2 : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, f u) (Ioo 0 T) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (f := f)
      (μ := volume) (by rwa [uIcc_of_le hT.le])
    rw [uIcc_of_le hT.le] at h2
    exact h2.mono Ioo_subset_Icc_self
  have e2 : EqOn (fractionalIntegral (1 - α) g) (fun t => ∫ u in (0 : ℝ)..t, f u) (Ioo 0 T) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' measurableSet_Ioo).2 ?_) isOpen_Ioo c1 c2
    filter_upwards [e1] with t ht ht'
    exact ht (Ioo_subset_Icc_self ht')
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hf
  have n1 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have n2 : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hi.ae_hasDerivAt_integral, n1, n2] with t ht t0 tT ht'
  have h3 := ht (by rwa [uIcc_of_le hT.le]) 0 left_mem_uIcc
  have h4 : Ioo 0 T ∈ 𝓝 t :=
    Ioo_mem_nhds (lt_of_le_of_ne ht'.1 t0.symm) (lt_of_le_of_ne ht'.2 tT)
  exact h3.congr_of_eventuallyEq (eventually_of_mem h4 e2)

/-- `abelSolution α g` solves Abel's equation. -/
theorem fractionalIntegral_abelSolution {α T : ℝ} (h0 : 0 < α) (h1 : α < 1) (hT : 0 < T)
    {g : ℝ → ℂ} (hg : AbsolutelyContinuousOnInterval g 0 T) :
    IntegrableOn (abelSolution α g) (Icc 0 T) ∧
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → fractionalIntegral α (abelSolution α g) t = g t := by
  have h1' : 0 < 1 - α := sub_pos.2 h1
  have hd : IntegrableOn (deriv g) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1
      (integral_deriv_of_absolutelyContinuous hg).1
  have hk := integrableOn_fracKernel h1' hT.le
  have hk0 : IntegrableOn (fun t => g 0 * fracKernel (1 - α) t) (Icc 0 T) :=
    Integrable.const_mul hk (g 0)
  have hI := (lopc_fractional h1' h0 hT hd).1.2.1
  have e : abelSolution α g = fun t => g 0 * fracKernel (1 - α) t +
      fractionalIntegral (1 - α) (deriv g) t := funext (abelSolution_eq α g)
  refine ⟨by rw [e]; exact Integrable.add hk0 hI, ?_⟩
  have hkα := integrableOn_fracKernel h0 hT.le
  filter_upwards [(laplaceConv_Icc hkα hk0).1, (laplaceConv_Icc hkα hI).1,
    fractionalIntegral_fracKernel h0 h1', (lopc_fractional h0 h1' hT hd).2] with t t1 t2 t3 t4 ht
  have i1 := t1 ht
  have i2 := t2 ht
  have s1 : fractionalIntegral α (abelSolution α g) t = g 0 *
      fractionalIntegral α (fracKernel (1 - α)) t +
        fractionalIntegral α (fractionalIntegral (1 - α) (deriv g)) t := by
    rw [fractionalIntegral_eq α, fractionalIntegral_eq α, fractionalIntegral_eq α, laplaceConv,
      laplaceConv, laplaceConv, ← intervalIntegral.integral_const_mul]
    have i3 : IntervalIntegrable (fun u => g 0 * (fracKernel α (t - u) * fracKernel (1 - α) u))
        volume 0 t := i1.congr fun u _ => by ring
    rw [← intervalIntegral.integral_add i3 i2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change fracKernel α (t - u) * abelSolution α g u =
      g 0 * (fracKernel α (t - u) * fracKernel (1 - α) u) +
        fracKernel α (t - u) * fractionalIntegral (1 - α) (deriv g) u
    rw [abelSolution_eq]
    ring
  have hgt : AbsolutelyContinuousOnInterval g 0 t := by
    refine hg.mono ?_
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  rw [s1, t3 ht.1, t4 ht, add_sub_cancel, fracKernel_one, fractionalIntegral_one,
    (integral_deriv_of_absolutelyContinuous hgt).2]
  ring

/-- *The solution of Abel's equation.* Let `0 < α < 1`, let `T > 0`, and let `g` be absolutely
continuous on `[0, T]`. Then there is exactly one `f ∈ L^1[0, T]`, up to values on a set of measure
0, with `I^α f = g` almost everywhere on `[0, T]`. It is
`f(t) = Γ(1 - α)⁻¹ (g(0) t^(-α) + ∫_0^t (t - u)^(-α) g'(u) du)`, and this is `abelSolution α g`. It
is also the derivative of `I^(1 - α) g`, almost everywhere. -/
@[book "thm:lopc-abel-equation"]
theorem lopc_abel_equation {α T : ℝ} (h0 : 0 < α) (h1 : α < 1) (hT : 0 < T) {g : ℝ → ℂ}
    (hg : AbsolutelyContinuousOnInterval g 0 T) :
    (IntegrableOn (abelSolution α g) (Icc 0 T) ∧
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → fractionalIntegral α (abelSolution α g) t = g t) ∧
    (∀ f : ℝ → ℂ, IntegrableOn f (Icc 0 T) →
      (∀ᵐ t : ℝ, t ∈ Icc 0 T → fractionalIntegral α f t = g t) →
        ∀ᵐ t : ℝ, t ∈ Icc 0 T → f t = abelSolution α g t) ∧
    ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      HasDerivAt (fractionalIntegral (1 - α) g) (abelSolution α g t) t := by
  have hs := fractionalIntegral_abelSolution h0 h1 hT hg
  have hc : ContinuousOn g (Icc 0 T) := by
    have := hg.continuousOn
    rwa [uIcc_of_le hT.le] at this
  have hd := hasDerivAt_of_abel h0 h1 hT hc hs.1 hs.2
  refine ⟨hs, fun f hf h => ?_, hd⟩
  filter_upwards [hd, hasDerivAt_of_abel h0 h1 hT hc hf h] with t t1 t2 ht
  exact (t2 ht).unique (t1 ht)

end Math3.N23
