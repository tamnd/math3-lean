/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Math3.N23.Ch04Tauberian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# N23 Chapter 4: division on a compact set of frequencies

The lemma on a narrow trapezoid and the division lemma of Wiener. The proofs work in the Banach
space `L¹(ℝ)`, where the convolution is a Bochner integral of translates. A function with a
Fourier transform that is `1` near a point replaces the trapezoid in the proof of the division
lemma, and the geometric series is the inverse of `1 - T` for an operator `T` with norm less
than `1`.
-/

namespace Math3.N23

open Set Filter MeasureTheory Topology
open scoped Real FourierTransform Convolution ENNReal SchwartzMap ContDiff

/-- The Banach space `L¹(ℝ)` of complex functions on the line. -/
abbrev LineL1 : Type := Lp ℂ 1 (volume : Measure ℝ)

/-! ## Functionals, translates and convolution in `L¹(ℝ)` -/

theorem integrable_bdd_mul_lineL1 {m : ℝ → ℂ} {C : ℝ} (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C)
    (f : LineL1) : Integrable fun t => m t * f t :=
  (L1.integrable_coeFn f).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hC)

theorem norm_integral_mul_lineL1_le {m : ℝ → ℂ} {C : ℝ} (hC : ∀ t, ‖m t‖ ≤ C) (f : LineL1) :
    ‖∫ t, m t * f t‖ ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul C)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

/-- The continuous functional `f ↦ ∫ m(t) f(t) dt` on `L¹(ℝ)`, for a bounded measurable `m`. -/
noncomputable def pairL1 (m : ℝ → ℂ) (C : ℝ) (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C) :
    LineL1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, m t * f t
      map_add' := fun f g => by
        rw [← integral_add (integrable_bdd_mul_lineL1 hm hC f) (integrable_bdd_mul_lineL1 hm hC g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]
        ring }
    C (norm_integral_mul_lineL1_le hC)

theorem pairL1_apply {m : ℝ → ℂ} {C : ℝ} (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C) (f : LineL1) :
    pairL1 m C hm hC f = ∫ t, m t * f t := rfl

theorem norm_pairL1_le {m : ℝ → ℂ} {C : ℝ} (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C)
    (f : LineL1) : ‖pairL1 m C hm hC f‖ ≤ C * ‖f‖ :=
  norm_integral_mul_lineL1_le hC f

theorem pairL1_toL1 {m : ℝ → ℂ} {C : ℝ} (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C) {f : ℝ → ℂ}
    (hf : Integrable f) : pairL1 m C hm hC (hf.toL1 f) = ∫ t, m t * f t := by
  rw [pairL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with t ht
  rw [ht]

/-- The translate `x ↦ f(x - y)` of `f ∈ L¹(ℝ)`, as a linear isometry. -/
noncomputable def translateL1 (y : ℝ) : LineL1 →ₗᵢ[ℂ] LineL1 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - y) (measurePreserving_sub_right volume y)

theorem coeFn_translateL1 (y : ℝ) (f : LineL1) :
    (translateL1 y f : ℝ → ℂ) =ᵐ[volume] fun x => f (x - y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)

theorem coeFn_translateL1_toL1 (y : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    (translateL1 y (hf.toL1 f) : ℝ → ℂ) =ᵐ[volume] fun x => f (x - y) :=
  (coeFn_translateL1 y _).trans
    ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1)

theorem translateL1_zero (f : LineL1) : translateL1 0 f = f := by
  refine Lp.ext ((coeFn_translateL1 0 f).trans (Eventually.of_forall fun x => ?_))
  simp

theorem continuous_translateL1 (f : LineL1) : Continuous fun y : ℝ => translateL1 y f := by
  have hg : Continuous fun y : ℝ => (⟨fun x => x - y, by fun_prop⟩ : C(ℝ, ℝ)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_snd.sub continuous_fst
  exact (continuous_const (y := f)).compMeasurePreservingLp hg
    (fun y => measurePreserving_sub_right volume y) ENNReal.one_ne_top

/-- A functional on a translate is the functional with the translated weight. -/
theorem pairL1_translateL1 {m : ℝ → ℂ} {C : ℝ} (hm : Measurable m) (hC : ∀ t, ‖m t‖ ≤ C) (y : ℝ)
    (f : LineL1) : pairL1 m C hm hC (translateL1 y f) = ∫ t, m (t + y) * f t := by
  rw [pairL1_apply]
  have h1 : ∫ t, m t * (translateL1 y f : ℝ → ℂ) t = ∫ t, m t * f (t - y) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_translateL1 y f] with t ht
    rw [ht]
  rw [h1, ← integral_add_right_eq_self (fun t => m t * f (t - y)) y]
  simp only [add_sub_cancel_right]

theorem integrable_smul_translateL1 (k f : LineL1) :
    Integrable fun y : ℝ => (k y : ℂ) • translateL1 y f := by
  refine ((L1.integrable_coeFn k).norm.mul_const ‖f‖).mono'
    ((L1.integrable_coeFn k).aestronglyMeasurable.smul
      (continuous_translateL1 f).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_smul, LinearIsometry.norm_map]

/-- The convolution `k * f` in `L¹(ℝ)`: the integral of the translates of `f` with the
weight `k`. -/
noncomputable def convL1 (k f : LineL1) : LineL1 := ∫ y : ℝ, (k y : ℂ) • translateL1 y f

theorem norm_convL1_le (k f : LineL1) : ‖convL1 k f‖ ≤ ‖k‖ * ‖f‖ := by
  rw [L1.norm_eq_integral_norm k, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn k).norm.mul_const ‖f‖)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, LinearIsometry.norm_map]

theorem clm_convL1 (L : LineL1 →L[ℂ] ℂ) (k f : LineL1) :
    L (convL1 k f) = ∫ y : ℝ, k y * L (translateL1 y f) := by
  rw [convL1, ← L.integral_comp_comm (integrable_smul_translateL1 k f)]
  simp only [map_smul, smul_eq_mul]

/-- The convolution with a fixed function, as a continuous linear operator. -/
noncomputable def convCLM (k : LineL1) : LineL1 →L[ℂ] LineL1 :=
  LinearMap.mkContinuous
    { toFun := convL1 k
      map_add' := fun f g => by
        simp only [convL1, map_add, smul_add]
        exact integral_add (integrable_smul_translateL1 k f) (integrable_smul_translateL1 k g)
      map_smul' := fun c f => by
        simp only [convL1, map_smul, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        exact smul_comm _ _ _ }
    ‖k‖ (norm_convL1_le k)

theorem convCLM_apply (k f : LineL1) : convCLM k f = convL1 k f := rfl

theorem norm_convCLM_le (k : LineL1) : ‖convCLM k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

/-! ## The Fourier transform on `L¹(ℝ)` -/

/-- The value of the Fourier transform at `ξ`, as a continuous functional on `L¹(ℝ)`. -/
noncomputable def fourierL1 (ξ : ℝ) : LineL1 →L[ℂ] ℂ :=
  pairL1 (fun t => Complex.exp (((-2 * π * t * ξ : ℝ) : ℂ) * Complex.I)) 1
    (by fun_prop) fun t => (Complex.norm_exp_ofReal_mul_I _).le

theorem fourierL1_apply (ξ : ℝ) (f : LineL1) : fourierL1 ξ f = 𝓕 (f : ℝ → ℂ) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

theorem fourierL1_toL1 (ξ : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    fourierL1 ξ (hf.toL1 f) = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, fourierL1, pairL1_toL1]
  rfl

theorem norm_fourierL1_le (ξ : ℝ) (f : LineL1) : ‖fourierL1 ξ f‖ ≤ ‖f‖ := by
  have h := norm_pairL1_le (m := fun t : ℝ =>
    Complex.exp (((-2 * π * t * ξ : ℝ) : ℂ) * Complex.I)) (C := 1) (by fun_prop)
    (fun t => (Complex.norm_exp_ofReal_mul_I _).le) f
  rw [one_mul] at h
  exact h

theorem fourierL1_translateL1 (ξ y : ℝ) (f : LineL1) :
    fourierL1 ξ (translateL1 y f) =
      Complex.exp (((-2 * π * y * ξ : ℝ) : ℂ) * Complex.I) * fourierL1 ξ f := by
  rw [fourierL1, pairL1_translateL1, pairL1_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The transform of a convolution is the product of the transforms. -/
theorem fourierL1_convL1 (ξ : ℝ) (k f : LineL1) :
    fourierL1 ξ (convL1 k f) = fourierL1 ξ k * fourierL1 ξ f := by
  rw [clm_convL1]
  simp only [fourierL1_translateL1]
  have h1 : fourierL1 ξ k =
      ∫ t : ℝ, Complex.exp (((-2 * π * t * ξ : ℝ) : ℂ) * Complex.I) * k t := rfl
  rw [h1, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  ring

/-- A function in `L¹(ℝ)` with the transform `0` is `0`. -/
theorem eq_zero_of_fourierL1 {f : LineL1} (h : ∀ ξ, fourierL1 ξ f = 0) : f = 0 := by
  have h0 : ∀ᵐ x, (f : ℝ → ℂ) x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (L1.integrable_coeFn f).locallyIntegrable fun g hg hgc => ?_
    have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    let η : 𝓢(ℝ, ℂ) := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have h1 : 𝓕 ((𝓕⁻ η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun x => ((g x : ℝ) : ℂ) := by
      rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
      rfl
    have h2 : ∫ ξ : ℝ, 𝓕 (f : ℝ → ℂ) ξ • (𝓕⁻ η : 𝓢(ℝ, ℂ)) ξ =
        ∫ x : ℝ, (f : ℝ → ℂ) x • 𝓕 ((𝓕⁻ η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (L1.integrable_coeFn f)
        (𝓕⁻ η : 𝓢(ℝ, ℂ)).integrable)
    have h3 : ∀ ξ, 𝓕 (f : ℝ → ℂ) ξ = 0 := fun ξ => by rw [← fourierL1_apply, h ξ]
    simp only [h3, zero_smul, integral_zero, h1] at h2
    rw [h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  exact (Lp.eq_zero_iff_ae_eq_zero).2 h0

theorem ext_of_fourierL1 {f g : LineL1} (h : ∀ ξ, fourierL1 ξ f = fourierL1 ξ g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_fourierL1 fun ξ => by rw [map_sub, h ξ, sub_self])

theorem convL1_comm (k f : LineL1) : convL1 k f = convL1 f k :=
  ext_of_fourierL1 fun ξ => by rw [fourierL1_convL1, fourierL1_convL1, mul_comm]

/-- The convolution of two integrable functions is integrable. -/
theorem integrable_mulConv {k f : ℝ → ℂ} (hk : Integrable k volume) (hf : Integrable f volume) :
    Integrable (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) volume :=
  Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk hf

/-- The convolution in `L¹(ℝ)` is the usual convolution of functions. -/
theorem convL1_toL1 {k f : ℝ → ℂ} (hk : Integrable k volume) (hf : Integrable f volume) :
    convL1 (hk.toL1 k) (hf.toL1 f) = (integrable_mulConv hk hf).toL1
      (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
  refine ext_of_fourierL1 fun ξ => ?_
  rw [fourierL1_convL1, fourierL1_toL1 ξ hk, fourierL1_toL1 ξ hf,
    fourierL1_toL1 ξ (integrable_mulConv hk hf), Real.fourier_mul_convolution_eq hk hf]

/-! ## Scaled and modulated functions -/

/-- The function `r V(r x) e^(2πixξ₀)`. -/
noncomputable def windowFn (V : ℝ → ℂ) (r ξ₀ x : ℝ) : ℂ :=
  Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) * ((r : ℂ) * V (r * x))

theorem integrable_windowFn {V : ℝ → ℂ} (hV : Integrable V) (r ξ₀ : ℝ) :
    Integrable (windowFn V r ξ₀) := by
  have h1 : Integrable fun x : ℝ => (r : ℂ) * V (r * x) := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · exact (hV.comp_mul_left' hr).const_mul _
  exact h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)

/-- The function `r V(r x) e^(2πixξ₀)` in `L¹(ℝ)`. -/
noncomputable def windowL1 {V : ℝ → ℂ} (hV : Integrable V) (r ξ₀ : ℝ) : LineL1 :=
  (integrable_windowFn hV r ξ₀).toL1 _

/-- The transform of `r V(r x) e^(2πixξ₀)` is the transform of `V` at `(ξ - ξ₀) / r`. -/
theorem fourierL1_windowL1 {V : ℝ → ℂ} (hV : Integrable V) {r : ℝ} (hr : 0 < r) (ξ₀ ξ : ℝ) :
    fourierL1 ξ (windowL1 hV r ξ₀) = 𝓕 V ((ξ - ξ₀) / r) := by
  rw [windowL1, fourierL1_toL1, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have h1 := Measure.integral_comp_mul_left (fun u : ℝ => (r : ℂ) *
    (Complex.exp (((-2 * π * u * ((ξ - ξ₀) / r) : ℝ) : ℂ) * Complex.I) • V u)) r
  simp only [integral_const_mul] at h1
  rw [abs_of_pos (inv_pos.2 hr), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [windowFn, smul_eq_mul]
  have h2 : Complex.exp (((-2 * π * (r * x) * ((ξ - ξ₀) / r) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * π * x * ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    field_simp
    ring
  rw [h2]
  ring

/-- The change of `r V(r x) e^(2πixξ₀)` under a translation by `y`, up to a constant factor, has
the norm of the change of `V` under the translation by `r y`. -/
theorem norm_translateL1_windowL1_sub {V : ℝ → ℂ} (hV : Integrable V volume) {r : ℝ}
    (hr : 0 < r) (ξ₀ y : ℝ) :
    ‖translateL1 y (windowL1 hV r ξ₀) -
        Complex.exp (((-2 * π * y * ξ₀ : ℝ) : ℂ) * Complex.I) • windowL1 hV r ξ₀‖ =
      ‖translateL1 (r * y) (hV.toL1 V) - hV.toL1 V‖ := by
  set c : ℂ := Complex.exp (((-2 * π * y * ξ₀ : ℝ) : ℂ) * Complex.I) with hc
  have h1 : ‖translateL1 y (windowL1 hV r ξ₀) - c • windowL1 hV r ξ₀‖ =
      ∫ x : ℝ, r * ‖V (r * x - r * y) - V (r * x)‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (translateL1 y (windowL1 hV r ξ₀)) (c • windowL1 hV r ξ₀),
      coeFn_translateL1_toL1 y (integrable_windowFn hV r ξ₀),
      Lp.coeFn_smul c (windowL1 hV r ξ₀), (integrable_windowFn hV r ξ₀).coeFn_toL1]
      with x hx1 hx2 hx3 hx4
    have hx2' : (translateL1 y (windowL1 hV r ξ₀) : ℝ → ℂ) x = windowFn V r ξ₀ (x - y) := hx2
    have hx4' : (windowL1 hV r ξ₀ : ℝ → ℂ) x = windowFn V r ξ₀ x := hx4
    rw [hx1, Pi.sub_apply, hx2', hx3, Pi.smul_apply, hx4', smul_eq_mul, windowFn, windowFn]
    have h2 : Complex.exp (((2 * π * (x - y) * ξ₀ : ℝ) : ℂ) * Complex.I) =
        c * Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [hc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 3
      ring
    have h3 : c * Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) *
          ((r : ℂ) * V (r * (x - y))) -
        c * (Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) * ((r : ℂ) * V (r * x))) =
        c * Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) *
          ((r : ℂ) * (V (r * x - r * y) - V (r * x))) := by
      rw [mul_sub r x y]
      ring
    rw [h2, h3, norm_mul, norm_mul, norm_mul, hc, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, one_mul,
      one_mul]
  have h2 : ‖translateL1 (r * y) (hV.toL1 V) - hV.toL1 V‖ = ∫ u : ℝ, ‖V (u - r * y) - V u‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (translateL1 (r * y) (hV.toL1 V)) (hV.toL1 V),
      coeFn_translateL1_toL1 (r * y) hV, hV.coeFn_toL1] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have h3 := Measure.integral_comp_mul_left (fun u : ℝ => ‖V (u - r * y) - V u‖) r
  rw [abs_of_pos (inv_pos.2 hr), smul_eq_mul] at h3
  rw [h1, h2, integral_const_mul, h3, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- The mean of the changes of `f` under the translations by `s y`, with the weight `|k(y)|`,
tends to `0` with `s`. -/
theorem tendsto_integral_norm_translateL1_sub (k f : LineL1) :
    Tendsto (fun s : ℝ => ∫ y : ℝ, ‖(k : ℝ → ℂ) y‖ * ‖translateL1 (s * y) f - f‖) (𝓝 0)
      (𝓝 0) := by
  have hc : ∀ s : ℝ, Continuous fun y : ℝ => ‖translateL1 (s * y) f - f‖ := fun s =>
    (((continuous_translateL1 f).comp (continuous_const_mul s)).sub continuous_const).norm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (F := fun s y : ℝ => ‖(k : ℝ → ℂ) y‖ * ‖translateL1 (s * y) f - f‖) (f := fun _ => (0 : ℝ))
    (l := 𝓝 (0 : ℝ)) (fun y => ‖(k : ℝ → ℂ) y‖ * (2 * ‖f‖))
    (Eventually.of_forall fun s =>
      (L1.integrable_coeFn k).aestronglyMeasurable.norm.mul (hc s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun y => ?_)
    ((L1.integrable_coeFn k).norm.mul_const _) (ae_of_all _ fun y => ?_)
  · simpa using h
  · rw [norm_mul, norm_norm, norm_norm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [LinearIsometry.norm_map]
    linarith
  · have h1 : Continuous fun s : ℝ => ‖(k : ℝ → ℂ) y‖ * ‖translateL1 (s * y) f - f‖ :=
      continuous_const.mul
        (((continuous_translateL1 f).comp (continuous_mul_const y)).sub continuous_const).norm
    have h2 := h1.tendsto 0
    simp only [zero_mul, translateL1_zero, sub_self, norm_zero, mul_zero] at h2
    exact h2

/-- The transform of `k` is nearly constant near `ξ₀`, in the norm of `L¹(ℝ)`. -/
theorem tendsto_norm_convL1_windowL1 (k : LineL1) {V : ℝ → ℂ} (hV : Integrable V) (ξ₀ : ℝ) :
    Tendsto (fun r : ℝ => ‖convL1 k (windowL1 hV r ξ₀) - fourierL1 ξ₀ k • windowL1 hV r ξ₀‖)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_
    ((tendsto_integral_norm_translateL1_sub k (hV.toL1 V)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  set W := windowL1 hV r ξ₀ with hW
  have hi : Integrable fun y : ℝ =>
      Complex.exp (((-2 * π * y * ξ₀ : ℝ) : ℂ) * Complex.I) * (k : ℝ → ℂ) y :=
    integrable_bdd_mul_lineL1 (C := 1) (by fun_prop)
      (fun t => (Complex.norm_exp_ofReal_mul_I _).le) k
  have h1 : fourierL1 ξ₀ k • W = ∫ y : ℝ,
      (Complex.exp (((-2 * π * y * ξ₀ : ℝ) : ℂ) * Complex.I) * (k : ℝ → ℂ) y) • W := by
    rw [integral_smul_const]
    rfl
  rw [h1, convL1, ← integral_sub (integrable_smul_translateL1 k W) (hi.smul_const W)]
  have hc : Continuous fun y : ℝ => ‖translateL1 (r * y) (hV.toL1 V) - hV.toL1 V‖ :=
    (((continuous_translateL1 _).comp (continuous_const_mul r)).sub continuous_const).norm
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun y => ?_)
  · refine ((L1.integrable_coeFn k).norm.mul_const (2 * ‖hV.toL1 V‖)).mono'
      ((L1.integrable_coeFn k).aestronglyMeasurable.norm.mul hc.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [LinearIsometry.norm_map]
    linarith
  · rw [mul_comm, mul_smul, ← smul_sub, norm_smul, hW, norm_translateL1_windowL1_sub hV hr']

/-! ## The narrow trapezoid -/

theorem integrable_lineFejerKernel {l : ℝ} (hl : 0 < l) :
    Integrable fun x => ((lineFejerKernel l x : ℝ) : ℂ) := by
  have hs : Integrable fun x : ℝ => Real.sinc x ^ 2 := by
    have h1 : Integrable fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2) :=
      integrable_rpow_neg_one_add_norm_sq (by simp)
    refine (h1.const_mul 2).mono' (Real.continuous_sinc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h2 : (-(2 : ℝ) / 2) = -1 := by norm_num
    have h3 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [h2, Real.rpow_neg_one, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      ← div_eq_mul_inv, le_div_iff₀ h3]
    have h4 : Real.sinc x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
    have h5 : Real.sinc x ^ 2 * x ^ 2 ≤ 1 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [Real.sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
        exact Real.sin_sq_le_one x
    nlinarith
  have h := ((hs.comp_mul_left' (mul_pos Real.pi_pos hl).ne').const_mul l).ofReal (𝕜 := ℂ)
  exact h

/-- The trapezoid kernel `V_(r, ξ₀)(x) = e^(2πixξ₀) (2 F_(2r)(x) - F_r(x))` with the Fejér
kernels `F_λ` on the line. -/
noncomputable def lineTrapezoidKernel (r ξ₀ x : ℝ) : ℂ :=
  Complex.exp (((2 * π * x * ξ₀ : ℝ) : ℂ) * Complex.I) *
    ((2 * lineFejerKernel (2 * r) x - lineFejerKernel r x : ℝ) : ℂ)

theorem integrable_trapezoid_one :
    Integrable fun x => ((2 * lineFejerKernel 2 x - lineFejerKernel 1 x : ℝ) : ℂ) := by
  have h := ((integrable_lineFejerKernel two_pos).const_mul (2 : ℂ)).sub
    (integrable_lineFejerKernel one_pos)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem lineTrapezoidKernel_eq (r ξ₀ : ℝ) :
    lineTrapezoidKernel r ξ₀ =
      windowFn (fun x => ((2 * lineFejerKernel 2 x - lineFejerKernel 1 x : ℝ) : ℂ)) r ξ₀ := by
  funext x
  rw [lineTrapezoidKernel, windowFn, ← Complex.ofReal_mul]
  congr 2
  simp only [lineFejerKernel]
  have h1 : π * (2 * r) * x = π * 2 * (r * x) := by ring
  have h2 : π * r * x = π * 1 * (r * x) := by ring
  rw [h1, h2]
  ring

/-- For `k ∈ L¹(ℝ)` and a real number `ξ₀`, the norm of `k * V_(r, ξ₀) - k̂(ξ₀) V_(r, ξ₀)` in
`L¹(ℝ)` tends to `0` as `r → 0+`, where `V_(r, ξ₀)` is the trapezoid kernel at `ξ₀`. -/
@[book "lem:taub-local"]
theorem taub_local {k : ℝ → ℂ} (hk : Integrable k) (ξ₀ : ℝ) :
    Tendsto (fun r : ℝ => eLpNorm (fun x =>
        (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] lineTrapezoidKernel r ξ₀) x -
          𝓕 k ξ₀ * lineTrapezoidKernel r ξ₀ x) 1 volume) (𝓝[>] 0) (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal
    (tendsto_norm_convL1_windowL1 (hk.toL1 k) integrable_trapezoid_one ξ₀)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun r => ?_
  have hw := integrable_windowFn integrable_trapezoid_one r ξ₀
  rw [lineTrapezoidKernel_eq, ofReal_norm, fourierL1_toL1, windowL1, convL1_toL1 hk hw,
    ← Integrable.toL1_smul', ← Integrable.toL1_sub, Integrable.toL1, Lp.eNorm_toLp]
  rfl

/-! ## The division lemma -/

/-- There is an integrable function whose transform is `1` on `[-1, 1]` and `0` outside
`(-2, 2)`. -/
theorem exists_bandlimited_window : ∃ V : ℝ → ℂ, Integrable V ∧ (∀ ξ, |ξ| ≤ 1 → 𝓕 V ξ = 1) ∧
    ∀ ξ, 2 ≤ |ξ| → 𝓕 V ξ = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  let η : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have h1 : 𝓕 ((𝓕⁻ η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun x => ((b x : ℝ) : ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
    rfl
  refine ⟨((𝓕⁻ η : 𝓢(ℝ, ℂ)) : ℝ → ℂ), (𝓕⁻ η : 𝓢(ℝ, ℂ)).integrable, fun ξ hξ => ?_,
    fun ξ hξ => ?_⟩
  · have h2 : b ξ = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hξ)
    simp only [h1, h2, Complex.ofReal_one]
  · have h2 : b ξ = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hξ)
    simp only [h1, h2, Complex.ofReal_zero]

/-- If the transform of `k` is not `0` at `c`, then each `G ∈ L¹(ℝ)` with a transform that is `0`
outside a certain interval around `c` is of the form `k * u`. -/
theorem exists_local_division (k : LineL1) {c : ℝ} (hc : fourierL1 c k ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ G : LineL1, (∀ ξ, r < |ξ - c| → fourierL1 ξ G = 0) →
      ∃ u, G = convL1 k u := by
  obtain ⟨V, hV, hV1, -⟩ := exists_bandlimited_window
  set a := fourierL1 c k with ha
  obtain ⟨r, hr1, hr2⟩ := (((tendsto_norm_convL1_windowL1 k hV c).eventually_lt_const
    (norm_pos_iff.2 hc)).and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr2
  refine ⟨r, hr, fun G hG => ?_⟩
  set W := windowL1 hV r c with hW
  set w : LineL1 := W - a⁻¹ • convL1 k W with hw
  have hw1 : ‖w‖ < 1 := by
    have h1 : w = -(a⁻¹ • (convL1 k W - a • W)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_sub]
    rw [h1, norm_neg, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hc), mul_one]
    exact hr1
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one ((norm_convCLM_le w).trans_lt hw1)
  set E : LineL1 := (↑U⁻¹ : LineL1 →L[ℂ] LineL1) G with hE
  have hE1 : E - convL1 w E = G := by
    have h1 : (U : LineL1 →L[ℂ] LineL1) E = G := by
      rw [hE, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [hU] at h1
    exact h1
  refine ⟨a⁻¹ • E, ext_of_fourierL1 fun ξ => ?_⟩
  have h2 : fourierL1 ξ E - fourierL1 ξ w * fourierL1 ξ E = fourierL1 ξ G := by
    rw [← hE1, map_sub (fourierL1 ξ) E (convL1 w E), fourierL1_convL1 ξ w E]
  rw [fourierL1_convL1, map_smul, smul_eq_mul]
  rcases le_or_gt |ξ - c| r with h3 | h3
  · have h4 : fourierL1 ξ W = 1 := by
      rw [hW, fourierL1_windowL1 hV hr]
      refine hV1 _ ?_
      rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).2 h3
    have h5 : fourierL1 ξ w = 1 - a⁻¹ * fourierL1 ξ k := by
      rw [hw, map_sub, map_smul, fourierL1_convL1, h4, mul_one, smul_eq_mul]
    rw [← h2, h5]
    ring
  · have h4 := hG ξ h3
    have h5 : fourierL1 ξ E = 0 := by
      have h6 : (1 - fourierL1 ξ w) * fourierL1 ξ E = 0 := by
        rw [sub_mul, one_mul, h2, h4]
      refine (mul_eq_zero.1 h6).resolve_left fun h7 => ?_
      have h8 := (norm_fourierL1_le ξ w).trans_lt hw1
      rw [← sub_eq_zero.1 h7, norm_one] at h8
      exact lt_irrefl _ h8
    rw [h4, h5, mul_zero, mul_zero]

/-- A function in `L¹(ℝ)` with a transform that is `0` outside `[-A, A]` is a finite sum of
functions `k * u`, if the functions `k` of the set `K` have no common zero in `[-A, A]`. -/
theorem mem_span_convL1 {K : Set LineL1} {A : ℝ}
    (hK : ∀ ξ ∈ Icc (-A) A, ∃ k ∈ K, fourierL1 ξ k ≠ 0) {g : LineL1}
    (hg : ∀ ξ, A < |ξ| → fourierL1 ξ g = 0) :
    g ∈ Submodule.span ℂ {G : LineL1 | ∃ k ∈ K, ∃ u, G = convL1 k u} := by
  obtain ⟨V, hV, hV1, hV2⟩ := exists_bandlimited_window
  set S := Submodule.span ℂ {G : LineL1 | ∃ k ∈ K, ∃ u, G = convL1 k u} with hS
  have h1 : ∀ c ∈ Icc (-A) A, ∃ r : ℝ, 0 < r ∧ ∀ G : LineL1,
      (∀ ξ, r < |ξ - c| → fourierL1 ξ G = 0) → G ∈ S := fun c hc => by
    obtain ⟨k, hk, hkc⟩ := hK c hc
    obtain ⟨r, hr, h⟩ := exists_local_division k hkc
    refine ⟨r, hr, fun G hG => ?_⟩
    obtain ⟨u, hu⟩ := h G hG
    exact Submodule.subset_span ⟨k, hk, u, hu⟩
  choose! r hr hdiv using h1
  obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun c : ℝ => Metric.ball c (r c / 2))
    fun c hc => Metric.ball_mem_nhds c (half_pos (hr c hc))
  have key : ∀ t : Finset ℝ, (∀ c ∈ t, c ∈ Icc (-A) A) → ∀ G : LineL1,
      (∀ ξ, (∀ c ∈ t, ξ ∉ Metric.ball c (r c / 2)) → fourierL1 ξ G = 0) → G ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ G hG
      have h2 : G = 0 := eq_zero_of_fourierL1 fun ξ => hG ξ (by simp)
      rw [h2]
      exact S.zero_mem
    | insert c t hct ih =>
      intro ht G hG
      have hc : c ∈ Icc (-A) A := ht c (Finset.mem_insert_self c t)
      have hrc : 0 < r c / 2 := half_pos (hr c hc)
      set P := windowL1 hV (r c / 2) c with hP
      have h2 : convL1 P G ∈ S := by
        refine hdiv c hc _ fun ξ hξ => ?_
        rw [fourierL1_convL1, hP, fourierL1_windowL1 hV hrc, hV2, zero_mul]
        rw [abs_div, abs_of_pos hrc, le_div_iff₀ hrc]
        linarith
      have h3 : G - convL1 P G ∈ S := by
        refine ih (fun x hx => ht x (Finset.mem_insert_of_mem hx)) _ fun ξ hξ => ?_
        rw [map_sub, fourierL1_convL1]
        by_cases h4 : ξ ∈ Metric.ball c (r c / 2)
        · rw [hP, fourierL1_windowL1 hV hrc, hV1, one_mul, sub_self]
          rw [abs_div, abs_of_pos hrc, div_le_one hrc]
          rw [Metric.mem_ball, Real.dist_eq] at h4
          exact h4.le
        · rw [hG ξ, mul_zero, sub_self]
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact h4
          · exact hξ x hx'
      have h4 := S.add_mem h3 h2
      rwa [sub_add_cancel] at h4
  refine key t ht g fun ξ hξ => hg ξ ?_
  by_contra h2
  have h3 : ξ ∈ Icc (-A) A := abs_le.1 (not_lt.1 h2)
  obtain ⟨c, hc, hξc⟩ := mem_iUnion₂.1 (hcov h3)
  exact hξ c hc hξc

/-- **Wiener's division lemma.** Let `g ∈ L¹(ℝ)` with `ĝ(ξ) = 0` for `|ξ| > A`. If `k ∈ L¹(ℝ)` and
`k̂` has no zero in `[-A, A]`, then there is `u ∈ L¹(ℝ)` with `g = k * u`. If `K` is a set of
functions in `L¹(ℝ)` such that for each `ξ ∈ [-A, A]` there is `k ∈ K` with `k̂(ξ) ≠ 0`, then there
are finitely many functions `k_1, ..., k_J` in `K` and `u_1, ..., u_J` in `L¹(ℝ)` with
`g = k_1 * u_1 + ... + k_J * u_J`. The equations hold almost everywhere, that is, in `L¹(ℝ)`. The
condition `A ≥ 0` is not needed. -/
@[book "lem:taub-division"]
theorem taub_division {A : ℝ} {g : ℝ → ℂ} (hg : Integrable g) (hgA : ∀ ξ, A < |ξ| → 𝓕 g ξ = 0) :
    (∀ k : ℝ → ℂ, Integrable k → (∀ ξ ∈ Icc (-A) A, 𝓕 k ξ ≠ 0) →
      ∃ u : ℝ → ℂ, Integrable u ∧
        g =ᵐ[volume] k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) ∧
    ∀ K : Set (ℝ → ℂ), (∀ k ∈ K, Integrable k) → (∀ ξ ∈ Icc (-A) A, ∃ k ∈ K, 𝓕 k ξ ≠ 0) →
      ∃ (J : ℕ) (k u : Fin J → ℝ → ℂ), (∀ j, k j ∈ K) ∧ (∀ j, Integrable (u j)) ∧
        g =ᵐ[volume] fun x =>
          ∑ j, (k j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u j) x := by
  have hgA' : ∀ ξ, A < |ξ| → fourierL1 ξ (hg.toL1 g) = 0 := fun ξ hξ => by
    rw [fourierL1_toL1, hgA ξ hξ]
  constructor
  · intro k hk hkA
    have h1 := mem_span_convL1 (K := {hk.toL1 k}) (fun ξ hξ => ⟨_, rfl, by
      rw [fourierL1_toL1]
      exact hkA ξ hξ⟩) hgA'
    have h2 : Submodule.span ℂ {G : LineL1 | ∃ k' ∈ ({hk.toL1 k} : Set LineL1), ∃ u,
        G = convL1 k' u} ≤ LinearMap.range (convCLM (hk.toL1 k)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro G ⟨k', hk', u, rfl⟩
      rw [mem_singleton_iff.1 hk']
      exact ⟨u, rfl⟩
    obtain ⟨u, hu⟩ := h2 h1
    have hui : Integrable (u : ℝ → ℂ) := L1.integrable_coeFn u
    refine ⟨u, hui, ?_⟩
    have h3 : convL1 (hk.toL1 k) (hui.toL1 u) = hg.toL1 g := by
      rw [Integrable.toL1_coeFn]
      exact hu
    rw [convL1_toL1 hk hui] at h3
    exact ((Integrable.toL1_eq_toL1_iff _ _ _ _).1 h3).symm
  · intro K hK hKA
    have h1 := mem_span_convL1 (K := {k : LineL1 | ∃ (f : ℝ → ℂ) (hf : Integrable f), f ∈ K ∧
      k = hf.toL1 f}) (fun ξ hξ => by
        obtain ⟨k, hk, hkξ⟩ := hKA ξ hξ
        refine ⟨(hK k hk).toL1 k, ⟨k, hK k hk, hk, rfl⟩, ?_⟩
        rw [fourierL1_toL1]
        exact hkξ) hgA'
    obtain ⟨J, a, G, hG⟩ := Submodule.mem_span_set'.1 h1
    have h2 : ∀ j, ∃ (k u : ℝ → ℂ) (hk : Integrable k volume) (hu : Integrable u volume), k ∈ K ∧
        a j • (G j : LineL1) = (integrable_mulConv hk hu).toL1
            (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) := fun j => by
      obtain ⟨k, ⟨f, hf, hfK, hkf⟩, u, hu⟩ := (G j).2
      have hui : Integrable ((a j • u : LineL1) : ℝ → ℂ) volume := L1.integrable_coeFn (a j • u)
      refine ⟨f, ((a j • u : LineL1) : ℝ → ℂ), hf, hui, hfK, ?_⟩
      have h3 : convL1 (hf.toL1 f) (a j • u) = a j • convL1 (hf.toL1 f) u :=
        map_smul (convCLM (hf.toL1 f)) (a j) u
      rw [← convL1_toL1 hf hui, Integrable.toL1_coeFn, h3, hu, hkf]
    choose k u hk hu hkK h3 using h2
    refine ⟨J, k, u, hkK, hu, ?_⟩
    simp only [h3] at hG
    have h4 := Lp.coeFn_finsetSum Finset.univ fun j =>
      (integrable_mulConv (hk j) (hu j)).toL1
        (k j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u j)
    rw [hG] at h4
    have h5 : ∀ᵐ x, ∀ j, ((integrable_mulConv (hk j) (hu j)).toL1
        (k j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u j) : ℝ → ℂ) x =
          (k j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u j) x :=
      ae_all_iff.2 fun j => Integrable.coeFn_toL1 _
    filter_upwards [hg.coeFn_toL1, h4, h5] with x hx1 hx2 hx3
    rw [← hx1, hx2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hx3 j

end Math3.N23
