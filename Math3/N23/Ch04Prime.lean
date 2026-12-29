/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Real.Irrational

/-!
# N23 Chapter 4: the two lemmas of the proof of the prime number theorem

The convolution of `h(u) = e^{-u} ψ(e^u)` with `k(v) = e^{-v} ⌊e^v⌋` is `u - 2` up to a small error,
and the transform of the kernel `K(v) = 2k(v) - k(v - 1) - k(v - √2)` has no zero.
-/

namespace Math3.N23

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real ArithmeticFunction.vonMangoldt

/-- The function `h(u) = e^{-u} ψ(e^u)` for `u ≥ 0`, and `h(u) = 0` for `u < 0`. -/
noncomputable def taubPsi (u : ℝ) : ℝ :=
  if 0 ≤ u then Real.exp (-u) * Chebyshev.psi (Real.exp u) else 0

/-- The function `k(v) = e^{-v} ⌊e^v⌋` for `v ≥ 0`, and `k(v) = 0` for `v < 0`. -/
noncomputable def taubFloor (v : ℝ) : ℝ :=
  if 0 ≤ v then Real.exp (-v) * ⌊Real.exp v⌋₊ else 0

/-- The kernel `K(v) = 2k(v) - k(v - 1) - k(v - √2)`. -/
noncomputable def taubKernel (v : ℝ) : ℝ :=
  2 * taubFloor v - taubFloor (v - 1) - taubFloor (v - √2)

/-! ## The transform of the kernel -/

private theorem taubFloor_of_neg {v : ℝ} (hv : v < 0) : taubFloor v = 0 :=
  ite_eq_right (not_le.2 hv)

private theorem taubFloor_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    taubFloor v = Real.exp (-v) * ⌊Real.exp v⌋₊ := ite_eq_left hv

private theorem taubFloor_nonneg (v : ℝ) : 0 ≤ taubFloor v := by
  rw [taubFloor]
  split_ifs
  · positivity
  · exact le_rfl

private theorem taubFloor_le_one (v : ℝ) : taubFloor v ≤ 1 := by
  rcases lt_or_ge v 0 with h | h
  · rw [taubFloor_of_neg h]
    exact zero_le_one
  · rw [taubFloor_of_nonneg h]
    calc Real.exp (-v) * ⌊Real.exp v⌋₊ ≤ Real.exp (-v) * Real.exp v :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos v).le) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem one_sub_taubFloor_le {v : ℝ} (hv : 0 ≤ v) : 1 - taubFloor v ≤ Real.exp (-v) := by
  rw [taubFloor_of_nonneg hv]
  have h1 := Nat.lt_floor_add_one (Real.exp v)
  have h2 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-v)]

private theorem measurable_taubFloor : Measurable taubFloor := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (Real.measurable_exp.comp measurable_neg).mul
    ((measurable_from_top.comp Nat.measurable_floor).comp Real.measurable_exp)

private theorem taubKernel_of_neg {v : ℝ} (hv : v < 0) : taubKernel v = 0 := by
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rw [taubKernel, taubFloor_of_neg hv, taubFloor_of_neg (by linarith),
    taubFloor_of_neg (by linarith)]
  ring

private theorem sqrt_two_lt_two : √2 < 2 := by
  rw [Real.sqrt_lt' two_pos]
  norm_num

private theorem abs_taubKernel_le {v : ℝ} (hv : 0 ≤ v) :
    |taubKernel v| ≤ 4 * Real.exp 2 * Real.exp (-v) := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  rw [mul_assoc, ← Real.exp_add]
  rcases lt_or_ge v √2 with h | h
  · have h2 : 1 ≤ Real.exp (2 + -v) := Real.one_le_exp (by linarith [sqrt_two_lt_two])
    have h3 : |taubKernel v| ≤ 4 := by
      rw [taubKernel, abs_le]
      constructor <;> linarith [taubFloor_nonneg v, taubFloor_nonneg (v - 1),
        taubFloor_nonneg (v - √2), taubFloor_le_one v, taubFloor_le_one (v - 1),
        taubFloor_le_one (v - √2)]
    linarith
  · have e1 : Real.exp (-v) ≤ Real.exp (2 + -v) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-(v - 1)) ≤ Real.exp (2 + -v) := Real.exp_le_exp.2 (by linarith)
    have e3 : Real.exp (-(v - √2)) ≤ Real.exp (2 + -v) :=
      Real.exp_le_exp.2 (by linarith [sqrt_two_lt_two])
    have h4 := one_sub_taubFloor_le hv
    have h5 := one_sub_taubFloor_le (v := v - 1) (by linarith)
    have h6 := one_sub_taubFloor_le (v := v - √2) (by linarith)
    rw [taubKernel, abs_le]
    constructor <;> linarith [taubFloor_le_one v, taubFloor_le_one (v - 1),
      taubFloor_le_one (v - √2), Real.exp_pos (2 + -v)]

private theorem measurable_taubKernel : Measurable taubKernel :=
  ((measurable_taubFloor.const_mul 2).sub
    (measurable_taubFloor.comp (measurable_id.sub_const 1))).sub
      (measurable_taubFloor.comp (measurable_id.sub_const √2))

private theorem integrable_exp_indicator {c : ℝ} (hc : 0 < c) :
    Integrable ((Ici (0 : ℝ)).indicator fun v => Real.exp (-c * v)) := by
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi (by simp)]
  exact exp_neg_integrableOn_Ioi 0 hc

/-- The kernel `K` is integrable. -/
theorem integrable_taubKernel : Integrable taubKernel := by
  refine ((integrable_exp_indicator one_pos).const_mul (4 * Real.exp 2)).mono'
    measurable_taubKernel.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs]
  rcases lt_or_ge v 0 with h | h
  · rw [taubKernel_of_neg h, abs_zero, indicator_of_notMem (by simpa using h), mul_zero]
  · rw [indicator_of_mem (mem_Ici.2 h), neg_one_mul]
    exact abs_taubKernel_le h

/-- The integrand of the transform of `k` at `z`. -/
private noncomputable def floorExp (z : ℂ) (v : ℝ) : ℂ :=
  (taubFloor v : ℂ) * Complex.exp (-z * v)

private theorem norm_cexp_neg_mul (z : ℂ) (v : ℝ) :
    ‖Complex.exp (-z * v)‖ = Real.exp (-z.re * v) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]

private theorem integrable_floorExp {z : ℂ} (hz : 0 < z.re) : Integrable (floorExp z) := by
  refine (integrable_exp_indicator hz).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((Complex.measurable_ofReal.comp measurable_taubFloor).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · rw [floorExp, norm_mul, norm_cexp_neg_mul, Complex.norm_real,
      Real.norm_of_nonneg (taubFloor_nonneg v)]
    rcases lt_or_ge v 0 with h | h
    · rw [taubFloor_of_neg h, zero_mul, indicator_of_notMem (by simpa using h)]
    · rw [indicator_of_mem (mem_Ici.2 h)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (taubFloor_le_one v)

private theorem image_exp_Ioi : Real.exp '' Ioi 0 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Real.one_lt_exp_iff.2 hv
  · intro ht
    exact ⟨Real.log t, Real.log_pos ht, Real.exp_log (zero_lt_one.trans ht)⟩

private theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have h1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k = n := fun n => by simp
  have h2 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [h1, Real.rpow_one, Complex.norm_natCast, Real.norm_natCast]
  have h3 := LSeries_eq_mul_integral 1 zero_le_one hs (LSeriesSummable_one_iff.2 hs) h2
  rw [LSeries_one_eq_riemannZeta hs] at h3
  simpa only [h1] using h3

private theorem integral_floorExp {z : ℂ} (hz : 0 < z.re) :
    ∫ v, floorExp z v = riemannZeta (1 + z) / (1 + z) := by
  have hs : 1 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hs0 : 1 + z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  rw [zeta_eq_integral hs, mul_div_cancel_left₀ _ hs0, ← image_exp_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with v hv
  rcases lt_or_gt_of_ne hv with h | h
  · rw [floorExp, taubFloor_of_neg h, indicator_of_notMem (by simpa using h.le),
      Complex.ofReal_zero, zero_mul]
  · rw [floorExp, taubFloor_of_nonneg h.le, indicator_of_mem (mem_Ioi.2 h), Real.abs_exp,
      Complex.real_smul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    push_cast
    have h1 : Complex.exp (v * -(1 + z + 1)) =
        Complex.exp (-v) * (Complex.exp (-v) * Complex.exp (-z * v)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have h2 : Complex.exp v * Complex.exp (-v) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1]
    linear_combination (-(Complex.exp (-v) * Complex.exp (-z * v) * (⌊Real.exp v⌋₊ : ℂ))) * h2

private theorem floorExp_sub (z : ℂ) (a v : ℝ) :
    (taubFloor (v - a) : ℂ) * Complex.exp (-z * v) =
      Complex.exp (-(a * z)) * floorExp z (v - a) := by
  rw [floorExp, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The formula for the transform of `K` for `Re z > 0`. -/
private theorem integral_taubKernel_mul_exp {z : ℂ} (hz : 0 < z.re) :
    ∫ v : ℝ, (taubKernel v : ℂ) * Complex.exp (-z * v) =
      (2 - Complex.exp (-z) - Complex.exp (-(√2 * z))) * (riemannZeta (1 + z) / (1 + z)) := by
  have h0 := integrable_floorExp hz
  have h1 : (fun v : ℝ => (taubKernel v : ℂ) * Complex.exp (-z * v)) = fun v : ℝ =>
      2 * floorExp z v - Complex.exp (-(((1 : ℝ) : ℂ) * z)) * floorExp z (v - 1) -
        Complex.exp (-(((√2 : ℝ) : ℂ) * z)) * floorExp z (v - √2) := by
    funext v
    rw [← floorExp_sub, ← floorExp_sub, floorExp, taubKernel]
    push_cast
    ring
  have i1 : Integrable fun v : ℝ => 2 * floorExp z v := h0.const_mul 2
  have i2 : Integrable fun v : ℝ =>
      Complex.exp (-(((1 : ℝ) : ℂ) * z)) * floorExp z (v - 1) := (h0.comp_sub_right 1).const_mul _
  have i3 : Integrable fun v : ℝ =>
      Complex.exp (-(((√2 : ℝ) : ℂ) * z)) * floorExp z (v - √2) :=
    (h0.comp_sub_right √2).const_mul _
  have i12 : Integrable fun v : ℝ =>
      2 * floorExp z v - Complex.exp (-(((1 : ℝ) : ℂ) * z)) * floorExp z (v - 1) := i1.sub i2
  rw [h1, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub_right_eq_self (floorExp z) 1,
    integral_sub_right_eq_self (floorExp z) √2, integral_floorExp hz, Complex.ofReal_one, one_mul]
  ring

private theorem tendsto_transform (ξ : ℝ) :
    Tendsto (fun σ : ℝ => ∫ v : ℝ,
        (taubKernel v : ℂ) * Complex.exp (-((σ : ℂ) + 2 * π * Complex.I * ξ) * v))
      (𝓝[>] 0) (𝓝 (∫ v : ℝ, (taubKernel v : ℂ) * Complex.exp (-(2 * π * Complex.I * ξ) * v))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v => |taubKernel v|)
    (Eventually.of_forall fun σ => ?_) ?_ integrable_taubKernel.abs (ae_of_all _ fun v => ?_)
  · exact ((Complex.measurable_ofReal.comp measurable_taubKernel).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine ae_of_all _ fun v => ?_
    have hσ0 : (0 : ℝ) < σ := hσ
    have hre : ((σ : ℂ) + 2 * π * Complex.I * ξ).re = σ := by simp
    rw [norm_mul, norm_cexp_neg_mul, hre, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_ge v 0 with h | h
    · rw [taubKernel_of_neg h, abs_zero, zero_mul]
    · refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hσ0.le h)
  · have hc : Continuous fun σ : ℝ =>
        (taubKernel v : ℂ) * Complex.exp (-((σ : ℂ) + 2 * π * Complex.I * ξ) * v) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.add continuous_const).neg).mul continuous_const))
    have h1 := hc.tendsto 0
    rw [Complex.ofReal_zero, zero_add] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- The first factor of the transform is 0 only at `ξ = 0`. -/
private theorem factor_ne_zero {y : ℝ} (hy : y ≠ 0) :
    2 - Complex.exp (-(y * Complex.I)) - Complex.exp (-(√2 * (y * Complex.I))) ≠ 0 := by
  intro h
  have e1 : -(y * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : -((√2 : ℝ) * (y * Complex.I)) = ((-(√2 * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h1 := congrArg Complex.re h
  rw [e1, e2, Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Complex.re_ofNat, Complex.zero_re, Real.cos_neg,
    Real.cos_neg] at h1
  have h2 := Real.cos_le_one y
  have h3 := Real.cos_le_one (√2 * y)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff y).1 (by linarith)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (√2 * y)).1 (by linarith)
  have hπ : (2 * π) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact hy hm.symm
  have h4 : (n : ℝ) = √2 * m := by
    refine mul_right_cancel₀ hπ ?_
    rw [hn, mul_assoc, hm]
  refine irrational_sqrt_two ⟨(n : ℚ) / m, ?_⟩
  push_cast
  rw [h4, mul_div_cancel_right₀ _ hm0]

private theorem tendsto_factor_zero :
    Tendsto (fun z : ℂ => (2 - Complex.exp (-z) - Complex.exp (-((√2 : ℝ) * z))) / z)
      (𝓝[≠] 0) (𝓝 (1 + (√2 : ℝ))) := by
  have h1 : HasDerivAt (fun z : ℂ => 2 - Complex.exp (-z) - Complex.exp (-((√2 : ℝ) * z)))
      (1 + (√2 : ℝ)) 0 := by
    have d1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (Complex.exp (-0) * -1) 0 :=
      (hasDerivAt_neg (0 : ℂ)).cexp
    have d2 : HasDerivAt (fun z : ℂ => Complex.exp (-((√2 : ℝ) * z)))
        (Complex.exp (-((√2 : ℝ) * 0)) * -((√2 : ℝ) * 1)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_mul ((√2 : ℝ) : ℂ)).fun_neg).cexp
    refine ((d1.const_sub 2).sub d2).congr_deriv ?_
    rw [mul_zero, neg_zero, Complex.exp_zero]
    ring
  refine (hasDerivAt_iff_tendsto_slope.1 h1).congr fun z => ?_
  rw [slope_def_field, neg_zero, mul_zero, neg_zero, Complex.exp_zero, sub_zero]
  congr 1
  ring

/-- Let `ξ ∈ ℝ` and `z = 2πiξ`. The transform of the kernel `K` is `1 + √2` at `0`, and for
`ξ ≠ 0` it is `(2 - e^{-z} - e^{-√2 z}) ζ(1 + z) / (1 + z)`. It is not 0 for any `ξ ∈ ℝ`. -/
@[book "lem:taub-kernel-transform"]
theorem taub_kernel_transform :
    𝓕 (fun v : ℝ => (taubKernel v : ℂ)) 0 = 1 + (√2 : ℝ) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → ∀ z : ℂ, z = 2 * π * Complex.I * ξ →
      𝓕 (fun v : ℝ => (taubKernel v : ℂ)) ξ =
        (2 - Complex.exp (-z) - Complex.exp (-((√2 : ℝ) * z))) * (riemannZeta (1 + z) / (1 + z))) ∧
    ∀ ξ : ℝ, 𝓕 (fun v : ℝ => (taubKernel v : ℂ)) ξ ≠ 0 := by
  have hF : ∀ ξ : ℝ, 𝓕 (fun v : ℝ => (taubKernel v : ℂ)) ξ =
      ∫ v : ℝ, (taubKernel v : ℂ) * Complex.exp (-(2 * π * Complex.I * ξ) * v) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change Complex.exp _ • (taubKernel v : ℂ) = (taubKernel v : ℂ) * Complex.exp _
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hlim : ∀ ξ : ℝ, Tendsto (fun σ : ℝ =>
      (2 - Complex.exp (-((σ : ℂ) + 2 * π * Complex.I * ξ)) -
        Complex.exp (-((√2 : ℝ) * ((σ : ℂ) + 2 * π * Complex.I * ξ)))) *
          (riemannZeta (1 + ((σ : ℂ) + 2 * π * Complex.I * ξ)) /
            (1 + ((σ : ℂ) + 2 * π * Complex.I * ξ)))) (𝓝[>] 0)
      (𝓝 (𝓕 (fun v : ℝ => (taubKernel v : ℂ)) ξ)) := by
    intro ξ
    rw [hF]
    refine (tendsto_transform ξ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    exact integral_taubKernel_mul_exp (by simpa using hσ0)
  have hzero : 𝓕 (fun v : ℝ => (taubKernel v : ℂ)) 0 = 1 + (√2 : ℝ) := by
    refine tendsto_nhds_unique (hlim 0) ?_
    have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
        rwa [Complex.ofReal_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact Complex.ofReal_ne_zero.2 (ne_of_gt hσ)
    have h2 : Tendsto (fun z : ℂ => z * riemannZeta (1 + z)) (𝓝[≠] 0) (𝓝 1) := by
      have h3 : Tendsto (fun z : ℂ => 1 + z) (𝓝[≠] 0) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => 1 + z) (𝓝 0) (𝓝 (1 + 0)) :=
            (continuous_const.add continuous_id).tendsto (0 : ℂ)
          rw [add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz h
          exact hz (by simpa using h)
      refine (riemannZeta_residue_one.comp h3).congr fun z => ?_
      change (1 + z - 1) * riemannZeta (1 + z) = _
      rw [add_sub_cancel_left]
    have h4 : Tendsto (fun z : ℂ => 1 + z) (𝓝[≠] 0) (𝓝 1) := by
      have : Tendsto (fun z : ℂ => 1 + z) (𝓝 0) (𝓝 (1 + 0)) :=
        (continuous_const.add continuous_id).tendsto (0 : ℂ)
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h5 := (tendsto_factor_zero.mul (h2.div h4 one_ne_zero)).comp h1
    rw [div_one, mul_one] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hσ)
    change (2 - Complex.exp (-(σ : ℂ)) - Complex.exp (-((√2 : ℝ) * (σ : ℂ)))) / (σ : ℂ) *
      ((σ : ℂ) * riemannZeta (1 + σ) / (1 + σ)) = _
    rw [Complex.ofReal_zero, mul_zero, add_zero]
    field_simp
  have hne : ∀ ξ : ℝ, ξ ≠ 0 → ∀ z : ℂ, z = 2 * π * Complex.I * ξ →
      𝓕 (fun v : ℝ => (taubKernel v : ℂ)) ξ =
        (2 - Complex.exp (-z) - Complex.exp (-((√2 : ℝ) * z))) *
          (riemannZeta (1 + z) / (1 + z)) := by
    rintro ξ hξ z rfl
    refine tendsto_nhds_unique (hlim ξ) ?_
    have hz0 : 2 * π * Complex.I * ξ ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.2 hξ)
    have hre : (1 + 2 * π * Complex.I * ξ).re = 1 := by simp
    have hz1 : 1 + 2 * π * Complex.I * ξ ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hre
      exact zero_ne_one hre
    have hc : ContinuousAt (fun z : ℂ => (2 - Complex.exp (-z) - Complex.exp (-((√2 : ℝ) * z))) *
        (riemannZeta (1 + z) / (1 + z))) (2 * π * Complex.I * ξ) := by
      have h1 : ContinuousAt (fun z : ℂ => riemannZeta (1 + z)) (2 * π * Complex.I * ξ) :=
        ContinuousAt.comp (g := riemannZeta) (f := fun z : ℂ => 1 + z)
          (differentiableAt_riemannZeta (by simpa using hz0)).continuousAt (by fun_prop)
      exact ContinuousAt.mul (by fun_prop) (h1.div (by fun_prop) hz1)
    have h2 : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * Complex.I * ξ) (𝓝[>] 0)
        (𝓝 (2 * π * Complex.I * ξ)) := by
      have : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * Complex.I * ξ) (𝓝 0)
          (𝓝 (((0 : ℝ) : ℂ) + 2 * π * Complex.I * ξ)) :=
        (Complex.continuous_ofReal.add continuous_const).tendsto (0 : ℝ)
      rw [Complex.ofReal_zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp h2
  refine ⟨hzero, hne, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ, hzero]
    have h1 : (0 : ℝ) < 1 + √2 := by positivity
    exact_mod_cast h1.ne'
  · rw [hne ξ hξ _ rfl]
    have hre : (1 + 2 * π * Complex.I * ξ).re = 1 := by simp
    refine mul_ne_zero ?_ (div_ne_zero (riemannZeta_ne_zero_of_one_le_re hre.ge) ?_)
    · have h1 : 2 * π * Complex.I * ξ = ((2 * π * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h1]
      exact factor_ne_zero (mul_ne_zero (by positivity) hξ)
    · intro h
      rw [h, Complex.zero_re] at hre
      exact zero_ne_one hre

/-! ## The mean of `ψ` -/

private theorem sum_ite_le_eq {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, f d =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, f d * if (d : ℝ) ≤ y then 1 else 0 := by
  have h1 : Finset.Ioc 0 ⌊y⌋₊ = (Finset.Ioc 0 ⌊x⌋₊).filter fun d : ℕ => (d : ℝ) ≤ y := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Nat.le_floor_iff hy,
      Nat.le_floor_iff (hy.trans hxy)]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hxy⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => by rw [mul_ite, mul_one, mul_zero]

private theorem taubPsi_mul_taubFloor (u v : ℝ) :
    taubPsi (u - v) * taubFloor v = ∑ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊,
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, Real.exp (-u) * Λ d *
        (Icc (Real.log n) (u - Real.log d)).indicator (fun _ => (1 : ℝ)) v := by
  have hpos : ∀ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, (0 : ℝ) < d := fun d hd => by
    exact_mod_cast (Finset.mem_Ioc.1 hd).1
  have hlog : ∀ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, 0 ≤ Real.log d := fun d _ =>
    Real.log_natCast_nonneg d
  by_cases hv : 0 ≤ v ∧ v ≤ u
  · obtain ⟨hv0, hvu⟩ := hv
    have h1 : Chebyshev.psi (Real.exp (u - v)) = ∑ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊,
        Λ d * if (d : ℝ) ≤ Real.exp (u - v) then 1 else 0 :=
      sum_ite_le_eq (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) _
    have h2 : (⌊Real.exp v⌋₊ : ℝ) = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊,
        1 * if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0 := by
      rw [← sum_ite_le_eq (Real.exp_pos _).le (Real.exp_le_exp.2 hvu) fun _ => 1]
      simp
    have h3 : Real.exp (-(u - v)) * Real.exp (-v) = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [taubPsi, ite_eq_left (sub_nonneg.2 hvu), taubFloor_of_nonneg hv0, mul_mul_mul_comm, h3, h1,
      h2, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h4 : (Icc (Real.log n) (u - Real.log d)).indicator (fun _ => (1 : ℝ)) v =
        (if (d : ℝ) ≤ Real.exp (u - v) then 1 else 0) *
          if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0 := by
      have h5 : ((d : ℝ) ≤ Real.exp (u - v)) ↔ v ≤ u - Real.log d := by
        rw [← Real.log_le_iff_le_exp (hpos d hd), le_sub_comm]
      have h6 : ((n : ℝ) ≤ Real.exp v) ↔ Real.log n ≤ v :=
        (Real.log_le_iff_le_exp (hpos n hn)).symm
      by_cases h7 : v ≤ u - Real.log d
      · by_cases h8 : Real.log n ≤ v
        · rw [indicator_of_mem (show v ∈ Icc _ _ from ⟨h8, h7⟩), ite_eq_left (h5.2 h7),
            ite_eq_left (h6.2 h8), one_mul]
        · rw [indicator_of_notMem fun h : v ∈ Icc (Real.log n) (u - Real.log d) => h8 h.1,
            ite_eq_right fun h => h8 (h6.1 h), mul_zero]
      · rw [indicator_of_notMem fun h : v ∈ Icc (Real.log n) (u - Real.log d) => h7 h.2,
          ite_eq_right fun h => h7 (h5.1 h), zero_mul]
    rw [h4]
    ring
  · have h1 : taubPsi (u - v) * taubFloor v = 0 := by
      rcases not_and_or.1 hv with h | h
      · rw [taubFloor_of_neg (not_le.1 h), mul_zero]
      · rw [taubPsi, ite_eq_right (by linarith [not_le.1 h]), zero_mul]
    rw [h1]
    refine (Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun n hn => ?_).symm
    rw [indicator_of_notMem, mul_zero]
    rintro ⟨h2, h3⟩
    exact hv ⟨(hlog n hn).trans h2, h3.trans (by linarith [hlog d hd])⟩

/-- The logarithm `u - ln m`, and 0 for `m > e^u`. -/
private noncomputable def posLog (u : ℝ) (m : ℕ) : ℝ := max (u - Real.log m) 0

private theorem integral_taubPsi_mul (u : ℝ) :
    ∫ v, taubPsi (u - v) * taubFloor v = Real.exp (-u) * ∑ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊,
      Λ d * ∑ n ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, posLog u (d * n) := by
  have hi : ∀ (c a b : ℝ), Integrable fun v : ℝ =>
      c * (Icc a b).indicator (fun _ => (1 : ℝ)) v := fun c a b =>
    ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)).const_mul c
  simp only [taubPsi_mul_taubFloor]
  rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun n _ => hi _ _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [integral_finsetSum _ fun n _ => hi _ _ _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.1 hd).1.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.1 hn).1.ne'
  rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Icc, posLog, Nat.cast_mul, Real.log_mul hd0 hn0, mul_assoc]
  congr 3
  ring

private theorem posLog_eq_zero {u : ℝ} {m : ℕ} (hm : ⌊Real.exp u⌋₊ < m) : posLog u m = 0 := by
  have h1 : Real.exp u < m := (Nat.floor_lt (Real.exp_pos u).le).1 hm
  have h2 : u ≤ Real.log m := (Real.le_log_iff_exp_le ((Real.exp_pos u).trans h1)).2 h1.le
  exact max_eq_right (by linarith)

private theorem sum_posLog_mul (u : ℝ) {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, posLog u (d * n) =
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, if d ∣ m then posLog u m else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (fun m => m / d) ?_ ?_ ?_ ?_
  · intro m hm m' hm' h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
    obtain ⟨b, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).2
    have h' : d * a / d = d * b / d := h
    rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at h'
    rw [h']
  · intro m hm
    obtain ⟨h1, a, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    have h2 := Finset.mem_Ioc.1 h1
    refine Finset.mem_coe.2 ?_
    change d * a / d ∈ _
    rw [Nat.mul_div_cancel_left _ hd]
    exact Finset.mem_Ioc.2 ⟨Nat.pos_of_mul_pos_left h2.1, (Nat.le_mul_of_pos_left a hd).trans h2.2⟩
  · intro n hn hn'
    refine posLog_eq_zero ?_
    by_contra hc
    refine hn' ⟨d * n, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2
      ⟨Nat.mul_pos hd (Finset.mem_Ioc.1 hn).1, not_lt.1 hc⟩, dvd_mul_right d n⟩), ?_⟩
    exact Nat.mul_div_cancel_left _ hd
  · intro m hm
    rw [Nat.mul_div_cancel' (Finset.mem_filter.1 hm).2]

/-- The integral of the convolution is a sum over `m = nd`. -/
private theorem integral_taubPsi_mul_eq (u : ℝ) :
    ∫ v, taubPsi (u - v) * taubFloor v = Real.exp (-u) *
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, Real.log m * (u - Real.log m) := by
  rw [integral_taubPsi_mul]
  congr 1
  have h1 : ∀ d ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊,
      Λ d * ∑ n ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, posLog u (d * n) =
        ∑ m ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, if d ∣ m then Λ d * posLog u m else 0 := by
    intro d hd
    rw [sum_posLog_mul u (Finset.mem_Ioc.1 hd).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_ite, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 := Finset.mem_Ioc.1 hm
  have h2 : m.divisors = (Finset.Ioc 0 ⌊Real.exp u⌋₊).filter fun d => d ∣ m := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm1.1, (Nat.le_of_dvd hm1.1 h.1).trans hm1.2⟩, h.1⟩,
      fun h => ⟨h.2, hm1.1.ne'⟩⟩
  have h3 : Real.log m ≤ u := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hm1.1)]
    exact (Nat.le_floor_iff (Real.exp_pos u).le).1 hm1.2
  rw [← Finset.sum_filter, ← h2, ← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum, posLog,
    max_eq_left (sub_nonneg.2 h3)]

/-! ### The size of `ln n!` and of the sum -/

private theorem mul_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  calc a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = b - a := by field_simp

private theorem sum_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    n * Real.log n - n + 1 ≤ ∑ m ∈ Finset.Ioc 0 n, Real.log m ∧
      ∑ m ∈ Finset.Ioc 0 n, Real.log m ≤ n * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_Ioc_succ_top n.zero_le]
    have h1 := mul_log_sub_log_le hn0 (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have h2 := mul_log_sub_log_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn0
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

private theorem abs_sum_log_sub_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (h1 : n ≤ t) (h2 : t ≤ n + 1) :
    |∑ m ∈ Finset.Ioc 0 n, Real.log m - (t * Real.log t - t + 1)| ≤ Real.log t := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < t := by linarith
  have hb := sum_log_bounds hn
  have h3 := mul_log_sub_log_le hn0 ht0
  have h4 : Real.log n ≤ Real.log t := Real.log_le_log hn0 h1
  have h5 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h6 : 0 ≤ Real.log t := h5.trans h4
  have h7 := mul_log_sub_log_le ht0 hn0
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) h6]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) h5]

/-- The sum `∑_{m ≤ n} ln m (ln t - ln m)`. -/
private noncomputable def logSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 n, Real.log m * (Real.log t - Real.log m)

private theorem hasDerivAt_logSum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logSum n) ((∑ m ∈ Finset.Ioc 0 n, Real.log m) * t⁻¹) t := by
  rw [Finset.sum_mul]
  exact HasDerivAt.fun_sum fun m _ =>
    ((Real.hasDerivAt_log ht.ne').sub_const _).const_mul (Real.log m)

/-- The function that grows on `[n, n + 1]`, for `e = 1` and for `e = -1`. -/
private noncomputable def logGap (n : ℕ) (e t : ℝ) : ℝ :=
  e * (logSum n t - (t * Real.log t - 2 * t + 2 + Real.log t)) + Real.log t ^ 2 / 2

private theorem hasDerivAt_logGap (n : ℕ) (e : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logGap n e) ((e * (∑ m ∈ Finset.Ioc 0 n, Real.log m -
      (t * Real.log t - t + 1)) + Real.log t) * t⁻¹) t := by
  have h1 := Real.hasDerivAt_log ht.ne'
  have h2 := (((((hasDerivAt_id' t).mul h1).sub ((hasDerivAt_id' t).const_mul 2)).add_const
    2).add h1)
  refine ((((hasDerivAt_logSum n ht).sub h2).const_mul e).add
    ((h1.pow 2).div_const 2)).congr_deriv ?_
  field_simp
  ring

private theorem logGap_nonneg {e : ℝ} (he : |e| = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∀ t : ℝ, n ≤ t → t ≤ n + 1 → 0 ≤ logGap n e t := by
  have mono : ∀ n : ℕ, 1 ≤ n → 0 ≤ logGap n e n → ∀ t : ℝ, n ≤ t → t ≤ n + 1 →
      0 ≤ logGap n e t := by
    intro n hn h0 t h1 h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : MonotoneOn (logGap n e) (Icc n (n + 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hasDerivAt_logGap n e (hn0.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Icc] at hs
        exact (hasDerivAt_logGap n e (hn0.trans hs.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(hasDerivAt_logGap n e (hn0.trans hs.1)).deriv]
        refine mul_nonneg ?_ (inv_nonneg.2 (hn0.trans hs.1).le)
        have h3 := abs_sum_log_sub_le hn hs.1.le hs.2.le
        have h4 := neg_abs_le (e * (∑ m ∈ Finset.Ioc 0 n, Real.log m -
          (s * Real.log s - s + 1)))
        rw [abs_mul, he, one_mul] at h4
        linarith
    exact h0.trans (hm ⟨le_rfl, by linarith⟩ ⟨h1, h2⟩ h1)
  induction n, hn using Nat.le_induction with
  | base =>
    refine mono 1 le_rfl ?_
    simp [logGap, logSum]
  | succ n hn ih =>
    refine mono (n + 1) (Nat.le_add_left _ _) ?_
    have h1 := ih (n + 1) (by linarith) le_rfl
    have h2 : logSum (n + 1) ((n + 1 : ℕ) : ℝ) = logSum n ((n : ℝ) + 1) := by
      rw [logSum, Finset.sum_Ioc_succ_top n.zero_le, sub_self, mul_zero, add_zero, Nat.cast_succ]
      rfl
    rw [logGap, h2, Nat.cast_succ]
    exact h1

/-- For `u ≥ 0` the convolution `(h * k)(u) = ∫ h(u - v) k(v) dv` satisfies
`|(h * k)(u) - (u - 2)| ≤ e^{-u} (2 + u + u² / 2)`. -/
@[book "lem:taub-ingham"]
theorem taub_ingham {u : ℝ} (hu : 0 ≤ u) :
    |(∫ v, taubPsi (u - v) * taubFloor v) - (u - 2)| ≤
      Real.exp (-u) * (2 + u + u ^ 2 / 2) := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hn : 1 ≤ ⌊Real.exp u⌋₊ := Nat.floor_pos.2 h1
  have h2 := Nat.floor_le (Real.exp_pos u).le
  have h3 := (Nat.lt_floor_add_one (Real.exp u)).le
  have h4 := logGap_nonneg (e := 1) (by simp) hn _ h2 h3
  have h5 := logGap_nonneg (e := -1) (by simp) hn _ h2 h3
  rw [integral_taubPsi_mul_eq]
  have h6 : ∑ m ∈ Finset.Ioc 0 ⌊Real.exp u⌋₊, Real.log m * (u - Real.log m) =
      logSum ⌊Real.exp u⌋₊ (Real.exp u) := by rw [logSum, Real.log_exp]
  rw [h6]
  rw [logGap, Real.log_exp] at h4 h5
  have h7 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h8 : Real.exp (-u) * logSum ⌊Real.exp u⌋₊ (Real.exp u) - (u - 2) =
      Real.exp (-u) * (logSum ⌊Real.exp u⌋₊ (Real.exp u) - (Real.exp u * u - 2 * Real.exp u)) := by
    linear_combination (u - 2) * h7
  rw [h8, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> linarith

end Math3.N23
