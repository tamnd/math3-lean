/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Math3.P1.Ch11CentralLimitTheorem
import Math3.P3.Ch07Arrays

/-!
# P3 Chapter 7: Lindeberg's replacement bound

This module states and proves results of Chapter 7 of the volume P3.

* Lindeberg's replacement bound with the constant `0.27`.
* The central limit theorem for triangular arrays in the form `P(S_n ≤ x) → Φ(x)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Taylor's bounds -/

/-- A bound for a derivative gives a bound for the function, by integration from `0`. -/
theorem lind_integrate_bound {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : g 0 = 0)
    {B B' : ℝ → ℝ} (hB : ∀ x, HasDerivAt B (B' x) x) (hB0 : B 0 = 0)
    (h : ∀ x, 0 ≤ x → |g' x| ≤ B' x) {x : ℝ} (hx : 0 ≤ x) : |g x| ≤ B x :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g') (a := 0) (b := x)
    (fun y _ => (hg y).continuousAt.continuousWithinAt) (fun y _ => (hg y).hasDerivWithinAt)
    (by rw [h0, hB0, norm_zero]) hB (fun y hy => h y hy.1) (right_mem_Icc.2 hx)

/-- The remainder of Taylor's formula of the second order at `u`, for `x ≥ 0`. -/
theorem lind_taylor_pos {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x) {M2 M3 : ℝ}
    (hM2 : ∀ x, |f2 x| ≤ M2) (hM3 : ∀ x, |f3 x| ≤ M3) (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |f (u + x) - f u - f1 u * x - f2 u * x ^ 2 / 2| ≤ M2 * x ^ 2 ∧
      |f (u + x) - f u - f1 u * x - f2 u * x ^ 2 / 2| ≤ M3 * x ^ 3 / 6 := by
  have hs : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) →
      ∀ y, HasDerivAt (fun y => g (u + y)) (g' (u + y)) y := fun hg y =>
    (hg (u + y)).comp_const_add u y
  have hsq : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := fun y =>
    (hasDerivAt_pow 2 y).congr_deriv (by simp)
  have hcu : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 3) (3 * y ^ 2) y := fun y =>
    (hasDerivAt_pow 3 y).congr_deriv (by simp)
  have d0 : ∀ y, HasDerivAt (fun y => f (u + y) - f u - f1 u * y - f2 u * y ^ 2 / 2)
      (f1 (u + y) - f1 u - f2 u * y) y := fun y =>
    ((((hs h1 y).sub_const (f u)).sub ((hasDerivAt_id' y).const_mul (f1 u))).sub
      (((hsq y).const_mul (f2 u)).div_const 2)).congr_deriv (by ring)
  have d1 : ∀ y, HasDerivAt (fun y => f1 (u + y) - f1 u - f2 u * y) (f2 (u + y) - f2 u) y :=
    fun y => (((hs h2 y).sub_const (f1 u)).sub
      ((hasDerivAt_id' y).const_mul (f2 u))).congr_deriv (by ring)
  have d2 : ∀ y, HasDerivAt (fun y => f2 (u + y) - f2 u) (f3 (u + y)) y := fun y =>
    (hs h3 y).sub_const (f2 u)
  constructor
  · refine lind_integrate_bound d0 (by simp) (B := fun y => M2 * y ^ 2)
      (B' := fun y => 2 * M2 * y) (fun y => ((hsq y).const_mul M2).congr_deriv (by ring))
      (by simp) (fun y hy => ?_) hx
    refine lind_integrate_bound d1 (by simp) (B := fun y => 2 * M2 * y)
      (B' := fun _ => 2 * M2)
      (fun y => ((hasDerivAt_id' y).const_mul (2 * M2)).congr_deriv (by ring)) (by simp)
      (fun z _ => ?_) hy
    refine (abs_sub _ _).trans ?_
    linarith [hM2 (u + z), hM2 u]
  · refine lind_integrate_bound d0 (by simp) (B := fun y => M3 * y ^ 3 / 6)
      (B' := fun y => M3 * y ^ 2 / 2)
      (fun y => (((hcu y).const_mul M3).div_const 6).congr_deriv (by ring)) (by simp)
      (fun y hy => ?_) hx
    refine lind_integrate_bound d1 (by simp) (B := fun y => M3 * y ^ 2 / 2)
      (B' := fun y => M3 * y)
      (fun y => (((hsq y).const_mul M3).div_const 2).congr_deriv (by ring)) (by simp)
      (fun z hz => ?_) hy
    exact lind_integrate_bound d2 (by simp) (B := fun y => M3 * y) (B' := fun _ => M3)
      (fun y => ((hasDerivAt_id' y).const_mul M3).congr_deriv (by ring)) (by simp)
      (fun w _ => hM3 (u + w)) hz

/-- The remainder of Taylor's formula of the second order is at most
`min(‖f''‖ x², ‖f'''‖ |x|³ / 6)`. -/
theorem lind_taylor {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x) {M2 M3 : ℝ}
    (hM2 : ∀ x, |f2 x| ≤ M2) (hM3 : ∀ x, |f3 x| ≤ M3) (u x : ℝ) :
    |f (u + x) - f u - f1 u * x - f2 u * x ^ 2 / 2| ≤ M2 * x ^ 2 ∧
      |f (u + x) - f u - f1 u * x - f2 u * x ^ 2 / 2| ≤ M3 * |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact lind_taylor_pos h1 h2 h3 hM2 hM3 u hx
  · have hr : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) →
        ∀ y, HasDerivAt (fun y => g (-y)) (-g' (-y)) y := fun hg y =>
      ((hg (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
    have e1 : ∀ y, HasDerivAt (fun y => -f1 (-y)) (f2 (-y)) y := fun y =>
      (hr h2 y).neg.congr_deriv (neg_neg _)
    have h := lind_taylor_pos (hr h1) e1 (hr h3) (M2 := M2) (M3 := M3) (fun y => hM2 (-y))
      (fun y => by rw [abs_neg]; exact hM3 (-y)) (-u) (neg_nonneg.2 hx)
    have e2 : f (-(-u + -x)) - f (- -u) - -f1 (- -u) * -x - f2 (- -u) * (-x) ^ 2 / 2 =
        f (u + x) - f u - f1 u * x - f2 u * x ^ 2 / 2 := by
      rw [neg_neg, neg_add, neg_neg, neg_neg]
      ring
    rw [abs_of_nonpos hx]
    simp only [e2] at h
    rwa [neg_sq] at h

/-! ### One step -/

section Step

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f f1 f2 f3 : ℝ → ℝ}

/-- For a centered variable `Y`, the mean of `f(u + Y)` is close to `f(u) + f''(u) E Y² / 2`. -/
theorem lind_step (h1 : ∀ x, HasDerivAt f (f1 x) x) {M0 : ℝ} (hM0 : ∀ x, |f x| ≤ M0)
    {Y : Ω → ℝ} (hY : Measurable Y) (hY2 : MemLp Y 2 P) (hY0 : ∫ ω, Y ω ∂P = 0) (u : ℝ)
    {g : Ω → ℝ} (hg : Integrable g P)
    (hR : ∀ ω, |f (u + Y ω) - f u - f1 u * Y ω - f2 u * Y ω ^ 2 / 2| ≤ g ω) :
    |∫ ω, f (u + Y ω) ∂P - (f u + f2 u * (∫ ω, Y ω ^ 2 ∂P) / 2)| ≤ ∫ ω, g ω ∂P := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have i1 : Integrable (fun ω => f (u + Y ω)) P :=
    Integrable.of_bound (hf.measurable.comp (hY.const_add u)).aestronglyMeasurable M0
      (ae_of_all _ fun ω => hM0 _)
  have i2 : Integrable (fun ω => f1 u * Y ω) P := (hY2.integrable one_le_two).const_mul _
  have i3 : Integrable (fun ω => f2 u * Y ω ^ 2 / 2) P :=
    (hY2.integrable_sq.const_mul _).div_const 2
  have i12 : Integrable (fun ω => f (u + Y ω) - f u) P := i1.sub (integrable_const _)
  have i4 : Integrable (fun ω => f (u + Y ω) - f u - f1 u * Y ω) P := i12.sub i2
  have e : ∫ ω, f (u + Y ω) ∂P - (f u + f2 u * (∫ ω, Y ω ^ 2 ∂P) / 2) =
      ∫ ω, (f (u + Y ω) - f u - f1 u * Y ω - f2 u * Y ω ^ 2 / 2) ∂P := by
    rw [integral_sub i4 i3, integral_sub i12 i2, integral_sub i1 (integrable_const _),
      integral_div, integral_const_mul, integral_const_mul, hY0, integral_const, probReal_univ,
      one_smul]
    ring
  rw [e]
  exact (abs_integral_le_integral_abs).trans (integral_mono (i4.sub i3).abs hg hR)

/-- The step for the term `X_k`: the mean of the remainder is at most
`‖f'''‖ ε σ² / 6 + ‖f''‖ E[X² 1{|X| > ε}]`. -/
theorem lind_step_tail (h1 : ∀ x, HasDerivAt f (f1 x) x) (h2 : ∀ x, HasDerivAt f1 (f2 x) x)
    (h3 : ∀ x, HasDerivAt f2 (f3 x) x) {M0 M2 M3 : ℝ} (hM0 : ∀ x, |f x| ≤ M0)
    (hM2 : ∀ x, |f2 x| ≤ M2) (hM3 : ∀ x, |f3 x| ≤ M3) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY2 : MemLp Y 2 P) (hY0 : ∫ ω, Y ω ∂P = 0) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |∫ ω, f (u + Y ω) ∂P - (f u + f2 u * (∫ ω, Y ω ^ 2 ∂P) / 2)| ≤
      M3 * ε / 6 * (∫ ω, Y ω ^ 2 ∂P) + M2 * lindTail P Y ε := by
  have hm2 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hm3 : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0)
  have ht := lind_tail_integrable hY hY2 ε
  have hsq := hY2.integrable_sq
  have h := lind_step (f2 := f2) h1 hM0 hY hY2 hY0 u
    (g := fun ω => M3 * ε / 6 * Y ω ^ 2 +
      M2 * {ω | ε < |Y ω|}.indicator (fun ω => Y ω ^ 2) ω)
    ((hsq.const_mul _).add (ht.const_mul _)) fun ω => by
      have hT := lind_taylor h1 h2 h3 hM2 hM3 u (Y ω)
      rcases lind_tail_cases Y ε ω with ⟨_, h⟩ | ⟨h4, h⟩
      · rw [h]
        have h5 : 0 ≤ M3 * ε / 6 * Y ω ^ 2 := by positivity
        linarith [hT.1]
      · rw [h, mul_zero, add_zero]
        refine hT.2.trans ?_
        have h5 : |Y ω| ^ 3 ≤ ε * Y ω ^ 2 := by
          rw [← sq_abs, pow_succ' |Y ω| 2]
          exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        calc M3 * |Y ω| ^ 3 / 6 ≤ M3 * (ε * Y ω ^ 2) / 6 := by gcongr
          _ = M3 * ε / 6 * Y ω ^ 2 := by ring
  refine h.trans (le_of_eq ?_)
  rw [integral_add (hsq.const_mul _) (ht.const_mul _), integral_const_mul, integral_const_mul,
    lindTail_eq hY]

end Step

/-! ### The third absolute moment of the normal law -/

theorem lind_gauss_half : ∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-x ^ 2 / 2) = 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 : ((1 : ℝ) / 2) ^ (-((3 : ℝ) + 1) / 2) = 4 := by
    rw [show -((3 : ℝ) + 1) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have h2 : Real.Gamma (((3 : ℝ) + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two]
  rw [h1, h2] at h
  rw [show (4 : ℝ) * (1 / 2) * 1 = 2 by norm_num] at h
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 2
  ring

/-- `E|Z|³ = 4/√(2π)` for a standard normal variable `Z`. -/
theorem lind_gauss_third : ∫ x, |x| ^ 3 ∂(gaussianReal 0 1) = 4 / √(2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ 3 =
      (√(2 * Real.pi))⁻¹ * (|x| ^ 3 * Real.exp (-|x| ^ 2 / 2)) := fun x => by
    rw [gaussianPDFReal_def, smul_eq_mul, sq_abs]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  simp only [h1]
  rw [integral_const_mul,
    integral_comp_abs (f := fun x : ℝ => x ^ 3 * Real.exp (-x ^ 2 / 2)), lind_gauss_half]
  ring

theorem lind_gauss_third_integrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_pow (by norm_num)
  simpa using h

/-- `E|Z|³ ≤ 1.62 σ³` for a normal variable `Z` with the mean `0` and the variance `σ²`. -/
theorem lind_gauss_third_le (v : ℝ≥0) :
    ∫ x, |x| ^ 3 ∂(gaussianReal 0 v) ≤ 1.62 * (v * √v) := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  have h2 : ∫ x, |x| ^ 3 ∂(gaussianReal 0 v) = v * √v * (4 / √(2 * Real.pi)) := by
    rw [h1, integral_map (measurable_const_mul _).aemeasurable
      (by fun_prop), ← lind_gauss_third, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change |√(v : ℝ) * x| ^ 3 = _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    nth_rewrite 2 [← Real.mul_self_sqrt v.coe_nonneg]
    ring
  have h3 : (2.47 : ℝ) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have h4 : 4 / √(2 * Real.pi) ≤ 1.62 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- The step for the normal variable. -/
theorem lind_step_gauss {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x) {M0 M2 M3 : ℝ}
    (hM0 : ∀ x, |f x| ≤ M0) (hM2 : ∀ x, |f2 x| ≤ M2) (hM3 : ∀ x, |f3 x| ≤ M3) (v : ℝ≥0)
    (u : ℝ) :
    |∫ x, f (u + x) ∂(gaussianReal 0 v) - (f u + f2 u * v / 2)| ≤ M3 * (0.27 * (v * √v)) := by
  have hm3 : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0)
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h0 : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have hv : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    rw [← variance_of_integral_eq_zero measurable_id'.aemeasurable h0]
    exact variance_fun_id_gaussianReal
  have h := lind_step (f2 := f2) h1 hM0 measurable_id' hL h0 u
    (((lind_gauss_third_integrable v).const_mul M3).div_const 6)
    fun x => (lind_taylor h1 h2 h3 hM2 hM3 u x).2
  rw [hv, integral_div, integral_const_mul] at h
  refine h.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (lind_gauss_third_le v) hm3
  linarith

/-! ### The replacement -/

/-- The mean of `f(u + S + Y)` for independent `S` and `Y`, as an iterated integral. -/
theorem lind_indep_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S Y : Ω → ℝ} (hS : Measurable S) (hY : Measurable Y)
    (h : IndepFun S Y P) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (u : ℝ) :
    ∫ ω, f (u + (S ω + Y ω)) ∂P = ∫ s, ∫ ω, f (u + s + Y ω) ∂P ∂(P.map S) := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hY.aemeasurable).1 h
  have hm : Measurable fun z : ℝ × ℝ => f (u + z.1 + z.2) := by fun_prop
  calc ∫ ω, f (u + (S ω + Y ω)) ∂P = ∫ ω, f (u + S ω + Y ω) ∂P := by simp only [add_assoc]
    _ = ∫ z : ℝ × ℝ, f (u + z.1 + z.2) ∂(P.map fun ω => (S ω, Y ω)) :=
        (integral_map (hS.prodMk hY).aemeasurable (f := fun z : ℝ × ℝ => f (u + z.1 + z.2))
          hm.aestronglyMeasurable).symm
    _ = ∫ s, ∫ y, f (u + s + y) ∂(P.map Y) ∂(P.map S) := by
        rw [h1, integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable M
          (ae_of_all _ fun z => hM _))]
    _ = ∫ s, ∫ ω, f (u + s + Y ω) ∂P ∂(P.map S) := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        exact integral_map hY.aemeasurable (f := fun y => f (u + s + y))
          (by fun_prop : Measurable fun y => f (u + s + y)).aestronglyMeasurable

theorem lind_integral_gap {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {F G : α → ℝ} (hF : Integrable F ν) (hG : Integrable G ν) {C : ℝ}
    (h : ∀ x, |F x - G x| ≤ C) : |∫ x, F x ∂ν - ∫ x, G x ∂ν| ≤ C := by
  rw [← integral_sub hF hG]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hF.sub hG).abs (integrable_const C) h).trans (le_of_eq ?_)
  simp

theorem lind_norm_integral_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {F : α → ℝ} {M : ℝ} (h : ∀ x, |F x| ≤ M) : ‖∫ x, F x ∂ν‖ ≤ M := by
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans ?_
  simp

/-- The replacement of the terms one after the other, for independent centered variables with any
variances. -/
theorem lind_replacement_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x) {M0 M2 M3 : ℝ}
    (hM0 : ∀ x, |f x| ≤ M0) (hM2 : ∀ x, |f2 x| ≤ M2) (hM3 : ∀ x, |f3 x| ≤ M3) {ε : ℝ}
    (hε : 0 < ε) (m : ℕ) : ∀ {X : Fin m → Ω → ℝ} {v : Fin m → ℝ≥0}, (∀ j, Measurable (X j)) →
      iIndepFun X P → (∀ j, MemLp (X j) 2 P) → (∀ j, ∫ ω, X j ω ∂P = 0) →
      (∀ j, ∫ ω, X j ω ^ 2 ∂P = v j) → ∀ u : ℝ,
      |∫ ω, f (u + ∑ j, X j ω) ∂P - ∫ z, f (u + z) ∂(gaussianReal 0 (∑ j, v j))| ≤
        ∑ j, (M3 * ε / 6 * v j + M2 * lindTail P (X j) ε + M3 * (0.27 * (v j * √(v j)))) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hfm := hf.measurable
  have hint : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      {g : α → ℝ}, Measurable g → Integrable (fun x => f (g x)) ν := fun ν _ g hg =>
    Integrable.of_bound (hfm.comp hg).aestronglyMeasurable M0 (ae_of_all _ fun x => hM0 _)
  induction m with
  | zero =>
    intro X v _ _ _ _ _ u
    simp [gaussianReal_zero_var]
  | succ m ih =>
    intro X v hX hind hL h0 hv u
    set S : Ω → ℝ := fun ω => ∑ j : Fin m, X j.castSucc ω with hSdef
    set Y : Ω → ℝ := X (Fin.last m) with hYdef
    set w : ℝ≥0 := v (Fin.last m) with hw
    set V : ℝ≥0 := ∑ j : Fin m, v j.castSucc with hV
    have hS : Measurable S := Finset.measurable_fun_sum _ fun j _ => hX _
    have hY : Measurable Y := hX _
    have hSY : IndepFun S Y P := by
      have h5 := (lind_indep_last hX hind).comp (φ := fun x : Fin m → ℝ => ∑ j, x j)
        (ψ := fun y : ℝ => y)
        (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j) measurable_id'
      exact h5
    have hB : ∀ (u : ℝ), |∫ ω, f (u + Y ω) ∂P - ∫ z, f (u + z) ∂(gaussianReal 0 w)| ≤
        M3 * ε / 6 * w + M2 * lindTail P Y ε + M3 * (0.27 * (w * √w)) := fun u => by
      have a := lind_step_tail h1 h2 h3 hM0 hM2 hM3 hY (hL _) (h0 _) hε u
      have b := lind_step_gauss h1 h2 h3 hM0 hM2 hM3 w u
      rw [hv (Fin.last m), ← hw] at a
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    -- the integrals over the sum
    have hsum : ∀ ω, ∑ j, X j ω = S ω + Y ω := fun ω => Fin.sum_univ_castSucc _
    have e1 : ∫ ω, f (u + ∑ j, X j ω) ∂P = ∫ s, ∫ ω, f (u + s + Y ω) ∂P ∂(P.map S) := by
      simp only [hsum]
      exact lind_indep_integral hS hY hSY hfm hM0 u
    have hm1 : StronglyMeasurable fun s : ℝ => ∫ ω, f (u + s + Y ω) ∂P := by
      have h5 : Measurable fun z : ℝ × Ω => f (u + z.1 + Y z.2) := by fun_prop
      exact h5.stronglyMeasurable.integral_prod_right
    have hm2 : StronglyMeasurable fun s : ℝ => ∫ z, f (u + s + z) ∂(gaussianReal 0 w) := by
      have h5 : Measurable fun z : ℝ × ℝ => f (u + z.1 + z.2) := by fun_prop
      exact h5.stronglyMeasurable.integral_prod_right
    have i1 : Integrable (fun s : ℝ => ∫ ω, f (u + s + Y ω) ∂P) (P.map S) :=
      Integrable.of_bound hm1.aestronglyMeasurable M0 (ae_of_all _ fun s =>
        lind_norm_integral_le P fun _ => hM0 _)
    have i2 : Integrable (fun s : ℝ => ∫ z, f (u + s + z) ∂(gaussianReal 0 w)) (P.map S) :=
      Integrable.of_bound hm2.aestronglyMeasurable M0 (ae_of_all _ fun s =>
        lind_norm_integral_le _ fun _ => hM0 _)
    have g1 := lind_integral_gap i1 i2 fun s => hB (u + s)
    -- exchange the order
    have hm3 : Measurable fun z : ℝ × ℝ => f (u + z.1 + z.2) := by fun_prop
    have e2 : ∫ s, ∫ z, f (u + s + z) ∂(gaussianReal 0 w) ∂(P.map S) =
        ∫ z, ∫ ω, f (u + z + S ω) ∂P ∂(gaussianReal 0 w) := by
      rw [integral_integral_swap (f := fun s z => f (u + s + z)) (Integrable.of_bound
        hm3.aestronglyMeasurable M0 (ae_of_all _ fun z => hM0 _))]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change ∫ s, f (u + s + z) ∂(P.map S) = ∫ ω, f (u + z + S ω) ∂P
      rw [integral_map hS.aemeasurable
        (by fun_prop : Measurable fun s => f (u + s + z)).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change f (u + S ω + z) = f (u + z + S ω)
      rw [add_right_comm]
    have e3 : ∫ z, f (u + z) ∂(gaussianReal 0 (∑ j, v j)) =
        ∫ z, ∫ y, f (u + z + y) ∂(gaussianReal 0 V) ∂(gaussianReal 0 w) := by
      have h5 : gaussianReal 0 (∑ j, v j) = (gaussianReal 0 w).conv (gaussianReal 0 V) := by
        rw [gaussianReal_conv_gaussianReal, add_zero, Fin.sum_univ_castSucc, add_comm]
      rw [h5, integral_conv (hint _ (measurable_const_add u))]
      simp only [add_assoc]
    have hm4 : StronglyMeasurable fun z : ℝ => ∫ ω, f (u + z + S ω) ∂P := by
      have h5 : Measurable fun z : ℝ × Ω => f (u + z.1 + S z.2) := by fun_prop
      exact h5.stronglyMeasurable.integral_prod_right
    have hm5 : StronglyMeasurable fun z : ℝ => ∫ y, f (u + z + y) ∂(gaussianReal 0 V) := by
      have h5 : Measurable fun z : ℝ × ℝ => f (u + z.1 + z.2) := by fun_prop
      exact h5.stronglyMeasurable.integral_prod_right
    have g2 := lind_integral_gap
      (Integrable.of_bound (μ := gaussianReal 0 w) hm4.aestronglyMeasurable M0
        (ae_of_all _ fun s => lind_norm_integral_le P fun _ => hM0 _))
      (Integrable.of_bound (μ := gaussianReal 0 w) hm5.aestronglyMeasurable M0
        (ae_of_all _ fun s => lind_norm_integral_le _ fun _ => hM0 _))
      fun z => ih (v := fun j => v j.castSucc) (fun j => hX j.castSucc)
        (hind.precomp (Fin.castSucc_injective m)) (fun j => hL j.castSucc)
        (fun j => h0 j.castSucc) (fun j => hv j.castSucc) (u + z)
    rw [e1, e3, Fin.sum_univ_castSucc]
    rw [e2] at g1
    rw [abs_le] at g1 g2 ⊢
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

/-- **Theorem (Lindeberg's replacement bound).** Let `X₁, …, X_m` be independent with the means
`0`, the variances `σ_k²` and `∑_k σ_k² = 1`, and let `S = X₁ + ⋯ + X_m`. Let `f : ℝ → ℝ` be
bounded with three bounded continuous derivatives, and let `Z` be standard normal. For each
`ε > 0`, `|E f(S) - E f(Z)| ≤ ‖f'''‖ (ε/6 + 0.27 max_k σ_k) + ‖f''‖ ∑_k E[X_k² 1{|X_k| > ε}]`,
where `‖g‖ = sup_x |g(x)|`.

In Lean: the suprema are `⨆ x, |g x|`, `σ_k` is `√(E X_k²)`, `lindTail P (X k) ε` is
`E[X_k² 1{|X_k| > ε}]`, and the condition on `f'` is not needed. -/
@[book "thm:lind-replacement"]
theorem lind_replacement {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} {m : ℕ} {X : Fin m → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (h2 : ∀ j, MemLp (X j) 2 P)
    (h0 : ∀ j, ∫ ω, X j ω ∂P = 0) (h1 : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (hb2 : ∃ C, ∀ x, |iteratedDeriv 2 f x| ≤ C) (hb3 : ∃ C, ∀ x, |iteratedDeriv 3 f x| ≤ C)
    {Z : Ω' → ℝ} (hZ : Measurable Z) (hZ' : P'.map Z = gaussianReal 0 1) {ε : ℝ} (hε : 0 < ε) :
    |∫ ω, f (∑ j, X j ω) ∂P - ∫ ω, f (Z ω) ∂P'| ≤
      (⨆ x, |iteratedDeriv 3 f x|) * (ε / 6 + 0.27 * ⨆ j, √(∫ ω, X j ω ^ 2 ∂P)) +
        (⨆ x, |iteratedDeriv 2 f x|) * ∑ j, lindTail P (X j) ε := by
  obtain ⟨M0, hM0⟩ := hb
  have hb2' : BddAbove (range fun x => |iteratedDeriv 2 f x|) := by
    obtain ⟨C, hC⟩ := hb2
    exact ⟨C, forall_mem_range.2 hC⟩
  have hb3' : BddAbove (range fun x => |iteratedDeriv 3 f x|) := by
    obtain ⟨C, hC⟩ := hb3
    exact ⟨C, forall_mem_range.2 hC⟩
  set M2 := ⨆ x, |iteratedDeriv 2 f x| with hM2
  set M3 := ⨆ x, |iteratedDeriv 3 f x| with hM3
  have hm3 : 0 ≤ M3 := Real.iSup_nonneg fun _ => abs_nonneg _
  have hd : ∀ i : ℕ, i < 3 → ∀ x, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x :=
    fun i hi x => by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  have hd0 : ∀ x, HasDerivAt f (iteratedDeriv 1 f x) x := fun x => by
    have h := hd 0 (by norm_num) x
    rwa [iteratedDeriv_zero] at h
  let v : Fin m → ℝ≥0 := fun j => ⟨∫ ω, X j ω ^ 2 ∂P, integral_nonneg fun _ => sq_nonneg _⟩
  have hvsum : ∑ j, v j = 1 := by
    ext
    rw [NNReal.coe_sum]
    exact h1
  have h := lind_replacement_sum hd0 (hd 1 (by norm_num)) (hd 2 (by norm_num)) hM0
    (fun x => le_ciSup hb2' x) (fun x => le_ciSup hb3' x) hε m hX hind h2 h0 (v := v)
    (fun _ => rfl) 0
  simp only [zero_add, hvsum] at h
  rw [← hZ', integral_map hZ.aemeasurable hf.continuous.aestronglyMeasurable] at h
  refine h.trans ?_
  rw [← hM2, ← hM3]
  set σ := ⨆ j, √(∫ ω, X j ω ^ 2 ∂P) with hσ
  have hle : ∀ j, √(v j : ℝ) ≤ σ := fun j =>
    le_ciSup (f := fun j => √(∫ ω, X j ω ^ 2 ∂P)) (Set.finite_range _).bddAbove j
  have hterm : ∀ j, M3 * ε / 6 * v j + M2 * lindTail P (X j) ε +
      M3 * (0.27 * (v j * √(v j))) ≤
      M3 * (ε / 6 + 0.27 * σ) * v j + M2 * lindTail P (X j) ε := fun j => by
    have h3 := mul_le_mul_of_nonneg_left (hle j) (mul_nonneg hm3 (v j).coe_nonneg)
    linarith
  refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
  have h4 : ∑ j, (v j : ℝ) = 1 := h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4, mul_one]

/-- **Corollary (the central limit theorem for arrays, with distribution functions).** If a
triangular array satisfies Lindeberg's condition, then `P(S_n ≤ x) → Φ(x)` for each `x`, so
`S_n ⇒ Z`.

In Lean: `Φ` is `P1.clPhi`. The proof here takes the convergence in law from part 1 of the
Lindeberg-Feller theorem. -/
@[book "cor:lind-replacement-clt"]
theorem lind_replacement_clt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ}
    {X : ∀ n, Fin (k n) → Ω n → ℝ} (h : LindArray P X) (hL : LindCondition P X) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ} (hZ : P'.map Z = gaussianReal 0 1) :
    (∀ x, Tendsto (fun n => (P n).real {ω | lindRow X n ω ≤ x}) atTop (𝓝 (P1.clPhi x))) ∧
      wconvInLaw P (lindRow X) P' Z := by
  have h1 := lind_lindeberg_clt h hL hZ
  refine ⟨fun x => ?_, h1⟩
  have hp : ∀ n, IsProbabilityMeasure ((P n).map (lindRow X n)) := fun n =>
    inferInstance
  rw [wconvInLaw, hZ] at h1
  have hc : ContinuousAt (cdf (gaussianReal 0 1)) x := by
    have e : P1.clPhi = cdf (gaussianReal 0 1) := funext P1.clPhi_eq_cdf
    rw [← e]
    exact P1.clt_continuous_clPhi.continuousAt
  have h2 := (wconv_cdf _ _).1 h1 x hc
  rw [P1.clPhi_eq_cdf]
  refine h2.congr fun n => ?_
  rw [cdf_eq_real, map_measureReal_apply (lindRow_measurable h n) measurableSet_Iic]
  rfl

end Math3.P3
