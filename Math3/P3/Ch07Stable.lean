/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Math3.P3.Ch06LevyContinuity

/-!
# P3 Chapter 7: Pareto sums and stable laws

This module states and proves results of Chapter 7 of the volume P3.

* The symmetric Pareto law with the index `α`, and its characteristic function.
* The sums of symmetric Pareto variables, divided by `n^(1/α)`, converge in law to a law with the
  characteristic function `e^{-c_α |t|^α}`.
* The definition of a stable law.
* A law with the characteristic function `e^{-c |t|^α}`, `α < 2`, has no finite second moment.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

section Constant

/-- The integrand `(1 - cos u) / u^(α + 1)` of the constant of the stable law. -/
noncomputable def lindStableKernel (α u : ℝ) : ℝ := (1 - Real.cos u) / u ^ (α + 1)

/-- The constant `c_α = α ∫₀^∞ (1 - cos u) / u^(α + 1) du`. -/
noncomputable def lindStableConst (α : ℝ) : ℝ := α * ∫ u in Ioi (0 : ℝ), lindStableKernel α u

/-- The integrand is not negative. -/
theorem lindStableKernel_nonneg (α : ℝ) {u : ℝ} (hu : 0 < u) : 0 ≤ lindStableKernel α u :=
  div_nonneg (by linarith [Real.cos_le_one u]) (Real.rpow_nonneg hu.le _)

/-- The integrand is measurable. -/
theorem lindStableKernel_measurable (α : ℝ) : Measurable (lindStableKernel α) :=
  (measurable_const.sub Real.measurable_cos).div (measurable_id.pow_const _)

/-- The integrand is integrable over `(0, ∞)` for `0 < α < 2`. -/
theorem lindStableKernel_integrableOn {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    IntegrableOn (lindStableKernel α) (Ioi 0) := by
  have h1 : IntegrableOn (lindStableKernel α) (Ioc 0 1) := by
    have h3 : IntegrableOn (fun u : ℝ => 1 / 2 * u ^ (1 - α)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine Integrable.mono' h3 (lindStableKernel_measurable α).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (lindStableKernel_nonneg α hu.1), lindStableKernel,
      div_le_iff₀ (Real.rpow_pos_of_pos hu.1 _), mul_assoc, ← Real.rpow_add hu.1,
      show 1 - α + (α + 1) = 2 by ring, Real.rpow_two]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have h4 : IntegrableOn (lindStableKernel α) (Ioi 1) := by
    have h3 : IntegrableOn (fun u : ℝ => 2 * u ^ (-(α + 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine Integrable.mono' h3 (lindStableKernel_measurable α).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 < u := one_pos.trans hu
    rw [Real.norm_of_nonneg (lindStableKernel_nonneg α hu0), lindStableKernel,
      Real.rpow_neg hu0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos u])
      (Real.rpow_nonneg hu0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h4

/-- The constant `c_α` is positive. -/
theorem lindStableConst_pos {α : ℝ} (h0 : 0 < α) (h2 : α < 2) : 0 < lindStableConst α := by
  have hi := lindStableKernel_integrableOn h0 h2
  refine mul_pos h0 (lt_of_lt_of_le ?_ (setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => lindStableKernel_nonneg α hu)
    (Eventually.of_forall (fun u hu => one_pos.trans hu.1 : Ioc (1 : ℝ) 2 ⊆ Ioi 0))))
  rw [← intervalIntegral.integral_of_le one_le_two]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).2
      (hi.mono_set fun u hu => one_pos.trans hu.1)) (fun u hu => ?_) one_lt_two
  have hu0 : 0 < u := one_pos.trans hu.1
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (by linarith [hu.2, Real.pi_gt_three] : u ≤ Real.pi) hu0
  rw [Real.cos_zero] at h3
  exact div_pos (by linarith) (Real.rpow_pos_of_pos hu0 _)

end Constant

section Pareto

/-- The density `α / (2 |x|^(α + 1))` for `|x| ≥ 1` of the symmetric Pareto law. -/
noncomputable def lindParetoDensity (α x : ℝ) : ℝ :=
  if 1 ≤ |x| then α / (2 * |x| ^ (α + 1)) else 0

/-- The symmetric Pareto law with the index `α`: the law with the density `α / (2 |x|^(α + 1))`
for `|x| ≥ 1`. -/
noncomputable def lindPareto (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (lindParetoDensity α x)

/-- The density is not negative. -/
theorem lindParetoDensity_nonneg {α : ℝ} (h0 : 0 < α) (x : ℝ) : 0 ≤ lindParetoDensity α x := by
  rw [lindParetoDensity]
  split_ifs
  · positivity
  · exact le_rfl

/-- The density is measurable. -/
theorem lindParetoDensity_measurable (α : ℝ) : Measurable (lindParetoDensity α) := by
  have h1 : Measurable fun x : ℝ => |x| ^ (α + 1) := continuous_abs.measurable.pow_const (α + 1)
  have h2 : Measurable fun x : ℝ => α / (2 * |x| ^ (α + 1)) :=
    measurable_const.div (h1.const_mul 2)
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable) h2
    measurable_const

/-- The density is integrable. -/
theorem lindParetoDensity_integrable {α : ℝ} (h0 : 0 < α) : Integrable (lindParetoDensity α) := by
  have h1 : Integrable (fun x : ℝ => α / 2 * 2 ^ (α + 1) * (1 + ‖x‖) ^ (-(α + 1))) :=
    (integrable_one_add_norm (by rw [Module.finrank_self]; push_cast; linarith)).const_mul _
  refine h1.mono' (lindParetoDensity_measurable α).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (lindParetoDensity_nonneg h0 x), lindParetoDensity, Real.norm_eq_abs]
  split_ifs with hx
  · have hx0 : 0 < |x| := one_pos.trans_le hx
    have h2 : (1 + |x|) ^ (α + 1) ≤ 2 ^ (α + 1) * |x| ^ (α + 1) := by
      rw [← Real.mul_rpow zero_le_two hx0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : 0 < (1 + |x|) ^ (α + 1) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : 0 < |x| ^ (α + 1) := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]
  · positivity

/-- The integral of a function of `|x|` against the density. -/
theorem lind_pareto_integral_abs (α : ℝ) (H : ℝ → ℝ) :
    ∫ x, H |x| * lindParetoDensity α x = ∫ u in Ioi (1 : ℝ), H u * (α / u ^ (α + 1)) := by
  have h1 : (fun x : ℝ => H |x| * lindParetoDensity α x) = fun x : ℝ =>
      (fun u : ℝ => (Ici (1 : ℝ)).indicator (fun u => H u * (α / (2 * u ^ (α + 1)))) u) |x| := by
    funext x
    change H |x| * lindParetoDensity α x =
      (Ici (1 : ℝ)).indicator (fun u => H u * (α / (2 * u ^ (α + 1)))) |x|
    by_cases hx : 1 ≤ |x|
    · rw [indicator_of_mem (mem_Ici.2 hx) (fun u : ℝ => H u * (α / (2 * u ^ (α + 1)))),
        lindParetoDensity, ite_eq_left hx]
    · rw [indicator_of_notMem (fun h => hx (mem_Ici.1 h))
        (fun u : ℝ => H u * (α / (2 * u ^ (α + 1)))), lindParetoDensity, ite_eq_right hx, mul_zero]
  have h2 : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 :=
    inter_eq_right.2 fun u hu => one_pos.trans_le (mem_Ici.1 hu)
  rw [h1, integral_comp_abs, setIntegral_indicator measurableSet_Ici, h2,
    integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u ^ (α + 1) := Real.rpow_pos_of_pos (one_pos.trans hu) _
  change 2 * (H u * (α / (2 * u ^ (α + 1)))) = H u * (α / u ^ (α + 1))
  field_simp

/-- The symmetric Pareto law is a probability measure. -/
theorem lindPareto_isProbabilityMeasure {α : ℝ} (h0 : 0 < α) :
    IsProbabilityMeasure (lindPareto α) := by
  constructor
  rw [lindPareto, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (lindParetoDensity_integrable h0)
      (ae_of_all _ (lindParetoDensity_nonneg h0))]
  have h1 := lind_pareto_integral_abs α fun _ => 1
  simp only [one_mul] at h1
  have h2 : ∫ u in Ioi (1 : ℝ), α / u ^ (α + 1) = 1 := by
    have h3 : ∫ u in Ioi (1 : ℝ), α / u ^ (α + 1) = ∫ u in Ioi (1 : ℝ), α * u ^ (-(α + 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [Real.rpow_neg (one_pos.trans hu).le, div_eq_mul_inv]
    rw [h3, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -(α + 1) + 1 = -α by ring, neg_div_neg_eq, mul_one_div, div_self h0.ne']
  rw [h1, h2, ENNReal.ofReal_one]

/-- An integral against the symmetric Pareto law. -/
theorem lind_pareto_integral {α : ℝ} (h0 : 0 < α) (H : ℝ → ℝ) :
    ∫ x, H x ∂(lindPareto α) = ∫ x, H x * lindParetoDensity α x := by
  rw [lindPareto, integral_withDensity_eq_integral_toReal_smul
    (lindParetoDensity_measurable α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (lindParetoDensity α x)).toReal • H x = H x * lindParetoDensity α x
  rw [ENNReal.toReal_ofReal (lindParetoDensity_nonneg h0 x), smul_eq_mul, mul_comm]

/-- The characteristic function of the symmetric Pareto law:
`1 - φ(s) = α |s|^α ∫_{|s|}^∞ (1 - cos u) / u^(α + 1) du` for `s ≠ 0`. -/
theorem lind_pareto_chf {α : ℝ} (h0 : 0 < α) {s : ℝ} (hs : s ≠ 0) :
    chfLaw (lindPareto α) s =
      ((1 - α * |s| ^ α * ∫ u in Ioi |s|, lindStableKernel α u : ℝ) : ℂ) := by
  have hP := lindPareto_isProbabilityMeasure h0
  have hs0 : 0 < |s| := abs_pos.2 hs
  have h1 : chfLaw (lindPareto α) s =
      ((∫ x, Real.cos (s * x) ∂(lindPareto α) : ℝ) : ℂ) +
        Complex.I * ((∫ x, Real.sin (s * x) ∂(lindPareto α) : ℝ) : ℂ) :=
    chf_eq_cos_add_sin (P := lindPareto α) measurable_id s
  have hsin : ∫ x, Real.sin (s * x) ∂(lindPareto α) = 0 := by
    rw [lind_pareto_integral h0 fun x => Real.sin (s * x)]
    have h2 := integral_neg_eq_self (μ := volume)
      (fun x : ℝ => Real.sin (s * x) * lindParetoDensity α x)
    have h3 : (fun x : ℝ => Real.sin (s * -x) * lindParetoDensity α (-x)) =
        fun x => -(Real.sin (s * x) * lindParetoDensity α x) := by
      funext x
      rw [mul_neg, Real.sin_neg, lindParetoDensity, lindParetoDensity, abs_neg, neg_mul]
    rw [h3, integral_neg] at h2
    linarith
  have hcos : ∫ x, Real.cos (s * x) ∂(lindPareto α) =
      1 - α * |s| ^ α * ∫ u in Ioi |s|, lindStableKernel α u := by
    have hci : Integrable (fun x : ℝ => Real.cos (s * x)) (lindPareto α) :=
      Integrable.of_bound (Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).aestronglyMeasurable 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)
    have h2 : ∫ x, (1 - Real.cos (s * x)) ∂(lindPareto α) =
        α * |s| ^ α * ∫ u in Ioi |s|, lindStableKernel α u := by
      rw [lind_pareto_integral h0 fun x => 1 - Real.cos (s * x)]
      have h3 : (fun x : ℝ => (1 - Real.cos (s * x)) * lindParetoDensity α x) =
          fun x : ℝ => (fun u : ℝ => 1 - Real.cos (|s| * u)) |x| * lindParetoDensity α x := by
        funext x
        change (1 - Real.cos (s * x)) * lindParetoDensity α x =
          (1 - Real.cos (|s| * |x|)) * lindParetoDensity α x
        rw [← abs_mul, Real.cos_abs]
      rw [h3, lind_pareto_integral_abs α fun u : ℝ => 1 - Real.cos (|s| * u)]
      have h4 := integral_comp_mul_left_Ioi (lindStableKernel α) 1 hs0
      rw [mul_one, smul_eq_mul] at h4
      have h5 : ∫ u in Ioi |s|, lindStableKernel α u =
          |s| * ∫ u in Ioi (1 : ℝ), lindStableKernel α (|s| * u) := by
        rw [h4, mul_inv_cancel_left₀ hs0.ne']
      rw [h5, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : (0 : ℝ) < u := one_pos.trans hu
      have h6 : (0 : ℝ) < u ^ (α + 1) := Real.rpow_pos_of_pos hu0 _
      have h7 : (0 : ℝ) < |s| ^ α := Real.rpow_pos_of_pos hs0 _
      change (1 - Real.cos (|s| * u)) * (α / u ^ (α + 1)) =
        α * |s| ^ α * |s| * ((1 - Real.cos (|s| * u)) / (|s| * u) ^ (α + 1))
      rw [Real.mul_rpow hs0.le hu0.le, Real.rpow_add_one hs0.ne']
      field_simp
    rw [integral_sub (integrable_const _) hci, integral_const, probReal_univ, one_smul] at h2
    linarith
  rw [h1, hsin, hcos, Complex.ofReal_zero, mul_zero, add_zero]

/-- The characteristic function of the sum of `n` independent variables with the law `μ`, times
`a`. -/
theorem lind_sum_chf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    {μ : Measure ℝ} (hlaw : ∀ k, P.map (X k) = μ) (a t : ℝ) :
    chfLaw (P.map fun ω => a * ∑ k, X k ω) t = chfLaw μ (a * t) ^ n := by
  have hS : Measurable fun ω => ∑ k, X k ω := Finset.measurable_fun_sum _ fun k _ => hX k
  have h1 := (chf_basic (P := P) hS).2.2.2 a 0 t
  simp only [add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1
  rw [← chf_eq_law (hS.const_mul a), h1, chf_sum.2 n X hX hindep,
    Finset.prod_congr rfl fun k _ => by rw [chf_eq_law (hX k), hlaw], Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The limit of the characteristic functions of the Pareto sums. -/
theorem lind_pareto_chf_limit {α : ℝ} (h0 : 0 < α) (h2 : α < 2) (t : ℝ) :
    Tendsto (fun n : ℕ => chfLaw (lindPareto α) (((n : ℝ) ^ α⁻¹)⁻¹ * t) ^ n) atTop
      (𝓝 ((Real.exp (-(lindStableConst α * |t| ^ α)) : ℝ) : ℂ)) := by
  have hP := lindPareto_isProbabilityMeasure h0
  rcases eq_or_ne t 0 with rfl | ht
  · have hz : chfLaw (lindPareto α) 0 = 1 := (chf_basic (P := lindPareto α) measurable_id).1.1
    have h1 : ∀ n : ℕ, chfLaw (lindPareto α) (((n : ℝ) ^ α⁻¹)⁻¹ * 0) ^ n = 1 := fun n => by
      rw [mul_zero, hz, one_pow]
    simp only [h1]
    rw [abs_zero, Real.zero_rpow h0.ne', mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one]
    exact tendsto_const_nhds
  have ht0 : 0 < |t| := abs_pos.2 ht
  have hi := lindStableKernel_integrableOn h0 h2
  -- the points `s_n = |t| / n^(1/α)` tend to `0`
  have hs0 : Tendsto (fun n : ℕ => ((n : ℝ) ^ α⁻¹)⁻¹ * |t|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ α⁻¹)⁻¹) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (inv_pos.2 h0)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [zero_mul] using h1.mul_const |t|
  have hJ : Tendsto (fun n : ℕ => ∫ u in Ioi (((n : ℝ) ^ α⁻¹)⁻¹ * |t|), lindStableKernel α u)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), lindStableKernel α u)) := by
    have hn0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) ^ α⁻¹)⁻¹ * |t| := fun n => by positivity
    have h1 : ∀ n : ℕ, ∫ u in Ioi (((n : ℝ) ^ α⁻¹)⁻¹ * |t|), lindStableKernel α u =
        ∫ u in Ioi (0 : ℝ), (Ioi (((n : ℝ) ^ α⁻¹)⁻¹ * |t|)).indicator (lindStableKernel α) u := by
      intro n
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.2 (Ioi_subset_Ioi (hn0 n))]
    simp only [h1]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖lindStableKernel α u‖)
      (fun n => ((lindStableKernel_measurable α).indicator measurableSet_Ioi).aestronglyMeasurable)
      hi.norm (fun n => ae_of_all _ fun u => norm_indicator_le_norm_self _ _)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs0.eventually_lt_const (mem_Ioi.1 hu)] with n hn
    exact (indicator_of_mem (mem_Ioi.2 hn) (lindStableKernel α)).symm
  have hlim : Tendsto (fun n : ℕ => (n : ℂ) * (((-(α * |((n : ℝ) ^ α⁻¹)⁻¹ * t| ^ α *
      ∫ u in Ioi |((n : ℝ) ^ α⁻¹)⁻¹ * t|, lindStableKernel α u) : ℝ)) : ℂ)) atTop
      (𝓝 ((-(lindStableConst α * |t| ^ α) : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => -(α * |t| ^ α *
        ∫ u in Ioi (((n : ℝ) ^ α⁻¹)⁻¹ * |t|), lindStableKernel α u)) atTop
        (𝓝 (-(α * |t| ^ α * ∫ u in Ioi (0 : ℝ), lindStableKernel α u))) :=
      (hJ.const_mul _).neg
    have h3 : -(lindStableConst α * |t| ^ α) =
        -(α * |t| ^ α * ∫ u in Ioi (0 : ℝ), lindStableKernel α u) := by
      rw [lindStableConst]
      ring
    rw [h3]
    refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn
    have hN : 0 < (n : ℝ) ^ α⁻¹ := Real.rpow_pos_of_pos hnp _
    have h4 : |((n : ℝ) ^ α⁻¹)⁻¹ * t| = ((n : ℝ) ^ α⁻¹)⁻¹ * |t| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hN)]
    have h5 : (((n : ℝ) ^ α⁻¹)⁻¹ * |t|) ^ α = (n : ℝ)⁻¹ * |t| ^ α := by
      rw [Real.mul_rpow (inv_pos.2 hN).le (abs_nonneg t), Real.inv_rpow hN.le,
        Real.rpow_inv_rpow hnp.le h0.ne']
    change ((-(α * |t| ^ α * ∫ u in Ioi (((n : ℝ) ^ α⁻¹)⁻¹ * |t|), lindStableKernel α u) : ℝ) : ℂ) =
      (n : ℂ) * (((-(α * |((n : ℝ) ^ α⁻¹)⁻¹ * t| ^ α *
        ∫ u in Ioi |((n : ℝ) ^ α⁻¹)⁻¹ * t|, lindStableKernel α u) : ℝ)) : ℂ)
    rw [h4, h5, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have h6 := Complex.tendsto_one_add_pow_exp_of_tendsto hlim
  rw [← Complex.ofReal_exp] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 < (n : ℝ) ^ α⁻¹ := Real.rpow_pos_of_pos hnp _
  rw [lind_pareto_chf h0 (mul_ne_zero (inv_pos.2 hN).ne' ht)]
  push_cast
  ring

/-- The stable limit of laws with the characteristic functions of the Pareto sums. -/
theorem lind_stable_of_chf {α : ℝ} (h0 : 0 < α) (h2 : α < 2) (μs : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (μs n)]
    (h : ∀ n t, chfLaw (μs n) t = chfLaw (lindPareto α) (((n : ℝ) ^ α⁻¹)⁻¹ * t) ^ n) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ t, chfLaw ν t = ((Real.exp (-(lindStableConst α * |t| ^ α)) : ℝ) : ℂ)) ∧
      wconvWeak μs ν := by
  have hc : Continuous fun t : ℝ => ((Real.exp (-(lindStableConst α * |t| ^ α)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr h0.le)).neg)
  obtain ⟨ν, hν, h3, h4⟩ := (chf_levy_continuity μs).2 _
    (fun t => (lind_pareto_chf_limit h0 h2 t).congr fun n => (h n t).symm) hc.continuousAt
  exact ⟨ν, hν, fun t => congrFun h3 t, h4⟩

/-- The characteristic function of the scaled sum of the coordinates, for the product of `n`
copies of the Pareto law. -/
theorem lind_pareto_pi_chf {α : ℝ} (h0 : 0 < α) (n : ℕ) (t : ℝ) :
    chfLaw ((Measure.pi fun _ : Fin n => lindPareto α).map
      fun x => ((n : ℝ) ^ α⁻¹)⁻¹ * ∑ k, x k) t =
      chfLaw (lindPareto α) (((n : ℝ) ^ α⁻¹)⁻¹ * t) ^ n := by
  have hP := lindPareto_isProbabilityMeasure h0
  have h1 : ∀ k : Fin n, (Measure.pi fun _ : Fin n => lindPareto α).map
      (fun x : Fin n → ℝ => x k) = lindPareto α := fun k =>
    (measurePreserving_eval (fun _ : Fin n => lindPareto α) k).map_eq
  have h2 : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) => x k)
      (Measure.pi fun _ : Fin n => lindPareto α) :=
    iIndepFun_pi (μ := fun _ : Fin n => lindPareto α) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h3 : ∀ k : Fin n, Measurable fun x : Fin n → ℝ => x k := fun k => measurable_pi_apply k
  exact lind_sum_chf h3 h2 h1 _ t

/-- The law of `(X₁ + ⋯ + X_n) / n^(1/α)` for independent variables with the density
`α / (2 |x|^(α + 1))`. -/
noncomputable def lindParetoSum (α : ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => lindPareto α).map fun x => ((n : ℝ) ^ α⁻¹)⁻¹ * ∑ k, x k

theorem lindParetoSum_chf {α : ℝ} (h0 : 0 < α) (n : ℕ) (t : ℝ) :
    chfLaw (lindParetoSum α n) t = chfLaw (lindPareto α) (((n : ℝ) ^ α⁻¹)⁻¹ * t) ^ n :=
  lind_pareto_pi_chf h0 n t

/-- **Theorem (Pareto sums and stable limits).** Let `X₁, X₂, …` be independent with the density
`α / (2 |x|^(α + 1))` for `|x| ≥ 1`, with `0 < α < 2`, and let `S_n = X₁ + ⋯ + X_n`. Then
`S_n / n^(1/α)` converges in law to a law with the characteristic function `e^{-c_α |t|^α}`, where
`c_α = α ∫₀^∞ (1 - cos u) / u^(α + 1) du`. In particular, `e^{-c |t|^α}` is a characteristic
function for each `c > 0` and `0 < α < 2`.

In Lean: the variables are `X 0, X 1, …`, and `c_α` is `lindStableConst α`. -/
@[book "thm:lind-stable"]
theorem lind_stable {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ), IsProbabilityMeasure P →
      (∀ k, Measurable (X k)) → iIndepFun X P → (∀ k, P.map (X k) = lindPareto α) →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        (∀ t, chfLaw ν t = ((Real.exp (-(lindStableConst α * |t| ^ α)) : ℝ) : ℂ)) ∧
        wconvWeak (fun n => P.map fun ω => (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) ^ (1 / α)) ν) ∧
    ∀ c : ℝ, 0 < c → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ t, chfLaw ν t = ((Real.exp (-(c * |t| ^ α)) : ℝ) : ℂ) := by
  have hP := lindPareto_isProbabilityMeasure h0
  refine ⟨fun Ω _ P X hPr hX hindep hlaw => ?_, fun c hc => ?_⟩
  · refine lind_stable_of_chf h0 h2 _ fun n t => ?_
    have e : (fun ω => (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) ^ (1 / α)) =
        fun ω => ((n : ℝ) ^ α⁻¹)⁻¹ * ∑ k : Fin n, X k ω := by
      funext ω
      rw [Fin.sum_univ_eq_sum_range (fun k => X k ω) n, one_div, div_eq_inv_mul]
    rw [e]
    exact lind_sum_chf (X := fun k : Fin n => X k) (fun k => hX k)
      (hindep.precomp Fin.val_injective) (fun k => hlaw k) _ t
  · -- the limit law for the product space, scaled by `(c / c_α)^(1/α)`
    have hcα := lindStableConst_pos h0 h2
    have hs : ∀ n, IsProbabilityMeasure (lindParetoSum α n) := fun n => by
      rw [lindParetoSum]
      infer_instance
    obtain ⟨ν, hν, h3, -⟩ := lind_stable_of_chf h0 h2 (lindParetoSum α)
      (lindParetoSum_chf h0)
    refine ⟨ν.map fun x => (c / lindStableConst α) ^ α⁻¹ * x + 0, inferInstance, fun t => ?_⟩
    have h4 := (chf_basic (P := ν) measurable_id).2.2.2 ((c / lindStableConst α) ^ α⁻¹) 0 t
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h4
    have h5 : chf ν id ((c / lindStableConst α) ^ α⁻¹ * t) =
        ((Real.exp (-(c * |t| ^ α)) : ℝ) : ℂ) := by
      change chfLaw ν ((c / lindStableConst α) ^ α⁻¹ * t) = _
      have h6 : 0 ≤ c / lindStableConst α := by positivity
      rw [h3, abs_mul, abs_of_nonneg (Real.rpow_nonneg h6 _),
        Real.mul_rpow (Real.rpow_nonneg h6 _) (abs_nonneg t), Real.rpow_inv_rpow h6 h0.ne',
        ← mul_assoc, mul_div_cancel₀ _ hcα.ne']
    rw [← h5, ← h4]
    exact (congrFun (chf_eq_law ((measurable_id.const_mul _).add_const _)) t).symm

end Pareto

section Stable

/-- **Definition (stable law).** Let `μ` be a law on `ℝ` that is not a point mass. Then `μ` is a
**stable law** if, for independent `X, X₁, X₂, …` with the law `μ` and for each `n ≥ 1`, there are
`a_n > 0` and `b_n` such that `X₁ + ⋯ + X_n` has the law of `a_n X + b_n`.

In Lean: the law of `X₁ + ⋯ + X_n` is the image of the product of `n` copies of `μ` under the
sum of the coordinates. -/
@[book "def:lind-stable"]
def LindStable (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ x, μ ≠ Measure.dirac x) ∧ ∀ n : ℕ, 1 ≤ n → ∃ a b : ℝ, 0 < a ∧
    (Measure.pi fun _ : Fin n => μ).map (fun x => ∑ k, x k) = μ.map fun x => a * x + b

/-- The function `1 - e^{-c t^α}` is not `O(t^β)` at `0` for `α < β`. -/
theorem lind_exp_rpow_lower {α β c M : ℝ} (h0 : 0 < α) (hαβ : α < β) (hc : 0 < c) :
    ¬ ∀ t : ℝ, 0 < t → 1 - Real.exp (-(c * t ^ α)) ≤ M * t ^ β := by
  intro h
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, c ≤ (1 + c) * M * t ^ (β - α) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht1
    have ht0 : (0 : ℝ) < t := ht
    have h2 : 0 < t ^ α := Real.rpow_pos_of_pos ht0 _
    have h3 : t ^ α ≤ 1 := Real.rpow_le_one ht0.le (le_of_lt ht1) h0.le
    have h4 : t ^ β = t ^ (β - α) * t ^ α := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    have h5 : 0 < c * t ^ α := mul_pos hc h2
    have h6 : Real.exp (-(c * t ^ α)) * (1 + c * t ^ α) ≤ 1 := by
      have h7 := Real.add_one_le_exp (c * t ^ α)
      have h8 : Real.exp (-(c * t ^ α)) * Real.exp (c * t ^ α) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← h8]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h9 := h t ht0
    have h10 : c * t ^ α ≤ M * t ^ β * (1 + c * t ^ α) := by
      have := mul_le_mul_of_nonneg_right h9 (by linarith : 0 ≤ 1 + c * t ^ α)
      linarith
    have h11 : 0 ≤ M * t ^ β := by
      refine le_trans ?_ h9
      linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 h5.le)]
    have h12 : c * t ^ α ≤ M * t ^ β * (1 + c) :=
      h10.trans (mul_le_mul_of_nonneg_left (by nlinarith) h11)
    rw [h4] at h12
    refine le_of_mul_le_mul_right (h12.trans (le_of_eq ?_)) h2
    ring
  have h2 : Tendsto (fun t : ℝ => (1 + c) * M * t ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (Real.continuousAt_rpow_const 0 (β - α) (Or.inr (by linarith))).tendsto.const_mul
      ((1 + c) * M)
    rw [Real.zero_rpow (by linarith), mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact absurd (ge_of_tendsto h2 h1) (not_le.2 hc)

/-- **Proposition (stable laws have no variance).** Let `X` have the characteristic function
`e^{-c |t|^α}` with `c > 0` and `0 < α < 2`. Then `E[X²] = ∞`. If `α < 1`, then also
`E|X| = ∞`. -/
@[book "prop:lind-stable-moments"]
theorem lind_stable_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {α c : ℝ} (hc : 0 < c) (h0 : 0 < α)
    (h2 : α < 2) (h : ∀ t : ℝ, chf P X t = ((Real.exp (-(c * |t| ^ α)) : ℝ) : ℂ)) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P = ∞ ∧
      (α < 1 → ∫⁻ ω, ENNReal.ofReal |X ω| ∂P = ∞) := by
  have hci : ∀ t : ℝ, Integrable (fun ω => Real.cos (t * X ω)) P := fun t =>
    Integrable.of_bound (Real.measurable_cos.comp (hX.const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => Real.abs_cos_le_one _)
  have h3 : ∀ t : ℝ, 0 < t → 1 - Real.exp (-(c * t ^ α)) = ∫ ω, (1 - Real.cos (t * X ω)) ∂P := by
    intro t ht
    have h4 := congrArg Complex.re ((h t).symm.trans (chf_eq_cos_add_sin hX t))
    rw [abs_of_pos ht] at h4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at h4
    rw [integral_sub (integrable_const _) (hci t), integral_const, probReal_univ, one_smul, h4]
  constructor
  · by_contra hne
    have hi : Integrable (fun ω => X ω ^ 2) P :=
      ⟨(hX.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)).2
          (lt_top_iff_ne_top.2 hne)⟩
    refine lind_exp_rpow_lower (β := 2) (M := (∫ ω, X ω ^ 2 ∂P) / 2) h0 h2 hc fun t ht => ?_
    have h5 : ∫ ω, (1 - Real.cos (t * X ω)) ∂P ≤ ∫ ω, t ^ 2 / 2 * X ω ^ 2 ∂P := by
      refine integral_mono ((integrable_const _).sub (hci t)) (hi.const_mul _) fun ω => ?_
      change 1 - Real.cos (t * X ω) ≤ t ^ 2 / 2 * X ω ^ 2
      have h6 := Real.one_sub_sq_div_two_le_cos (x := t * X ω)
      rw [mul_pow] at h6
      linarith
    rw [integral_const_mul] at h5
    rw [h3 t ht, Real.rpow_two]
    linarith
  · intro h1
    by_contra hne
    have hi : Integrable (fun ω => |X ω|) P :=
      ⟨(continuous_abs.measurable.comp hX).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => abs_nonneg _)).2
          (lt_top_iff_ne_top.2 hne)⟩
    refine lind_exp_rpow_lower (β := 1) (M := ∫ ω, |X ω| ∂P) h0 h1 hc fun t ht => ?_
    have h5 : ∫ ω, (1 - Real.cos (t * X ω)) ∂P ≤ ∫ ω, t * |X ω| ∂P := by
      refine integral_mono ((integrable_const _).sub (hci t)) (hi.const_mul _) fun ω => ?_
      change 1 - Real.cos (t * X ω) ≤ t * |X ω|
      have h6 := Real.one_sub_sq_div_two_le_cos (x := t * X ω)
      have h7 := Real.neg_one_le_cos (t * X ω)
      have h8 : t * |X ω| = |t * X ω| := by rw [abs_mul, abs_of_pos ht]
      rw [h8]
      rw [← sq_abs] at h6
      have h9 := abs_nonneg (t * X ω)
      rcases le_total |t * X ω| 2 with h10 | h10
      · nlinarith
      · linarith
    rw [integral_const_mul] at h5
    rw [h3 t ht, Real.rpow_one]
    linarith

end Stable

end Math3.P3
