/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Math3.Core

/-!
# N23 Chapter 1: The volume of the `p`-balls

The volume of the set of the points `x` of `ℝ^d` with `∑ |x i| ^ p ≤ 1`, for each `p > 0`. Mathlib
has the case `p ≥ 1`, where the set is the unit ball of a norm. The proof here computes the integral
of `exp (-∑ |x i| ^ p)` in two ways, so it needs no norm.
-/

namespace Math3.N23

open MeasureTheory Set Real

/-- The set `B_p^d` of the points of `ℝ^d` with `∑ |x i| ^ p ≤ 1`. -/
def pBall (p : ℝ) (d : ℕ) : Set (Fin d → ℝ) := {x | ∑ i, |x i| ^ p ≤ 1}

theorem measurable_sum_abs_rpow {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Measurable fun x : Fin d → ℝ => ∑ i, |x i| ^ p := by
  have h : Continuous fun x : Fin d → ℝ => ∑ i, |x i| ^ p :=
    continuous_finsetSum _ fun i _ =>
      (continuous_abs.comp (continuous_apply i)).rpow_const fun _ => Or.inr hp.le
  exact h.measurable

/-- The sublevel sets of `∑ |x i| ^ p` are dilates of `B_p^d`. -/
theorem volume_sum_abs_rpow_le {p : ℝ} (hp : 0 < p) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    volume {x : Fin d → ℝ | ∑ i, |x i| ^ p ≤ t} =
      ENNReal.ofReal (t ^ (d / p)) * volume (pBall p d) := by
  have hr : 0 < t ^ (-(1 / p)) := rpow_pos_of_pos ht _
  have hset : {x : Fin d → ℝ | ∑ i, |x i| ^ p ≤ t} =
      (t ^ (-(1 / p)) • ·) ⁻¹' pBall p d := by
    ext x
    have h1 : ∑ i, |(t ^ (-(1 / p)) • x) i| ^ p = t⁻¹ * ∑ i, |x i| ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
        mul_rpow hr.le (abs_nonneg _), ← rpow_mul ht.le, neg_mul,
        one_div_mul_cancel hp.ne', rpow_neg_one]
    have h2 : x ∈ (t ^ (-(1 / p)) • ·) ⁻¹' pBall p d ↔
        ∑ i, |(t ^ (-(1 / p)) • x) i| ^ p ≤ 1 := Iff.rfl
    rw [h2, h1, inv_mul_le_iff₀ ht, mul_one]
    exact Iff.rfl
  rw [hset, Measure.addHaar_preimage_smul _ hr.ne', Module.finrank_fin_fun]
  congr 2
  rw [abs_of_pos (inv_pos.2 (pow_pos hr d)), ← rpow_natCast, ← rpow_mul ht.le, ← rpow_neg ht.le]
  congr 1
  ring

theorem integral_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, exp (-|x| ^ p) = 2 * Gamma (1 + 1 / p) := by
  rw [integral_comp_abs (f := fun x : ℝ => exp (-x ^ p)), integral_exp_neg_rpow hp, add_comm]

theorem integrable_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    Integrable fun x : ℝ => exp (-|x| ^ p) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_abs_rpow hp]
  have : 0 < Gamma (1 + 1 / p) := Gamma_pos_of_pos (by positivity)
  positivity

theorem lintegral_exp_neg_sum_abs_rpow {p : ℝ} (hp : 0 < p) (d : ℕ) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (exp (-∑ i, |x i| ^ p)) =
      ENNReal.ofReal ((2 * Gamma (1 + 1 / p)) ^ d) := by
  have h1 : (fun x : Fin d → ℝ => exp (-∑ i, |x i| ^ p)) =
      fun x => ∏ i, exp (-|x i| ^ p) := by
    funext x
    rw [← Finset.sum_neg_distrib, exp_sum]
  have h2 : Integrable (fun x : Fin d → ℝ => ∏ i, exp (-|x i| ^ p)) :=
    Integrable.fintype_prod (f := fun _ : Fin d => fun x : ℝ => exp (-|x| ^ p))
      fun _ => integrable_exp_neg_abs_rpow hp
  have h3 : ∫ x : Fin d → ℝ, ∏ i, exp (-|x i| ^ p) = (2 * Gamma (1 + 1 / p)) ^ d := by
    have := integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun x : ℝ => exp (-|x| ^ p))
    rwa [integral_exp_neg_abs_rpow hp, Fintype.card_fin] at this
  rw [← h3, ← h1]
  rw [← h1] at h2
  exact (ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x => (exp_pos _).le)).symm

/-- The function `exp (-s)` is an integral of `exp (-t)` over `t ≥ s`, written over `t > 0`. -/
theorem ofReal_exp_neg_eq_lintegral {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (exp (-s)) =
      ∫⁻ t in Ioi (0 : ℝ), (Ici s).indicator (fun t => ENNReal.ofReal (exp (-t))) t := by
  have h1 : ∫⁻ t in Ioi s, ENNReal.ofReal (exp (-t)) = ENNReal.ofReal (exp (-s)) := by
    rw [← integral_exp_neg_Ioi s]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi s)
      (ae_of_all _ fun x => (exp_pos _).le)).symm
  have h2 : ∀ᵐ t : ℝ, t ≠ s := by
    simp [ae_iff, measure_singleton]
  rw [← h1, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with t ht
  by_cases hts : s < t
  · rw [indicator_of_mem (mem_Ioi.2 hts), indicator_of_mem (mem_Ioi.2 (hs.trans_lt hts)),
      indicator_of_mem (mem_Ici.2 hts.le)]
  · rw [indicator_of_notMem (by simpa using hts)]
    by_cases h0 : (0 : ℝ) < t
    · rw [indicator_of_mem (mem_Ioi.2 h0), indicator_of_notMem]
      intro h
      exact hts (lt_of_le_of_ne h ht.symm)
    · rw [indicator_of_notMem (by simpa using h0)]

/-- For `p > 0` and each integer `d ≥ 1`, the volume of `B_p^d` is
`(2 Γ(1 + 1/p)) ^ d / Γ(1 + d/p)`. The formula also holds for `d = 0`. -/
@[book "cor:gmfn-p-balls"]
theorem gmfn_p_balls {p : ℝ} (hp : 0 < p) (d : ℕ) :
    volume (pBall p d) =
      ENNReal.ofReal ((2 * Gamma (1 + 1 / p)) ^ d / Gamma (1 + d / p)) := by
  have hdp : 0 < 1 + (d : ℝ) / p := by positivity
  have hG : 0 < Gamma (1 + d / p) := Gamma_pos_of_pos hdp
  have hg := measurable_sum_abs_rpow hp d
  have hexp : Measurable fun t : ℝ => ENNReal.ofReal (exp (-t)) :=
    (continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hS : MeasurableSet {q : (Fin d → ℝ) × ℝ | ∑ i, |q.1 i| ^ p ≤ q.2} :=
    measurableSet_le (hg.comp measurable_fst) measurable_snd
  have hF : Measurable (Function.uncurry fun (x : Fin d → ℝ) (t : ℝ) =>
      (Ici (∑ i, |x i| ^ p)).indicator (fun t => ENNReal.ofReal (exp (-t))) t) :=
    (hexp.comp (measurable_snd (α := Fin d → ℝ))).indicator hS
  have h1 : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (exp (-∑ i, |x i| ^ p)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Fin d → ℝ,
        (Ici (∑ i, |x i| ^ p)).indicator (fun t => ENNReal.ofReal (exp (-t))) t := by
    refine Eq.trans ?_ (lintegral_lintegral_swap hF.aemeasurable)
    exact lintegral_congr fun x => ofReal_exp_neg_eq_lintegral
      (Finset.sum_nonneg fun i _ => rpow_nonneg (abs_nonneg _) _)
  have h2 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x : Fin d → ℝ,
      (Ici (∑ i, |x i| ^ p)).indicator (fun t => ENNReal.ofReal (exp (-t))) t =
      volume (pBall p d) * ENNReal.ofReal (exp (-t) * t ^ (1 + d / p - 1)) := by
    intro t ht
    have h3 : (fun x : Fin d → ℝ =>
        (Ici (∑ i, |x i| ^ p)).indicator (fun t => ENNReal.ofReal (exp (-t))) t) =
        {x : Fin d → ℝ | ∑ i, |x i| ^ p ≤ t}.indicator
          fun _ => ENNReal.ofReal (exp (-t)) := by
      funext x
      rfl
    rw [h3, lintegral_indicator_const (measurableSet_le hg measurable_const),
      volume_sum_abs_rpow_le hp d ht, add_sub_cancel_left, ENNReal.ofReal_mul (exp_pos _).le]
    ring
  have h4 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-t) * t ^ (1 + d / p - 1)) =
      ENNReal.ofReal (Gamma (1 + d / p)) := by
    rw [Gamma_eq_integral hdp]
    refine (ofReal_integral_eq_lintegral_ofReal (GammaIntegral_convergent hdp) ?_).symm
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (exp (-t) * t ^ (1 + d / p - 1)) :=
    ((continuous_exp.comp continuous_neg).measurable.mul
      (measurable_id.pow_const _)).ennreal_ofReal
  rw [lintegral_exp_neg_sum_abs_rpow hp d, setLIntegral_congr_fun measurableSet_Ioi h2,
    lintegral_const_mul _ hm, h4] at h1
  rw [ENNReal.ofReal_div_of_pos hG, h1]
  exact (ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hG).ne' ENNReal.ofReal_ne_top).symm

end Math3.N23
