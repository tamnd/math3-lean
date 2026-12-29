/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Math3.N23.Ch05Asymptotic
import Math3.Core

/-!
# N23 Chapter 5: The theorem of Borel and Ritt

Each power series, convergent or not, is the asymptotic expansion of a holomorphic function in the
slit plane near `0`. The proof uses the series of the book, where the term `a_n z ^ n` has the
factor `1 - exp (-b_n z ^ (-1/3))`.
-/

open Asymptotics Filter Set Topology
open scoped Nat

namespace Math3.N23

/-- The term `a_n z ^ n (1 - exp (-b_n z ^ (-1/3)))` with `b_n = 1 / (1 + |a_n|)`. The power is the
principal one. -/
noncomputable def rittTerm (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  a n * z ^ n *
    (1 - Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ)))

/-- The real part of `z ^ (-1/3)` is at least half of its absolute value. -/
theorem half_rpow_le_re_cpow (z : ℂ) :
    ‖z‖ ^ (-1 / 3 : ℝ) / 2 ≤ (z ^ (((-1 / 3 : ℝ)) : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  have h : 1 / 2 ≤ Real.cos (z.arg * (-1 / 3)) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    have h3 : |z.arg * (-1 / 3)| = |z.arg| / 3 := by
      rw [abs_mul, abs_of_neg (by norm_num : (-1 / 3 : ℝ) < 0)]
      ring
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [h3]
    linarith [Complex.abs_arg_le_pi z]
  have h2 := Real.rpow_nonneg (norm_nonneg z) (-1 / 3)
  nlinarith

theorem rittCoeff_pos (a : ℕ → ℂ) (n : ℕ) : 0 < 1 / (1 + ‖a n‖) := by positivity

theorem norm_exp_ritt_le (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))‖ ≤
      Real.exp (-(1 / (1 + ‖a n‖) / 2 * ‖z‖ ^ (-1 / 3 : ℝ))) := by
  rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h := mul_le_mul_of_nonneg_left (half_rpow_le_re_cpow z) (rittCoeff_pos a n).le
  linarith

theorem norm_exp_ritt_le_one (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))‖ ≤ 1 := by
  refine (norm_exp_ritt_le a n z).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
  have h1 := rittCoeff_pos a n
  positivity

theorem norm_one_sub_exp_ritt_le_two (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖1 - Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [norm_exp_ritt_le_one a n z]

theorem norm_one_sub_exp_ritt_le (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖1 - Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))‖ ≤
      2 * (1 / (1 + ‖a n‖) * ‖z‖ ^ (-1 / 3 : ℝ)) := by
  have h1 : ‖-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ)‖ =
      1 / (1 + ‖a n‖) * ‖z‖ ^ (-1 / 3 : ℝ) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rittCoeff_pos a n),
      Complex.norm_cpow_real]
  rcases le_or_gt (1 / (1 + ‖a n‖) * ‖z‖ ^ (-1 / 3 : ℝ)) 1 with h | h
  · rw [norm_sub_rev, ← h1]
    exact Complex.norm_exp_sub_one_le (h1.trans_le h)
  · exact (norm_one_sub_exp_ritt_le_two a n z).trans (by linarith)

theorem norm_rittTerm_le (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖rittTerm a n z‖ ≤ 2 * (‖z‖ ^ n * ‖z‖ ^ (-1 / 3 : ℝ)) := by
  have h1 : ‖a n‖ * (1 / (1 + ‖a n‖)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have h2 : 0 ≤ ‖z‖ ^ n * ‖z‖ ^ (-1 / 3 : ℝ) := by positivity
  rw [rittTerm, norm_mul, norm_mul, norm_pow]
  calc ‖a n‖ * ‖z‖ ^ n *
        ‖1 - Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))‖
      ≤ ‖a n‖ * ‖z‖ ^ n * (2 * (1 / (1 + ‖a n‖) * ‖z‖ ^ (-1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (norm_one_sub_exp_ritt_le a n z) (by positivity)
    _ = ‖a n‖ * (1 / (1 + ‖a n‖)) * (2 * (‖z‖ ^ n * ‖z‖ ^ (-1 / 3 : ℝ))) := by ring
    _ ≤ 1 * (2 * (‖z‖ ^ n * ‖z‖ ^ (-1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (‖z‖ ^ n * ‖z‖ ^ (-1 / 3 : ℝ)) := one_mul _

theorem summable_rittTerm (a : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => rittTerm a n z :=
  Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right _).mul_left 2)
    fun n => norm_rittTerm_le a n z

theorem differentiableAt_rittTerm (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (rittTerm a n) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (((-1 / 3 : ℝ)) : ℂ)) z :=
    DifferentiableAt.cpow differentiableAt_fun_id (differentiableAt_const _) hz
  have h2 : DifferentiableAt ℂ (fun z : ℂ => a n * z ^ n) z := by fun_prop
  exact h2.mul ((differentiableAt_const 1).sub (h1.const_mul _).cexp)

theorem differentiableOn_tsum_rittTerm (a : ℕ → ℂ) :
    DifferentiableOn ℂ (fun z => ∑' n, rittTerm a n z)
      (Complex.slitPlane ∩ Metric.ball 0 1) := by
  rintro z₀ ⟨hz₀, hz₁⟩
  rw [mem_ball_zero_iff] at hz₁
  have hpos : 0 < ‖z₀‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz₀)
  obtain ⟨r, hr, hr1⟩ := exists_between hz₁
  have hr0 : 0 ≤ r := hpos.le.trans hr.le
  set U : Set ℂ := Complex.slitPlane ∩ ({z | ‖z₀‖ / 2 < ‖z‖} ∩ {z | ‖z‖ < r}) with hU
  have hUo : IsOpen U := Complex.isOpen_slitPlane.inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hmem : z₀ ∈ U := ⟨hz₀, half_lt_self hpos, hr⟩
  have h : DifferentiableOn ℂ (fun z => ∑' n, rittTerm a n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n => 2 * (r ^ n * (‖z₀‖ / 2) ^ (-1 / 3 : ℝ)))
      (((summable_geometric_of_lt_one hr0 hr1).mul_right _).mul_left 2)
      (fun n z hz => (differentiableAt_rittTerm a n hz.1).differentiableWithinAt) hUo
      fun n z hz => (norm_rittTerm_le a n z).trans ?_
    have h1 : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hz.2.2) n
    have h2 : ‖z‖ ^ (-1 / 3 : ℝ) ≤ (‖z₀‖ / 2) ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hpos) (le_of_lt hz.2.1) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg z) _) (pow_nonneg hr0 n)
  exact (h.differentiableAt (hUo.mem_nhds hmem)).differentiableWithinAt

/-- The exponential factor is smaller than each power of `z`. -/
theorem exp_neg_rpow_le {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (N : ℕ) :
    Real.exp (-(b * x ^ (-1 / 3 : ℝ))) ≤ (3 * N)! / b ^ (3 * N) * x ^ N := by
  have hP : 0 < x ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  have h3 : (x ^ (-1 / 3 : ℝ)) ^ (3 * N) = (x ^ N)⁻¹ := by
    have h : (x ^ (-1 / 3 : ℝ)) ^ 3 = x⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg_one x]
      norm_num
    rw [pow_mul, h, inv_pow]
  have h1 := Real.pow_div_factorial_le_exp _ (mul_pos hb hP).le (3 * N)
  have h2 : 0 < (b * x ^ (-1 / 3 : ℝ)) ^ (3 * N) / (3 * N)! := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans (le_of_eq ?_)
  rw [mul_pow, h3]
  have hx' : x ^ N ≠ 0 := (pow_pos hx N).ne'
  have hb' : b ^ (3 * N) ≠ 0 := (pow_pos hb _).ne'
  field_simp

theorem eventually_slitPlane_norm {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝[Complex.slitPlane] (0 : ℂ), 0 < ‖z‖ ∧ ‖z‖ < r := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with z hz hz1
  exact ⟨norm_pos_iff.2 (Complex.slitPlane_ne_zero hz), mem_ball_zero_iff.1 hz1⟩

theorem isBigO_rittTerm_sub (a : ℕ → ℂ) (n N : ℕ) :
    (fun z => rittTerm a n z - a n * z ^ n) =O[𝓝[Complex.slitPlane] 0] fun z => z ^ N := by
  have hb := half_pos (rittCoeff_pos a n)
  refine IsBigO.of_bound (‖a n‖ * ((3 * N)! / (1 / (1 + ‖a n‖) / 2) ^ (3 * N))) ?_
  filter_upwards [eventually_slitPlane_norm one_pos] with z hz
  have h1 : rittTerm a n z - a n * z ^ n = -(a n * z ^ n *
      Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ))) := by
    rw [rittTerm]
    ring
  have h2 := (norm_exp_ritt_le a n z).trans (exp_neg_rpow_le hb hz.1 N)
  rw [h1, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz.1.le hz.2.le)).trans h2

theorem isBigO_tsum_rittTerm_sub (a : ℕ → ℂ) (N : ℕ) :
    (fun z => ∑' n, rittTerm a n z - ∑ n ∈ Finset.range N, a n * z ^ n)
      =O[𝓝[Complex.slitPlane] 0] fun z => z ^ N := by
  have h1 : (fun z => ∑ n ∈ Finset.range N, (rittTerm a n z - a n * z ^ n))
      =O[𝓝[Complex.slitPlane] 0] fun z => z ^ N :=
    IsBigO.fun_sum fun n _ => isBigO_rittTerm_sub a n N
  have h2 : (fun z => rittTerm a N z) =O[𝓝[Complex.slitPlane] 0] fun z => z ^ N := by
    refine IsBigO.of_bound (‖a N‖ * 2) (Eventually.of_forall fun z => ?_)
    rw [rittTerm, norm_mul, norm_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_one_sub_exp_ritt_le_two a N z) (norm_nonneg _)) (norm_nonneg _)
  have h3 : (fun z => ∑' n, rittTerm a (n + (N + 1)) z)
      =O[𝓝[Complex.slitPlane] 0] fun z => z ^ N := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_slitPlane_norm one_half_pos] with z hz
    have hP : ‖z‖ * ‖z‖ ^ (-1 / 3 : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_ge hz.1 (by linarith [hz.2])
        (by norm_num : (-1 : ℝ) ≤ -1 / 3)
      rw [Real.rpow_neg_one] at h
      calc ‖z‖ * ‖z‖ ^ (-1 / 3 : ℝ) ≤ ‖z‖ * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left h hz.1.le
        _ = 1 := mul_inv_cancel₀ hz.1.ne'
    have hs : HasSum (fun n : ℕ => 2 * ‖z‖ ^ N * (1 / 2 : ℝ) ^ n) (2 * ‖z‖ ^ N * 2) :=
      hasSum_geometric_two.mul_left _
    have hb : ∀ n, ‖rittTerm a (n + (N + 1)) z‖ ≤ 2 * ‖z‖ ^ N * (1 / 2 : ℝ) ^ n := by
      intro n
      refine (norm_rittTerm_le a (n + (N + 1)) z).trans ?_
      have h4 : ‖z‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hz.1.le hz.2.le n
      calc 2 * (‖z‖ ^ (n + (N + 1)) * ‖z‖ ^ (-1 / 3 : ℝ))
          = 2 * ‖z‖ ^ N * (‖z‖ ^ n * (‖z‖ * ‖z‖ ^ (-1 / 3 : ℝ))) := by ring
        _ ≤ 2 * ‖z‖ ^ N * ((1 / 2 : ℝ) ^ n * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul h4 hP ?_ ?_) ?_ <;> positivity
        _ = 2 * ‖z‖ ^ N * (1 / 2 : ℝ) ^ n := by rw [mul_one]
    have h := tsum_of_norm_bounded hs hb
    rw [norm_pow]
    linarith
  refine ((h1.add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_slitPlane_norm one_pos] with z hz
  rw [← (summable_rittTerm a hz.2).sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ,
    Finset.sum_sub_distrib]
  ring

/-- *The theorem of Borel and Ritt.* Let `a₀, a₁, a₂, …` be any complex numbers. Then there is a
function `F`, holomorphic for `0 < |z| < 1` and `|arg z| < π`, with `F(z) ∼ ∑ a_n z ^ n` as
`z → 0`, uniformly for `|arg z| < π`. One such function is, with the principal power,
`F(z) = ∑ a_n z ^ n (1 - exp (-b_n z ^ (-1/3)))` with `b_n = 1 / (1 + |a_n|)`.

The set `|arg z| < π`, `z ≠ 0` is `Complex.slitPlane`. The expansion is along the filter
`𝓝[Complex.slitPlane] 0`, so its bounds do not depend on `arg z`. -/
@[book "thm:asxp-borel-ritt"]
theorem asxp_borel_ritt (a : ℕ → ℂ) :
    ∃ F : ℂ → ℂ,
      (∀ z ∈ Complex.slitPlane ∩ Metric.ball 0 1, HasSum (fun n => a n * z ^ n *
        (1 - Complex.exp (-((1 / (1 + ‖a n‖) : ℝ) : ℂ) * z ^ (((-1 / 3 : ℝ)) : ℂ)))) (F z)) ∧
      DifferentiableOn ℂ F (Complex.slitPlane ∩ Metric.ball 0 1) ∧
      HasAsymptoticExpansion (𝓝[Complex.slitPlane] 0) (fun n z => z ^ n) F a := by
  refine ⟨fun z => ∑' n, rittTerm a n z,
    fun z hz => (summable_rittTerm a (mem_ball_zero_iff.1 hz.2)).hasSum,
    differentiableOn_tsum_rittTerm a, ⟨fun n => ?_, fun n => ?_⟩, isBigO_tsum_rittTerm_sub a⟩
  · filter_upwards [eventually_slitPlane_norm one_pos] with z hz
    exact pow_ne_zero n (norm_pos_iff.1 hz.1)
  · exact (isLittleO_pow_pow n.lt_succ_self).mono nhdsWithin_le_nhds

end Math3.N23
