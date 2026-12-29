/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Math3.N23.Ch02Stirling
import Math3.Core

/-!
# N23 Chapter 11: The sum over divisors

The behaviour of `∑ d(n) e^(-n x)` as `x → 0+`, where `d(n)` is the number of divisors of `n`.

The handbook moves the line of a Mellin integral over the poles. The proof here uses the formula of
Euler and Maclaurin. The sum is `∑ 1/(e^(k x) - 1)`. The function
`g(t) = 1/(e^t - 1) - e^(-t)/t` is holomorphic near the half line `[0, ∞)` and decays there with all
its derivatives. Its integral is Euler's constant, and the sum of `e^(-k x)/(k x)` is a logarithm.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Asymptotics Metric
open scoped Nat Real

/-! ## Bounds near zero -/

theorem abs_exp_sub_taylor_two_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, x ^ m / (m ! : ℝ) = 1 + x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem abs_exp_sub_taylor_three_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  have e : ∑ m ∈ Finset.range 4, x ^ m / (m ! : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem abs_exp_sub_taylor_four_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 * (1 / 100) := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  have e : ∑ m ∈ Finset.range 5, x ^ m / (m ! : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem abs_sinh_sub_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    |Real.sinh y - (y + y ^ 3 / 6)| ≤ y ^ 5 / 100 := by
  have hy : |y| = y := abs_of_pos h0
  have hy' : |-y| = y := by rw [abs_neg, hy]
  have h2 := abs_exp_sub_taylor_four_le (x := y) (by rw [hy]; exact h1)
  have h3 := abs_exp_sub_taylor_four_le (x := -y) (by rw [hy']; exact h1)
  rw [hy] at h2
  rw [hy'] at h3
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  have e3 : (-y) ^ 3 = -y ^ 3 := by ring
  have e2 : (-y) ^ 2 = y ^ 2 := by ring
  have e4 : (-y) ^ 4 = y ^ 4 := by ring
  rw [e2, e3, e4] at b1 b2
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith

/-- `log (1 - e^(-x)) = log x - x/2 + x²/24 + O(x⁴)`. -/
theorem abs_log_one_sub_exp_neg_sub_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    |Real.log (1 - Real.exp (-x)) - Real.log x + x / 2 - x ^ 2 / 24| ≤ x ^ 4 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  have hy0 : 0 < y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have h2 := abs_le.1 (abs_sinh_sub_le hy0 hy1)
  obtain ⟨s, hs⟩ : ∃ s, Real.sinh y = y * (1 + s) :=
    ⟨Real.sinh y / y - 1, by rw [add_sub_cancel, mul_div_cancel₀ _ hy0.ne']⟩
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have hy42 : y ^ 4 ≤ y ^ 2 := by
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ y ^ 2 * 1 := by gcongr
      _ = y ^ 2 := mul_one _
  have s1 : y ^ 2 / 6 - y ^ 4 / 100 ≤ s := by
    refine le_of_mul_le_mul_left ?_ hy0
    have e : y * (y ^ 2 / 6 - y ^ 4 / 100) = y ^ 3 / 6 - y ^ 5 / 100 := by ring
    rw [e]
    linarith [h2.1, hs, mul_add y 1 s]
  have s2 : s ≤ y ^ 2 / 6 + y ^ 4 / 100 := by
    refine le_of_mul_le_mul_left ?_ hy0
    have e : y * (y ^ 2 / 6 + y ^ 4 / 100) = y ^ 3 / 6 + y ^ 5 / 100 := by ring
    rw [e]
    linarith [h2.2, hs, mul_add y 1 s]
  have s0 : 0 ≤ s := by nlinarith
  have s3 : s ≤ y ^ 2 := by nlinarith
  have s4 : s ^ 2 ≤ y ^ 4 := by
    calc s ^ 2 ≤ (y ^ 2) ^ 2 := pow_le_pow_left₀ s0 s3 2
      _ = y ^ 4 := by ring
  have hs' : 0 < 1 + s := by linarith
  have e1 : 1 - Real.exp (-(2 * y)) = 2 * y * (Real.exp (-y) * (1 + s)) := by
    have e2 : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have e4 := Real.sinh_eq y
    rw [e2]
    linear_combination (2 * Real.exp (-y)) * hs - (2 * Real.exp (-y)) * e4 - e3
  have e5 : Real.log (1 - Real.exp (-(2 * y))) = Real.log (2 * y) + (-y + Real.log (1 + s)) := by
    rw [e1, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) hs'.ne', Real.log_exp]
  have l1 : Real.log (1 + s) ≤ s := by
    have := Real.log_le_sub_one_of_pos hs'
    linarith
  have l2 : s - s ^ 2 ≤ Real.log (1 + s) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hs')
    have e6 : (1 + s) * (1 + s)⁻¹ = 1 := mul_inv_cancel₀ hs'.ne'
    refine le_of_mul_le_mul_left ?_ hs'
    have e7 : (1 + s) * (1 - (1 + s)⁻¹) = s := by linear_combination -e6
    rw [e7]
    nlinarith [pow_nonneg s0 3]
  rw [e5, abs_le]
  constructor <;> nlinarith

/-- The function `1/(e^t - 1) - e^(-t)/t` is `1/2 - 5 t/12 + O(t²)`. -/
theorem abs_lambert_sub_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    |1 / (Real.exp t - 1) - Real.exp (-t) / t - 1 / 2 + 5 * t / 12| ≤ t ^ 2 := by
  have ht : |t| = t := abs_of_pos h0
  have ht' : |-t| = t := by rw [abs_neg, ht]
  have r1 := abs_exp_sub_taylor_three_le (x := -t) (by rw [ht']; exact h1)
  have r2 := abs_exp_sub_taylor_two_le (x := t) (by rw [ht]; exact h1)
  rw [ht'] at r1
  rw [ht] at r2
  have hae : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  generalize Real.exp (-t) = a at r1 hae ⊢
  generalize Real.exp t = e at r2 hae hE ⊢
  have hE0 : 0 < e - 1 := h0.trans_le hE
  obtain ⟨p, hp⟩ : ∃ p, p = a - (1 + -t + (-t) ^ 2 / 2 + (-t) ^ 3 / 6) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = e - (1 + t + t ^ 2 / 2) := ⟨_, rfl⟩
  rw [← hp] at r1
  rw [← hq] at r2
  have k1 : 1 / (e - 1) * (e - 1) = 1 := one_div_mul_cancel hE0.ne'
  have k2 : a / t * t = a := div_mul_cancel₀ _ h0.ne'
  have key : (1 / (e - 1) - a / t - 1 / 2 + 5 * t / 12) * (t * (e - 1)) =
      p + 5 * t ^ 4 / 24 + (-t / 2 + 5 * t ^ 2 / 12) * q := by
    rw [hp, hq]
    linear_combination t * k1 - (e - 1) * k2 - hae
  have hq' : |(-t / 2 + 5 * t ^ 2 / 12) * q| ≤ t * (t ^ 3 * (2 / 9)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ r2 (abs_nonneg _) h0.le
    rw [abs_le]
    constructor <;> nlinarith
  have hnum : |p + 5 * t ^ 4 / 24 + (-t / 2 + 5 * t ^ 2 / 12) * q| ≤ t ^ 2 * t ^ 2 := by
    have a1 := abs_le.1 r1
    have a2 := abs_le.1 hq'
    have a3 : 0 ≤ t ^ 4 := by positivity
    have a4 : t * (t ^ 3 * (2 / 9)) = t ^ 4 * (2 / 9) := by ring
    have a5 : t ^ 2 * t ^ 2 = t ^ 4 := by ring
    rw [a4] at a2
    rw [a5, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hD : t ^ 2 ≤ t * (e - 1) := by nlinarith
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < t ^ 2)
  calc |1 / (e - 1) - a / t - 1 / 2 + 5 * t / 12| * t ^ 2 ≤
        |1 / (e - 1) - a / t - 1 / 2 + 5 * t / 12| * (t * (e - 1)) := by gcongr
    _ = |(1 / (e - 1) - a / t - 1 / 2 + 5 * t / 12) * (t * (e - 1))| := by
        rw [abs_mul, abs_of_pos (mul_pos h0 hE0)]
    _ ≤ t ^ 2 * t ^ 2 := by
        rw [key]
        exact hnum

/-! ## The function without its pole -/

/-- The strip `|Im z| < 1`. -/
def lambertStrip : Set ℂ := {z | |z.im| < 1}

theorem isOpen_lambertStrip : IsOpen lambertStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem ofReal_mem_lambertStrip (t : ℝ) : (t : ℂ) ∈ lambertStrip := by
  simp [lambertStrip]

/-- The entire function `(e^z - 1)/z`. -/
noncomputable def expQuotient : ℂ → ℂ := dslope Complex.exp 0

theorem expQuotient_zero : expQuotient 0 = 1 := by
  rw [expQuotient, dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]

theorem expQuotient_of_ne {z : ℂ} (hz : z ≠ 0) : expQuotient z = (Complex.exp z - 1) / z := by
  rw [expQuotient, dslope_of_ne _ hz, slope_def_field, Complex.exp_zero, sub_zero]

theorem differentiable_expQuotient : Differentiable ℂ expQuotient := by
  have h : DifferentiableOn ℂ expQuotient univ :=
    (Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact differentiableOn_univ.1 h

theorem exp_ne_one_of_mem_lambertStrip {z : ℂ} (h : z ∈ lambertStrip) (hz : z ≠ 0) :
    Complex.exp z ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : z.im = n * (2 * π) := by
    rw [hn]
    simp
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hz (by simpa using hn)
  have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have h4 : |z.im| < 1 := h
  rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h4
  nlinarith [Real.pi_gt_three]

theorem expQuotient_ne_zero {z : ℂ} (h : z ∈ lambertStrip) : expQuotient z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [expQuotient_zero]
    exact one_ne_zero
  · rw [expQuotient_of_ne hz]
    exact div_ne_zero (sub_ne_zero.2 (exp_ne_one_of_mem_lambertStrip h hz)) hz

/-- The function `z/(e^z - 1) - e^(-z)`. -/
noncomputable def lambertNumerator (z : ℂ) : ℂ := (expQuotient z)⁻¹ - Complex.exp (-z)

theorem lambertNumerator_zero : lambertNumerator 0 = 0 := by
  rw [lambertNumerator, expQuotient_zero, neg_zero, Complex.exp_zero, inv_one, sub_self]

/-- The function `1/(e^z - 1) - e^(-z)/z`, with its value at `0`. -/
noncomputable def lambertKernel : ℂ → ℂ := dslope lambertNumerator 0

theorem lambertKernel_of_ne {z : ℂ} (hz : z ≠ 0) :
    lambertKernel z = 1 / (Complex.exp z - 1) - Complex.exp (-z) / z := by
  rw [lambertKernel, dslope_of_ne _ hz, slope_def_field, lambertNumerator_zero, sub_zero, sub_zero,
    lambertNumerator, expQuotient_of_ne hz, inv_div, sub_div, div_right_comm, div_self hz]

theorem lambertKernel_ofReal {t : ℝ} (ht : t ≠ 0) :
    lambertKernel t = ((1 / (Real.exp t - 1) - Real.exp (-t) / t : ℝ) : ℂ) := by
  simp [lambertKernel_of_ne (Complex.ofReal_ne_zero.2 ht)]

theorem analyticOnNhd_lambertKernel : AnalyticOnNhd ℂ lambertKernel lambertStrip := by
  have h1 : DifferentiableOn ℂ lambertNumerator lambertStrip := by
    have h2 : DifferentiableOn ℂ (fun z => (expQuotient z)⁻¹) lambertStrip :=
      differentiable_expQuotient.differentiableOn.fun_inv fun z hz => expQuotient_ne_zero hz
    have h3 : Differentiable ℂ fun z : ℂ => Complex.exp (-z) := by fun_prop
    exact h2.fun_sub h3.differentiableOn
  have h0 : lambertStrip ∈ 𝓝 (0 : ℂ) := by
    have h := isOpen_lambertStrip.mem_nhds (ofReal_mem_lambertStrip 0)
    rwa [Complex.ofReal_zero] at h
  exact ((Complex.differentiableOn_dslope h0).2 h1).analyticOnNhd isOpen_lambertStrip

theorem hasDerivAt_iteratedDeriv_lambertKernel (j : ℕ) {z : ℂ} (hz : z ∈ lambertStrip) :
    HasDerivAt (iteratedDeriv j lambertKernel) (iteratedDeriv (j + 1) lambertKernel z) z := by
  have h : AnalyticAt ℂ (iteratedDeriv j lambertKernel) z := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOnNhd_lambertKernel.iterated_deriv j z hz
  rw [iteratedDeriv_succ]
  exact h.differentiableAt.hasDerivAt

theorem continuous_iteratedDeriv_lambertKernel (j : ℕ) :
    Continuous fun t : ℝ => iteratedDeriv j lambertKernel t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := (hasDerivAt_iteratedDeriv_lambertKernel j (ofReal_mem_lambertStrip t)).continuousAt
  exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) h Complex.continuous_ofReal.continuousAt

/-! ## The decay -/

theorem norm_lambertKernel_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) :
    ‖lambertKernel z‖ ≤ 5 * Real.exp (-z.re) := by
  have hn : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hz : z ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at h1
    linarith
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : 3 / 2 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
  have h3 : Real.exp z.re / 3 ≤ ‖Complex.exp z - 1‖ := by
    have h4 := norm_sub_norm_le (Complex.exp z) 1
    rw [Complex.norm_exp, norm_one] at h4
    linarith
  have h5 : ‖1 / (Complex.exp z - 1)‖ ≤ 3 * Real.exp (-z.re) := by
    rw [norm_div, norm_one, Real.exp_neg]
    calc 1 / ‖Complex.exp z - 1‖ ≤ 1 / (Real.exp z.re / 3) := by gcongr
      _ = 3 * (Real.exp z.re)⁻¹ := by rw [one_div_div, div_eq_mul_inv]
  have h6 : ‖Complex.exp (-z) / z‖ ≤ 2 * Real.exp (-z.re) := by
    rw [norm_div, Complex.norm_exp, Complex.neg_re, div_le_iff₀ hz0]
    nlinarith [mul_nonneg (Real.exp_pos (-z.re)).le (sub_nonneg.2 (h1.trans hn))]
  rw [lambertKernel_of_ne hz]
  calc _ ≤ ‖1 / (Complex.exp z - 1)‖ + ‖Complex.exp (-z) / z‖ := norm_sub_le _ _
    _ ≤ 3 * Real.exp (-z.re) + 2 * Real.exp (-z.re) := add_le_add h5 h6
    _ = 5 * Real.exp (-z.re) := by ring

theorem norm_iteratedDeriv_lambertKernel_le (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖iteratedDeriv j lambertKernel t‖ ≤
      j ! * 5 * Real.exp (1 / 2) / (1 / 2) ^ j * Real.exp (-t) := by
  have hb (z : ℂ) (hz : z ∈ closedBall (t : ℂ) (1 / 2)) : t - 1 / 2 ≤ z.re ∧ |z.im| ≤ 1 / 2 := by
    have h1 : ‖z - t‖ ≤ 1 / 2 := mem_closedBall_iff_norm.1 hz
    have h2 := (Complex.abs_re_le_norm (z - t)).trans h1
    have h3 := (Complex.abs_im_le_norm (z - t)).trans h1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact ⟨by linarith [(abs_le.1 h2).1], h3⟩
  have hsub : closedBall (t : ℂ) (1 / 2) ⊆ lambertStrip := fun z hz =>
    show |z.im| < 1 from (hb z hz).2.trans_lt (by norm_num)
  have hd : DiffContOnCl ℂ lambertKernel (ball (t : ℂ) (1 / 2)) :=
    analyticOnNhd_lambertKernel.differentiableOn.diffContOnCl_ball hsub
  have hC (z : ℂ) (hz : z ∈ sphere (t : ℂ) (1 / 2)) :
      ‖lambertKernel z‖ ≤ 5 * (Real.exp (1 / 2) * Real.exp (-t)) := by
    have h1 := (hb z (sphere_subset_closedBall hz)).1
    refine (norm_lambertKernel_le (by linarith)).trans ?_
    rw [← Real.exp_add]
    have h2 : Real.exp (-z.re) ≤ Real.exp (1 / 2 + -t) := Real.exp_le_exp.2 (by linarith)
    linarith
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num) hd hC).trans
    (le_of_eq ?_)
  ring

/-- Each derivative of the function decays as `e^(-t)`. -/
theorem exists_norm_iteratedDeriv_lambertKernel_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv j lambertKernel t‖ ≤ C * Real.exp (-t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_iteratedDeriv_lambertKernel j).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = j ! * 5 * Real.exp (1 / 2) / (1 / 2) ^ j := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hB0 : 0 ≤ M * Real.exp 1 := by positivity
  refine ⟨M * Real.exp 1 + A, add_nonneg hB0 hA0, fun t ht => ?_⟩
  rcases le_total t 1 with h | h
  · calc ‖iteratedDeriv j lambertKernel t‖ ≤ M := hM t ⟨ht, h⟩
      _ = M * Real.exp 1 * Real.exp (-1) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ M * Real.exp 1 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB0
      _ ≤ (M * Real.exp 1 + A) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have h1 := norm_iteratedDeriv_lambertKernel_le j h
    rw [← hA] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-! ## The values at zero -/

theorem norm_lambertKernel_ofReal_sub_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ‖lambertKernel t - 1 / 2 + 5 * t / 12‖ ≤ t ^ 2 := by
  have h := abs_lambert_sub_le h0 h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
  rw [lambertKernel_ofReal h0.ne']
  convert h using 2
  simp

theorem continuous_lambertKernel_ofReal : Continuous fun t : ℝ => lambertKernel t := by
  simpa only [iteratedDeriv_zero] using continuous_iteratedDeriv_lambertKernel 0

theorem lambertKernel_zero : lambertKernel 0 = 1 / 2 := by
  have h1 : Tendsto (fun t : ℝ => lambertKernel t - 1 / 2 + 5 * t / 12) (𝓝[>] 0)
      (𝓝 (lambertKernel ((0 : ℝ) : ℂ) - 1 / 2 + 5 * ((0 : ℝ) : ℂ) / 12)) := by
    have h2 : Continuous fun t : ℝ => lambertKernel t - 1 / 2 + 5 * (t : ℂ) / 12 :=
      (continuous_lambertKernel_ofReal.sub continuous_const).add
        ((continuous_const.mul Complex.continuous_ofReal).div_const _)
    exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h4 := (continuous_pow (M := ℝ) 2).tendsto 0
    rw [zero_pow two_ne_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun t : ℝ => lambertKernel t - 1 / 2 + 5 * t / 12) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact norm_lambertKernel_ofReal_sub_le ht.1 ht.2
  have h6 := tendsto_nhds_unique h1 h5
  rw [Complex.ofReal_zero, mul_zero, zero_div, add_zero] at h6
  exact sub_eq_zero.1 h6

theorem deriv_lambertKernel_zero : deriv lambertKernel 0 = -(5 / 12) := by
  have h0 : HasDerivAt (fun t : ℝ => lambertKernel t) (deriv lambertKernel 0) 0 := by
    have h1 := hasDerivAt_iteratedDeriv_lambertKernel 0 (ofReal_mem_lambertStrip 0)
    rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h1
    have h2 := h1.comp_ofReal
    rwa [Complex.ofReal_zero] at h2
  have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h4 : HasDerivAt (fun t : ℝ => lambertKernel t - 1 / 2 + 5 * (t : ℂ) / 12)
      (deriv lambertKernel 0 + 5 * 1 / 12) 0 :=
    (h0.sub_const _).fun_add ((h3.const_mul 5).div_const 12)
  have h5 := h4.tendsto_slope_zero_right
  have h6 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h7 : Tendsto (fun t : ℝ => t⁻¹ • ((lambertKernel ((0 + t : ℝ) : ℂ) - 1 / 2 +
      5 * ((0 + t : ℝ) : ℂ) / 12) - (lambertKernel ((0 : ℝ) : ℂ) - 1 / 2 +
      5 * ((0 : ℝ) : ℂ) / 12))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h8 : lambertKernel ((0 : ℝ) : ℂ) - 1 / 2 + 5 * ((0 : ℝ) : ℂ) / 12 = 0 := by
      rw [Complex.ofReal_zero, lambertKernel_zero]
      ring
    rw [h8, zero_add, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le,
      inv_mul_le_iff₀ ht.1, ← pow_two]
    exact norm_lambertKernel_ofReal_sub_le ht.1 ht.2
  have h9 := tendsto_nhds_unique h5 h7
  linear_combination h9

/-! ## The integral -/

theorem integrableOn_lambertKernel_mul {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => lambertKernel ((x * t : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_lambertKernel_le 0
  have h1 : IntegrableOn (fun t : ℝ => C * Real.exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hx) 0).const_mul C
  have hc : Continuous fun t : ℝ => lambertKernel ((x * t : ℝ) : ℂ) :=
    continuous_lambertKernel_ofReal.comp (continuous_const.mul continuous_id)
  refine Integrable.mono' h1 hc.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have h2 := hC (x * t) (mul_pos hx ht).le
  rw [iteratedDeriv_zero] at h2
  rwa [neg_mul]

/-- The integral of `1/(e^t - 1) - e^(-t)/t` over `(0, ∞)` is Euler's constant. -/
theorem integral_lambert_real :
    ∫ t in Ioi (0 : ℝ), (1 / (Real.exp t - 1) - Real.exp (-t) / t) =
      Real.eulerMascheroniConstant := by
  have hg : IntegrableOn (fun t : ℝ => 1 / (Real.exp t - 1) - Real.exp (-t) / t) (Ioi 0) := by
    have h1 := (integrableOn_lambertKernel_mul one_pos).re
    refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
    have ht0 : t ≠ 0 := ne_of_gt ht
    change (lambertKernel ((1 * t : ℝ) : ℂ)).re = _
    rw [one_mul, lambertKernel_ofReal ht0, Complex.ofReal_re]
  have hl : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero fun h => ?_
    have h1 := Real.eulerMascheroniConstant_eq_neg_integral_log
    rw [h, neg_zero] at h1
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)) - Real.exp (-t) * Real.log t)
        (1 / (Real.exp t - 1) - Real.exp (-t) / t + Real.log t * Real.exp (-t)) t := by
    have ht0 : 0 < t := ht
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg' t).exp
    have h2 : 0 < 1 - Real.exp (-t) := by
      have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht0)
      linarith
    have h3 := ((h1.const_sub 1).log h2.ne').fun_sub (h1.fun_mul (Real.hasDerivAt_log ht0.ne'))
    refine h3.congr_deriv ?_
    have h4 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have h6 : - -Real.exp (-t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
      rw [neg_neg, div_eq_div_iff h2.ne' h5.ne']
      linear_combination h4
    rw [h6]
    ring
  have hzero : Real.log (1 - Real.exp (-0)) - Real.exp (-0) * Real.log 0 = 0 := by simp
  have hcont : ContinuousWithinAt
      (fun t : ℝ => Real.log (1 - Real.exp (-t)) - Real.exp (-t) * Real.log t) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hzero]
    have hu : Tendsto (fun t : ℝ => t ^ 4 + t + |t * Real.log t|) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => t ^ 4 + t + |t * Real.log t| :=
        ((continuous_pow 4).add continuous_id').add Real.continuous_mul_log.abs
      have h2 := h1.tendsto 0
      have h3 : (0 : ℝ) ^ 4 + 0 + |0 * Real.log 0| = 0 := by simp
      rw [h3] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h1 := abs_le.1 (abs_log_one_sub_exp_neg_sub_le ht.1 ht.2)
    have h2 : |(1 - Real.exp (-t)) * Real.log t| ≤ |t * Real.log t| := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h3 := Real.add_one_le_exp (-t)
      have h4 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht.1)
      rw [abs_of_pos (by linarith), abs_of_pos ht.1]
      linarith
    have h5 := abs_le.1 h2
    have h6 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have h7 := ht.1
    have h8 : Real.exp (-t) * Real.log t =
        Real.log t - (1 - Real.exp (-t)) * Real.log t := by ring
    have h9 : 0 ≤ t ^ 2 := sq_nonneg t
    rw [Real.norm_eq_abs, abs_le, h8]
    constructor <;> linarith [h1.1, h1.2, h5.1, h5.2]
  have htop : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-t)) - Real.exp (-t) * Real.log t)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
    have h2 : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-t))) atTop (𝓝 0) := by
      have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rwa [Real.log_one] at h3
    have h4 : Tendsto (fun t : ℝ => Real.exp (-t) * Real.log t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      filter_upwards [eventually_ge_atTop 1] with t ht
      have h5 : 0 ≤ Real.log t := Real.log_nonneg ht
      have h6 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h5), pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    simpa using h2.sub h4
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (hg.add hl) htop
  rw [hzero, sub_zero, integral_add hg hl] at h
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log]
  linarith

theorem integral_lambertKernel :
    ∫ t in Ioi (0 : ℝ), lambertKernel t = (Real.eulerMascheroniConstant : ℂ) := by
  rw [← integral_lambert_real, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => lambertKernel_ofReal (ne_of_gt ht)

/-! ## The formula of Euler and Maclaurin -/

/-- The derivatives of `t ↦ g(x t)`. -/
noncomputable def lambertChain (x : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ j * iteratedDeriv j lambertKernel ((x * t : ℝ) : ℂ)

theorem lambertChain_zero (x t : ℝ) : lambertChain x 0 t = lambertKernel ((x * t : ℝ) : ℂ) := by
  rw [lambertChain, pow_zero, one_mul, iteratedDeriv_zero]

theorem lambertChain_one_zero (x : ℝ) : lambertChain x 1 0 = x * deriv lambertKernel 0 := by
  rw [lambertChain, pow_one, iteratedDeriv_one, mul_zero, Complex.ofReal_zero]

theorem hasDerivAt_lambertChain (x : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (lambertChain x j) (lambertChain x (j + 1) t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((x * t : ℝ) : ℂ)) (x : ℂ) t := by
    simpa using ((hasDerivAt_id' t).const_mul x).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => iteratedDeriv j lambertKernel ((x * t : ℝ) : ℂ))
      (iteratedDeriv (j + 1) lambertKernel ((x * t : ℝ) : ℂ) * x) t :=
    HasDerivAt.comp (h₂ := iteratedDeriv j lambertKernel) (h := fun t : ℝ => ((x * t : ℝ) : ℂ)) t
      (hasDerivAt_iteratedDeriv_lambertKernel j (ofReal_mem_lambertStrip _)) h1
  have h3 : HasDerivAt (lambertChain x j)
      ((x : ℂ) ^ j * (iteratedDeriv (j + 1) lambertKernel ((x * t : ℝ) : ℂ) * x)) t :=
    h2.const_mul _
  refine h3.congr_deriv ?_
  rw [lambertChain]
  ring

theorem continuous_lambertChain (x : ℝ) (j : ℕ) : Continuous (lambertChain x j) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lambertChain x j t).continuousAt

theorem tendsto_lambertChain {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Tendsto (fun N : ℕ => lambertChain x j N) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_lambertKernel_le j
  have h1 : Tendsto (fun N : ℕ => x * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hx
  have h2 : Tendsto (fun N : ℕ => x ^ j * (C * Real.exp (-(x * N)))) atTop (𝓝 0) := by
    have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C).const_mul (x ^ j)
    rwa [mul_zero, mul_zero] at h3
  refine squeeze_zero_norm (fun N => ?_) h2
  rw [lambertChain, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
  exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)

/-- The bound of the last derivative. -/
theorem integral_norm_lambertChain_le {x C : ℝ} (hx : 0 < x) (hC0 : 0 ≤ C)
    (hC : ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv 4 lambertKernel t‖ ≤ C * Real.exp (-t)) {b : ℝ}
    (hb : 0 ≤ b) : ∫ t in (0 : ℝ)..b, ‖lambertChain x 4 t‖ ≤ C * x ^ 3 := by
  have hc : Continuous fun t : ℝ => x ^ 4 * (C * Real.exp (-(x * t))) := by fun_prop
  have h1 : ∫ t in (0 : ℝ)..b, ‖lambertChain x 4 t‖ ≤
      ∫ t in (0 : ℝ)..b, x ^ 4 * (C * Real.exp (-(x * t))) := by
    refine intervalIntegral.integral_mono_on hb
      ((continuous_lambertChain x 4).norm.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun t ht => ?_
    rw [lambertChain, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
    exact mul_le_mul_of_nonneg_left (hC _ (mul_nonneg hx.le ht.1)) (by positivity)
  have h2 : ∫ t in (0 : ℝ)..b, x ^ 4 * (C * Real.exp (-(x * t))) =
      -(C * x ^ 3 * Real.exp (-(x * b))) - -(C * x ^ 3 * Real.exp (-(x * 0))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(C * x ^ 3 * Real.exp (-(x * t)))) (fun t _ => ?_)
      (hc.intervalIntegrable _ _)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-(x * t))) (Real.exp (-(x * t)) * -(x * 1)) t :=
      ((hasDerivAt_id' t).const_mul x).fun_neg.exp
    refine (h3.const_mul (C * x ^ 3)).fun_neg.congr_deriv ?_
    ring
  rw [h2, mul_zero, neg_zero, Real.exp_zero] at h1
  have h4 : 0 ≤ C * x ^ 3 * Real.exp (-(x * b)) := by positivity
  linarith

theorem emChainError_lambertChain (x : ℝ) (N : ℕ) :
    emChainError (lambertChain x) 0 N 1 =
      ∑ i ∈ Finset.range (N + 1), lambertChain x 0 i - (∫ t in (0 : ℝ)..N, lambertChain x 0 t) -
        (1 / 2 : ℝ) • (lambertChain x 0 0 + lambertChain x 0 N) -
        (1 / 12 : ℝ) • (lambertChain x 1 N - lambertChain x 1 0) := by
  have h1 : emChainTerm (lambertChain x) 0 N 1 =
      (1 / 12 : ℝ) • (lambertChain x 1 N - lambertChain x 1 0) := by
    have h2 : emChainTerm (lambertChain x) 0 N 1 =
      ((bernoulli 2 : ℝ) / (2 ! : ℕ)) • (lambertChain x 1 N - lambertChain x 1 0) := rfl
    rw [h2, bernoulli_two]
    congr 1
    norm_num [Nat.factorial]
  have h3 := sum_Icc_int_eq_sum_range (fun k : ℤ => lambertChain x 0 (k : ℝ)) N
  simp only [Int.cast_natCast] at h3
  rw [emChainError, h3, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero, Int.cast_natCast, h1]

/-- The sum of `g(k x)` by the formula of Euler and Maclaurin. -/
theorem exists_norm_sum_lambertKernel_le :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x →
      Summable (fun k : ℕ => lambertKernel ((x * k : ℝ) : ℂ)) ∧
      ‖∑' k : ℕ, lambertKernel ((x * k : ℝ) : ℂ) -
        ((x : ℂ)⁻¹ * Real.eulerMascheroniConstant + 1 / 4 + 5 * x / 144)‖ ≤ K * x ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedDeriv_lambertKernel_le 4
  obtain ⟨C', -, hC'⟩ := exists_norm_iteratedDeriv_lambertKernel_le 0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * |(bernoulli (2 * 1 + 2) : ℝ)| / (2 * 1 + 2)! := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  refine ⟨B * C, fun x hx => ?_⟩
  have hsum : Summable (fun k : ℕ => lambertChain x 0 k) := by
    have h1 : Summable fun k : ℕ => C' * Real.exp (-x) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))).mul_left C'
    refine Summable.of_norm_bounded h1 fun k => ?_
    have h2 := hC' (x * k) (by positivity)
    rw [iteratedDeriv_zero] at h2
    rw [lambertChain_zero, ← Real.exp_nat_mul]
    refine h2.trans (le_of_eq ?_)
    congr 2
    ring
  have hint : IntegrableOn (lambertChain x 0) (Ioi 0) := by
    have h1 : lambertChain x 0 = fun t : ℝ => lambertKernel ((x * t : ℝ) : ℂ) :=
      funext (lambertChain_zero x)
    rw [h1]
    exact integrableOn_lambertKernel_mul hx
  have hI : ∫ t in Ioi (0 : ℝ), lambertChain x 0 t =
      (x : ℂ)⁻¹ * Real.eulerMascheroniConstant := by
    have h1 := integral_comp_mul_left_Ioi (fun t : ℝ => lambertKernel t) 0 hx
    rw [mul_zero, integral_lambertKernel, Complex.real_smul, Complex.ofReal_inv] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun t => lambertChain_zero x t)
  have hlim : Tendsto (fun N : ℕ => emChainError (lambertChain x) 0 N 1) atTop
      (𝓝 (∑' k : ℕ, lambertChain x 0 k - (∫ t in Ioi (0 : ℝ), lambertChain x 0 t) -
        (1 / 2 : ℝ) • (lambertChain x 0 0 + 0) - (1 / 12 : ℝ) • (0 - lambertChain x 1 0))) := by
    refine Tendsto.congr (fun N => (emChainError_lambertChain x N).symm) ?_
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h3 := ((tendsto_lambertChain hx 0).const_add (lambertChain x 0 0)).const_smul (1 / 2 : ℝ)
    have h4 := ((tendsto_lambertChain hx 1).sub_const (lambertChain x 1 0)).const_smul (1 / 12 : ℝ)
    exact ((h1.sub h2).sub h3).sub h4
  have hbound (N : ℕ) : ‖emChainError (lambertChain x) 0 N 1‖ ≤ B * C * x ^ 3 := by
    have h1 := norm_emChainError_le (lambertChain x) (a := 0) (b := N) (Int.natCast_nonneg N) 1
      (fun j _ => (continuous_lambertChain x j).continuousOn)
      (fun j _ t _ => hasDerivAt_lambertChain x j t)
    rw [← hB, Int.cast_zero, Int.cast_natCast] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_norm_lambertChain_le hx hC0 hC (Nat.cast_nonneg N)) hB0)
  have hfin := le_of_tendsto hlim.norm (Eventually.of_forall hbound)
  have hfun : (fun k : ℕ => lambertChain x 0 k) = fun k : ℕ => lambertKernel ((x * k : ℝ) : ℂ) :=
    funext fun k => lambertChain_zero x k
  rw [hfun] at hsum hfin
  refine ⟨hsum, ?_⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) hfin
  rw [hI, lambertChain_one_zero, lambertChain_zero, mul_zero, Complex.ofReal_zero,
    lambertKernel_zero, deriv_lambertKernel_zero, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-! ## The theorem -/

/-- The sum over divisors as a sum of geometric series. -/
theorem tsum_card_divisors_eq {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) =
      ∑' n : ℕ, 1 / (Real.exp (x * (n + 1 : ℕ)) - 1) := by
  have hr : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-x) ^ (n + 1) /
      (1 - Real.exp (-x) ^ (n + 1)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 0 (n + 1) : ℝ) * Real.exp (-x) ^ (n + 1) :=
    (tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ => (n : ℝ) ^ 0 * Real.exp (-x) ^ n / (1 - Real.exp (-x) ^ n))).symm.trans
      ((tsum_pow_div_one_sub_eq_tsum_sigma hr 0).trans (tsum_pnat_eq_tsum_succ
        (f := fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ) * Real.exp (-x) ^ n)))
  have e1 (n : ℕ) : Real.exp (-x) ^ n = Real.exp (-((n : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine Eq.trans (tsum_congr fun n => ?_) (h.symm.trans (tsum_congr fun n => ?_))
  · rw [ArithmeticFunction.sigma_zero_apply, e1]
  · have h0 : 0 < x * ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.exp (-x) ^ (n + 1) = (Real.exp (x * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
      rw [e1, ← Real.exp_neg, mul_comm]
    have h2 : 1 < Real.exp (x * ((n + 1 : ℕ) : ℝ)) := Real.one_lt_exp_iff.2 h0
    rw [h1, pow_zero, one_mul]
    generalize Real.exp (x * ((n + 1 : ℕ) : ℝ)) = E at h2
    have h3 : 0 < E := one_pos.trans h2
    have h4 : 1 - E⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      exact (inv_lt_one_of_one_lt₀ h2).ne'
    rw [div_eq_div_iff h4 (sub_pos.2 h2).ne']
    linear_combination mul_inv_cancel₀ h3.ne'

private theorem summable_card_divisors {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ((n + 1).divisors.card : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) := by
  have hr : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-x) ^ n) 1).2
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  rw [pow_one, ← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) * -x = -(((n + 1 : ℕ) : ℝ) * x) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact_mod_cast Nat.card_divisors_le_self (n + 1)

/-- The sum over divisors by the function `lambertKernel` and a logarithm. -/
private theorem tsum_card_divisors_cast {x : ℝ} (hx0 : 0 < x)
    (hs : Summable fun k : ℕ => lambertKernel ((x * k : ℝ) : ℂ)) :
    ((∑' n : ℕ, ((n + 1).divisors.card : ℝ) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ) =
        ∑' k : ℕ, lambertKernel ((x * k : ℝ) : ℂ) - 1 / 2 +
          ((x⁻¹ * -Real.log (1 - Real.exp (-x)) : ℝ) : ℂ) := by
  have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx0)
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-x))
    (by rwa [abs_of_pos (Real.exp_pos _)])
  have hlog' := Complex.hasSum_ofReal.2 (hlog.mul_left x⁻¹)
  have hs1 := (summable_nat_add_iff (f := fun k : ℕ => lambertKernel ((x * k : ℝ) : ℂ)) 1).2 hs
  have hterm (n : ℕ) : ((1 / (Real.exp (x * (n + 1 : ℕ)) - 1) : ℝ) : ℂ) =
      lambertKernel ((x * (n + 1 : ℕ) : ℝ) : ℂ) +
        ((x⁻¹ * (Real.exp (-x) ^ (n + 1) / (n + 1)) : ℝ) : ℂ) := by
    have h0 : 0 < x * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [lambertKernel_ofReal h0.ne', ← Complex.ofReal_add]
    congr 1
    have h1 : Real.exp (-x) ^ (n + 1) = Real.exp (-(x * ((n + 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h2 : x⁻¹ * (Real.exp (-x) ^ (n + 1) / (n + 1)) =
        Real.exp (-(x * ((n + 1 : ℕ) : ℝ))) / (x * ((n + 1 : ℕ) : ℝ)) := by
      rw [h1, Nat.cast_add, Nat.cast_one, inv_mul_eq_div, div_div, mul_comm x]
    rw [h2, sub_add_cancel]
  have h1 := hs.tsum_eq_zero_add
  rw [Nat.cast_zero, mul_zero, Complex.ofReal_zero, lambertKernel_zero] at h1
  rw [tsum_card_divisors_eq hx0, Complex.ofReal_tsum, tsum_congr hterm,
    hs1.tsum_add hlog'.summable, hlog'.tsum_eq, h1]
  ring

/-- As `x → 0+`, `∑_{n ≥ 1} d(n) e^(-n x) = (γ - log x)/x + 1/4 - x/144 + O(x³)`, where `d(n)` is
the number of divisors of `n`. The series converges for each `x > 0`. The index in Lean is `n + 1`
with `n ≥ 0`. -/
@[book "prop:melh-divisors"]
theorem melh_divisors :
    (∀ x : ℝ, 0 < x →
      Summable fun n : ℕ => ((n + 1).divisors.card : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x))) ∧
    (fun x : ℝ => ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) -
      ((Real.eulerMascheroniConstant - Real.log x) / x + 1 / 4 - x / 144))
      =O[𝓝[>] 0] fun x : ℝ => x ^ 3 := by
  constructor
  · exact fun x hx => summable_card_divisors hx
  · obtain ⟨K, hK⟩ := exists_norm_sum_lambertKernel_le
    refine IsBigO.of_bound (K + 1) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    obtain ⟨hs, hb⟩ := hK x hx.1
    have hx0 : 0 < x := hx.1
    have hS := tsum_card_divisors_cast hx0 hs
    obtain ⟨e, he⟩ : ∃ e : ℂ, e = ∑' k : ℕ, lambertKernel ((x * k : ℝ) : ℂ) -
        ((x : ℂ)⁻¹ * Real.eulerMascheroniConstant + 1 / 4 + 5 * x / 144) := ⟨_, rfl⟩
    rw [← he] at hb
    have hl := abs_log_one_sub_exp_neg_sub_le hx0 hx.2
    obtain ⟨l, hle⟩ : ∃ l : ℝ, l = Real.log (1 - Real.exp (-x)) - Real.log x + x / 2 -
        x ^ 2 / 24 := ⟨_, rfl⟩
    rw [← hle] at hl
    have hreal : x⁻¹ * -Real.log (1 - Real.exp (-x)) =
        -(Real.log x) / x + 1 / 2 - x / 24 - x⁻¹ * l := by
      rw [hle]
      field_simp
      ring
    have hkey : ((∑' n : ℕ, ((n + 1).divisors.card : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) -
        ((Real.eulerMascheroniConstant - Real.log x) / x + 1 / 4 - x / 144) : ℝ) : ℂ) =
        e - ((x⁻¹ * l : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, hS, hreal, he]
      push_cast
      ring
    rw [← Complex.norm_real, hkey, Real.norm_of_nonneg (by positivity : 0 ≤ x ^ 3), add_mul,
      one_mul]
    refine (norm_sub_le _ _).trans (add_le_add hb ?_)
    rw [Complex.norm_real, norm_mul, norm_inv, Real.norm_of_nonneg hx0.le, Real.norm_eq_abs,
      inv_mul_le_iff₀ hx0]
    calc |l| ≤ x ^ 4 := hl
      _ = x * x ^ 3 := by ring

end Math3.N23
