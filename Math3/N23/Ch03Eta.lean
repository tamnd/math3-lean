/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Math3.N23.Ch04Tauberian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# N23 Chapter 3: Abel sums and the zeta function

The Abel sum of the series `∑ (-1) ^ (n - 1) n ^ (-s)` for each complex `s`. The proof writes the
power series as a Mellin transform, which converges for `Re s > -m` for each natural number `m`,
and goes to the limit in the integral.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real

/-! ### The power series with polynomial coefficients -/

/-- The sums `∑ (n + 1) ^ m C(n + k, k) (-w) ^ n` for `0 ≤ w < 1` are the values of a function
that is continuous on `[0, 1]`. -/
theorem exists_continuousOn_hasSum_choose (m : ℕ) : ∀ k : ℕ, ∃ g : ℝ → ℝ,
    ContinuousOn g (Icc 0 1) ∧ ∀ w : ℝ, 0 ≤ w → w < 1 →
      HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ m * (((n + k).choose k : ℝ) * (-w) ^ n)) (g w) := by
  induction m with
  | zero =>
    intro k
    refine ⟨fun w => 1 / (1 - -w) ^ (k + 1), ?_, fun w h0 h1 => ?_⟩
    · intro w hw
      have h : (1 - -w) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith [hw.1] : (0 : ℝ) < 1 - -w).ne'
      have hc : ContinuousAt (fun w : ℝ => (1 - -w) ^ (k + 1)) w := by fun_prop
      exact (continuousAt_const.div hc h).continuousWithinAt
    · have h : ‖-w‖ < 1 := by rwa [norm_neg, Real.norm_of_nonneg h0]
      exact (hasSum_choose_mul_geometric_of_norm_lt_one k h).congr_fun
        fun n => by rw [pow_zero, one_mul]
  | succ m ih =>
    intro k
    obtain ⟨g1, hc1, h1⟩ := ih (k + 1)
    obtain ⟨g0, hc0, h0⟩ := ih k
    refine ⟨fun w => ((k : ℝ) + 1) * g1 w - k * g0 w,
      (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc0), fun w hw0 hw1 => ?_⟩
    refine (((h1 w hw0 hw1).mul_left ((k : ℝ) + 1)).sub
      ((h0 w hw0 hw1).mul_left (k : ℝ))).congr_fun fun n => ?_
    have h' : ((n : ℝ) + k + 1) * ((n + k).choose k : ℝ) =
        ((n + (k + 1)).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + k) k
    rw [pow_succ]
    linear_combination ((n : ℝ) + 1) ^ m * (-w) ^ n * h'

/-- The sums `∑ (-1) ^ n (n + 1) ^ m w ^ (n + 1)` for `0 ≤ w < 1` are the values of a function
that is continuous on `[0, 1]` and is at most a constant times `w`. -/
theorem exists_alternating_power_sum (m : ℕ) : ∃ (G : ℝ → ℝ) (C : ℝ),
    ContinuousOn G (Icc 0 1) ∧ (∀ w ∈ Icc (0 : ℝ) 1, |G w| ≤ C * w) ∧
    ∀ w : ℝ, 0 ≤ w → w < 1 →
      HasSum (fun n : ℕ => (-1) ^ n * ((n : ℝ) + 1) ^ m * w ^ (n + 1)) (G w) := by
  obtain ⟨g, hg, h⟩ := exists_continuousOn_hasSum_choose m 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨fun w => w * g w, C, continuousOn_id.mul hg, fun w hw => ?_, fun w h0 h1 => ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left (hC w hw) hw.1
    rw [Real.norm_eq_abs] at h2
    change |w * g w| ≤ C * w
    rw [abs_mul, abs_of_nonneg hw.1]
    linarith
  · refine ((h w h0 h1).mul_left w).congr_fun fun n => ?_
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, neg_pow]
    ring

/-! ### The Mellin transform -/

/-- The point `x e ^ (-t)` is in `[0, 1]` and is at most `e ^ (-t)`. -/
theorem mul_exp_neg_mem {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    x * Real.exp (-t) ∈ Icc (0 : ℝ) 1 ∧ x * Real.exp (-t) ≤ Real.exp (-t) ∧
      Real.exp (-t) < 1 := by
  have he0 := Real.exp_pos (-t)
  have he1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := mul_le_of_le_one_left he0.le hx.2
  exact ⟨⟨mul_nonneg hx.1 he0.le, h.trans he1.le⟩, h, he1⟩

/-- The power series as a Mellin transform. -/
theorem hasSum_eta_mellin {m : ℕ} {G : ℝ → ℝ}
    (hG : ∀ w : ℝ, 0 ≤ w → w < 1 →
      HasSum (fun n : ℕ => (-1) ^ n * ((n : ℝ) + 1) ^ m * w ^ (n + 1)) (G w))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {s : ℂ} (hs : 0 < (s + m).re)
    (hsum : Summable fun n : ℕ => x ^ (n + 1) * ((n : ℝ) + 1) ^ (-s.re)) :
    HasSum (fun n : ℕ => (-1) ^ n * ((n : ℂ) + 1) ^ (-s) * (x : ℂ) ^ (n + 1))
      (mellin (fun t : ℝ => ((G (x * Real.exp (-t)) : ℝ) : ℂ)) (s + m) /
        Complex.Gamma (s + m)) := by
  have hΓ : Complex.Gamma (s + m) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ =>
      (((-1) ^ n * ((n : ℝ) + 1) ^ m * x ^ (n + 1) : ℝ) : ℂ) *
        ((Real.exp (-((n : ℝ) + 1) * t) : ℝ) : ℂ))
      ((G (x * Real.exp (-t)) : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mul_exp_neg_mem hx ht
    refine (Complex.hasSum_ofReal.2 (hG _ h1.1 (h2.trans_lt h3))).congr_fun fun n => ?_
    have h4 : -((n : ℝ) + 1) * t = ((n + 1 : ℕ) : ℝ) * (-t) := by push_cast; ring
    rw [← Complex.ofReal_mul, h4, Real.exp_nat_mul, mul_pow]
    congr 1
    ring
  have hS : Summable fun n : ℕ =>
      ‖(((-1) ^ n * ((n : ℝ) + 1) ^ m * x ^ (n + 1) : ℝ) : ℂ)‖ /
        ((n : ℝ) + 1) ^ (s + m).re := by
    refine (summable_congr fun n => ?_).2 hsum
    have hp : (0 : ℝ) < n + 1 := by positivity
    have hq : ((n : ℝ) + 1) ^ s.re ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hp.le m) (pow_nonneg hx.1 _)),
      Complex.add_re, Complex.natCast_re, Real.rpow_add hp, Real.rpow_natCast,
      Real.rpow_neg hp.le]
    field_simp
  have key := hasSum_mellin (p := fun n : ℕ => (n : ℝ) + 1)
    (fun n => Or.inr (by positivity)) hs hF hS
  refine (key.div_const (Complex.Gamma (s + m))).congr_fun fun n => ?_
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by simp
  have h2 : ((n : ℂ) + 1) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn]
  change _ = Complex.Gamma (s + m) *
    (((-1) ^ n * ((n : ℝ) + 1) ^ m * x ^ (n + 1) : ℝ) : ℂ) /
      (((n : ℝ) + 1 : ℝ) : ℂ) ^ (s + m) / Complex.Gamma (s + m)
  rw [h1, Complex.cpow_add _ _ hn, Complex.cpow_natCast, Complex.cpow_neg]
  push_cast
  field_simp

/-- The constant in the bound is not negative. -/
theorem const_nonneg_of_bound {G : ℝ → ℝ} {C : ℝ}
    (hb : ∀ w ∈ Icc (0 : ℝ) 1, |G w| ≤ C * w) : 0 ≤ C := by
  have h := (abs_nonneg _).trans (hb 1 ⟨zero_le_one, le_rfl⟩)
  rwa [mul_one] at h

/-- The bound for the function in the Mellin transform. -/
theorem abs_comp_mul_exp_le {G : ℝ → ℝ} {C : ℝ}
    (hb : ∀ w ∈ Icc (0 : ℝ) 1, |G w| ≤ C * w) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    |G (x * Real.exp (-t))| ≤ C * Real.exp (-t) :=
  (hb _ (mul_exp_neg_mem hx ht).1).trans
    (mul_le_mul_of_nonneg_left (mul_exp_neg_mem hx ht).2.1 (const_nonneg_of_bound hb))

/-- The function in the Mellin transform is continuous on `(0, ∞)`. -/
theorem continuousOn_comp_mul_exp {G : ℝ → ℝ} (hc : ContinuousOn G (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ => ((G (x * Real.exp (-t)) : ℝ) : ℂ)) (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ => x * Real.exp (-t)) (Ioi 0) := by fun_prop
  have h2 : ContinuousOn (fun t : ℝ => G (x * Real.exp (-t))) (Ioi 0) :=
    ContinuousOn.comp (t := Icc 0 1) (g := G) (f := fun t : ℝ => x * Real.exp (-t)) hc h1
      fun t ht => (mul_exp_neg_mem hx ht).1
  exact Complex.continuous_ofReal.comp_continuousOn h2

/-- The limit of the Mellin transforms for `x → 1` from the left. -/
theorem tendsto_eta_mellin {G : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn G (Icc 0 1))
    (hb : ∀ w ∈ Icc (0 : ℝ) 1, |G w| ≤ C * w) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ => mellin (fun t : ℝ => ((G (x * Real.exp (-t)) : ℝ) : ℂ)) z) (𝓝[<] 1)
      (𝓝 (mellin (fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) z)) := by
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx using Ioo_subset_Icc_self hx
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Ioi 0) := fun t ht =>
    (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 ht)).continuousWithinAt
  simp only [mellin]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C * (Real.exp (-t) * t ^ (z.re - 1))) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with x hx
    exact (hpow.smul (continuousOn_comp_mul_exp hc hx)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hev] with x hx
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    calc t ^ (z.re - 1) * |G (x * Real.exp (-t))|
        ≤ t ^ (z.re - 1) * (C * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (abs_comp_mul_exp_le hb hx ht)
            (Real.rpow_nonneg (le_of_lt ht) _)
      _ = C * (Real.exp (-t) * t ^ (z.re - 1)) := by ring
  · exact Integrable.const_mul (Real.GammaIntegral_convergent hz) C
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h1 : (1 : ℝ) * Real.exp (-t) < 1 := by
      rw [one_mul]
      exact (mul_exp_neg_mem ⟨zero_le_one, le_rfl⟩ ht).2.2
    have h0 : 0 < (1 : ℝ) * Real.exp (-t) := by positivity
    have h2 : Tendsto (fun x : ℝ => x * Real.exp (-t)) (𝓝[<] 1) (𝓝 (1 * Real.exp (-t))) :=
      ((continuous_id.mul continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun x : ℝ => G (x * Real.exp (-t))) (𝓝[<] 1)
        (𝓝 (G (1 * Real.exp (-t)))) :=
      Tendsto.comp (hc.continuousAt (Icc_mem_nhds h0 h1)) h2
    exact ((Complex.continuous_ofReal.tendsto _).comp h3).const_smul _

/-- The limit is an analytic function of the exponent. -/
theorem differentiableAt_eta_mellin {G : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn G (Icc 0 1))
    (hb : ∀ w ∈ Icc (0 : ℝ) 1, |G w| ≤ C * w) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (mellin fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) z := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb' : ∀ t : ℝ, 0 < t →
      ‖((G (1 * Real.exp (-t)) : ℝ) : ℂ)‖ ≤ C * Real.exp (-t) := fun t ht => by
    rw [Complex.norm_real]
    exact abs_comp_mul_exp_le hb h1 ht
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
    ((continuousOn_comp_mul_exp hc h1).locallyIntegrableOn measurableSet_Ioi) ?_ ?_ hz
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
    exact hb' t ht
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact (hb' t ht).trans (mul_le_of_le_one_right (const_nonneg_of_bound hb)
      (mul_exp_neg_mem h1 ht).2.2.le)

/-! ### The alternating zeta function -/

/-- The point `1 / 2` of the circle `ℝ / ℤ` is not zero. -/
theorem half_ne_zero_unitAddCircle : (((1 / 2 : ℝ) : UnitAddCircle)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  have h : (2 * (n : ℝ)) = 1 := by linarith
  have h' : 2 * n = 1 := by exact_mod_cast h
  lia

/-- The alternating zeta function `∑ (-1) ^ (n - 1) n ^ (-s)`, as an entire function. -/
noncomputable def altZeta (s : ℂ) : ℂ := -HurwitzZeta.expZeta ((1 / 2 : ℝ) : UnitAddCircle) s

theorem differentiable_altZeta : Differentiable ℂ altZeta :=
  (HurwitzZeta.differentiable_expZeta_of_ne_zero half_ne_zero_unitAddCircle).neg

theorem cexp_two_pi_half (n : ℕ) :
    Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) = (-1) ^ n := by
  rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) = (n : ℂ) * (π * Complex.I) by
    push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- The alternating series for `Re s > 1`. -/
theorem hasSum_altZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (-1) ^ n * ((n : ℂ) + 1) ^ (-s) * ((1 : ℝ) : ℂ) ^ (n + 1))
      (altZeta s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have h := HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / 2) hs
  have h0 := ((hasSum_nat_add_iff' 1).2 h).neg
  have hz : ∑ i ∈ Finset.range 1,
      Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (i : ℂ)) / (i : ℂ) ^ s = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hs0, div_zero]
  rw [hz, sub_zero] at h0
  refine h0.congr_fun fun n => ?_
  rw [cexp_two_pi_half (n + 1), Complex.cpow_neg, Complex.ofReal_one, one_pow, pow_succ,
    Nat.cast_add_one]
  ring

/-- The alternating zeta function and the zeta function for `Re s > 1`. -/
theorem altZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    altZeta s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have hz : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (Complex.summable_one_div_nat_cpow.2 hs).hasSum
  have h1 := hz.add (HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / 2) hs)
  have h2 : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s +
      Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) / (n : ℂ) ^ s)
      (2 * 2 ^ (-s) * riemannZeta s + 0) := by
    refine HasSum.even_add_odd ?_ ?_
    · refine (hz.mul_left (2 * 2 ^ (-s))).congr_fun fun k => ?_
      rw [cexp_two_pi_half (2 * k), pow_mul, neg_one_sq, one_pow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, Complex.cpow_neg, Nat.cast_ofNat]
      ring
    · refine hasSum_zero.congr_fun fun k => ?_
      rw [cexp_two_pi_half (2 * k + 1), pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
  have h3 := h1.unique h2
  have h4 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [h4, altZeta]
  linear_combination -h3

/-- The alternating zeta function and the zeta function for `s ≠ 1`. -/
theorem altZeta_eq {s : ℂ} (hs : s ≠ 1) :
    altZeta s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have hg : DifferentiableOn ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) {1}ᶜ := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) z :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    exact (((differentiableAt_const _).sub h1).mul
      (differentiableAt_riemannZeta hz)).differentiableWithinAt
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hev : altZeta =ᶠ[𝓝 2] fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
    have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re :
        IsOpen {z : ℂ | (1 : ℝ) < z.re}).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)
    exact h2.mono fun z hz => altZeta_eq_of_one_lt_re hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (differentiable_altZeta.differentiableOn.analyticOnNhd isOpen_compl_singleton)
    (hg.analyticOnNhd isOpen_compl_singleton) hU
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) hev hs

/-! ### The Abel sum -/

/-- The terms `(-1) ^ (n - 1) n ^ (-s)` for `n ≥ 1`, with the value `0` for `n = 0`. -/
noncomputable def altCoeff (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1) ^ (n + 1) * (n : ℂ) ^ (-s)

theorem hasSum_altCoeff {s g : ℂ} {x : ℝ}
    (h : HasSum (fun n : ℕ => (-1) ^ n * ((n : ℂ) + 1) ^ (-s) * (x : ℂ) ^ (n + 1)) g) :
    HasSum (fun n : ℕ => altCoeff s n * (x : ℂ) ^ n) g := by
  have h0 : altCoeff s 0 = 0 := ite_eq_left rfl
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, zero_mul, sub_zero]
  refine h.congr_fun fun n => ?_
  have h1 : (-1 : ℂ) ^ (n + 1 + 1) = (-1) ^ n := by
    rw [pow_succ, pow_succ]
    ring
  rw [altCoeff, ite_eq_right n.succ_ne_zero, h1, Nat.cast_add_one]

theorem summable_pow_mul_rpow {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (σ : ℝ) :
    Summable fun n : ℕ => x ^ (n + 1) * ((n : ℝ) + 1) ^ (-σ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-σ)
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one K
    (r := x) (by rwa [Real.norm_of_nonneg h0]))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  have h2 : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have h3 : ((n : ℝ) + 1) ^ (-σ) ≤ ((n : ℝ) + 1) ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h2 hK
  calc x ^ (n + 1) * ((n : ℝ) + 1) ^ (-σ) ≤ x ^ (n + 1) * ((n : ℝ) + 1) ^ K :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg h0 _)
    _ = ((n + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1) := by rw [Nat.cast_add_one, mul_comm]

/-- The Abel sum of the alternating series is the value of the alternating zeta function. -/
theorem hasAbelSum_altCoeff (s : ℂ) : HasAbelSum (altCoeff s) (altZeta s) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-s.re)
  obtain ⟨G, C, hc, hb, hG⟩ := exists_alternating_power_sum m
  have hre : ∀ z : ℂ, (z + m).re = z.re + m := fun z => by
    rw [Complex.add_re, Complex.natCast_re]
  have hs : 0 < (s + m).re := by rw [hre]; linarith
  have hsum : ∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n : ℕ => altCoeff s n * (x : ℂ) ^ n)
      (mellin (fun t : ℝ => ((G (x * Real.exp (-t)) : ℝ) : ℂ)) (s + m) /
        Complex.Gamma (s + m)) := fun x h0 h1 =>
    hasSum_altCoeff (hasSum_eta_mellin hG ⟨h0, h1.le⟩ hs (summable_pow_mul_rpow h0 h1 s.re))
  have hid : altZeta s = mellin (fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) (s + m) /
      Complex.Gamma (s + m) := by
    have hne : ∀ {w : ℂ}, 0 < w.re → ∀ n : ℕ, w ≠ -n := by
      rintro w hw n rfl
      rw [Complex.neg_re, Complex.natCast_re] at hw
      linarith [n.cast_nonneg (α := ℝ)]
    have hU : IsOpen {z : ℂ | -(m : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (fun z : ℂ =>
        mellin (fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) (z + m) /
          Complex.Gamma (z + m)) {z : ℂ | -(m : ℝ) < z.re} := by
      intro z hz
      have hz' : 0 < (z + m).re := by
        have hz1 : -(m : ℝ) < z.re := hz
        rw [hre]
        linarith
      have hadd : DifferentiableAt ℂ (fun z : ℂ => z + m) z := by fun_prop
      have h1 : DifferentiableAt ℂ (fun z : ℂ =>
          mellin (fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) (z + m)) z := by
        have h := DifferentiableAt.comp z (differentiableAt_eta_mellin hc hb hz') hadd
        exact h
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + m)) z :=
        DifferentiableAt.comp z (Complex.differentiableAt_Gamma _ (hne hz')) hadd
      exact (h1.div h2 (Complex.Gamma_ne_zero_of_re_pos hz')).differentiableWithinAt
    have hev : altZeta =ᶠ[𝓝 2] fun z : ℂ =>
        mellin (fun t : ℝ => ((G (1 * Real.exp (-t)) : ℝ) : ℂ)) (z + m) /
          Complex.Gamma (z + m) := by
      have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re :
          IsOpen {z : ℂ | (1 : ℝ) < z.re}).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)
      filter_upwards [h2] with z hz1
      have hz' : 0 < (z + m).re := by
        rw [hre]
        linarith [m.cast_nonneg (α := ℝ)]
      refine (hasSum_altZeta hz1).unique
        (hasSum_eta_mellin hG ⟨zero_le_one, le_rfl⟩ hz' ?_)
      refine (summable_congr fun n => ?_).2 ((Real.summable_one_div_nat_add_rpow 1 z.re).2 hz1)
      have hp : (0 : ℝ) < n + 1 := by positivity
      rw [one_pow, one_mul, Real.rpow_neg hp.le, abs_of_pos hp, one_div]
    have h2 : (2 : ℂ) ∈ {z : ℂ | -(m : ℝ) < z.re} := by
      change -(m : ℝ) < (2 : ℂ).re
      have h3 : (2 : ℂ).re = 2 := by norm_num
      rw [h3]
      linarith [m.cast_nonneg (α := ℝ)]
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_altZeta.differentiableOn.analyticOnNhd hU) (hd.analyticOnNhd hU)
      (convex_halfSpace_re_gt (-(m : ℝ))).isPreconnected h2 hev
      (show -(m : ℝ) < s.re by linarith)
  refine ⟨fun x h0 h1 => (hsum x h0 h1).summable, ?_⟩
  rw [hid]
  refine ((tendsto_eta_mellin hc hb hs).div_const _).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact (hsum x hx.1.le hx.2).tsum_eq.symm

/-- The value of the alternating zeta function at `s = 1`. -/
theorem altZeta_one : altZeta 1 = (Real.log 2 : ℝ) := by
  refine tendsto_nhds_unique (hasAbelSum_altCoeff 1).2 ?_
  have hc : ContinuousAt (fun x : ℝ => ((Real.log (1 - -x) : ℝ) : ℂ)) 1 := by
    have h1 : ContinuousAt (fun x : ℝ => Real.log (1 - -x)) 1 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    exact Complex.continuous_ofReal.continuousAt.comp h1
  have h2 : ((Real.log (1 - -1) : ℝ) : ℂ) = (Real.log 2 : ℝ) := by norm_num
  have h3 : Tendsto (fun x : ℝ => ((Real.log (1 - -x) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 ((Real.log 2 : ℝ) : ℂ)) := h2 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hx1 : |-x| < 1 := by rw [abs_neg, abs_of_pos hx.1]; exact hx.2
  have h4 := (Real.hasSum_pow_div_log_of_abs_lt_one hx1).neg
  rw [neg_neg] at h4
  refine (hasSum_altCoeff ((Complex.hasSum_ofReal.2 h4).congr_fun fun n => ?_)).tsum_eq.symm
  rw [Complex.cpow_neg_one, neg_pow]
  push_cast
  ring

/-- For each complex `s ≠ 1`, the series `∑ (-1) ^ (n - 1) n ^ (-s)` over `n ≥ 1` has the Abel sum
`(1 - 2 ^ (1 - s)) ζ(s)`. At `s = 1` its Abel sum is the limit of this function, and the limit is
`ln 2`. -/
@[book "thm:smby-abel-eta"]
theorem smby_abel_eta :
    (∀ s : ℂ, s ≠ 1 → HasAbelSum (altCoeff s) ((1 - 2 ^ (1 - s)) * riemannZeta s)) ∧
    HasAbelSum (altCoeff 1) (Real.log 2 : ℝ) ∧
    Tendsto (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) (𝓝[≠] 1)
      (𝓝 (Real.log 2 : ℝ)) := by
  refine ⟨fun s hs => altZeta_eq hs ▸ hasAbelSum_altCoeff s,
    altZeta_one ▸ hasAbelSum_altCoeff 1, ?_⟩
  rw [← altZeta_one]
  refine (differentiable_altZeta.continuous.tendsto 1).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using altZeta_eq hs

end Math3.N23
