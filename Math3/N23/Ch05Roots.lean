/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# N23 Chapter 5: The error of Euler's series, and roots of equations

The bounds for the error of Euler's divergent series, with the best number of terms, and the
expansions of the roots of `x tan x = 1` and of Lambert's function.
-/

namespace Math3.N23

open Asymptotics Filter Topology MeasureTheory
open scoped Nat Real

/-! ## Euler's series -/

/-- Euler's integral `S(x) = ∫_0^∞ e^{-t} / (1 + x t) dt`. -/
noncomputable def eulerS (x : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) / (1 + x * t)

/-- The error `R_N(x) = S(x) - ∑_{n < N} (-1)^n n! x^n` of Euler's series after `N` terms. -/
noncomputable def eulerR (N : ℕ) (x : ℝ) : ℝ :=
  eulerS x - ∑ n ∈ Finset.range N, (-1) ^ n * (n ! : ℝ) * x ^ n

/-- The integral `∫_0^∞ t^N e^{-t} / (1 + x t) dt`. -/
private noncomputable def eulerJ (N : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ N * Real.exp (-t) / (1 + x * t)

theorem integrableOn_pow_mul_exp_neg (N : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ N * Real.exp (-t)) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := (N : ℝ) + 1) (by positivity)).congr_fun
    (fun t _ => ?_) measurableSet_Ioi
  beta_reduce
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

theorem integral_pow_mul_exp_neg (N : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ N * Real.exp (-t) = (N ! : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private theorem one_le_one_add_mul {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    1 ≤ 1 + x * t := by
  have ht' : 0 < t := ht
  linarith [mul_pos hx ht']

private theorem integrableOn_eulerJ (N : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ N * Real.exp (-t) / (1 + x * t)) (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_pow_mul_exp_neg N) ?_ ?_
  · have h1 : Continuous fun t : ℝ => t ^ N * Real.exp (-t) := by fun_prop
    have h2 : Continuous fun t : ℝ => 1 + x * t := by fun_prop
    have h3 : ∀ t ∈ Set.Ioi (0 : ℝ), 1 + x * t ≠ 0 := fun t ht =>
      (zero_lt_one.trans_le (one_le_one_add_mul hx ht)).ne'
    exact (h1.continuousOn.div h2.continuousOn h3).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h1 := one_le_one_add_mul hx ht
    have ht' : 0 < t := ht
    have h2 : 0 ≤ t ^ N * Real.exp (-t) := by positivity
    rw [Real.norm_of_nonneg (div_nonneg h2 (by linarith))]
    exact div_le_self h2 h1

private theorem eulerJ_succ (N : ℕ) {x : ℝ} (hx : 0 < x) :
    eulerJ N x = (N ! : ℝ) - x * eulerJ (N + 1) x := by
  rw [eulerJ, eulerJ, ← integral_pow_mul_exp_neg N, ← integral_const_mul,
    ← integral_sub (integrableOn_pow_mul_exp_neg N) ((integrableOn_eulerJ (N + 1) hx).const_mul x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h1 := one_le_one_add_mul hx ht
  have h2 : 1 + x * t ≠ 0 := (by linarith : (0 : ℝ) < 1 + x * t).ne'
  rw [← mul_div_assoc, eq_sub_iff_add_eq, ← add_div, div_eq_iff h2]
  ring

/-- The formula for the error: `R_N(x) = (-x)^N ∫_0^∞ t^N e^{-t} / (1 + x t) dt`. -/
private theorem eulerR_eq (N : ℕ) {x : ℝ} (hx : 0 < x) :
    eulerR N x = (-x) ^ N * eulerJ N x := by
  induction N with
  | zero => simp [eulerR, eulerS, eulerJ]
  | succ N ih =>
    have h1 : eulerR (N + 1) x = eulerR N x - (-1) ^ N * (N ! : ℝ) * x ^ N := by
      rw [eulerR, eulerR, Finset.sum_range_succ]
      ring
    have h2 : (-x) ^ N = (-1) ^ N * x ^ N := by rw [← mul_pow, neg_one_mul]
    rw [h1, ih, eulerJ_succ N hx, pow_succ, h2]
    ring

private theorem le_eulerJ (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (N ! : ℝ) / (1 + (N + 1) * x) ≤ eulerJ N x := by
  set c : ℝ := 1 + (N + 1) * x with hc
  have hc0 : 0 < c := by positivity
  have h1 : (∫ t in Set.Ioi (0 : ℝ), ((1 / c + x * (N + 1) / c ^ 2) * (t ^ N * Real.exp (-t)) -
      x / c ^ 2 * (t ^ (N + 1) * Real.exp (-t)))) = (N ! : ℝ) / c := by
    rw [integral_sub ((integrableOn_pow_mul_exp_neg N).const_mul _)
      ((integrableOn_pow_mul_exp_neg (N + 1)).const_mul _), integral_const_mul,
      integral_const_mul, integral_pow_mul_exp_neg, integral_pow_mul_exp_neg, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [← h1, eulerJ]
  refine setIntegral_mono_on (((integrableOn_pow_mul_exp_neg N).const_mul _).sub
    ((integrableOn_pow_mul_exp_neg (N + 1)).const_mul _)) (integrableOn_eulerJ N hx)
    measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have hd : 0 < 1 + x * t := by positivity
  have h2 : 1 / c + x * (N + 1) / c ^ 2 - x / c ^ 2 * t ≤ 1 / (1 + x * t) := by
    have h3 : 1 / c + x * (N + 1) / c ^ 2 - x / c ^ 2 * t = (2 * c - (1 + x * t)) / c ^ 2 := by
      field_simp
      rw [hc]
      ring
    rw [h3, div_le_div_iff₀ (by positivity) hd]
    nlinarith [sq_nonneg (c - (1 + x * t))]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t ^ N * Real.exp (-t))
  calc (1 / c + x * (N + 1) / c ^ 2) * (t ^ N * Real.exp (-t)) -
        x / c ^ 2 * (t ^ (N + 1) * Real.exp (-t))
      = t ^ N * Real.exp (-t) * (1 / c + x * (N + 1) / c ^ 2 - x / c ^ 2 * t) := by ring
    _ ≤ t ^ N * Real.exp (-t) * (1 / (1 + x * t)) := h4
    _ = t ^ N * Real.exp (-t) / (1 + x * t) := by ring

private theorem eulerJ_pos (N : ℕ) {x : ℝ} (hx : 0 < x) : 0 < eulerJ N x :=
  lt_of_lt_of_le (by positivity) (le_eulerJ N hx)

private theorem abs_eulerR (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |eulerR N x| = x ^ N * eulerJ N x := by
  rw [eulerR_eq N hx, abs_mul, abs_pow, abs_neg, abs_of_pos hx, abs_of_pos (eulerJ_pos N hx)]

/-- *The error of Euler's series.* Let `x > 0` and `N ≥ 0`. Then `R_N(x)` has the sign `(-1)^N` of
the first omitted term, and `N! x^N / (1 + (N + 1) x) ≤ |R_N(x)| < N! x^N`.

Partial: This is the first part of the proposition. The bound for the best number `N = ⌊1/x⌋` of
terms is left out here, it is `asxp_euler_error_best`. -/
@[book "prop:asxp-euler-error"]
theorem asxp_euler_error (N : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1) ^ N * eulerR N x ∧
      (N ! : ℝ) * x ^ N / (1 + (N + 1) * x) ≤ |eulerR N x| ∧
      |eulerR N x| < (N ! : ℝ) * x ^ N := by
  have hp := pow_pos hx N
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (-1) ^ N * eulerR N x = x ^ N * eulerJ N x := by
      rw [eulerR_eq N hx, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
    rw [h1]
    exact mul_pos hp (eulerJ_pos N hx)
  · rw [abs_eulerR N hx, mul_comm (N ! : ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_eulerJ N hx) hp.le
  · rw [abs_eulerR N hx, mul_comm (N ! : ℝ)]
    refine mul_lt_mul_of_pos_left ?_ hp
    rw [eulerJ_succ N hx]
    linarith [mul_pos hx (eulerJ_pos (N + 1) hx)]

/-- The upper bound `N! ≤ e √N (N / e)^N`. -/
theorem factorial_le_stirling {N : ℕ} (hN : 1 ≤ N) :
    (N ! : ℝ) ≤ Real.exp 1 * √N * (N ^ N * Real.exp (-N)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by lia⟩
  have h1 : Stirling.stirlingSeq (m + 1) ≤ Real.exp 1 / √2 := by
    rw [← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have h0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h2 : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [Stirling.stirlingSeq, div_le_iff₀ h2] at h1
  refine h1.trans (le_of_eq ?_)
  have h3 : Real.exp (-((m + 1 : ℕ) : ℝ)) = (Real.exp 1 ^ (m + 1))⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one]
  have h4 : √(2 : ℝ) ≠ 0 := by positivity
  rw [h3, Real.sqrt_mul zero_le_two, div_pow]
  field_simp

private theorem exp_sub_le {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (h1 : (N : ℝ) ≤ y) (h2 : y ≤ N + 1) :
    Real.exp (y - N) ≤ (y / N) ^ N * √(y / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : 0 < y := hN0.trans_le h1
  have hq : 0 < y / N := div_pos hy hN0
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_sqrt hq.le]
  have h3 : 0 ≤ (y - N) / N := div_nonneg (by linarith) hN0.le
  have h4 := Real.le_log_one_add_of_nonneg h3
  have h5 : 1 + (y - N) / N = y / N := by
    field_simp
    ring
  have h6 : 2 * ((y - N) / N) / ((y - N) / N + 2) = 2 * (y - N) / (y + N) := by
    have : y - N + 2 * N ≠ 0 := (by linarith : (0 : ℝ) < y - N + 2 * N).ne'
    have : y + N ≠ 0 := (by linarith : (0 : ℝ) < y + N).ne'
    field_simp
    ring
  rw [h5, h6] at h4
  have h7 : y - N ≤ (N + 1 / 2) * (2 * (y - N) / (y + N)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ N + 1 / 2)
  linarith

/-- *The error of Euler's series with the best number of terms.* If `0 < x ≤ 1` and
`N = ⌊1/x⌋`, then `|R_N(x)| < e / √x · e^{-1/x}`.

Partial: This is the second part of the proposition. The sign of `R_N(x)` and the two bounds for
each `N` are left out here, they are `asxp_euler_error`. -/
@[book "prop:asxp-euler-error"]
theorem asxp_euler_error_best {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |eulerR ⌊1 / x⌋₊ x| < Real.exp 1 / √x * Real.exp (-(1 / x)) := by
  set y : ℝ := 1 / x with hy
  set N : ℕ := ⌊y⌋₊ with hN
  have hy0 : 0 < y := by positivity
  have hy1 : 1 ≤ y := by rwa [hy, le_div_iff₀ hx, one_mul]
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 : (N : ℝ) ≤ y := Nat.floor_le hy0.le
  have h2 : y ≤ N + 1 := (Nat.lt_floor_add_one y).le
  have hxy : x = y⁻¹ := by rw [hy, one_div, inv_inv]
  refine (asxp_euler_error N hx).2.2.trans_le ?_
  have h3 : Real.exp 1 / √x = Real.exp 1 * √y := by
    rw [hxy, Real.sqrt_inv, div_inv_eq_mul]
  have h4 : √(N : ℝ) * N ^ N * ((y / N) ^ N * √(y / N)) = y ^ N * √y := by
    rw [Real.sqrt_div hy0.le, div_pow]
    have : √(N : ℝ) ≠ 0 := by positivity
    field_simp
  have h5 : Real.exp (-(N : ℝ)) = Real.exp (-y) * Real.exp (y - N) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3, hxy, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hy0 N)]
  calc (N ! : ℝ) ≤ Real.exp 1 * √N * (N ^ N * Real.exp (-N)) := factorial_le_stirling hN1
    _ = Real.exp 1 * Real.exp (-y) * (√N * N ^ N * Real.exp (y - N)) := by rw [h5]; ring
    _ ≤ Real.exp 1 * Real.exp (-y) * (√N * N ^ N * ((y / N) ^ N * √(y / N))) := by
        have := exp_sub_le hN1 h1 h2
        gcongr
    _ = Real.exp 1 * √y * Real.exp (-y) * y ^ N := by rw [h4]; ring

/-! ## The roots of `x tan x = 1` -/

private theorem nonneg_of_hasDerivAt {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) (hp : ∀ t, 0 ≤ g' t) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g u := by
  have h1 : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
      fun t _ => by rw [(h t).deriv]; exact hp t
  have h2 := h1 Set.self_mem_Ici (Set.mem_Ici.2 hu) hu
  rwa [h0] at h2

theorem sub_le_arctan {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ Real.arctan u := by
  have h (t : ℝ) : HasDerivAt (fun t => Real.arctan t - (t - t ^ 3 / 3))
      (1 / (1 + t ^ 2) - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3)) t :=
    (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3))
  have h1 := nonneg_of_hasDerivAt h (by simp) (fun t => ?_) hu
  · beta_reduce at h1
    linarith
  · have h2 : 1 / (1 + t ^ 2) - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3) = t ^ 4 / (1 + t ^ 2) := by
      have : 1 + t ^ 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [h2]
    positivity

theorem arctan_le_add {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u - u ^ 3 / 3 + u ^ 5 / 5 := by
  have h (t : ℝ) : HasDerivAt (fun t => t - t ^ 3 / 3 + t ^ 5 / 5 - Real.arctan t)
      (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 5 -
        1 / (1 + t ^ 2)) t :=
    (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).sub (Real.hasDerivAt_arctan t)
  have h1 := nonneg_of_hasDerivAt h (by simp) (fun t => ?_) hu
  · beta_reduce at h1
    linarith
  · have h2 : 1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 5 -
        1 / (1 + t ^ 2) = t ^ 6 / (1 + t ^ 2) := by
      have : 1 + t ^ 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [h2]
    positivity

/-- In the interval `(kπ, kπ + π/2)` the equation `x tan x = 1` says `x = kπ + arctan (1/x)`. -/
private theorem mul_tan_eq_one_iff {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) * π) (k * π + π / 2)) :
    x * Real.tan x = 1 ↔ x = k * π + Real.arctan (1 / x) := by
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  have h1 : Real.tan (x - k * π) = Real.tan x := Real.tan_sub_nat_mul_pi x k
  have h2 : Real.arctan (Real.tan (x - k * π)) = x - k * π :=
    Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
  rw [h1] at h2
  constructor
  · intro h
    have h3 : Real.tan x = 1 / x := by
      rw [eq_div_iff hx0.ne', mul_comm]
      exact h
    rw [← h3, h2]
    ring
  · intro h
    have h3 : x - k * π = Real.arctan (1 / x) := by linarith
    rw [← h1, h3, Real.tan_arctan]
    field_simp

private theorem existsUnique_root {k : ℕ} (hk : 1 ≤ k) :
    ∃! x, x ∈ Set.Ioo ((k : ℝ) * π) (k * π + π / 2) ∧ x * Real.tan x = 1 := by
  have hk0 : (0 : ℝ) < k * π := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hle : (k : ℝ) * π ≤ k * π + π / 2 := by linarith [Real.pi_pos]
  have hc : ContinuousOn (fun x : ℝ => x - k * π - Real.arctan (1 / x))
      (Set.Icc ((k : ℝ) * π) (k * π + π / 2)) := by
    refine ContinuousOn.sub (continuous_id.sub continuous_const).continuousOn
      (Real.continuous_arctan.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx => ?_))
    exact (hk0.trans_le hx.1).ne'
  have h1 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x - k * π - Real.arctan (1 / x)) (k * π))
      ((fun x : ℝ => x - k * π - Real.arctan (1 / x)) (k * π + π / 2)) := by
    constructor
    · have := Real.arctan_pos.2 (one_div_pos.2 hk0)
      beta_reduce
      linarith
    · have := Real.arctan_lt_pi_div_two (1 / (k * π + π / 2))
      beta_reduce
      linarith
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Ioo hle hc h1
  beta_reduce at hx1
  refine ⟨x, ⟨hx, (mul_tan_eq_one_iff hx).2 (by linarith)⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  have h2 := (mul_tan_eq_one_iff hz).1 hz1
  have h3 : x = k * π + Real.arctan (1 / x) := by linarith
  have hx0 : 0 < x := hk0.trans hx.1
  have hz0 : 0 < z := hk0.trans hz.1
  rcases lt_trichotomy z x with h | h | h
  · have := Real.arctan_mono (one_div_le_one_div_of_le hz0 h.le)
    linarith
  · exact h
  · have := Real.arctan_mono (one_div_le_one_div_of_le hx0 h.le)
    linarith

private theorem root_error {p x : ℝ} (hp : 1 ≤ p) (hx : p < x)
    (h : x = p + Real.arctan (1 / x)) :
    |x - (p + 1 / p - 4 / (3 * p ^ 3))| ≤ 5 * (1 / p) ^ 5 := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := hp0.trans hx
  set w : ℝ := 1 / p with hw
  set u : ℝ := 1 / x with hu
  set y : ℝ := Real.arctan u with hy
  have hu0 : 0 < u := one_div_pos.2 hx0
  have hw0 : 0 < w := one_div_pos.2 hp0
  have huw : u ≤ w := one_div_le_one_div_of_le hp0 hx.le
  have hy0 : 0 ≤ y := (Real.arctan_pos.2 hu0).le
  have hyu : y ≤ u := Real.arctan_le_self hu0.le
  have l1 : u - u ^ 3 / 3 ≤ y := sub_le_arctan hu0.le
  have l2 : y ≤ u - u ^ 3 / 3 + u ^ 5 / 5 := arctan_le_add hu0.le
  have e1 : w - u = w * u * y := by
    have h3 : y = x - p := by linarith
    rw [h3, hw, hu]
    field_simp
  have hyw : y ≤ w := hyu.trans huw
  have u3 : u ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hu0.le huw 3
  have u5 : u ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ hu0.le huw 5
  -- the first approximations
  have a1 : 0 ≤ w - u := by linarith
  have a2 : w - u ≤ w ^ 3 := by
    rw [e1]
    calc w * u * y ≤ w * w * w := by gcongr
      _ = w ^ 3 := by ring
  -- the second approximations
  have b1 : 0 ≤ w ^ 3 - w * u * y := by linarith
  have b2 : w ^ 3 - w * u * y ≤ 7 / 3 * w ^ 5 := by
    have c1 : w - y ≤ 4 / 3 * w ^ 3 := by linarith
    have c2 : w ^ 3 - w * u * y = w ^ 2 * (w - y) + w * y * (w - u) := by ring
    have c3 : w ^ 2 * (w - y) ≤ w ^ 2 * (4 / 3 * w ^ 3) := by gcongr
    have c4 : w * y * (w - u) ≤ w * w * w ^ 3 := by gcongr
    rw [c2]
    calc w ^ 2 * (w - y) + w * y * (w - u) ≤ w ^ 2 * (4 / 3 * w ^ 3) + w * w * w ^ 3 :=
          add_le_add c3 c4
      _ = 7 / 3 * w ^ 5 := by ring
  have b3 : w ^ 3 - u ^ 3 ≤ 3 * w ^ 5 := by
    have c1 : w ^ 3 - u ^ 3 = (w - u) * (w ^ 2 + w * u + u ^ 2) := by ring
    rw [c1]
    calc (w - u) * (w ^ 2 + w * u + u ^ 2) ≤ w ^ 3 * (w ^ 2 + w * w + w ^ 2) := by gcongr
      _ = 3 * w ^ 5 := by ring
  have w5 : 0 < w ^ 5 := by positivity
  have e2 : x - (p + w - 4 / (3 * p ^ 3)) = y - w + 4 / 3 * w ^ 3 := by
    have h3 : 4 / (3 * p ^ 3) = 4 / 3 * w ^ 3 := by
      rw [hw]
      field_simp
    rw [h3]
    linarith
  rw [e2, abs_le]
  constructor <;> linarith

/-- *The roots of `x tan x = 1`.* For `k ≥ 1` the equation `x tan x = 1` has exactly one solution
`x_k` in `(kπ, kπ + π/2)`, and `x_k = kπ + 1/(kπ) - 4/(3 (kπ)³) + O(k^{-5})` as `k → ∞`. -/
@[book "prop:asxp-tangent-roots"]
theorem asxp_tangent_roots :
    (∀ k : ℕ, 1 ≤ k →
      ∃! x, x ∈ Set.Ioo ((k : ℝ) * π) (k * π + π / 2) ∧ x * Real.tan x = 1) ∧
    ∀ x : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k →
      x k ∈ Set.Ioo ((k : ℝ) * π) (k * π + π / 2) ∧ x k * Real.tan (x k) = 1) →
      (fun k : ℕ => x k - (k * π + 1 / (k * π) - 4 / (3 * (k * π) ^ 3))) =O[atTop]
        fun k : ℕ => 1 / (k : ℝ) ^ 5 := by
  refine ⟨fun k hk => existsUnique_root hk, fun x hx => IsBigO.of_bound 5 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨h1, h2⟩ := hx k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (k : ℝ) ≤ k * π :=
    le_mul_of_one_le_right (by linarith) (by linarith [Real.pi_gt_three])
  have h3 := root_error (hk1.trans hkp) h1.1 ((mul_tan_eq_one_iff h1).1 h2)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hkp 5)

/-! ## Lambert's function -/

private theorem existsUnique_lambert {y : ℝ} (hy : 0 < y) :
    ∃! w, 0 < w ∧ w * Real.exp w = y := by
  have hc : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 y) := by fun_prop
  have h1 : y ∈ Set.Icc ((fun w : ℝ => w * Real.exp w) 0) ((fun w : ℝ => w * Real.exp w) y) := by
    constructor
    · simpa using hy.le
    · exact le_mul_of_one_le_right hy.le (Real.one_le_exp hy.le)
  obtain ⟨w, hw, hw1⟩ := intermediate_value_Icc hy.le hc h1
  beta_reduce at hw1
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a * Real.exp a < b * Real.exp b :=
    mul_lt_mul hab (Real.exp_le_exp.2 hab.le) (Real.exp_pos a) (ha.trans hab.le)
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne hw.1 fun h => ?_
    rw [← h, zero_mul] at hw1
    exact hy.ne hw1
  refine ⟨w, ⟨hw0, hw1⟩, ?_⟩
  rintro v ⟨hv, hv1⟩
  rcases lt_trichotomy v w with h | h | h
  · have := hmono hv.le h
    linarith
  · exact h
  · have := hmono hw0.le h
    linarith

private theorem lambert_error {L W : ℝ} (hL : Real.exp 1 ≤ L) (hW : 1 < W)
    (h : W + Real.log W = L) :
    |W - (L - Real.log L + Real.log L / L)| ≤ 2 * (Real.log L / L) ^ 2 := by
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  set l := Real.log L with hl
  set m := Real.log W with hm
  have hl1 : 1 ≤ l := (Real.le_log_iff_exp_le hL0).2 hL
  have hm0 : 0 < m := Real.log_pos hW
  have hml : m ≤ l := Real.log_le_log (by linarith) (by linarith)
  have hlL : l ≤ L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (half_pos hL0)
    rw [Real.log_div hL0.ne' two_ne_zero] at h1
    have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
    linarith
  set v := m / L with hv
  have hv0 : 0 < v := div_pos hm0 hL0
  have hv1 : v ≤ l / L := by
    rw [hv]
    gcongr
  have hv2 : v ≤ 1 / 2 := by
    rw [hv, div_le_iff₀ hL0]
    linarith
  have e1 : m = l + Real.log (1 - v) := by
    have h1 : W = L * (1 - v) := by
      rw [hv]
      field_simp
      linarith
    rw [hm, h1, Real.log_mul hL0.ne' (by linarith : (0 : ℝ) < 1 - v).ne']
  have b1 : Real.log (1 - v) ≤ -v := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - v)]
  have b2 : -v - 2 * v ^ 2 ≤ Real.log (1 - v) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 - v))
    have h1 : 0 < 1 - v := by linarith
    have h2 : (1 - v)⁻¹ ≤ 1 + v + 2 * v ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [mul_nonneg (sq_nonneg v) (by linarith : (0 : ℝ) ≤ 1 - 2 * v)]
    linarith
  have hvv : v ^ 2 ≤ (l / L) ^ 2 := pow_le_pow_left₀ hv0.le hv1 2
  have hvv2 : v * v ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right hv2 hv0.le
  have c1 : l / L - v = -Real.log (1 - v) / L := by
    have h1 : Real.log (1 - v) = m - l := by linarith
    rw [h1, hv]
    ring
  have c2 : -Real.log (1 - v) / L ≤ 2 * (l / L) ^ 2 := by
    have h1 : -Real.log (1 - v) ≤ 2 * v := by nlinarith
    calc -Real.log (1 - v) / L ≤ 2 * v / L := by gcongr
      _ ≤ 2 * (l / L) / L := by gcongr
      _ ≤ 2 * (l / L) * l / L :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl1) hL0.le
      _ = 2 * (l / L) ^ 2 := by ring
  have e2 : W - (L - l + l / L) = l - m - l / L := by linarith
  rw [e2, abs_le]
  constructor <;> linarith

/-- *Lambert's function for large arguments.* For `y > 0` the equation `w e^w = y` has exactly one
solution `W(y) > 0`, and as `y → ∞`,
`W(y) = ln y - ln ln y + (ln ln y) / (ln y) + O(((ln ln y) / (ln y))²)`. -/
@[book "prop:asxp-lambert"]
theorem asxp_lambert :
    (∀ y : ℝ, 0 < y → ∃! w, 0 < w ∧ w * Real.exp w = y) ∧
    ∀ W : ℝ → ℝ, (∀ y, Real.exp 1 < y → W y * Real.exp (W y) = y) →
      (fun y => W y - (Real.log y - Real.log (Real.log y) + Real.log (Real.log y) / Real.log y))
        =O[atTop] fun y => (Real.log (Real.log y) / Real.log y) ^ 2 := by
  refine ⟨fun y hy => existsUnique_lambert hy, fun W hW => IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)), eventually_gt_atTop (Real.exp 1)]
    with y hy1 hy2
  have hy0 : 0 < y := (Real.exp_pos 1).trans hy2
  have h1 := hW y hy2
  have hW1 : 1 < W y := by
    by_contra hle
    rw [not_lt] at hle
    have h2 : W y * Real.exp (W y) ≤ 1 * Real.exp 1 := by
      rcases le_or_gt (W y) 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le).trans (by positivity)
      · exact mul_le_mul hle (Real.exp_le_exp.2 hle) (Real.exp_pos _).le zero_le_one
    linarith
  have h3 : W y + Real.log (W y) = Real.log y := by
    have hW0 : W y ≠ 0 := (zero_lt_one.trans hW1).ne'
    have h4 := congrArg Real.log h1
    rw [Real.log_mul hW0 (Real.exp_pos _).ne', Real.log_exp] at h4
    linarith
  have h5 := lambert_error ((Real.le_log_iff_exp_le hy0).2 hy1) hW1 h3
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]

end Math3.N23
