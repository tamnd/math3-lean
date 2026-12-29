/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core
import Math3.N23.Ch10Transform

/-!
# N23 Chapter 10: The formula of Post and Widder

The inversion of the Laplace transform with the derivatives on the positive axis, from Chapter 10 of
N23 Special Functions, Asymptotics and Approximation.

The operator `L_n f (t)` is an integral of `f(u)` with a density `K_n(t, u)` that concentrates at
`u = t`. The part of the integral far from `t` is small by one estimate, `norm_far_le`. On the right
side the integral may converge only conditionally, and the estimate uses a monotone weight and the
primitive of `e^{-s₁ u} f(u)`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Asymptotics

/-! ## The density -/

/-- The density `K_n(t, u) = (n/t)^{n+1} u^n e^{-nu/t} / n!`. -/
noncomputable def pwKernel (n : ℕ) (t u : ℝ) : ℝ :=
  (n / t) ^ (n + 1) / (n.factorial : ℝ) * (u ^ n * Real.exp (-(n / t * u)))

theorem pwKernel_nonneg (n : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ pwKernel n t u := by
  unfold pwKernel
  positivity

theorem continuous_pwKernel (n : ℕ) (t : ℝ) : Continuous (pwKernel n t) := by
  unfold pwKernel
  fun_prop

/-- The bound for `v e^{1 - v}` at the distance `η` from `v = 1`. -/
noncomputable def pwRatio (η : ℝ) : ℝ :=
  max ((1 - η) * Real.exp η) ((1 + η) * Real.exp (-η))

theorem pwRatio_nonneg {η : ℝ} (h0 : 0 < η) : 0 ≤ pwRatio η :=
  le_max_of_le_right (by positivity)

theorem pwRatio_lt_one {η : ℝ} (h0 : 0 < η) : pwRatio η < 1 := by
  have h1 := Real.add_one_lt_exp (x := -η) (by linarith)
  have h2 := Real.add_one_lt_exp (x := η) h0.ne'
  refine max_lt ?_ ?_
  · calc (1 - η) * Real.exp η < Real.exp (-η) * Real.exp η :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos η)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · calc (1 + η) * Real.exp (-η) < Real.exp η * Real.exp (-η) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-η))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem mul_exp_le_pwRatio_left {η v : ℝ} (h0 : 0 < η) (h1 : η < 1) (hv : v ≤ 1 - η) :
    v * Real.exp (1 - v) ≤ pwRatio η := by
  refine le_trans ?_ (le_max_left _ _)
  have h2 := Real.add_one_le_exp ((v - (1 - η)) / (1 - η))
  have h3 : (v - (1 - η)) / (1 - η) ≤ v - (1 - η) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : v ≤ (1 - η) * Real.exp (v - (1 - η)) := by
    calc v = (1 - η) * ((v - (1 - η)) / (1 - η) + 1) := by
          have h5 : 1 - η ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ (1 - η) * Real.exp (v - (1 - η)) :=
          mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 h3)) (by linarith)
  calc v * Real.exp (1 - v) ≤ (1 - η) * Real.exp (v - (1 - η)) * Real.exp (1 - v) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = (1 - η) * Real.exp η := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem mul_exp_le_pwRatio_right {η v : ℝ} (h0 : 0 < η) (hv : 1 + η ≤ v) :
    v * Real.exp (1 - v) ≤ pwRatio η := by
  refine le_trans ?_ (le_max_right _ _)
  have h2 := Real.add_one_le_exp ((v - (1 + η)) / (1 + η))
  have h3 : (v - (1 + η)) / (1 + η) ≤ v - (1 + η) :=
    div_le_self (by linarith) (by linarith)
  have h4 : v ≤ (1 + η) * Real.exp (v - (1 + η)) := by
    calc v = (1 + η) * ((v - (1 + η)) / (1 + η) + 1) := by
          have h5 : 1 + η ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ (1 + η) * Real.exp (v - (1 + η)) :=
          mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 h3)) (by linarith)
  calc v * Real.exp (1 - v) ≤ (1 + η) * Real.exp (v - (1 + η)) * Real.exp (1 - v) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = (1 + η) * Real.exp (-η) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem pwKernel_le (n : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    pwKernel n t u ≤ n / t * (u / t * Real.exp (1 - u / t)) ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have h2 : pwKernel n t u =
      n / t * ((n : ℝ) ^ n / (n.factorial : ℝ)) * ((u / t) ^ n * Real.exp (-(n / t * u))) := by
    unfold pwKernel
    rw [pow_succ, div_pow, div_pow]
    ring
  have h3 : n / t * (u / t * Real.exp (1 - u / t)) ^ n =
      n / t * Real.exp n * ((u / t) ^ n * Real.exp (-(n / t * u))) := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show (n : ℝ) * (1 - u / t) = n + -(n / t * u) by ring, Real.exp_add]
    ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)

theorem pwKernel_le_of_far (n : ℕ) {t u η : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (h0 : 0 < η) (h1 : η < 1)
    (h : u ≤ (1 - η) * t ∨ (1 + η) * t ≤ u) : pwKernel n t u ≤ n / t * pwRatio η ^ n := by
  refine (pwKernel_le n ht hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ?_ n) (by positivity))
  rcases h with h | h
  · exact mul_exp_le_pwRatio_left h0 h1 (by rwa [div_le_iff₀ ht])
  · exact mul_exp_le_pwRatio_right h0 (by rwa [le_div_iff₀ ht])

/-! ## The moments -/

theorem integral_pow_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-(s * u)) = m.factorial / s ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := s) (by positivity) hs
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  have h1 : (1 / s) ^ ((m : ℝ) + 1) = 1 / s ^ (m + 1) := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div_pow]
  rw [h, h1, Real.Gamma_nat_eq_factorial]
  ring

theorem integrableOn_pow_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-(s * u))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp_neg_mul hs m]
  positivity

theorem pwKernel_mul_pow (n j : ℕ) (t u : ℝ) : pwKernel n t u * u ^ j =
    (n / t) ^ (n + 1) / (n.factorial : ℝ) * (u ^ (n + j) * Real.exp (-(n / t * u))) := by
  unfold pwKernel
  rw [pow_add]
  ring

theorem integrableOn_pwKernel_mul_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    IntegrableOn (fun u => pwKernel n t u * u ^ j) (Ioi 0) := by
  have hs : (0 : ℝ) < n / t := div_pos (by exact_mod_cast hn) ht
  simp only [pwKernel_mul_pow]
  exact (integrableOn_pow_mul_exp_neg_mul hs (n + j)).const_mul _

theorem integral_pwKernel_mul_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∫ u in Ioi (0 : ℝ), pwKernel n t u * u ^ j =
      (n + j).factorial / n.factorial * (t / n) ^ j := by
  have hs : (0 : ℝ) < n / t := div_pos (by exact_mod_cast hn) ht
  have hs' : (t / n : ℝ) = (n / t : ℝ)⁻¹ := (inv_div _ _).symm
  simp only [pwKernel_mul_pow]
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul hs, hs', show n + j + 1 = n + 1 + j by lia,
    pow_add _ (n + 1) j, inv_pow]
  have h1 := pow_ne_zero (n + 1) hs.ne'
  have h2 := pow_ne_zero j hs.ne'
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  generalize ((n : ℝ) / t) ^ (n + 1) = x at *
  generalize ((n : ℝ) / t) ^ j = y at *
  field_simp

/-- The integral of the density times a polynomial of degree `2`. -/
theorem integral_pwKernel_mul_quadratic {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (a b c : ℂ) :
    IntegrableOn (fun u : ℝ => (pwKernel n t u : ℂ) * (a + b * (u - t) + c * (u - t) ^ 2))
      (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (pwKernel n t u : ℂ) * (a + b * (u - t) + c * (u - t) ^ 2) =
      a + b * (t / n) + c * (t ^ 2 * (n + 2) / n ^ 2) := by
  have hi (j : ℕ) : IntegrableOn (fun u : ℝ => ((pwKernel n t u * u ^ j : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_pwKernel_mul_pow hn ht j).ofReal
  have hv (j : ℕ) : ∫ u in Ioi (0 : ℝ), ((pwKernel n t u * u ^ j : ℝ) : ℂ) =
      (((n + j).factorial / n.factorial * (t / n) ^ j : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_pwKernel_mul_pow hn ht j]
  have he (u : ℝ) : (pwKernel n t u : ℂ) * (a + b * (u - t) + c * (u - t) ^ 2) =
      (a - b * t + c * t ^ 2) * ((pwKernel n t u * u ^ 0 : ℝ) : ℂ) +
        (b - 2 * c * t) * ((pwKernel n t u * u ^ 1 : ℝ) : ℂ) +
        c * ((pwKernel n t u * u ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h0 := (hi 0).const_mul (a - b * t + c * t ^ 2)
  have h1 := (hi 1).const_mul (b - 2 * c * t)
  have h2 := (hi 2).const_mul c
  have h3 : IntegrableOn (fun u : ℝ => (a - b * t + c * t ^ 2) *
      ((pwKernel n t u * u ^ 0 : ℝ) : ℂ) + (b - 2 * c * t) *
        ((pwKernel n t u * u ^ 1 : ℝ) : ℂ)) (Ioi 0) := h0.add h1
  simp only [he]
  refine ⟨h3.add h2, ?_⟩
  rw [integral_add h3 h2, integral_add h0 h1, integral_const_mul, integral_const_mul,
    integral_const_mul, hv, hv, hv]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e1 : ((n + 1).factorial : ℂ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have e2 : ((n + 2).factorial : ℂ) = (n + 2) * ((n + 1) * n.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, e1]
    push_cast
    ring
  push_cast
  rw [Nat.add_zero, e1, e2]
  field_simp
  ring

theorem integral_pwKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (pwKernel n t) (Ioi 0) ∧ ∫ u in Ioi (0 : ℝ), pwKernel n t u = 1 := by
  have h1 := integrableOn_pwKernel_mul_pow hn ht 0
  have h2 := integral_pwKernel_mul_pow hn ht 0
  simp only [pow_zero, mul_one, Nat.add_zero] at h1 h2
  rw [div_self (by positivity)] at h2
  exact ⟨h1, h2⟩

theorem integral_pwKernel_mul_sq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => pwKernel n t u * (u - t) ^ 2) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), pwKernel n t u * (u - t) ^ 2 = t ^ 2 * (n + 2) / n ^ 2 := by
  obtain ⟨h1, h2⟩ := integral_pwKernel_mul_quadratic hn ht 0 0 1
  have he (u : ℝ) : (pwKernel n t u : ℂ) * (0 + 0 * (u - t) + 1 * (u - t) ^ 2) =
      ((pwKernel n t u * (u - t) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [he] at h1 h2
  rw [integral_complex_ofReal] at h2
  have h3 : IntegrableOn (fun u => pwKernel n t u * (u - t) ^ 2) (Ioi 0) := by
    have h4 := h1.re
    exact h4
  refine ⟨h3, ?_⟩
  have h5 : ((∫ u in Ioi (0 : ℝ), pwKernel n t u * (u - t) ^ 2 : ℝ) : ℂ) =
      ((t ^ 2 * (n + 2) / n ^ 2 : ℝ) : ℂ) := by
    rw [h2]
    push_cast
    ring
  exact_mod_cast h5

/-! ## The operator as an integral -/

/-- The operator of Post and Widder, `L_n f(t) = ((-1)^n / n!) (n/t)^{n+1} F^{(n)}(n/t)`, where `F`
is the transform of `f`. -/
noncomputable def postWidder (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (-1) ^ n / (n.factorial : ℂ) * ((n / t : ℝ) : ℂ) ^ (n + 1) *
    iteratedDeriv n (laplaceTransform f) ((n / t : ℝ) : ℂ)

variable {f : ℝ → ℂ} {s₀ F₀ : ℂ}

theorem tendsto_postWidder (hf : LocallyIntegrableOn f (Ici 0)) (h₀ : HasLaplaceTransform f s₀ F₀)
    {n : ℕ} {t : ℝ} (hs : s₀.re < n / t) :
    Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (pwKernel n t u : ℂ) * f u) atTop
      (𝓝 (postWidder f n t)) := by
  have h1 := (tendstoLocallyUniformlyOn_partialLaplace hf h₀ n).tendsto_at
    (a := ((n / t : ℝ) : ℂ)) (by rw [Set.mem_ofPred_eq, Complex.ofReal_re]; exact hs)
  have h2 := h1.const_mul ((-1) ^ n / (n.factorial : ℂ) * ((n / t : ℝ) : ℂ) ^ (n + 1))
  refine h2.congr fun T => ?_
  rw [partialLaplace, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h3 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h4 : (pwKernel n t u : ℂ) = ((n / t : ℝ) : ℂ) ^ (n + 1) / (n.factorial : ℂ) *
      ((u : ℂ) ^ n * Complex.exp (-(((n / t : ℝ) : ℂ) * u))) := by
    unfold pwKernel
    push_cast
    ring
  rw [h4, neg_pow (u : ℂ) n]
  linear_combination (((n / t : ℝ) : ℂ) ^ (n + 1) / (n.factorial : ℂ) *
      ((u : ℂ) ^ n * Complex.exp (-(((n / t : ℝ) : ℂ) * u))) * f u) * h3

theorem intervalIntegrable_pwKernel_mul {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ici 0)) (n : ℕ)
    (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => (pwKernel n t u : ℂ) * g u) volume a b :=
  intervalIntegrable_of_locallyIntegrableOn (hg.continuousOn_mul
    (Complex.continuous_ofReal.comp (continuous_pwKernel n t)).continuousOn
    isClosed_Ici.isLocallyClosed) ha hb

/-- `L_n f(t)` minus the value for a polynomial of degree `2` is the limit of an integral. -/
theorem tendsto_postWidder_sub (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (hs : s₀.re < n / t) (a b c : ℂ) :
    Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (pwKernel n t u : ℂ) *
      (f u - (a + b * (u - t) + c * (u - t) ^ 2))) atTop
      (𝓝 (postWidder f n t - (a + b * (t / n) + c * (t ^ 2 * (n + 2) / n ^ 2)))) := by
  obtain ⟨h1, h2⟩ := integral_pwKernel_mul_quadratic hn ht a b c
  have h3 := intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id
  rw [h2] at h3
  refine ((tendsto_postWidder hf h₀ hs).sub h3).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hq : Continuous fun u : ℝ => (pwKernel n t u : ℂ) * (a + b * (u - t) + c * (u - t) ^ 2) :=
    (Complex.continuous_ofReal.comp (continuous_pwKernel n t)).mul (by fun_prop)
  rw [id, ← intervalIntegral.integral_sub (intervalIntegrable_pwKernel_mul hf n t le_rfl hT)
    (hq.intervalIntegrable 0 T)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

/-! ## The part far from the peak -/

/-- A form of the second mean value theorem: a decreasing weight `κ` and a bounded primitive of
`h`. -/
theorem norm_integral_mul_le_of_antitone {κ κ' : ℝ → ℝ} {h : ℝ → ℂ} {a b R : ℝ} (hab : a ≤ b)
    (hκ : ∀ u, HasDerivAt κ (κ' u) u) (hκ' : Continuous κ') (hneg : ∀ u ∈ Icc a b, κ' u ≤ 0)
    (hb : 0 ≤ κ b) (hh : IntervalIntegrable h volume a b)
    (hR : ∀ u ∈ Icc a b, ‖∫ v in a..u, h v‖ ≤ R) :
    ‖∫ u in a..b, (κ u : ℂ) * h u‖ ≤ R * κ a := by
  have h1 := integral_deriv_mul_primitive (k := fun u => (κ u : ℂ)) (k' := fun u => (κ' u : ℂ)) hab
    (fun u => (hκ u).ofReal_comp) (Complex.continuous_ofReal.comp hκ') hh
  have hκc : Continuous fun u => (κ u : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun u => (hκ u).continuousAt)
  have h2 : ∫ u in a..b, ((κ b : ℂ) - κ u) * h u =
      (κ b : ℂ) * (∫ u in a..b, h u) - ∫ u in a..b, (κ u : ℂ) * h u := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hh.const_mul _) (hh.continuousOn_mul hκc.continuousOn)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have h3 : ∫ u in a..b, (κ u : ℂ) * h u =
      (κ b : ℂ) * (∫ u in a..b, h u) - ∫ u in a..b, (κ' u : ℂ) * ∫ v in a..u, h v := by
    rw [h1, h2]
    ring
  have h4 : ‖∫ u in a..b, (κ' u : ℂ) * ∫ v in a..u, h v‖ ≤ ∫ u in a..b, -κ' u * R := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun u hu => ?_) ((hκ'.neg.mul continuous_const).intervalIntegrable a b)
    have h5 : u ∈ Icc a b := Ioc_subset_Icc_self hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hneg u h5)]
    exact mul_le_mul_of_nonneg_left (hR u h5) (neg_nonneg.2 (hneg u h5))
  have h5 : ∫ u in a..b, -κ' u * R = (κ a - κ b) * R := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hκ u)
        (hκ'.intervalIntegrable a b)]
    ring
  rw [h5] at h4
  rw [h3]
  calc ‖(κ b : ℂ) * (∫ u in a..b, h u) - ∫ u in a..b, (κ' u : ℂ) * ∫ v in a..u, h v‖
      ≤ ‖(κ b : ℂ) * (∫ u in a..b, h u)‖ + ‖∫ u in a..b, (κ' u : ℂ) * ∫ v in a..u, h v‖ :=
        norm_sub_le _ _
    _ ≤ κ b * R + (κ a - κ b) * R := by
        refine add_le_add ?_ h4
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left (hR b (right_mem_Icc.2 hab)) hb
    _ = R * κ a := by ring

/-- The weight `K_n(t, u) e^{s₁ u}` decreases to the right of `(1 + η) t`. -/
theorem norm_right_le {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ici 0)) {s₁ M η : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) * g v‖ ≤ M)
    (h0 : 0 < η) (h1 : η < 1) {n : ℕ} (hn1 : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (hn : s₁ * t * (1 + η) ≤ n * η) {T : ℝ} (hT : (1 + η) * t ≤ T) :
    ‖∫ u in (1 + η) * t..T, (pwKernel n t u : ℂ) * g u‖ ≤
      2 * M * (n / t * pwRatio η ^ n * Real.exp (s₁ * ((1 + η) * t))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  set B : ℝ := (1 + η) * t with hB
  have hBpos : 0 < B := by positivity
  set c : ℝ := (N / t) ^ (m + 1 + 1) / ((m + 1).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set w : ℝ := N / t - s₁ with hw
  let κ : ℝ → ℝ := fun u => c * (u ^ (m + 1) * Real.exp (-(w * u)))
  let κ' : ℝ → ℝ := fun u =>
    c * (((m + 1 : ℕ) : ℝ) * u ^ m * Real.exp (-(w * u)) +
      u ^ (m + 1) * (Real.exp (-(w * u)) * -w))
  have hκ : ∀ u, HasDerivAt κ (κ' u) u := by
    intro u
    have h2 : HasDerivAt (fun u : ℝ => -(w * u)) (-w) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul w).fun_neg
    have h3 : HasDerivAt (fun u : ℝ => u ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
      have h4 := hasDerivAt_pow (m + 1) u
      rwa [Nat.add_sub_cancel] at h4
    exact (h3.fun_mul h2.exp).const_mul c
  have hκ' : Continuous κ' := by
    change Continuous fun u : ℝ => c * (((m + 1 : ℕ) : ℝ) * u ^ m * Real.exp (-(w * u)) +
      u ^ (m + 1) * (Real.exp (-(w * u)) * -w))
    fun_prop
  have hwB : N ≤ w * B := by
    have h2 : w * B = N * (1 + η) - s₁ * t * (1 + η) := by
      rw [hw, hB]
      field_simp
    rw [h2]
    linarith
  have hw0 : 0 < w := by
    have h2 : 0 < N := by positivity
    exact pos_of_mul_pos_left (h2.trans_le hwB) hBpos.le
  have hneg : ∀ u ∈ Icc B T, κ' u ≤ 0 := by
    intro u hu
    have hu0 : 0 < u := hBpos.trans_le hu.1
    have h2 : N ≤ w * u := hwB.trans (mul_le_mul_of_nonneg_left hu.1 hw0.le)
    have h3 : κ' u = -(c * (u ^ m * Real.exp (-(w * u))) * (w * u - N)) := by
      change c * (((m + 1 : ℕ) : ℝ) * u ^ m * Real.exp (-(w * u)) +
        u ^ (m + 1) * (Real.exp (-(w * u)) * -w)) = _
      rw [← hN, pow_succ]
      ring
    rw [h3]
    exact neg_nonpos.2 (mul_nonneg (by positivity) (sub_nonneg.2 h2))
  have hrel (u : ℝ) : κ u = pwKernel (m + 1) t u * Real.exp (s₁ * u) := by
    change c * (u ^ (m + 1) * Real.exp (-(w * u))) = _
    rw [pwKernel, ← hN, ← hc, hw, mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hT0 : 0 ≤ T := hBpos.le.trans hT
  have hloc := LocallyIntegrableOn.cexp_mul hg s₁
  have h5 := norm_integral_mul_le_of_antitone (κ := κ) (κ' := κ')
    (h := fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) * g v) (R := 2 * M) hT hκ hκ' hneg
    (by rw [hrel]; exact mul_nonneg (pwKernel_nonneg _ ht hT0) (Real.exp_pos _).le)
    (intervalIntegrable_of_locallyIntegrableOn hloc hBpos.le hT0) (by
      intro u hu
      have hu0 : 0 ≤ u := hBpos.le.trans hu.1
      rw [← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_locallyIntegrableOn hloc le_rfl hu0)
        (intervalIntegrable_of_locallyIntegrableOn hloc le_rfl hBpos.le)]
      refine (norm_sub_le _ _).trans ?_
      linarith [hM u hu0, hM B hBpos.le])
  have h6 : ∫ u in B..T, (pwKernel (m + 1) t u : ℂ) * g u =
      ∫ u in B..T, (κ u : ℂ) * (Complex.exp (-((s₁ : ℂ) * u)) * g u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h7 : (Real.exp (s₁ * u) : ℂ) * Complex.exp (-((s₁ : ℂ) * u)) = 1 := by
      push_cast
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [hrel]
    rw [Complex.ofReal_mul]
    linear_combination (-((pwKernel (m + 1) t u : ℂ) * g u)) * h7
  rw [h6]
  refine h5.trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  rw [hrel]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (by positivity)
  exact pwKernel_le_of_far (m + 1) ht hBpos.le h0 h1 (Or.inr le_rfl)

/-- The integral over `[0, T']` minus the integral over the part near `t`. -/
theorem norm_far_le {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ici 0)) {s₁ M I a T η : ℝ}
    (hs₁ : 0 < s₁)
    (hM : ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) * g v‖ ≤ M)
    (ha : 0 < a) (hI : ∫ u in (0 : ℝ)..T, ‖g u‖ ≤ I) (h0 : 0 < η) (h1 : η < 1) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : s₁ * T * (1 + η) ≤ n * η) {t : ℝ} (hat : a ≤ t) (htT : t ≤ T) {T' : ℝ}
    (hT' : (1 + η) * t ≤ T') :
    ‖(∫ u in (0 : ℝ)..T', (pwKernel n t u : ℂ) * g u) -
      ∫ u in (1 - η) * t..(1 + η) * t, (pwKernel n t u : ℂ) * g u‖ ≤
      (I / a + 2 * M / a * Real.exp (s₁ * (2 * T))) * (n * pwRatio η ^ n) := by
  have ht : 0 < t := ha.trans_le hat
  have hT : 0 < T := ht.trans_le htT
  have hA0 : 0 ≤ (1 - η) * t := mul_nonneg (by linarith) ht.le
  have hB0 : 0 ≤ (1 + η) * t := by positivity
  have hT0 : 0 ≤ T' := hB0.trans hT'
  have hq0 := pwRatio_nonneg h0
  have hint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :=
    intervalIntegrable_pwKernel_mul hg n t hx hy
  have hsplit : (∫ u in (0 : ℝ)..T', (pwKernel n t u : ℂ) * g u) -
      ∫ u in (1 - η) * t..(1 + η) * t, (pwKernel n t u : ℂ) * g u =
      (∫ u in (0 : ℝ)..(1 - η) * t, (pwKernel n t u : ℂ) * g u) +
        ∫ u in (1 + η) * t..T', (pwKernel n t u : ℂ) * g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hB0) (hint hB0 hT0),
      ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hA0) (hint hA0 hB0)]
    ring
  have hnt : (n : ℝ) / t ≤ n / a := div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha hat
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hgi : IntervalIntegrable (fun u => ‖g u‖) volume 0 T :=
    (intervalIntegrable_of_locallyIntegrableOn hg le_rfl hT.le).norm
  -- the left part
  have hAT : (1 - η) * t ≤ T := by nlinarith
  have hleft : ‖∫ u in (0 : ℝ)..(1 - η) * t, (pwKernel n t u : ℂ) * g u‖ ≤
      n / a * pwRatio η ^ n * I := by
    have hsub : uIcc 0 ((1 - η) * t) ⊆ uIcc 0 T := by
      rw [uIcc_of_le hA0, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right hAT
    have hgi' := hgi.mono_set hsub
    calc ‖∫ u in (0 : ℝ)..(1 - η) * t, (pwKernel n t u : ℂ) * g u‖
        ≤ ∫ u in (0 : ℝ)..(1 - η) * t, n / a * pwRatio η ^ n * ‖g u‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hA0
            (Eventually.of_forall fun u hu => ?_) (hgi'.const_mul _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pwKernel_nonneg n ht hu.1.le)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (pwKernel_le_of_far n ht hu.1.le h0 h1 (Or.inl hu.2)).trans
            (mul_le_mul_of_nonneg_right hnt (pow_nonneg hq0 n))
      _ = n / a * pwRatio η ^ n * ∫ u in (0 : ℝ)..(1 - η) * t, ‖g u‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ n / a * pwRatio η ^ n * I := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hI)
            (mul_nonneg (by positivity) (pow_nonneg hq0 n))
          exact intervalIntegral.integral_mono_interval le_rfl hA0 hAT
            (Eventually.of_forall fun u => norm_nonneg _) hgi
  -- the right part
  have hright : ‖∫ u in (1 + η) * t..T', (pwKernel n t u : ℂ) * g u‖ ≤
      2 * M * (n / a * pwRatio η ^ n * Real.exp (s₁ * (2 * T))) := by
    refine (norm_right_le hg hM h0 h1 hn1 ht (le_trans ?_ hn) hT').trans ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT hs₁.le) (by linarith)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul (mul_le_mul_of_nonneg_right hnt (pow_nonneg hq0 n)) ?_
        (Real.exp_pos _).le (mul_nonneg (by positivity) (pow_nonneg hq0 n))
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hs₁.le)
      nlinarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans (le_of_eq ?_))
  ring

/-- The part near `t`, with a bound of the function by a weight. -/
theorem norm_near_le {g : ℝ → ℂ} {w : ℝ → ℝ} {ε V η : ℝ} (hε : 0 ≤ ε) (h0 : 0 < η) (h1 : η < 1)
    {n : ℕ} {t : ℝ} (ht : 0 < t) (hw : ∀ u, 0 ≤ w u)
    (hwi : IntegrableOn (fun u => pwKernel n t u * w u) (Ioi 0))
    (hV : ∫ u in Ioi (0 : ℝ), pwKernel n t u * w u = V)
    (hg : ∀ u, |u - t| ≤ η * t → ‖g u‖ ≤ ε * w u) :
    ‖∫ u in (1 - η) * t..(1 + η) * t, (pwKernel n t u : ℂ) * g u‖ ≤ ε * V := by
  have hA0 : 0 ≤ (1 - η) * t := mul_nonneg (by linarith) ht.le
  have hAB : (1 - η) * t ≤ (1 + η) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  have hsub : Ioc ((1 - η) * t) ((1 + η) * t) ⊆ Ioi 0 := fun u hu => hA0.trans_lt hu.1
  have hi : IntervalIntegrable (fun u => ε * (pwKernel n t u * w u)) volume ((1 - η) * t)
      ((1 + η) * t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).2 ((hwi.mono_set hsub).const_mul ε)
  calc ‖∫ u in (1 - η) * t..(1 + η) * t, (pwKernel n t u : ℂ) * g u‖
      ≤ ∫ u in (1 - η) * t..(1 + η) * t, ε * (pwKernel n t u * w u) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hAB
          (Eventually.of_forall fun u hu => ?_) hi
        have hu0 : 0 ≤ u := (hsub hu).le
        have h2 : ‖g u‖ ≤ ε * w u := hg u (by
          rw [abs_le]
          constructor
          · linarith [hu.1]
          · linarith [hu.2])
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pwKernel_nonneg n ht hu0)]
        calc pwKernel n t u * ‖g u‖ ≤ pwKernel n t u * (ε * w u) :=
              mul_le_mul_of_nonneg_left h2 (pwKernel_nonneg n ht hu0)
          _ = ε * (pwKernel n t u * w u) := by ring
    _ = ε * ∫ u in Ioc ((1 - η) * t) ((1 + η) * t), pwKernel n t u * w u := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hAB]
    _ ≤ ε * V := by
        rw [← hV]
        refine mul_le_mul_of_nonneg_left ?_ hε
        refine setIntegral_mono_set hwi ?_ hsub.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (pwKernel_nonneg n ht (le_of_lt hu)) (hw u)

/-! ## The bounds of the primitives -/

theorem hasLaplaceTransform_max (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) :
    HasLaplaceTransform f ((max s₀.re 0 + 1 : ℝ) : ℂ)
      (laplaceTransform f ((max s₀.re 0 + 1 : ℝ) : ℂ)) := by
  refine (lopc_abscissa hf h₀).1.1 _ ?_
  rw [Complex.ofReal_re]
  linarith [le_max_left s₀.re 0]

/-- The primitive of `e^{-s₁ v} p(v)` is bounded for a polynomial `p` of degree `2`. -/
theorem exists_bound_quadratic {s₁ : ℝ} (hs₁ : 0 < s₁) (a b c : ℂ) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
      (a + b * (v - t) + c * (v - t) ^ 2)‖ ≤ M := by
  set p : ℝ → ℂ := fun v => a + b * (v - t) + c * (v - t) ^ 2 with hp
  have hpc : Continuous p := by
    rw [hp]
    fun_prop
  have hi (j : ℕ) : IntegrableOn (fun v : ℝ => ((v ^ j * Real.exp (-(s₁ * v)) : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul hs₁ j).ofReal
  have h1 : ConvergesAbsolutely p s₁ := by
    have h2 := (((hi 0).const_mul (a - b * t + c * t ^ 2)).add
      ((hi 1).const_mul (b - 2 * c * t))).add ((hi 2).const_mul c)
    refine Integrable.congr h2 (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply, hp]
    push_cast
    ring
  exact exists_norm_partialLaplace_le (f := p)
    (hpc.locallyIntegrable.locallyIntegrableOn _) h1.hasLaplaceTransform

/-- The estimate that both parts of the theorem use. `p` is a polynomial of degree `2`, and the
difference `f - p` is at most `ε w` near `t`. -/
theorem norm_postWidder_sub_le (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {s₁ M I a T η : ℝ} (hs₁ : 0 < s₁) (hs₀ : s₀.re < s₁)
    (ha : 0 < a) (h0 : 0 < η) (h1 : η < 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : s₁ * T * (1 + η) ≤ n * η) {t : ℝ} (hat : a ≤ t) (htT : t ≤ T) (A B C : ℂ)
    (hM : ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
      (f v - (A + B * (v - t) + C * (v - t) ^ 2))‖ ≤ M)
    (hI : ∫ u in (0 : ℝ)..T, ‖f u - (A + B * (u - t) + C * (u - t) ^ 2)‖ ≤ I)
    {w : ℝ → ℝ} {ε V : ℝ} (hε : 0 ≤ ε) (hw : ∀ u, 0 ≤ w u)
    (hwi : IntegrableOn (fun u => pwKernel n t u * w u) (Ioi 0))
    (hV : ∫ u in Ioi (0 : ℝ), pwKernel n t u * w u = V)
    (hg : ∀ u : ℝ, |u - t| ≤ η * t →
      ‖f u - (A + B * (u - t) + C * (u - t) ^ 2)‖ ≤ ε * w u) :
    ‖postWidder f n t - (A + B * (t / n) + C * (t ^ 2 * (n + 2) / n ^ 2))‖ ≤
      (I / a + 2 * M / a * Real.exp (s₁ * (2 * T))) * (n * pwRatio η ^ n) + ε * V := by
  have ht : 0 < t := ha.trans_le hat
  have hT : 0 < T := ht.trans_le htT
  have hsn : s₀.re < n / t := by
    refine hs₀.trans_le ((le_div_iff₀ ht).2 ?_)
    have h2 : s₁ * t ≤ s₁ * T := mul_le_mul_of_nonneg_left htT hs₁.le
    have h3 : (n : ℝ) * η ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) h1.le
    have h4 : 0 < s₁ * T := mul_pos hs₁ hT
    nlinarith
  have hpc : Continuous fun u : ℝ => A + B * ((u : ℂ) - t) + C * ((u : ℂ) - t) ^ 2 := by
    fun_prop
  have hgl : LocallyIntegrableOn
      (fun u : ℝ => f u - (A + B * ((u : ℂ) - t) + C * ((u : ℂ) - t) ^ 2)) (Ici 0) :=
    hf.sub (hpc.locallyIntegrable.locallyIntegrableOn _)
  refine le_of_tendsto (tendsto_postWidder_sub hf h₀ hn1 ht hsn A B C).norm ?_
  filter_upwards [eventually_ge_atTop ((1 + η) * t)] with T' hT'
  have h2 := norm_far_le hgl hs₁ hM ha hI h0 h1 hn1 hn hat htT hT'
  have h3 := norm_near_le (n := n) hε h0 h1 ht hw hwi hV hg
  have h4 := norm_le_norm_sub_add
    (∫ u in (0 : ℝ)..T', (pwKernel n t u : ℂ) *
      (f u - (A + B * ((u : ℂ) - t) + C * ((u : ℂ) - t) ^ 2)))
    (∫ u in (1 - η) * t..(1 + η) * t, (pwKernel n t u : ℂ) *
      (f u - (A + B * ((u : ℂ) - t) + C * ((u : ℂ) - t) ^ 2)))
  linarith

/-! ## The theorem -/

/-- The first part of the theorem, for a compact set where `f` is continuous. -/
theorem tendstoUniformlyOn_postWidder (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Ioi 0)
    (hc : ∀ t ∈ K, ContinuousAt f t) : TendstoUniformlyOn (postWidder f) f atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hne
  obtain ⟨T, hTK, hT⟩ := hK.exists_isGreatest hne
  have ha0 : 0 < a := hK0 haK
  have hT0 : 0 < T := hK0 hTK
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn fun t ht => (hc t ht).continuousWithinAt
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a haK)
  set s₁ : ℝ := max s₀.re 0 + 1 with hs₁
  have hs₁0 : 0 < s₁ := by linarith [le_max_right s₀.re 0]
  have hs₀ : s₀.re < s₁ := by linarith [le_max_left s₀.re 0]
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_partialLaplace_le hf (hasLaplaceTransform_max hf h₀)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_quadratic hs₁0 1 0 0 0
  have hexp : Continuous fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) := continuous_cexp_neg_mul _
  have hfi : IntervalIntegrable (fun u => ‖f u‖) volume 0 T :=
    (intervalIntegrable_of_locallyIntegrableOn hf le_rfl hT0.le).norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  -- the choice of `η`
  obtain ⟨δ, hδ, hδc⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f hc (Metric.dist_mem_uniformity hε2))
  set η : ℝ := min (1 / 2) (δ / (2 * T)) with hη
  have h0 : 0 < η := lt_min (by norm_num) (by positivity)
  have h1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηT : η * T < δ := by
    have h2 : η * T ≤ δ / (2 * T) * T := mul_le_mul_of_nonneg_right (min_le_right _ _) hT0.le
    have h3 : δ / (2 * T) * T = δ / 2 := by field_simp
    linarith
  set D : ℝ := ((∫ u in (0 : ℝ)..T, ‖f u‖) + M₀ * T) / a +
    2 * (M₁ + M₀ * M₂) / a * Real.exp (s₁ * (2 * T)) with hD
  have hlim : Tendsto (fun n : ℕ => D * (n * pwRatio η ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_self_mul_const_pow_of_lt_one (pwRatio_nonneg h0) (pwRatio_lt_one h0)).const_mul D
  have hnη : Tendsto (fun n : ℕ => (n : ℝ) * η) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h0
  filter_upwards [eventually_ge_atTop 1, hnη.eventually_ge_atTop (s₁ * T * (1 + η)),
    hlim.eventually_lt_const hε2] with n hn1 hn hsmall t htK
  have hat : a ≤ t := ha htK
  have htT : t ≤ T := hT htK
  have ht : 0 < t := ha0.trans_le hat
  have hq (u : ℝ) : f t + 0 * ((u : ℂ) - t) + 0 * ((u : ℂ) - t) ^ 2 = f t := by ring
  have hM : ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
      (f v - (f t + 0 * (v - t) + 0 * (v - t) ^ 2))‖ ≤ M₁ + M₀ * M₂ := by
    intro u hu
    have h2 : ∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
        (f v - (f t + 0 * (v - t) + 0 * (v - t) ^ 2)) = partialLaplace f s₁ u -
        f t * ∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
          (1 + 0 * (v - (0 : ℝ)) + 0 * (v - (0 : ℝ)) ^ 2) := by
      have i1 : IntervalIntegrable (fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) * f v) volume 0 u :=
        intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hf _) le_rfl hu
      have c1 : Continuous fun v : ℝ => f t * (Complex.exp (-((s₁ : ℂ) * v)) *
          (1 + 0 * (v - (0 : ℝ)) + 0 * (v - (0 : ℝ)) ^ 2)) :=
        continuous_const.mul (hexp.mul (by fun_prop))
      rw [partialLaplace, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        i1 (c1.intervalIntegrable 0 u)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add (hM₁ u hu) ?_)
    rw [norm_mul]
    exact mul_le_mul (hM₀ t htK) (hM₂ u hu) (norm_nonneg _) hM₀0
  have hI : ∫ u in (0 : ℝ)..T, ‖f u - (f t + 0 * ((u : ℂ) - t) + 0 * ((u : ℂ) - t) ^ 2)‖ ≤
      (∫ u in (0 : ℝ)..T, ‖f u‖) + M₀ * T := by
    simp only [hq]
    calc ∫ u in (0 : ℝ)..T, ‖f u - f t‖ ≤ ∫ u in (0 : ℝ)..T, (‖f u‖ + M₀) := by
          refine intervalIntegral.integral_mono_on hT0.le
            ((intervalIntegrable_of_locallyIntegrableOn hf le_rfl hT0.le).sub
              intervalIntegrable_const).norm (hfi.add intervalIntegrable_const) fun u _ => ?_
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (hM₀ t htK))
      _ = (∫ u in (0 : ℝ)..T, ‖f u‖) + M₀ * T := by
          rw [intervalIntegral.integral_add hfi intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T]
  obtain ⟨hk1, hk2⟩ := integral_pwKernel hn1 ht
  have hmain := norm_postWidder_sub_le hf h₀ hs₁0 hs₀ ha0 h0 h1 hn1 hn hat htT (f t) 0 0 hM hI
    (w := fun _ => 1) (V := 1) hε2.le (fun _ => zero_le_one)
    (by simpa only [mul_one] using hk1) (by simpa only [mul_one] using hk2) (by
      intro u hu
      rw [hq, mul_one, ← dist_eq_norm, dist_comm]
      refine le_of_lt (hδc (a := t) (b := u) ?_ htK)
      rw [dist_comm, Real.dist_eq]
      exact (hu.trans (mul_le_mul_of_nonneg_left htT h0.le)).trans_lt hηT)
  rw [zero_mul, zero_mul, add_zero, add_zero, mul_one, ← hD] at hmain
  rw [dist_comm, dist_eq_norm]
  linarith

/-- The second part of the theorem. -/
theorem isLittleO_postWidder (hf : LocallyIntegrableOn f (Ici 0))
    (h₀ : HasLaplaceTransform f s₀ F₀) {t : ℝ} (ht : 0 < t) (f₁ f₂ : ℂ)
    (h : (fun u : ℝ => f u - (f t + f₁ * (u - t) + f₂ / 2 * (u - t) ^ 2)) =o[𝓝 t]
      fun u : ℝ => (u - t) ^ 2) :
    (fun n : ℕ => postWidder f n t - (f t + 1 / n * (t * f₁ + t ^ 2 / 2 * f₂))) =o[atTop]
      fun n : ℕ => (1 / n : ℝ) := by
  set s₁ : ℝ := max s₀.re 0 + 1 with hs₁
  have hs₁0 : 0 < s₁ := by linarith [le_max_right s₀.re 0]
  have hs₀ : s₀.re < s₁ := by linarith [le_max_left s₀.re 0]
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_partialLaplace_le hf (hasLaplaceTransform_max hf h₀)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_quadratic hs₁0 (f t) f₁ (f₂ / 2) t
  have hexp : Continuous fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) := continuous_cexp_neg_mul _
  have hM : ∀ u : ℝ, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
      (f v - (f t + f₁ * (v - t) + f₂ / 2 * (v - t) ^ 2))‖ ≤ M₁ + M₂ := by
    intro u hu
    have h2 : ∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
        (f v - (f t + f₁ * (v - t) + f₂ / 2 * (v - t) ^ 2)) = partialLaplace f s₁ u -
        ∫ v in (0 : ℝ)..u, Complex.exp (-((s₁ : ℂ) * v)) *
          (f t + f₁ * (v - t) + f₂ / 2 * (v - t) ^ 2) := by
      have i1 : IntervalIntegrable (fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) * f v) volume 0 u :=
        intervalIntegrable_of_locallyIntegrableOn (LocallyIntegrableOn.cexp_mul hf _) le_rfl hu
      have c1 : Continuous fun v : ℝ => Complex.exp (-((s₁ : ℂ) * v)) *
          (f t + f₁ * (v - t) + f₂ / 2 * (v - t) ^ 2) := hexp.mul (by fun_prop)
      rw [partialLaplace, ← intervalIntegral.integral_sub i1 (c1.intervalIntegrable 0 u)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ u hu) (hM₂ u hu))
  refine isLittleO_iff.2 fun c hc => ?_
  set ε : ℝ := c / (9 * t ^ 2) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 (isLittleO_iff.1 h hε)
  set η : ℝ := min (1 / 2) (δ / (2 * t)) with hη
  have h0 : 0 < η := lt_min (by norm_num) (by positivity)
  have h1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηT : η * t < δ := by
    have h2 : η * t ≤ δ / (2 * t) * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le
    have h3 : δ / (2 * t) * t = δ / 2 := by field_simp
    linarith
  set D : ℝ := (∫ u in (0 : ℝ)..t, ‖f u - (f t + f₁ * (u - t) + f₂ / 2 * (u - t) ^ 2)‖) / t +
    2 * (M₁ + M₂) / t * Real.exp (s₁ * (2 * t)) with hD
  have hlim : Tendsto (fun n : ℕ => D * ((n : ℝ) ^ 2 * pwRatio η ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (pwRatio_nonneg h0) (pwRatio_lt_one h0)).const_mul D
  have hlim2 : Tendsto (fun n : ℕ => ‖f₂‖ * t ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnη : Tendsto (fun n : ℕ => (n : ℝ) * η) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h0
  filter_upwards [eventually_ge_atTop 1, hnη.eventually_ge_atTop (s₁ * t * (1 + η)),
    hlim.eventually_lt_const (show 0 < c / 3 by positivity),
    hlim2.eventually_lt_const (show 0 < c / 3 by positivity)] with n hn1 hn hsmall hsmall2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hk1, hk2⟩ := integral_pwKernel_mul_sq hn1 ht
  have hmain := norm_postWidder_sub_le hf h₀ hs₁0 hs₀ ht h0 h1 hn1 hn le_rfl le_rfl (f t) f₁
    (f₂ / 2) hM le_rfl hε.le (w := fun u => (u - t) ^ 2) (fun u => sq_nonneg _) hk1 hk2 (by
      intro u hu
      have h2 := hδc (y := u) (by rw [Real.dist_eq]; exact hu.trans_lt hηT)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h2)
  rw [← hD] at hmain
  have hdiff : postWidder f n t - (f t + 1 / n * (t * f₁ + t ^ 2 / 2 * f₂)) =
      (postWidder f n t - (f t + f₁ * (t / n) + f₂ / 2 * (t ^ 2 * (n + 2) / n ^ 2))) +
        f₂ * ((t ^ 2 / n ^ 2 : ℝ) : ℂ) := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    push_cast
    field_simp
    ring
  have e1 : D * (n * pwRatio η ^ n) = D * ((n : ℝ) ^ 2 * pwRatio η ^ n) / n := by
    field_simp
  have e2 : ε * (t ^ 2 * (n + 2) / n ^ 2) ≤ c / 3 / n := by
    have h2 : ε * (t ^ 2 * (n + 2) / n ^ 2) = c / 9 * ((n + 2) / n) / n := by
      rw [hεdef]
      field_simp
    have h3 : ((n : ℝ) + 2) / n ≤ 3 := by
      rw [div_le_iff₀ hnpos]
      linarith
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    calc c / 9 * ((n + 2) / n) ≤ c / 9 * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c / 3 := by ring
  have e3 : ‖f₂ * ((t ^ 2 / n ^ 2 : ℝ) : ℂ)‖ = ‖f₂‖ * t ^ 2 / n / n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have e4 : ‖(1 / n : ℝ)‖ = 1 / n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hdiff, e4]
  calc ‖(postWidder f n t - (f t + f₁ * (t / n) + f₂ / 2 * (t ^ 2 * (n + 2) / n ^ 2))) +
        f₂ * ((t ^ 2 / n ^ 2 : ℝ) : ℂ)‖
      ≤ (D * (n * pwRatio η ^ n) + ε * (t ^ 2 * (n + 2) / n ^ 2)) + ‖f₂‖ * t ^ 2 / n / n :=
        (norm_add_le _ _).trans (add_le_add hmain e3.le)
    _ ≤ (c / 3 / n + c / 3 / n) + c / 3 / n := by
        rw [e1]
        exact add_le_add (add_le_add (div_le_div_of_nonneg_right hsmall.le hnpos.le) e2)
          (div_le_div_of_nonneg_right hsmall2.le hnpos.le)
    _ = c * (1 / n) := by ring

/-- *Post and Widder.* Let `f` be locally integrable on `[0, ∞)`, and let its transform converge at
some point `s₀`. Let `L_n f(t) = ((-1)^n / n!) (n/t)^{n+1} F^{(n)}(n/t)`, where `F` is the
transform.

1. If `f` is continuous at `t > 0`, then `L_n f(t) → f(t)` as `n → ∞`. If `f` is continuous on an
   open set `J ⊆ (0, ∞)`, for example on an open interval, then the convergence is uniform on each
   compact subset of `J`.
2. If `f(u) = f(t) + f₁ (u - t) + (f₂ / 2) (u - t)² + o((u - t)²)` as `u → t`, with two numbers `f₁`
   and `f₂`, then `L_n f(t) = f(t) + (1/n) (t f₁ + (t²/2) f₂) + o(1/n)` as `n → ∞`. -/
@[book "thm:lopc-post-widder"]
theorem lopc_post_widder (hf : LocallyIntegrableOn f (Ici 0)) (h₀ : HasLaplaceTransform f s₀ F₀) :
    ((∀ t : ℝ, 0 < t → ContinuousAt f t →
        Tendsto (fun n : ℕ => postWidder f n t) atTop (𝓝 (f t))) ∧
      ∀ J : Set ℝ, IsOpen J → J ⊆ Ioi 0 → ContinuousOn f J → ∀ K ⊆ J, IsCompact K →
        TendstoUniformlyOn (postWidder f) f atTop K) ∧
    ∀ t : ℝ, 0 < t → ∀ f₁ f₂ : ℂ,
      ((fun u : ℝ => f u - (f t + f₁ * (u - t) + f₂ / 2 * (u - t) ^ 2)) =o[𝓝 t]
        fun u : ℝ => (u - t) ^ 2) →
      (fun n : ℕ => postWidder f n t - (f t + 1 / n * (t * f₁ + t ^ 2 / 2 * f₂))) =o[atTop]
        fun n : ℕ => (1 / n : ℝ) := by
  refine ⟨⟨fun t ht hc => ?_, fun J hJ hJ0 hc K hKJ hK => ?_⟩, fun t ht f₁ f₂ h =>
    isLittleO_postWidder hf h₀ ht f₁ f₂ h⟩
  · have h1 := tendstoUniformlyOn_postWidder hf h₀ (K := {t}) isCompact_singleton
      (singleton_subset_iff.2 ht) (by
        intro x hx
        rw [mem_singleton_iff.1 hx]
        exact hc)
    exact h1.tendsto_at (mem_singleton t)
  · exact tendstoUniformlyOn_postWidder hf h₀ hK (hKJ.trans hJ0) fun t ht =>
      hc.continuousAt (hJ.mem_nhds (hKJ ht))

end Math3.N23
