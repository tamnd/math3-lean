/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Math3.Core

/-!
# N23 Chapter 9: Bessel functions

The statement of Chapter 9 of N23 Special Functions, Asymptotics and Approximation that has a Lean
form: the Wronskian of `J_ν` and `J_{-ν}`. The Bessel function is `Complex.besselJ` of Mathlib. The
proof here is not the proof of the book. Both functions are a power times a function `F(u; w)` with
`w = -(z/2)²`, and the rules for `F(u; w)` show that `z W` is constant. In this way the case of an
integer `ν` is not special.

The functions of the second kind are in `Math3.N23.Ch09Second`, Poisson's integral is in
`Math3.N23.Ch09Poisson`, the zeros with the orthogonality are in `Math3.N23.Ch09Zeros`, the addition
theorem is in `Math3.N23.Ch09Addition`, and the expansion of a plane wave is in
`Math3.N23.Ch09PlaneWave`.

Not stated here: the contour integrals, the product over the zeros, the completeness of the system
of Fourier and Bessel, and the asymptotic expansions. The handbook gives the reasons.
-/

namespace Math3.N23

open Complex Set
open scoped Nat

/-- The function `F(u; w) = ∑ w^n / (n! Γ(u + n))`. -/
private noncomputable abbrev besselSeries (u w : ℂ) : ℂ := regularizedHGFun 0 {u} w

private theorem besselSeries_eq_tsum (u w : ℂ) :
    besselSeries u w = ∑' n : ℕ, w ^ n * regularizedHGFunCoeff 0 {u} n := by
  rw [besselSeries, regularizedHGFun, FormalMultilinearSeries.sum]
  exact tsum_congr fun n => by simp

private theorem succ_mul_coeff (u : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * regularizedHGFunCoeff 0 {u} (n + 1) =
      regularizedHGFunCoeff 0 {u + 1} n := by
  have h1 : u + ((n + 1 : ℕ) : ℂ) = u + 1 + n := by
    push_cast
    ring
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton]
  rw [h1, Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_one_div, div_mul_cancel_left₀ h2,
    one_div]

/-- The derivative of `F(u; w)` with respect to `w` is `F(u + 1; w)`. -/
private theorem hasDerivAt_besselSeries (u w : ℂ) :
    HasDerivAt (besselSeries u) (besselSeries (u + 1) w) w := by
  set c := regularizedHGFunCoeff 0 {u} with hc
  set R : ℝ := ‖w‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hs : Summable fun n : ℕ => (n : ℝ) * R ^ (n - 1) * ‖c n‖ := by
    refine (summable_nat_add_iff 1).1 ?_
    refine (summable_pow_mul_regularizedHGFunCoeff_zero (b := {u + 1}) (R : ℂ)).norm.congr
      fun n => ?_
    rw [← succ_mul_coeff, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0,
      Complex.norm_natCast, Nat.add_sub_cancel]
    ring
  have h1 : HasDerivAt (fun z => ∑' n : ℕ, z ^ n * c n)
      (∑' n : ℕ, (n : ℂ) * w ^ (n - 1) * c n) w := by
    have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
        HasDerivAt (fun z : ℂ => z ^ n * c n) ((n : ℂ) * y ^ (n - 1) * c n) y :=
      fun n y _ => (hasDerivAt_pow n y).mul_const (c n)
    have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
        ‖(n : ℂ) * y ^ (n - 1) * c n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖c n‖ := by
      intro n y hy
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
      gcongr
    have hw : w ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hR]
      exact lt_add_one _
    have hsw : Summable fun n : ℕ => w ^ n * c n :=
      summable_pow_mul_regularizedHGFunCoeff_zero (b := {u}) w
    exact hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (z : ℂ) => z ^ n * c n)
      (g' := fun (n : ℕ) (z : ℂ) => (n : ℂ) * z ^ (n - 1) * c n) (y₀ := w) hs Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected hg hg' hw hsw hw
  have h2 : ∑' n : ℕ, (n : ℂ) * w ^ (n - 1) * c n = besselSeries (u + 1) w := by
    have hsum : Summable fun n : ℕ => (n : ℂ) * w ^ (n - 1) * c n := by
      refine Summable.of_norm_bounded hs fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hw : ‖w‖ ≤ R := by linarith
      gcongr
    rw [hsum.tsum_eq_zero_add, besselSeries_eq_tsum]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun n => ?_
    rw [← succ_mul_coeff]
    ring
  rw [← h2]
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => besselSeries_eq_tsum u z)

/-- The derivative of `₀F₁(; u; w)/Γ(u)` with respect to `w` has the parameter `u + 1`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (u w : ℂ) :
    HasDerivAt (fun w : ℂ => regularizedHGFun 0 {u} w) (regularizedHGFun 0 {u + 1} w) w :=
  hasDerivAt_besselSeries u w

/-- The combination that belongs to `z W / 2`. -/
private noncomputable def besselCombination (ν w : ℂ) : ℂ :=
  besselSeries (ν + 1) w * besselSeries (-ν) w -
    w * (besselSeries (ν + 2) w * besselSeries (-ν + 1) w)

private theorem hasDerivAt_besselCombination (ν w : ℂ) :
    HasDerivAt (besselCombination ν) 0 w := by
  have h1 := hasDerivAt_besselSeries (ν + 1) w
  have h2 := hasDerivAt_besselSeries (-ν) w
  have h3 := hasDerivAt_besselSeries (ν + 2) w
  have h4 := hasDerivAt_besselSeries (-ν + 1) w
  have r1 := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) w
  have r2 := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) w
  rw [show ν + 1 + 1 = ν + 2 by ring] at h1 r1
  rw [show ν + 1 + 2 = ν + 2 + 1 by ring] at r1
  rw [show -ν + 1 + 1 = -ν + 2 by ring] at h4
  refine ((h1.mul h2).sub ((hasDerivAt_id w).mul (h3.mul h4))).congr_deriv ?_
  simp only [besselSeries, id, Pi.mul_apply] at *
  linear_combination regularizedHGFun 0 {ν + 2} w * r2 + regularizedHGFun 0 {-ν + 1} w * r1

private theorem besselCombination_eq (ν w : ℂ) :
    besselCombination ν w = -(sin (ν * Real.pi) / Real.pi) := by
  have h1 : besselCombination ν w = besselCombination ν 0 :=
    is_const_of_deriv_eq_zero (fun z => (hasDerivAt_besselCombination ν z).differentiableAt)
      (fun z => (hasDerivAt_besselCombination ν z).deriv) w 0
  have h2 : Gamma (ν + 1) * Gamma (-ν) = Real.pi / sin (Real.pi * -ν) := by
    rw [← Gamma_mul_Gamma_one_sub, mul_comm, sub_neg_eq_add, add_comm 1 ν]
  rw [h1, besselCombination, zero_mul, sub_zero, besselSeries, besselSeries, regularizedHGFun_zero,
    regularizedHGFun_zero]
  have h3 : regularizedHGFunCoeff 0 {ν + 1} 0 * regularizedHGFunCoeff 0 {-ν} 0 =
      (Gamma (ν + 1) * Gamma (-ν))⁻¹ := by
    simp [regularizedHGFunCoeff, mul_comm]
  rw [h3, h2, inv_div, mul_neg, sin_neg, neg_div, mul_comm (Real.pi : ℂ)]

/-- The derivative of `J_ν` on the slit plane is `(ν / z) J_ν(z) - J_{ν+1}(z)`. -/
theorem hasDerivAt_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (ν / z * besselJ ν z - besselJ (ν + 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have hz20 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have h0 : HasDerivAt (fun x : ℂ => x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h1 := h0.cpow_const (c := ν) hz2
  have h2 : HasDerivAt (fun x : ℂ => -(x / 2) ^ 2) (-(2 * (z / 2) * (1 / 2))) z :=
    (h0.fun_pow 2).fun_neg.congr_deriv (by simp)
  have h3 := (hasDerivAt_besselSeries (ν + 1) (-(z / 2) ^ 2)).comp z h2
  refine (h1.mul h3).congr_deriv ?_
  rw [besselJ, besselJ, cpow_sub _ _ hz20, cpow_add _ _ hz20, cpow_one]
  simp only [Function.comp_apply, besselSeries]
  field_simp
  ring

/-- **The Wronskian of** `J_ν` **and** `J_{-ν}`. For each `ν ∈ ℂ` and `z` in the slit plane,
`W(J_ν, J_{-ν})(z) = -2 sin(νπ) / (π z)`, where `W(f, g) = f g' - f' g`. -/
@[book "prop:bsfn-wronskian"]
theorem bsfn_wronskian (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z =
      -(2 * sin (ν * Real.pi) / (Real.pi * z)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz20 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [(hasDerivAt_besselJ ν hz).deriv, (hasDerivAt_besselJ (-ν) hz).deriv]
  have h1 := besselCombination_eq ν (-(z / 2) ^ 2)
  have r2 := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) (-(z / 2) ^ 2)
  have hp : (z / 2) ^ ν * (z / 2) ^ (-ν) = 1 := by
    rw [← cpow_add _ _ hz20, add_neg_cancel, cpow_zero]
  have e1 : besselJ (ν + 1) z = (z / 2) ^ ν * (z / 2) * besselSeries (ν + 2) (-(z / 2) ^ 2) := by
    rw [besselJ, cpow_add _ _ hz20, cpow_one, show ν + 1 + 1 = ν + 2 by ring]
  have e2 : besselJ (-ν + 1) z =
      (z / 2) ^ (-ν) * (z / 2) * besselSeries (-ν + 2) (-(z / 2) ^ 2) := by
    rw [besselJ, cpow_add _ _ hz20, cpow_one, show -ν + 1 + 1 = -ν + 2 by ring]
  rw [e1, e2, besselJ, besselJ]
  simp only [besselCombination, besselSeries] at h1 ⊢
  set A := regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)
  set B := regularizedHGFun 0 {ν + 2} (-(z / 2) ^ 2)
  set C := regularizedHGFun 0 {-ν} (-(z / 2) ^ 2)
  set D := regularizedHGFun 0 {-ν + 1} (-(z / 2) ^ 2)
  set E := regularizedHGFun 0 {-ν + 2} (-(z / 2) ^ 2)
  set P := (z / 2) ^ ν
  set Q := (z / 2) ^ (-ν)
  have h4 : -(2 * sin (ν * Real.pi) / (Real.pi * z)) = 2 / z * -(sin (ν * Real.pi) / Real.pi) := by
    field_simp
  rw [h4, ← h1, r2]
  have h5 : P * A * (-ν / z * (Q * D) - Q * (z / 2) * E) -
      (ν / z * (P * A) - P * (z / 2) * B) * (Q * D) =
      P * Q * (A * (-ν / z * D - z / 2 * E) - (ν / z * A - z / 2 * B) * D) := by
    ring
  rw [h5, hp]
  field_simp
  ring

end Math3.N23
