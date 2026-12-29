/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Math3.Core
import Math3.N23.Ch08Generating

/-!
# Laplace's integral for the Legendre polynomials

One proposition from Chapter 6 of N23 Special Functions, Asymptotics and Approximation. The
integrals satisfy the recurrence of three terms of the Legendre polynomials, by integration of the
derivative of `(x + r cos θ)^(n+1) r sin θ` over `[0, π]`.
-/

open Polynomial Set

namespace Math3.N23

/-- The integral of `(x + r cos θ)^n` over `[0, π]`. -/
noncomputable def lapInt (x r : ℂ) (n : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ n

theorem lapInt_algebra {x r : ℂ} (hr : r ^ 2 = x ^ 2 - 1) (n : ℕ) {u c s : ℂ} (hu : u = x + r * c)
    (hs : s ^ 2 = 1 - c ^ 2) :
    ((n : ℂ) + 2) * u ^ (n + 2) - (2 * n + 3) * x * u ^ (n + 1) + ((n : ℂ) + 1) * u ^ n =
      ((n : ℂ) + 1) * u ^ n * (r * -s) * (r * s) + u ^ (n + 1) * (r * c) := by
  linear_combination ((n : ℂ) + 1) * u ^ n * (r ^ 2 * hs + hr) +
    (((n : ℂ) + 1) * u ^ n * (u - x + r * c) + u ^ (n + 1)) * hu

theorem lapInt_rec {x r : ℂ} (hr : r ^ 2 = x ^ 2 - 1) (n : ℕ) :
    ((n : ℂ) + 2) * lapInt x r (n + 2) =
      (2 * n + 3) * x * lapInt x r (n + 1) - ((n : ℂ) + 1) * lapInt x r n := by
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ (n + 1) *
      (r * ((Real.sin θ : ℝ) : ℂ)))
      (((n : ℂ) + 2) * (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ (n + 2) -
        (2 * n + 3) * x * (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ (n + 1) +
          ((n : ℂ) + 1) * (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ n) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => x + r * ((Real.cos θ : ℝ) : ℂ))
        (r * ((-Real.sin θ : ℝ) : ℂ)) θ :=
      ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul r).const_add x
    have h2 : HasDerivAt (fun θ : ℝ => r * ((Real.sin θ : ℝ) : ℂ)) (r * ((Real.cos θ : ℝ) : ℂ)) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp.const_mul r
    refine ((h1.fun_pow (n + 1)).fun_mul h2).congr_deriv ?_
    have h3 : ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 - ((Real.cos θ : ℝ) : ℂ) ^ 2 := by
      exact_mod_cast Real.sin_sq θ
    rw [lapInt_algebra hr n rfl h3, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Complex.ofReal_neg]
  have hc (m : ℕ) : Continuous fun θ : ℝ => (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ m := by
    have h1 : Continuous fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp Real.continuous_cos
    fun_prop
  have hi (m : ℕ) (k : ℂ) : IntervalIntegrable
      (fun θ : ℝ => k * (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ m) MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (hc m)).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (((hi (n + 2) ((n : ℂ) + 2)).sub (hi (n + 1) ((2 * n + 3) * x))).add (hi n ((n : ℂ) + 1)))
  rw [intervalIntegral.integral_add ((hi (n + 2) ((n : ℂ) + 2)).sub
      (hi (n + 1) ((2 * n + 3) * x))) (hi n ((n : ℂ) + 1)),
    intervalIntegral.integral_sub (hi (n + 2) ((n : ℂ) + 2)) (hi (n + 1) ((2 * n + 3) * x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, Real.sin_pi, Real.sin_zero, Complex.ofReal_zero, mul_zero,
    mul_zero, mul_zero, sub_zero] at h1
  unfold lapInt
  linear_combination h1

theorem lapInt_eq {x r : ℂ} (hr : r ^ 2 = x ^ 2 - 1) (n : ℕ) :
    lapInt x r n = (Real.pi : ℂ) * aeval x (geg (1 / 2) n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lapInt, geg]
  | one =>
    have h1 : Continuous fun θ : ℝ => r * ((Real.cos θ : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)
    have h2 : lapInt x r 1 = ∫ θ in (0 : ℝ)..Real.pi, (x + r * ((Real.cos θ : ℝ) : ℂ)) := by
      simp only [lapInt, pow_one]
    rw [h2, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (h1.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_cos,
      Real.sin_pi, Real.sin_zero, sub_zero, sub_zero, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.real_smul, geg, map_mul, map_mul, aeval_C, aeval_X, map_ofNat,
      Complex.coe_algebraMap]
    push_cast
    ring
  | more n ih0 ih1 =>
    have h3 := congrArg (aeval x) (geg_rec (1 / 2) n)
    simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one, aeval_C, aeval_X,
      Complex.coe_algebraMap] at h3
    push_cast at h3
    have h4 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by lia : n + 2 ≠ 0)
    refine mul_left_cancel₀ h4 ?_
    rw [lapInt_rec hr n, ih0, ih1]
    linear_combination -(Real.pi : ℂ) * h3

theorem IsJacobi.isGegenbauer_half {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) :
    IsGegenbauer (1 / 2) n P := by
  refine ⟨⟨hP.1.natDegree_eq, fun q hq => ?_⟩, ?_⟩
  · have h1 := hP.1.orthogonal q hq
    simpa only [Real.rpow_zero, mul_one, sub_self] using h1
  · rw [hP.2, zero_add, mul_one_div_cancel (two_ne_zero' ℝ)]

/-- *Laplace's integral for the Legendre polynomials.* Let `n ≥ 0` and let `x` be complex, and let
`r` be one of the two numbers with `r^2 = x^2 - 1`. Then `P_n(x)` is `1/π` times the integral of
`(x + r cos θ)^n` over `[0, π]`. The Legendre polynomial `P_n` is the Jacobi polynomial with
`α = β = 0`. -/
@[book "prop:sdpt-legendre-integral"]
theorem sdpt_legendre_integral {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) {x r : ℂ}
    (hr : r ^ 2 = x ^ 2 - 1) :
    aeval x P =
      1 / (Real.pi : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, (x + r * ((Real.cos θ : ℝ) : ℂ)) ^ n := by
  have h1 := lapInt_eq hr n
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold lapInt at h1
  rw [hP.isGegenbauer_half.aeval_eq (by norm_num) x, h1, ← mul_assoc, one_div_mul_cancel h2,
    one_mul]

end Math3.N23
