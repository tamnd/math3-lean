/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Equation
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# N23 Chapter 7: a quadratic transformation

For `R = √(1 - s)` the function `(1 + z)^{2a} F(a, a - b + 1/2; b + 1/2; z²)` with
`z = (1 - R) / (1 + R)` solves the hypergeometric equation with the parameters `a, b, 2b` in the
variable `s = 4z / (1 + z)²`. This gives the quadratic transformation, Landen's transformation of
the complete elliptic integral, and the formula of Gauss with the arithmetic-geometric mean.
-/

namespace Math3.N23

open Filter Topology MeasureTheory
open scoped Nat Real

local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-! ## The function in the variable `R` -/

section inR

variable {R : ℂ} (hR : 0 < R.re)

include hR

private theorem one_add_ne_zero_of_re : 1 + R ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
  linarith

private theorem norm_cayley_lt_one : ‖(1 - R) / (1 + R)‖ < 1 := by
  have h1 := one_add_ne_zero_of_re hR
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  nlinarith

private theorem cayley_sq_mem : ((1 - R) / (1 + R)) ^ 2 ∈ cutPlane := by
  refine mem_cutPlane_of_norm_lt_one ?_
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_cayley_lt_one hR) two_ne_zero

private theorem two_div_mem_slitPlane : 2 / (1 + R) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1 := one_add_ne_zero_of_re hR
  rw [Complex.div_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, add_zero]
  refine div_pos (mul_pos two_pos ?_) (Complex.normSq_pos.2 h1)
  rw [Complex.add_re, Complex.one_re]
  linarith

private theorem hasDerivAt_cayley_sq :
    HasDerivAt (fun R : ℂ => ((1 - R) / (1 + R)) ^ 2) (-4 * (1 - R) / (1 + R) ^ 3) R := by
  have h1 := one_add_ne_zero_of_re hR
  have h := (((hasDerivAt_id' R).const_sub 1).fun_div ((hasDerivAt_id' R).const_add 1) h1).fun_pow 2
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem hasDerivAt_two_div_cpow (a : ℂ) :
    HasDerivAt (fun R : ℂ => (2 / (1 + R)) ^ (2 * a))
      ((2 / (1 + R)) ^ (2 * a) * (-(2 * a) / (1 + R))) R := by
  have h1 := one_add_ne_zero_of_re hR
  have h2 : HasDerivAt (fun R : ℂ => 2 / (1 + R)) (-2 / (1 + R) ^ 2) R := by
    refine ((hasDerivAt_const R (2 : ℂ)).fun_div ((hasDerivAt_id' R).const_add 1) h1).congr_deriv ?_
    ring
  have h3 := h2.cpow_const (c := 2 * a) (two_div_mem_slitPlane hR)
  refine h3.congr_deriv ?_
  rw [Complex.cpow_sub _ _ (div_ne_zero two_ne_zero h1), Complex.cpow_one]
  field_simp

end inR

private theorem quad_algebra (a b E g0 g1 g2 : ℂ) {R : ℂ} (hR : R ≠ 0) (h1 : 1 + R ≠ 0)
    (H : ((1 - R) / (1 + R)) ^ 2 * (1 - ((1 - R) / (1 + R)) ^ 2) * g2 +
      (b + 1 / 2 - (a + (a - b + 1 / 2) + 1) * ((1 - R) / (1 + R)) ^ 2) * g1 -
        a * (a - b + 1 / 2) * g0 = 0) :
    (1 - R ^ 2) * (1 - (1 - R ^ 2)) *
      (-(E * (-(2 * a) / (1 + R)) *
          (a / (R * (1 + R)) * g0 + 2 * (1 - R) / (R * (1 + R) ^ 3) * g1) +
        E * (-(a * (1 + 2 * R)) / (R * (1 + R)) ^ 2 * g0 +
          a / (R * (1 + R)) * (g1 * (-4 * (1 - R) / (1 + R) ^ 3)) +
          (2 * (-(R * (1 + R)) - (1 - R) * (1 + 4 * R)) / (R ^ 2 * (1 + R) ^ 4) * g1 +
            2 * (1 - R) / (R * (1 + R) ^ 3) * (g2 * (-4 * (1 - R) / (1 + R) ^ 3))))) / (2 * R)) +
      (2 * b - (a + b + 1) * (1 - R ^ 2)) *
        (E * (a / (R * (1 + R)) * g0 + 2 * (1 - R) / (R * (1 + R) ^ 3) * g1)) -
      a * b * (E * g0) = 0 := by
  refine Eq.trans (b := E * (1 - R) / (R * (1 + R)) *
    (((1 - R) / (1 + R)) ^ 2 * (1 - ((1 - R) / (1 + R)) ^ 2) * g2 +
      (b + 1 / 2 - (a + (a - b + 1 / 2) + 1) * ((1 - R) / (1 + R)) ^ 2) * g1 -
        a * (a - b + 1 / 2) * g0)) ?_ (by rw [H, mul_zero])
  field_simp
  ring

/-- The function `(1 + z)^{2a} F(a, a - b + 1/2; b + 1/2; z²)` for `z = (1 - R) / (1 + R)`. -/
private noncomputable def quadFun (a b R : ℂ) : ℂ :=
  (2 / (1 + R)) ^ (2 * a) * hygfCut a (a - b + 1 / 2) (b + 1 / 2) (((1 - R) / (1 + R)) ^ 2)

/-- The derivative of `quadFun` for the variable `s = 1 - R²`. -/
private noncomputable def quadDeriv (a b R : ℂ) : ℂ :=
  (2 / (1 + R)) ^ (2 * a) *
    (a / (R * (1 + R)) * hygfCut a (a - b + 1 / 2) (b + 1 / 2) (((1 - R) / (1 + R)) ^ 2) +
      2 * (1 - R) / (R * (1 + R) ^ 3) *
        deriv (hygfCut a (a - b + 1 / 2) (b + 1 / 2)) (((1 - R) / (1 + R)) ^ 2))

private theorem half_ne_neg {b : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k) : ∀ k : ℕ, b + 1 / 2 ≠ -k :=
  fun k hk => hb (2 * k + 1) (by
    push_cast
    linear_combination 2 * hk)

private theorem hasDerivAt_comp_cayley (a b : ℂ) {c R : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hR : 0 < R.re) :
    HasDerivAt (fun R : ℂ => hygfCut a b c (((1 - R) / (1 + R)) ^ 2))
      (deriv (hygfCut a b c) (((1 - R) / (1 + R)) ^ 2) * (-4 * (1 - R) / (1 + R) ^ 3)) R := by
  have h := ((differentiableOn_hygfCut a b hc).differentiableAt
    (isOpen_cutPlane.mem_nhds (cayley_sq_mem hR))).hasDerivAt
  exact h.comp R (hasDerivAt_cayley_sq hR)

private theorem hasDerivAt_deriv_comp_cayley (a b : ℂ) {c R : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hR : 0 < R.re) :
    HasDerivAt (fun R : ℂ => deriv (hygfCut a b c) (((1 - R) / (1 + R)) ^ 2))
      (deriv (deriv (hygfCut a b c)) (((1 - R) / (1 + R)) ^ 2) *
        (-4 * (1 - R) / (1 + R) ^ 3)) R := by
  have h := (((differentiableOn_hygfCut a b hc).deriv isOpen_cutPlane).differentiableAt
    (isOpen_cutPlane.mem_nhds (cayley_sq_mem hR))).hasDerivAt
  exact h.comp R (hasDerivAt_cayley_sq hR)

private theorem hasDerivAt_quadFun (a : ℂ) {b R : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k) (hR : 0 < R.re) :
    HasDerivAt (quadFun a b) (-(2 * R) * quadDeriv a b R) R := by
  have h1 := one_add_ne_zero_of_re hR
  have h0 : R ≠ 0 := fun h => by simp [h] at hR
  have h := (hasDerivAt_two_div_cpow hR a).fun_mul
    (hasDerivAt_comp_cayley a (a - b + 1 / 2) (half_ne_neg hb) hR)
  refine h.congr_deriv ?_
  rw [quadDeriv]
  field_simp
  ring

private theorem hasDerivAt_coeff_one (a : ℂ) {R : ℂ} (h0 : R ≠ 0) (h1 : 1 + R ≠ 0) :
    HasDerivAt (fun R : ℂ => a / (R * (1 + R))) (-(a * (1 + 2 * R)) / (R * (1 + R)) ^ 2) R := by
  refine ((hasDerivAt_const R a).fun_div
    ((hasDerivAt_id' R).fun_mul ((hasDerivAt_id' R).const_add 1))
      (mul_ne_zero h0 h1)).congr_deriv ?_
  ring

private theorem hasDerivAt_coeff_two {R : ℂ} (h0 : R ≠ 0) (h1 : 1 + R ≠ 0) :
    HasDerivAt (fun R : ℂ => 2 * (1 - R) / (R * (1 + R) ^ 3))
      (2 * (-(R * (1 + R)) - (1 - R) * (1 + 4 * R)) / (R ^ 2 * (1 + R) ^ 4)) R := by
  refine ((((hasDerivAt_id' R).const_sub 1).const_mul 2).fun_div
    ((hasDerivAt_id' R).fun_mul (((hasDerivAt_id' R).const_add 1).fun_pow 3))
      (mul_ne_zero h0 (pow_ne_zero 3 h1))).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- The square root `√(1 - s)` with positive real part. -/
private noncomputable def quadRoot (s : ℂ) : ℂ := (1 - s) ^ (2⁻¹ : ℂ)

private theorem quadRoot_sq (s : ℂ) : quadRoot s ^ 2 = 1 - s :=
  Complex.cpow_nat_inv_pow (1 - s) (n := 2) two_ne_zero

private theorem quadRoot_re_pos {s : ℂ} (hs : s ∈ cutPlane) : 0 < (quadRoot s).re := by
  have h := mem_cutPlane_iff.1 hs
  rw [quadRoot, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : (Complex.log (1 - s) * 2⁻¹).im = Complex.arg (1 - s) / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  have h2 := Complex.neg_pi_lt_arg (1 - s)
  have h3 := (Complex.arg_le_pi (1 - s)).lt_of_ne (Complex.slitPlane_arg_ne_pi h)
  rw [h1]
  constructor <;> linarith

private theorem hasDerivAt_quadRoot {s : ℂ} (hs : s ∈ cutPlane) :
    HasDerivAt quadRoot (-1 / (2 * quadRoot s)) s := by
  have h := mem_cutPlane_iff.1 hs
  have h0 : quadRoot s ≠ 0 := fun h => by
    have h1 := quadRoot_re_pos hs
    simp [h] at h1
  have h1 := ((hasDerivAt_id' s).const_sub 1).cpow_const (c := (2⁻¹ : ℂ)) h
  refine h1.congr_deriv ?_
  have h2 : (1 - s) ^ (2⁻¹ - 1 : ℂ) = quadRoot s / quadRoot s ^ 2 := by
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero h), Complex.cpow_one, quadRoot_sq]
    rfl
  rw [h2]
  field_simp

private theorem hasDerivAt_quadFun_comp (a : ℂ) {b s : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k)
    (hs : s ∈ cutPlane) :
    HasDerivAt (fun s => quadFun a b (quadRoot s)) (quadDeriv a b (quadRoot s)) s := by
  have h0 : quadRoot s ≠ 0 := fun h => by
    have h1 := quadRoot_re_pos hs
    simp [h] at h1
  refine ((hasDerivAt_quadFun a hb (quadRoot_re_pos hs)).comp s
    (hasDerivAt_quadRoot hs)).congr_deriv ?_
  field_simp

private theorem isHygfSolution_quadFun (a : ℂ) {b : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k) :
    IsHygfSolution a b (2 * b) (fun s => quadFun a b (quadRoot s)) cutPlane := by
  refine ⟨fun s hs => (hasDerivAt_quadFun_comp a hb hs).differentiableAt.differentiableWithinAt,
    fun s hs => ?_⟩
  have hR := quadRoot_re_pos hs
  have h0 : quadRoot s ≠ 0 := fun h => by simp [h] at hR
  have h1 := one_add_ne_zero_of_re hR
  have hc := half_ne_neg hb
  have d1 : HasDerivAt (quadDeriv a b) _ (quadRoot s) := (hasDerivAt_two_div_cpow hR a).fun_mul
    (((hasDerivAt_coeff_one a h0 h1).fun_mul
      (hasDerivAt_comp_cayley a (a - b + 1 / 2) hc hR)).fun_add
        ((hasDerivAt_coeff_two h0 h1).fun_mul
          (hasDerivAt_deriv_comp_cayley a (a - b + 1 / 2) hc hR)))
  have d2 := d1.comp s (hasDerivAt_quadRoot hs)
  rw [hygfOde_eq_of_hasDerivAt a b (2 * b) isOpen_cutPlane
    (fun y hy => hasDerivAt_quadFun_comp a hb hy) hs d2]
  have H := (isHygfSolution_hygfCut a (a - b + 1 / 2) hc).2 _ (cayley_sq_mem hR)
  rw [hygfOde] at H
  have key := quad_algebra a b ((2 / (1 + quadRoot s)) ^ (2 * a)) _ _ _ h0 h1 H
  have hs1 : 1 - quadRoot s ^ 2 = s := by rw [quadRoot_sq, sub_sub_cancel]
  rw [hs1] at key
  rw [quadDeriv, quadFun]
  linear_combination key

/-! ## The transformation -/

/-- **A quadratic transformation.** Let `2b ∉ {0, -1, -2, …}`. For `|z| < 1` the number
`4z / (1 + z)²` is not in `[1, ∞)`, and
`F(a, b; 2b; 4z / (1 + z)²) = (1 + z)^{2a} F(a, a - b + 1/2; b + 1/2; z²)`. -/
@[book "thm:hygf-quadratic"]
theorem hygf_quadratic (a : ℂ) {b z : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k) (hz : ‖z‖ < 1) :
    4 * z / (1 + z) ^ 2 ∈ cutPlane ∧
    hygfCut a b (2 * b) (4 * z / (1 + z) ^ 2) =
      (1 + z) ^ (2 * a) * hypergeometric a (a - b + 1 / 2) (b + 1 / 2) (z ^ 2) := by
  have h1 : 1 + z ≠ 0 := fun h => by
    rw [show z = -1 by linear_combination h, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  have hq : 0 < ((1 - z) / (1 + z)).re := by
    have h2 : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    rw [Complex.normSq_apply] at h2
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 h1)
    rw [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  have hsq : 1 - 4 * z / (1 + z) ^ 2 = ((1 - z) / (1 + z)) ^ 2 := by
    field_simp
    ring
  have hroot : quadRoot (4 * z / (1 + z) ^ 2) = (1 - z) / (1 + z) := by
    rw [quadRoot, hsq, Complex.sq_cpow_two_inv hq]
  have hs : 4 * z / (1 + z) ^ 2 ∈ cutPlane := by
    intro x hx h
    have h3 : ((1 - z) / (1 + z)) ^ 2 = ((1 - x : ℝ) : ℂ) := by
      rw [← hsq, h]
      push_cast
      rfl
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    rw [sq, Complex.mul_re, Complex.ofReal_re] at h4
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h5
    have h6 : ((1 - z) / (1 + z)).im = 0 := by
      have h7 : ((1 - z) / (1 + z)).re * ((1 - z) / (1 + z)).im = 0 := by linarith
      exact (mul_eq_zero.1 h7).resolve_left hq.ne'
    rw [h6] at h4
    nlinarith
  refine ⟨hs, ?_⟩
  have hsol := isHygfSolution_quadFun a hb
  have hW := (hsol.1.analyticOnNhd isOpen_cutPlane) 0 zero_mem_cutPlane
  have hev := eq_const_mul_hygfCut a b hb hW (by
    filter_upwards [isOpen_cutPlane.mem_nhds zero_mem_cutPlane] with s hs using hsol.2 s hs)
  have hW0 : quadFun a b (quadRoot 0) = 1 := by
    rw [quadRoot, sub_zero, Complex.one_cpow, quadFun, sub_self, zero_div, zero_pow two_ne_zero,
      hygfCut_zero _ _ (half_ne_neg hb), one_add_one_eq_two, div_self two_ne_zero, Complex.one_cpow,
      mul_one]
  have hall := (hsol.1.analyticOnNhd isOpen_cutPlane).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_hygfCut a b hb).analyticOnNhd isOpen_cutPlane) isPreconnected_cutPlane
    zero_mem_cutPlane (hev.mono fun s hs => by
      change quadFun a b (quadRoot s) = _
      rw [hs, hW0, one_mul])
  have h8 : quadFun a b (quadRoot (4 * z / (1 + z) ^ 2)) =
      hygfCut a b (2 * b) (4 * z / (1 + z) ^ 2) := hall hs
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have h9 : 2 / (1 + (1 - z) / (1 + z)) = 1 + z := by
    have h10 : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by
      field_simp
      ring
    rw [h10, div_div_cancel₀ two_ne_zero]
  have h11 : (1 - (1 - z) / (1 + z)) / (1 + (1 - z) / (1 + z)) = z := by
    have h12 : 1 - (1 - z) / (1 + z) = z * (2 / (1 + z)) := by
      field_simp
      ring
    have h13 : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by
      field_simp
      ring
    rw [h12, h13, mul_div_cancel_right₀ _ (div_ne_zero two_ne_zero h1)]
  rw [← h8, hroot, quadFun, h9, h11, hygfCut_eq (half_ne_neg hb) hz2]

/-! ## The complete elliptic integral -/

/-- The complete elliptic integral of the first kind,
`K(k) = ∫ t in 0..π/2, 1 / √(1 - k² sin² t)`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..π / 2, 1 / √(1 - k ^ 2 * Real.sin t ^ 2)

private theorem integral_sin_pow_two_mul (n : ℕ) :
    ((∫ t in (0 : ℝ)..π / 2, Real.sin t ^ (2 * n) : ℝ) : ℂ) = π / 2 * (⟪(1 / 2 : ℂ)⟫_n / n !) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h3 : (∫ t in (0 : ℝ)..π / 2, Real.sin t ^ (2 * (n + 1))) =
        (2 * n + 1) / (2 * n + 2) * ∫ t in (0 : ℝ)..π / 2, Real.sin t ^ (2 * n) := by
      have h := integral_sin_pow (a := 0) (b := π / 2) (n := 2 * n)
      rw [Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero,
        sub_zero, zero_div, zero_add] at h
      push_cast at h
      exact h
    rw [h3, Complex.ofReal_mul, ih, poch_succ, Nat.factorial_succ]
    push_cast
    have h4 : (2 * (n : ℂ) + 2) ≠ 0 := by
      rw [show 2 * (n : ℂ) + 2 = 2 * (n + 1) by ring]
      exact mul_ne_zero two_ne_zero h1
    field_simp
    ring

private theorem one_ne_neg_nat : ∀ k : ℕ, (1 : ℂ) ≠ -k := fun k hk => by
  have h : ((1 + k : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination hk
  exact absurd (Nat.cast_eq_zero.1 h) (by lia)

/-- The series `K(k) = (π/2) F(1/2, 1/2; 1; k²)` for `0 ≤ k < 1`. -/
theorem ellipticK_eq {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    (ellipticK k : ℂ) = π / 2 * hypergeometric (1 / 2) (1 / 2) 1 ((k : ℂ) ^ 2) := by
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have hn : ‖((k ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
    exact hk2
  have hb := (hasSum_one_sub_cpow_neg (1 / 2) hn).summable.norm
  have hle : ∀ t : ℝ, 0 ≤ k ^ 2 * Real.sin t ^ 2 ∧ k ^ 2 * Real.sin t ^ 2 ≤ k ^ 2 := fun t =>
    ⟨by positivity, mul_le_of_le_one_right (sq_nonneg k) (Real.sin_sq_le_one t)⟩
  have key : HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..π / 2,
      ⟪(1 / 2 : ℂ)⟫_n / n ! * ((k ^ 2 * Real.sin t ^ 2 : ℝ) : ℂ) ^ n)
      (∫ t in (0 : ℝ)..π / 2, ((1 / √(1 - k ^ 2 * Real.sin t ^ 2) : ℝ) : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖⟪(1 / 2 : ℂ)⟫_n / n ! * ((k ^ 2 : ℝ) : ℂ) ^ n‖) (fun n => ?_)
      (fun n => ae_of_all _ fun t _ => ?_) (ae_of_all _ fun t _ => hb) intervalIntegrable_const
      (ae_of_all _ fun t _ => ?_)
    · have hc : Continuous fun t : ℝ => ((k ^ 2 * Real.sin t ^ 2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (by fun_prop)
      exact (continuous_const.mul (hc.pow n)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hle t).1, Real.norm_of_nonneg (sq_nonneg k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hle t).1 (hle t).2 n) (norm_nonneg _)
    · have hx : ‖((k ^ 2 * Real.sin t ^ 2 : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hle t).1]
        exact (hle t).2.trans_lt hk2
      have hp : 0 ≤ 1 - k ^ 2 * Real.sin t ^ 2 := by linarith [(hle t).2]
      have h := hasSum_one_sub_cpow_neg (1 / 2) hx
      have e : (1 - ((k ^ 2 * Real.sin t ^ 2 : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) =
          ((1 / √(1 - k ^ 2 * Real.sin t ^ 2) : ℝ) : ℂ) := by
        have e0 : 1 / √(1 - k ^ 2 * Real.sin t ^ 2) =
            (1 - k ^ 2 * Real.sin t ^ 2) ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hp, ← Real.sqrt_eq_rpow, one_div]
        rw [e0, Complex.ofReal_cpow hp, Complex.ofReal_sub, Complex.ofReal_one]
        congr 1
        norm_num
      rwa [e] at h
  rw [intervalIntegral.integral_ofReal] at key
  rw [ellipticK]
  have hF := (hasSum_hygfCoeff (1 / 2) (1 / 2) one_ne_neg_nat
    (z := (k : ℂ) ^ 2) (by simpa using hn)).mul_left ((π : ℂ) / 2)
  refine key.unique (hF.congr_fun fun n => ?_)
  have e1 : ∀ t : ℝ, ⟪(1 / 2 : ℂ)⟫_n / n ! * ((k ^ 2 * Real.sin t ^ 2 : ℝ) : ℂ) ^ n =
      ⟪(1 / 2 : ℂ)⟫_n / n ! * ((k : ℂ) ^ 2) ^ n * ((Real.sin t ^ (2 * n) : ℝ) : ℂ) := fun t => by
    rw [pow_mul (Real.sin t) 2 n, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow _ n,
      mul_pow, mul_assoc]
  rw [intervalIntegral.integral_congr fun t _ => e1 t, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_sin_pow_two_mul, hygfCoeff]
  have e2 : ⟪(1 : ℂ)⟫_n = n ! := ascPochhammer_eval_one ℂ n
  rw [e2]
  have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

private theorem hygf_half_landen {k : ℂ} (hk : ‖k‖ < 1) :
    hygfCut (1 / 2) (1 / 2) 1 (4 * k / (1 + k) ^ 2) =
      (1 + k) * hygfCut (1 / 2) (1 / 2) 1 (k ^ 2) := by
  have hk2 : ‖k ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hk two_ne_zero
  have e : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  have h := (hygf_quadratic (1 / 2) (b := 1 / 2) (by rw [e]; exact one_ne_neg_nat) hk).2
  rw [e, Complex.cpow_one, sub_self, zero_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at h
  rw [h, hygfCut_eq one_ne_neg_nat hk2]

/-- The value `F(1/2, 1/2; 1; 1 - β²/α²) / α`, which the step to the two means does not change. -/
private noncomputable def agmFun (α β : ℝ) : ℂ :=
  hygfCut (1 / 2) (1 / 2) 1 ((1 - (β / α) ^ 2 : ℝ) : ℂ) / α

private theorem agmFun_step {α β : ℝ} (hβ : 0 < β) (h : β ≤ α) :
    agmFun ((α + β) / 2) (√(β * α)) = agmFun α β := by
  have hα : 0 < α := hβ.trans_le h
  have hs : α + β ≠ 0 := by positivity
  set k : ℝ := (α - β) / (α + β) with hkdef
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by positivity)
  have hk1 : k < 1 := by
    rw [hkdef, div_lt_one (by positivity)]
    linarith
  have hk : ‖(k : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hk0]
  have e0 : 1 + k = 2 * α / (α + β) := by
    rw [hkdef]
    field_simp
    ring
  have e1 : 1 - (β / α) ^ 2 = 4 * k / (1 + k) ^ 2 := by
    rw [e0, hkdef]
    field_simp
    ring
  have e2 : 1 - (√(β * α) / ((α + β) / 2)) ^ 2 = k ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), hkdef]
    field_simp
    ring
  have hL := hygf_half_landen hk
  have e3 : ((1 - (β / α) ^ 2 : ℝ) : ℂ) = 4 * k / (1 + k) ^ 2 := by
    rw [e1]
    push_cast
    rfl
  have e4 : (1 : ℂ) + k = 2 * α / (α + β) := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) e0
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hs' : (α : ℂ) + β ≠ 0 := by exact_mod_cast hs
  rw [agmFun, agmFun, e2, e3, hL, e4]
  push_cast
  field_simp

private theorem agmFun_agmSequences {β : NNReal} (hβ : 0 < β) (h1 : β ≤ 1) (n : ℕ) :
    0 < (NNReal.agmSequences β 1 n).1 ∧
    agmFun (NNReal.agmSequences β 1 n).2 (NNReal.agmSequences β 1 n).1 = agmFun 1 β := by
  induction n with
  | zero =>
    refine ⟨by simpa using hβ, ?_⟩
    have h := agmFun_step (α := 1) (β := β) (by exact_mod_cast hβ) (by exact_mod_cast h1)
    rw [← h, NNReal.agmSequences_zero]
    push_cast
    rw [add_comm]
  | succ n ih =>
    have h2 := NNReal.agmSequences_fst_le_snd (x := β) (y := 1) n n
    have h := agmFun_step (α := (NNReal.agmSequences β 1 n).2) (β := (NNReal.agmSequences β 1 n).1)
      (by exact_mod_cast ih.1) (by exact_mod_cast h2)
    rw [NNReal.agmSequences_succ']
    refine ⟨NNReal.sqrt_pos.2 (mul_pos ih.1 (ih.1.trans_le h2)), ?_⟩
    rw [← ih.2, ← h]
    push_cast
    rw [add_comm]

/-- **Landen's transformation.** For `0 ≤ k < 1`, `K(2√k / (1 + k)) = (1 + k) K(k)`. With
`k' = √(1 - k²)` and the arithmetic-geometric mean `M`, `K(k) = π / (2 M(1, k'))`. -/
@[book "cor:hygf-landen"]
theorem hygf_landen {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    ellipticK (2 * √k / (1 + k)) = (1 + k) * ellipticK k ∧
    ellipticK k = π / (2 * NNReal.agm 1 (Real.toNNReal (√(1 - k ^ 2)))) := by
  have hk : ‖(k : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have hnk2 : ‖(k : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hk two_ne_zero
  constructor
  · have hs0 := Real.sqrt_nonneg k
    have hs2 := Real.sq_sqrt h0
    have hs1 : √k < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact h1
    have hl0 : 0 ≤ 2 * √k / (1 + k) := by positivity
    have hl1 : 2 * √k / (1 + k) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_pos (sub_pos.2 hs1)]
    have e : ((2 * √k / (1 + k) : ℝ) : ℂ) ^ 2 = 4 * k / (1 + k) ^ 2 := by
      have h : (2 * √k / (1 + k)) ^ 2 = 4 * k / (1 + k) ^ 2 := by
        rw [div_pow, mul_pow, hs2]
        ring
      rw [← Complex.ofReal_pow, h]
      push_cast
      rfl
    have hn : ‖((2 * √k / (1 + k) : ℝ) : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl0]
      exact pow_lt_one₀ hl0 hl1 two_ne_zero
    have h : (ellipticK (2 * √k / (1 + k)) : ℂ) = ((1 + k) * ellipticK k : ℝ) := by
      rw [ellipticK_eq hl0 hl1, ← hygfCut_eq one_ne_neg_nat hn, e, hygf_half_landen hk,
        hygfCut_eq one_ne_neg_nat hnk2, Complex.ofReal_mul, ellipticK_eq h0 h1]
      push_cast
      ring
    exact_mod_cast h
  · have hp : 0 < 1 - k ^ 2 := by linarith
    set β : NNReal := Real.toNNReal (√(1 - k ^ 2)) with hβdef
    have hβ : 0 < β := Real.toNNReal_pos.2 (Real.sqrt_pos.2 hp)
    have hβc : (β : ℝ) = √(1 - k ^ 2) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
    have hβ1 : β ≤ 1 := by
      rw [← NNReal.coe_le_coe, hβc, NNReal.coe_one, Real.sqrt_le_one]
      linarith [sq_nonneg k]
    set M : ℝ := (NNReal.agm β 1 : ℝ) with hM
    have hM0 : 0 < M := by exact_mod_cast NNReal.agm_pos hβ one_pos
    have t1 : Tendsto (fun n => ((NNReal.agmSequences β 1 n).1 : ℝ)) atTop (𝓝 M) :=
      (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_fst_agm)
    have t2 : Tendsto (fun n => ((NNReal.agmSequences β 1 n).2 : ℝ)) atTop (𝓝 M) :=
      (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_snd_agm)
    have t3 : Tendsto (fun n => ((1 - (((NNReal.agmSequences β 1 n).1 : ℝ) /
        (NNReal.agmSequences β 1 n).2) ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto _).comp
        (((t1.div t2 hM0.ne').pow 2).const_sub 1)
      rwa [div_self hM0.ne', one_pow, sub_self, Complex.ofReal_zero] at h
    have hc0 : Tendsto (hygfCut (1 / 2) (1 / 2) 1) (𝓝 0) (𝓝 1) := by
      have h := ((differentiableOn_hygfCut (1 / 2) (1 / 2) one_ne_neg_nat).continuousOn.continuousAt
        (isOpen_cutPlane.mem_nhds zero_mem_cutPlane)).tendsto
      rwa [hygfCut_zero _ _ one_ne_neg_nat] at h
    have t4 := (hc0.comp t3).div ((Complex.continuous_ofReal.tendsto _).comp t2)
      (by exact_mod_cast hM0.ne' : (M : ℂ) ≠ 0)
    have t5 : agmFun 1 β = 1 / (M : ℂ) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
        (agmFun_agmSequences hβ hβ1 n).2.symm) t4
    have e : ((1 - ((β : ℝ) / 1) ^ 2 : ℝ) : ℂ) = (k : ℂ) ^ 2 := by
      rw [hβc, div_one, Real.sq_sqrt hp.le, sub_sub_cancel, Complex.ofReal_pow]
    rw [agmFun, e, Complex.ofReal_one, div_one] at t5
    have h : (ellipticK k : ℂ) = ((π / (2 * M) : ℝ) : ℂ) := by
      rw [ellipticK_eq h0 h1, ← hygfCut_eq one_ne_neg_nat hnk2, t5]
      push_cast
      rw [div_mul_div_comm, mul_one]
    rw [NNReal.agm_comm, ← hM]
    exact_mod_cast h

end Math3.N23
