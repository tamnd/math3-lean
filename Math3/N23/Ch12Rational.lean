/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Math3.Core

/-!
# N23 Chapter 12: Extreme polynomials, the mean and rational functions

More statements of Chapter 12 of N23 Special Functions, Asymptotics and Approximation: the growth of
a polynomial outside the interval, the criterion for the best approximation in the mean, the type of
a rational function, and Newman's theorem on the approximation of `|x|`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial

/-! ## Growth outside the interval -/

/-- The iterated derivatives of a product of factors `X - a` with `a ≤ x` are not negative at `x`.
This is the induction step. -/
theorem eval_iterate_derivative_X_sub_C_mul_nonneg {x a : ℝ} (ha : a ≤ x) {P : ℝ[X]}
    (hP : ∀ k, 0 ≤ (derivative^[k] P).eval x) (k : ℕ) :
    0 ≤ (derivative^[k] ((X - C a) * P)).eval x := by
  have key : ∀ k, derivative^[k] ((X - C a) * P) =
      (X - C a) * derivative^[k] P + (k : ℝ[X]) * derivative^[k - 1] P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      cases k with
      | zero => simp [add_comm]
      | succ k =>
        simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
          sub_zero, one_mul, derivative_natCast, zero_mul, zero_add, Nat.add_sub_cancel,
          Function.iterate_succ_apply']
        push_cast
        ring
  rw [key]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_natCast]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 ha) (hP k)) (mul_nonneg k.cast_nonneg (hP _))

/-- The iterated derivatives of `∏ (X - a_j)` with `a_j ≤ x` are not negative at `x`. -/
theorem eval_iterate_derivative_prod_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ} {x : ℝ}
    (ha : ∀ j ∈ s, a j ≤ x) (k : ℕ) :
    0 ≤ (derivative^[k] (∏ j ∈ s, (X - C (a j)))).eval x := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [Function.iterate_succ_apply]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact eval_iterate_derivative_X_sub_C_mul_nonneg (ha i (Finset.mem_insert_self i s))
      (fun k => ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) k) k

open Chebyshev in
/-- The case `x ≥ 1` of the theorem on the growth outside the interval. -/
theorem norm_iterate_derivative_eval_le_of_one_le {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ n)
    (hb : ∀ i ≤ n, ‖p.eval (node n i : ℂ)‖ ≤ 1) (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(derivative^[k] p).eval (x : ℂ)‖ ≤ (derivative^[k] (T ℝ n)).eval x := by
  set s := Finset.range (n + 1) with hs
  set ℓ : ℕ → ℝ[X] := Lagrange.basis s (node n) with hℓ
  have hinj : InjOn (node n) s := (strictAntiOn_node n).injOn
  have hlt {q : ℕ} : q ∈ s ↔ q ≤ n := by rw [hs, Finset.mem_range, Nat.lt_succ_iff]
  -- the sign of the derivatives of the basis polynomials
  have hsign (i : ℕ) (hi : i ∈ s) : 0 ≤ (-1) ^ i * (derivative^[k] (ℓ i)).eval x := by
    have h1 : ℓ i = C (∏ j ∈ s.erase i, (node n i - node n j))⁻¹ *
        ∏ j ∈ s.erase i, (X - C (node n j)) := by
      rw [hℓ, Lagrange.basis, ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [h1, iterate_derivative_C_mul, eval_mul, eval_C, ← mul_assoc]
    refine mul_nonneg ?_ (eval_iterate_derivative_prod_nonneg _
      (fun j _ => node_mem_Icc.2.trans hx) k)
    have h2 := (inv_pos.2 (zero_lt_prod_node_sub_node (hlt.1 hi))).le
    rwa [mul_inv, ← inv_pow, inv_neg_one] at h2
  have habs (i : ℕ) (hi : i ∈ s) :
      |(derivative^[k] (ℓ i)).eval x| = (-1) ^ i * (derivative^[k] (ℓ i)).eval x := by
    rw [← abs_of_nonneg (hsign i hi), abs_mul, abs_neg_one_pow, one_mul]
  -- the Chebyshev polynomial
  have hT : (derivative^[k] (T ℝ n)).eval x =
      ∑ i ∈ s, (-1) ^ i * (derivative^[k] (ℓ i)).eval x := by
    have h1 : (T ℝ n).degree < s.card := by
      rw [hs, Finset.card_range]
      refine lt_of_le_of_lt (b := (n : WithBot ℕ)) (by simp) ?_
      exact_mod_cast n.lt_succ_self
    conv_lhs => rw [Lagrange.eq_interpolate hinj h1, Lagrange.interpolate_apply]
    rw [iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C,
      eval_T_real_node (Finset.mem_Iic.2 (hlt.1 hi))]
  -- the polynomial `p`
  have hinj' : InjOn (fun i => (node n i : ℂ)) s := fun i hi j hj hij =>
    hinj hi hj (Complex.ofReal_injective hij)
  have hbasis (i : ℕ) : Lagrange.basis s (fun i => (node n i : ℂ)) i =
      (ℓ i).map Complex.ofRealHom := by
    rw [hℓ, Lagrange.basis, Lagrange.basis, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
  have hP : (derivative^[k] p).eval (x : ℂ) =
      ∑ i ∈ s, p.eval (node n i : ℂ) * ((derivative^[k] (ℓ i)).eval x : ℝ) := by
    have h1 : p.degree < s.card := by
      rw [hs, Finset.card_range]
      refine lt_of_le_of_lt hp ?_
      exact_mod_cast n.lt_succ_self
    conv_lhs => rw [Lagrange.eq_interpolate hinj' h1, Lagrange.interpolate_apply]
    rw [iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, hbasis, iterate_derivative_map]
    congr 1
    exact eval_map_apply Complex.ofRealHom x
  rw [hP, hT]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs i hi]
  exact mul_le_of_le_one_left (hsign i hi) (hb i (hlt.1 hi))

/-- The iterated derivatives of `p(-X)`. -/
theorem iterate_derivative_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    derivative^[k] (p.comp (-X)) = (-1) ^ k * (derivative^[k] p).comp (-X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have : ((-1 : R[X]) ^ k) = C ((-1) ^ k) := by simp
    rw [this, derivative_C_mul, derivative_comp, derivative_neg, derivative_X, ← this, pow_succ]
    ring

open Chebyshev in
/-- **Growth outside the interval.** Let `n ≥ 1`, and let `p` be a polynomial of degree at most `n`
with real or complex coefficients and `|p(ξ_i)| ≤ 1` at the points `ξ_i = cos (iπ/n)`,
`0 ≤ i ≤ n`. Then `|p^(k)(x)| ≤ |T_n^(k)(x)|` for all real `x` with `|x| ≥ 1` and all `k ≥ 0`. -/
@[book "thm:chba-growth"]
theorem norm_iterate_derivative_eval_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.degree ≤ n)
    (hb : ∀ i ≤ n, ‖p.eval (Real.cos (i * Real.pi / n) : ℂ)‖ ≤ 1) (k : ℕ) {x : ℝ}
    (hx : 1 ≤ |x|) :
    ‖(derivative^[k] p).eval (x : ℂ)‖ ≤ |(derivative^[k] (T ℝ n)).eval x| := by
  rcases le_abs'.1 hx with h | h
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
    have hb' (i : ℕ) (hi : i ≤ n) : ‖(p.comp (-X)).eval (node n i : ℂ)‖ ≤ 1 := by
      have h1 : -(node n i : ℂ) = (Real.cos ((n - i : ℕ) * Real.pi / n) : ℂ) := by
        rw [← Complex.ofReal_neg, node, ← Real.cos_pi_sub, Nat.cast_sub hi]
        congr 2
        field_simp
      rw [eval_comp, eval_neg, eval_X, h1]
      exact hb _ (Nat.sub_le n i)
    have h1 := norm_iterate_derivative_eval_le_of_one_le
      (by rw [degree_comp_neg_X]; exact hp) hb' k (x := -x) (by linarith)
    have h2 : (T ℝ n).comp (-X) = C ((-1 : ℝ) ^ n) * T ℝ n := by
      refine Polynomial.funext fun y => ?_
      rw [eval_comp, eval_neg, eval_X, T_eval_neg, eval_mul, eval_C]
      simp
    have h3 : (derivative^[k] (T ℝ n)).eval (-x) =
        (-1) ^ k * (-1) ^ n * (derivative^[k] (T ℝ n)).eval x := by
      have h4 := congrArg (eval x) (iterate_derivative_comp_neg_X (T ℝ n) k)
      rw [h2, iterate_derivative_C_mul, eval_mul, eval_C, eval_mul, eval_comp, eval_neg, eval_X]
        at h4
      have h5 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      have h6 : eval x ((-1 : ℝ[X]) ^ k) = (-1) ^ k := by simp
      rw [h6] at h4
      linear_combination (-(-1) ^ k) * h4 - (derivative^[k] (T ℝ n)).eval (-x) * h5
    rw [iterate_derivative_comp_neg_X, eval_mul, eval_comp, eval_neg, eval_X, norm_mul] at h1
    have h7 : ‖eval ((-x : ℝ) : ℂ) ((-1 : ℂ[X]) ^ k)‖ = 1 := by simp
    rw [h7, one_mul, Complex.ofReal_neg, neg_neg] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    rw [h3, abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, one_mul, one_mul]
  · exact (norm_iterate_derivative_eval_le_of_one_le hp hb k h).trans (le_abs_self _)

/-! ## Best approximation in the mean -/

section Mean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The derivative of `t ↦ |e - t q|` at `t = 0` from the right. -/
noncomputable def meanSlope (e q : ℝ) : ℝ := if e = 0 then |q| else -(q * SignType.sign e)

theorem abs_add_meanSlope_le (e q : ℝ) : |e| + meanSlope e q ≤ |e - q| := by
  unfold meanSlope
  rcases lt_trichotomy e 0 with h | rfl | h
  · rw [ite_eq_right h.ne, abs_of_neg h, sign_neg h]
    simp only [SignType.coe_neg_one]
    linarith [neg_abs_le (e - q)]
  · simp
  · rw [ite_eq_right h.ne', abs_of_pos h, sign_pos h]
    simp only [SignType.coe_one]
    linarith [le_abs_self (e - q)]

theorem abs_meanSlope_le (e q : ℝ) : |meanSlope e q| ≤ |q| := by
  unfold meanSlope
  rcases lt_trichotomy e 0 with h | rfl | h
  · simp [h.ne, sign_neg h]
  · simp
  · simp [h.ne', sign_pos h]

theorem tendsto_meanSlope (e q : ℝ) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (|e - 1 / ((m : ℝ) + 1) * q| - |e|)) atTop
      (𝓝 (meanSlope e q)) := by
  have h0 : Tendsto (fun m : ℕ => e - 1 / ((m : ℝ) + 1) * q) atTop (𝓝 e) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const q
    simpa using tendsto_const_nhds.sub h1
  refine tendsto_const_nhds.congr' ?_
  have hm (m : ℕ) : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold meanSlope
  rcases lt_trichotomy e 0 with h | rfl | h
  · filter_upwards [h0.eventually_lt_const h] with m hm'
    rw [ite_eq_right h.ne, abs_of_neg h, abs_of_neg hm', sign_neg h]
    simp only [SignType.coe_neg_one]
    field_simp [hm m]
    ring
  · refine Eventually.of_forall fun m => ?_
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h2 : |0 - 1 / ((m : ℝ) + 1) * q| = 1 / ((m : ℝ) + 1) * |q| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos h1]
    simp only [ite_eq_left, h2, abs_zero, sub_zero]
    field_simp [hm m]
  · filter_upwards [h0.eventually_const_lt h] with m hm'
    rw [ite_eq_right h.ne', abs_of_pos h, abs_of_pos hm', sign_pos h]
    simp only [SignType.coe_one]
    field_simp [hm m]
    ring

theorem integral_meanSlope {e q : α → ℝ} (he : Integrable e μ) (hq : Integrable q μ) :
    Integrable (fun x => meanSlope (e x) (q x)) μ ∧
      ∫ x, meanSlope (e x) (q x) ∂μ =
        -∫ x, q x * SignType.sign (e x) ∂μ + ∫ x in {x | e x = 0}, |q x| ∂μ := by
  have hZ : NullMeasurableSet {x | e x = 0} μ :=
    he.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const
  have hs : AEStronglyMeasurable (fun x => ((SignType.sign (e x) : SignType) : ℝ)) μ := by
    have h1 : Measurable fun r : ℝ => ((SignType.sign r : SignType) : ℝ) := by
      have h2 : (fun r : ℝ => ((SignType.sign r : SignType) : ℝ)) =
          fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
        funext r
        rcases lt_trichotomy r 0 with h | h | h
        · simp [h, h.le]
        · simp [h]
        · simp [h]
      rw [h2]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact (h1.comp_aemeasurable he.aemeasurable).aestronglyMeasurable
  have h1 : Integrable (fun x => q x * SignType.sign (e x)) μ := by
    refine hq.mono (hq.aestronglyMeasurable.mul hs) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases lt_trichotomy (e x) 0 with h | h | h <;> simp [h]
  have h2 : Integrable ({x | e x = 0}.indicator fun x => |q x|) μ := hq.abs.indicator₀ hZ
  have h3 : (fun x => meanSlope (e x) (q x)) =
      fun x => -(q x * SignType.sign (e x)) + {x | e x = 0}.indicator (fun x => |q x|) x := by
    funext x
    by_cases h : e x = 0
    · simp [meanSlope, h]
    · simp [meanSlope, h]
  rw [h3]
  refine ⟨h1.neg.add h2, ?_⟩
  rw [← integral_neg, ← integral_indicator₀ hZ]
  exact integral_add h1.neg h2

/-- **Best approximation in the mean.** Let `V` be a linear subspace of `L^1[-1, 1]`, let
`f ∈ L^1[-1, 1]` and `p ∈ V`. Then `‖f - p‖₁ ≤ ‖f - u‖₁` for all `u ∈ V` if and only if
`|∫ q sgn(f - p) dx| ≤ ∫_{f = p} |q| dx` for all `q ∈ V`. Here the interval is replaced by any space
with a measure `μ`; for the statement of the book take the Lebesgue measure on `[-1, 1]`. -/
@[book "thm:chba-mean"]
theorem mean_criterion {V : Submodule ℝ (α →₁[μ] ℝ)} {f p : α →₁[μ] ℝ} (hp : p ∈ V) :
    (∀ u ∈ V, ‖f - p‖ ≤ ‖f - u‖) ↔
      ∀ q ∈ V, |∫ x, q x * SignType.sign (f x - p x) ∂μ| ≤ ∫ x in {x | f x = p x}, |q x| ∂μ := by
  have hZ : {x | f x = p x} = {x | f x - p x = 0} := by
    ext x
    exact sub_eq_zero.symm
  rw [hZ]
  have hfi (g : α →₁[μ] ℝ) : Integrable g μ := L1.integrable_coeFn g
  have he : Integrable (fun x => f x - p x) μ := (hfi f).sub (hfi p)
  have hn1 : ‖f - p‖ = ∫ x, |f x - p x| ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f p] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  constructor
  · intro h
    have key (q : α →₁[μ] ℝ) (hq : q ∈ V) : 0 ≤ ∫ x, meanSlope (f x - p x) (q x) ∂μ := by
      have hlim : Tendsto (fun m : ℕ => ∫ x, ((m : ℝ) + 1) *
          (|f x - p x - 1 / ((m : ℝ) + 1) * q x| - |f x - p x|) ∂μ) atTop
          (𝓝 (∫ x, meanSlope (f x - p x) (q x) ∂μ)) := by
        have hint (m : ℕ) : Integrable (fun x => ((m : ℝ) + 1) *
            (|f x - p x - 1 / ((m : ℝ) + 1) * q x| - |f x - p x|)) μ :=
          (((he.sub ((hfi q).const_mul _)).abs.sub he.abs).const_mul _)
        refine tendsto_integral_of_dominated_convergence (fun x => |q x|)
          (fun m => (hint m).aestronglyMeasurable) (hfi q).abs (fun m => ?_)
          (Eventually.of_forall fun x => tendsto_meanSlope _ _)
        refine Eventually.of_forall fun x => ?_
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm]
        have h1 := abs_abs_sub_abs_le (f x - p x - 1 / ((m : ℝ) + 1) * q x) (f x - p x)
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (one_div_pos.2 hm)] at h1
        calc ((m : ℝ) + 1) * |(|f x - p x - 1 / ((m : ℝ) + 1) * q x| - |f x - p x|)|
            ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * |q x|) := mul_le_mul_of_nonneg_left h1 hm.le
          _ = |q x| := by field_simp
      refine ge_of_tendsto' hlim fun m => ?_
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsplit : ∫ x, (|f x - p x - 1 / ((m : ℝ) + 1) * q x| - |f x - p x|) ∂μ =
          ∫ x, |f x - p x - 1 / ((m : ℝ) + 1) * q x| ∂μ - ∫ x, |f x - p x| ∂μ :=
        integral_sub (he.sub ((hfi q).const_mul _)).abs he.abs
      rw [integral_const_mul, hsplit, ← hn1]
      refine mul_nonneg hm.le (sub_nonneg.2 ?_)
      refine (h (p + (1 / ((m : ℝ) + 1)) • q) (V.add_mem hp (V.smul_mem _ hq))).trans_eq ?_
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (p + (1 / ((m : ℝ) + 1)) • q),
        Lp.coeFn_add p ((1 / ((m : ℝ) + 1)) • q), Lp.coeFn_smul (1 / ((m : ℝ) + 1)) q]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        sub_sub]
    intro q hq
    have h1 := key q hq
    have h2 := key (-q) (V.neg_mem hq)
    rw [(integral_meanSlope he (hfi q)).2] at h1
    rw [(integral_meanSlope he (hfi (-q))).2] at h2
    have h3 : ∫ x, (-q : α →₁[μ] ℝ) x * SignType.sign (f x - p x) ∂μ =
        -∫ x, q x * SignType.sign (f x - p x) ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg q] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    have h4 : ∫ x in {x | f x - p x = 0}, |(-q : α →₁[μ] ℝ) x| ∂μ =
        ∫ x in {x | f x - p x = 0}, |q x| ∂μ := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Lp.coeFn_neg q] with x hx
      rw [hx, Pi.neg_apply, abs_neg]
    rw [h3, h4] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h u hu
    have hq := V.sub_mem hu hp
    have h1 := (abs_le.1 (h _ hq)).2
    obtain ⟨hint, h2⟩ := integral_meanSlope he (hfi (u - p))
    have h3 : ‖f - u‖ = ∫ x, |f x - p x - (u - p : α →₁[μ] ℝ) x| ∂μ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f u, Lp.coeFn_sub u p] with x h1 h2
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, sub_sub_sub_cancel_right]
    rw [hn1, h3]
    have h4 : ∫ x, (|f x - p x| + meanSlope (f x - p x) ((u - p : α →₁[μ] ℝ) x)) ∂μ ≤
        ∫ x, |f x - p x - (u - p : α →₁[μ] ℝ) x| ∂μ :=
      integral_mono (he.abs.add hint) (he.sub (hfi _)).abs fun x => abs_add_meanSlope_le _ _
    rw [integral_add he.abs hint, h2] at h4
    linarith

end Mean

/-! ## Rational functions -/

/-- Let `m, n ≥ 0`. A rational function `r` has the *type* `(m, n)` if `r = p / q` with real
polynomials `p` of degree at most `m` and `q ≠ 0` of degree at most `n`. -/
@[book "def:chba-type"]
def HasRationalType (m n : ℕ) (r : RatFunc ℝ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧
    r = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q

/-- The number `ξ = e ^ (-1/√n)`. -/
noncomputable def newmanXi (n : ℕ) : ℝ := Real.exp (-(1 / √n))

/-- Newman's polynomial `p(x) = ∏_{k=1}^{n-1} (x + ξ^k)`. -/
noncomputable def newmanPoly (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range (n - 1), (X + C (newmanXi n ^ (k + 1)))

/-- The numerator `x (p(x) - p(-x))` of Newman's function. -/
noncomputable def newmanNum (n : ℕ) : ℝ[X] := X * (newmanPoly n - (newmanPoly n).comp (-X))

/-- The denominator `p(x) + p(-x)` of Newman's function. -/
noncomputable def newmanDen (n : ℕ) : ℝ[X] := newmanPoly n + (newmanPoly n).comp (-X)

theorem newmanXi_pos (n : ℕ) : 0 < newmanXi n := Real.exp_pos _

theorem eval_newmanPoly (n : ℕ) (x : ℝ) :
    (newmanPoly n).eval x = ∏ k ∈ Finset.range (n - 1), (x + newmanXi n ^ (k + 1)) := by
  simp [newmanPoly, eval_prod]

theorem natDegree_newmanPoly (n : ℕ) : (newmanPoly n).natDegree = n - 1 := by
  rw [newmanPoly, natDegree_prod_of_monic _ _ fun k _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem eval_newmanPoly_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < (newmanPoly n).eval x := by
  rw [eval_newmanPoly]
  exact Finset.prod_pos fun k _ => add_pos_of_nonneg_of_pos hx (pow_pos (newmanXi_pos n) _)

theorem abs_eval_newmanPoly_neg (n : ℕ) (x : ℝ) :
    |(newmanPoly n).eval (-x)| = ∏ k ∈ Finset.range (n - 1), |newmanXi n ^ (k + 1) - x| := by
  rw [eval_newmanPoly, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ => by rw [neg_add_eq_sub]

/-- For `x > 0` the value `p(-x)` is smaller than `p(x)`. The factor 1 is needed for `n = 1`, where
`p = 1`. -/
theorem abs_eval_newmanPoly_neg_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(newmanPoly n).eval (-x)| ≤ (newmanPoly n).eval x := by
  rw [abs_eval_newmanPoly_neg, eval_newmanPoly]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
  have := pow_pos (newmanXi_pos n) (k + 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `(1 - t)/(1 + t) ≤ e ^ (-2t)` for `0 ≤ t < 1`. -/
theorem one_sub_div_one_add_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (1 - t) / (1 + t) ≤ Real.exp (-(2 * t)) := by
  have h2 : 0 < 1 - t := by linarith
  have h3 : 0 < 1 + t := by linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h4 := le_hasSum hs 0 fun j _ => by positivity
  have h5 : 2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by simpa using h4
  rw [← Real.log_div h3.ne' h2.ne', Real.le_log_iff_exp_le (div_pos h3 h2)] at h5
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (Real.exp_pos _) h5

/-- The estimate of the sum in Newman's proof: `√n ≤ 2 ∑_{i=1}^{n-1} ξ^i` for `n ≥ 5`. -/
theorem sqrt_le_two_mul_sum_newmanXi {n : ℕ} (hn : 5 ≤ n) :
    √n ≤ 2 * ∑ i ∈ Finset.range (n - 1), newmanXi n ^ (i + 1) := by
  set s : ℝ := √n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have hs5 : (5 : ℝ) ≤ s ^ 2 := by rw [hs2]; exact_mod_cast hn
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hslow : 2.236 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  set u : ℝ := 1 / s with hu
  have hus : u * s = 1 := by rw [hu]; field_simp
  have hupos : 0 < u := by positivity
  have huup : u ≤ 0.4473 := by nlinarith
  set ξ : ℝ := newmanXi n with hξ
  have hξu : ξ = Real.exp (-u) := rfl
  have hξpos : 0 < ξ := newmanXi_pos n
  have hξu1 : ξ * Real.exp u = 1 := by rw [hξu, ← Real.exp_add]; simp
  -- the power `ξ ^ (n - 1)`
  have hpow : ξ ^ (n - 1) = Real.exp (-(s - u)) := by
    rw [hξu, ← Real.exp_nat_mul, Nat.cast_sub (by lia), ← hs2]
    congr 1
    push_cast
    linear_combination (-s) * hus
  have hE : Real.exp (-(s - u)) ≤ 0.2763 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := s - u) (by linarith)
    have h2 : (3.62 : ℝ) ≤ Real.exp (s - u) := by nlinarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ h2
    norm_num
  have hexp : Real.exp u - 1 ≤ u + u ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u)
      (by rw [abs_of_pos hupos]; linarith))).2
    linarith
  have hexp0 : 0 < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hupos.ne']
  -- the geometric sum
  have hgeom : (∑ i ∈ Finset.range (n - 1), ξ ^ (i + 1)) * (Real.exp u - 1) = 1 - ξ ^ (n - 1) := by
    have h1 := geom_sum_mul ξ (n - 1)
    have h2 : ∑ i ∈ Finset.range (n - 1), ξ ^ (i + 1) =
        ξ * ∑ i ∈ Finset.range (n - 1), ξ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' _ _
    rw [h2]
    linear_combination (∑ i ∈ Finset.range (n - 1), ξ ^ i) * hξu1 - h1
  refine le_of_mul_le_mul_right ?_ hexp0
  rw [mul_assoc, hgeom, hpow]
  have h3 : s * (Real.exp u - 1) ≤ s * (u + u ^ 2) := mul_le_mul_of_nonneg_left hexp hs0
  have h4 : s * (u + u ^ 2) = 1 + u := by linear_combination (1 + u) * hus
  linarith

/-- The central estimate: `|p(-x)| ≤ e ^ (-√n) p(x)` for `ξ^n < x ≤ 1`. -/
theorem abs_eval_newmanPoly_neg_le_exp {n : ℕ} (hn : 5 ≤ n) {x : ℝ} (hx : newmanXi n ^ n < x)
    (hx1 : x ≤ 1) :
    |(newmanPoly n).eval (-x)| ≤ Real.exp (-√n) * (newmanPoly n).eval x := by
  set ξ : ℝ := newmanXi n with hξ
  have hξ0 : 0 < ξ := newmanXi_pos n
  have hn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast (by lia : 0 < n))
  have hξ1 : ξ < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hx0 : 0 < x := (pow_pos hξ0 n).trans hx
  have hanti := pow_right_strictAnti₀ hξ0 hξ1
  let g : ℕ → ℝ := fun i => (1 - ξ ^ (i + 1)) / (1 + ξ ^ (i + 1))
  have hpow1 (i : ℕ) : ξ ^ (i + 1) < 1 := pow_lt_one₀ hξ0.le hξ1 (Nat.succ_ne_zero i)
  have hg0 (i : ℕ) : 0 ≤ g i :=
    div_nonneg (by linarith [hpow1 i]) (by linarith [pow_pos hξ0 (i + 1)])
  have hgmono : Monotone g := by
    intro i j hij
    have h1 : ξ ^ (j + 1) ≤ ξ ^ (i + 1) := hanti.antitone (by lia)
    have h2 := pow_pos hξ0 (i + 1)
    have h3 := pow_pos hξ0 (j + 1)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  -- a quotient of two powers
  have hquot (a b : ℕ) (hab : a < b) :
      (ξ ^ a - ξ ^ b) / (ξ ^ a + ξ ^ b) = g (b - a - 1) := by
    have h1 : ξ ^ b = ξ ^ a * ξ ^ (b - a - 1 + 1) := by
      rw [← pow_add]
      congr 1
      lia
    have h2 := pow_pos hξ0 a
    have h3 := pow_pos hξ0 (b - a - 1 + 1)
    simp only [g]
    rw [h1, div_eq_div_iff (by positivity) (by positivity)]
    ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hx0 hx1 hξ0 hξ1
  have hjn : j < n := (hanti.lt_iff_gt).1 (hx.trans_le hj2)
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = j + m := ⟨n - 1 - j, by lia⟩
  -- the factors
  have hf1 (i : ℕ) (hi : i < j) :
      |ξ ^ (i + 1) - x| / (x + ξ ^ (i + 1)) ≤ g (j - 1 - i) := by
    have h1 : x ≤ ξ ^ (i + 1) := hj2.trans (hanti.antitone (by lia))
    have h2 := pow_pos hξ0 (i + 1)
    have h3 := pow_pos hξ0 (j + 1)
    have h4 := hquot (i + 1) (j + 1) (by lia)
    rw [show j + 1 - (i + 1) - 1 = j - 1 - i by lia] at h4
    rw [← h4, abs_of_nonneg (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hf2 (i : ℕ) :
      |ξ ^ (j + i + 1) - x| / (x + ξ ^ (j + i + 1)) ≤ g i := by
    have h1 : ξ ^ (j + i + 1) ≤ x := (hanti.antitone (by lia)).trans hj1.le
    have h2 := pow_pos hξ0 (j + i + 1)
    have h3 := pow_pos hξ0 j
    have h4 := hquot j (j + i + 1) (by lia)
    rw [show j + i + 1 - j - 1 = i by lia] at h4
    rw [← h4, abs_sub_comm, abs_of_nonneg (by linarith), div_le_div_iff₀ (by linarith)
      (by linarith)]
    nlinarith
  have hP := eval_newmanPoly_pos n hx0.le
  rw [← div_le_iff₀ hP, abs_eval_newmanPoly_neg, eval_newmanPoly, ← Finset.prod_div_distrib]
  have hq0 (i : ℕ) : 0 ≤ |ξ ^ (i + 1) - x| / (x + ξ ^ (i + 1)) :=
    div_nonneg (abs_nonneg _) (by linarith [pow_pos hξ0 (i + 1)])
  calc ∏ i ∈ Finset.range (n - 1), |ξ ^ (i + 1) - x| / (x + ξ ^ (i + 1))
      = (∏ i ∈ Finset.range j, |ξ ^ (i + 1) - x| / (x + ξ ^ (i + 1))) *
          ∏ i ∈ Finset.range m, |ξ ^ (j + i + 1) - x| / (x + ξ ^ (j + i + 1)) := by
        rw [hm, Finset.prod_range_add]
    _ ≤ (∏ i ∈ Finset.range j, g (j - 1 - i)) * ∏ i ∈ Finset.range m, g (j + i) := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => hq0 i) fun i hi =>
          hf1 i (Finset.mem_range.1 hi)) (Finset.prod_le_prod₀ (fun i _ => hq0 _) fun i _ =>
          (hf2 i).trans (hgmono (Nat.le_add_left i j)))
          (Finset.prod_nonneg fun i _ => hq0 _) (Finset.prod_nonneg fun i _ => hg0 _)
    _ = ∏ i ∈ Finset.range (n - 1), g i := by
        rw [Finset.prod_range_reflect, hm, Finset.prod_range_add]
    _ ≤ ∏ i ∈ Finset.range (n - 1), Real.exp (-(2 * ξ ^ (i + 1))) :=
        Finset.prod_le_prod₀ (fun i _ => hg0 i) fun i _ =>
          one_sub_div_one_add_le_exp (pow_pos hξ0 _).le (hpow1 i)
    _ = Real.exp (-(2 * ∑ i ∈ Finset.range (n - 1), ξ ^ (i + 1))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
    _ ≤ Real.exp (-√n) := Real.exp_le_exp.2 (neg_le_neg (sqrt_le_two_mul_sum_newmanXi hn))

/-- **Newman's theorem.** Let `n ≥ 5`, `ξ = e ^ (-1/√n)`, `p(x) = ∏_{k=1}^{n-1} (x + ξ^k)` and
`r(x) = x (p(x) - p(-x)) / (p(x) + p(-x))`. Then `r` is a rational function of the type `(n, n)`
without a pole on `ℝ`, and `| |x| - r(x) | ≤ 3 e ^ (-√n)` for `-1 ≤ x ≤ 1`. -/
@[book "thm:chba-newman"]
theorem newman {n : ℕ} (hn : 5 ≤ n) :
    HasRationalType n n (algebraMap ℝ[X] (RatFunc ℝ) (newmanNum n) /
        algebraMap ℝ[X] (RatFunc ℝ) (newmanDen n)) ∧
      (∀ x : ℝ, (newmanDen n).eval x ≠ 0) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        |(|x| - (newmanNum n).eval x / (newmanDen n).eval x)| ≤ 3 * Real.exp (-√n) := by
  have hnum (x : ℝ) : (newmanNum n).eval x =
      x * ((newmanPoly n).eval x - (newmanPoly n).eval (-x)) := by
    simp [newmanNum, eval_comp]
  have hden (x : ℝ) : (newmanDen n).eval x =
      (newmanPoly n).eval x + (newmanPoly n).eval (-x) := by
    simp [newmanDen, eval_comp]
  have hnumneg (x : ℝ) : (newmanNum n).eval (-x) = (newmanNum n).eval x := by
    rw [hnum, hnum, neg_neg]
    ring
  have hdenneg (x : ℝ) : (newmanDen n).eval (-x) = (newmanDen n).eval x := by
    rw [hden, hden, neg_neg, add_comm]
  -- the denominator is positive for `x ≥ 0`
  have hdenpos (x : ℝ) (hx : 0 ≤ x) : 0 < (newmanDen n).eval x := by
    rw [hden]
    rcases hx.eq_or_lt with rfl | hx
    · rw [neg_zero]
      have := eval_newmanPoly_pos n le_rfl
      linarith
    · have h1 : |(newmanPoly n).eval (-x)| < (newmanPoly n).eval x := by
        by_cases h0 : ∃ k ∈ Finset.range (n - 1), newmanXi n ^ (k + 1) = x
        · obtain ⟨k, hk, hkx⟩ := h0
          rw [abs_eval_newmanPoly_neg, Finset.prod_eq_zero hk (by rw [hkx, sub_self, abs_zero])]
          exact eval_newmanPoly_pos n hx.le
        · rw [abs_eval_newmanPoly_neg, eval_newmanPoly]
          refine Finset.prod_lt_prod_of_nonempty₀
            (fun k hk => abs_pos.2 (sub_ne_zero.2 fun h => h0 ⟨k, hk, h⟩)) (fun k _ => ?_)
            (Finset.nonempty_range_iff.2 (by lia))
          have := pow_pos (newmanXi_pos n) (k + 1)
          exact abs_lt.2 ⟨by linarith, by linarith⟩
      linarith [neg_abs_le ((newmanPoly n).eval (-x))]
  have hden0 (x : ℝ) : (newmanDen n).eval x ≠ 0 := by
    rcases le_total 0 x with h | h
    · exact (hdenpos x h).ne'
    · rw [← hdenneg]
      exact (hdenpos (-x) (by linarith)).ne'
  refine ⟨⟨newmanNum n, newmanDen n, fun h => hden0 0 (by rw [h, eval_zero]), ?_, ?_, rfl⟩,
    hden0, ?_⟩
  · have h1 : (newmanPoly n - (newmanPoly n).comp (-X)).natDegree ≤ n - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_newmanPoly n).le ?_)
      rw [natDegree_eq_natDegree (degree_comp_neg_X (p := newmanPoly n)), natDegree_newmanPoly]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    lia
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_newmanPoly]
      lia
    · rw [natDegree_eq_natDegree (degree_comp_neg_X (p := newmanPoly n)), natDegree_newmanPoly]
      lia
  -- the error for `0 ≤ x ≤ 1`
  have key (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      |x - (newmanNum n).eval x / (newmanDen n).eval x| ≤ 3 * Real.exp (-√n) := by
    have hD := hdenpos x hx0
    have hP := eval_newmanPoly_pos n hx0
    have herr : x - (newmanNum n).eval x / (newmanDen n).eval x =
        2 * x * (newmanPoly n).eval (-x) / (newmanDen n).eval x := by
      rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne', hnum, hden]
      ring
    have hE := Real.exp_pos (-√n)
    rw [herr, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_mul, abs_of_nonneg (by linarith), hden]
    have hn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast (by lia : 0 < n))
    rcases le_or_gt x (newmanXi n ^ n) with h | h
    · have h1 : newmanXi n ^ n = Real.exp (-√n) := by
        rw [newmanXi, ← Real.exp_nat_mul]
        congr 1
        have := Real.mul_self_sqrt (n.cast_nonneg (α := ℝ))
        field_simp
        linarith
      have h2 : 0 ≤ (newmanPoly n).eval (-x) := by
        rw [eval_newmanPoly]
        refine Finset.prod_nonneg fun k hk => ?_
        have h3 : newmanXi n ^ n ≤ newmanXi n ^ (k + 1) :=
          pow_le_pow_of_le_one (newmanXi_pos n).le
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
            (by have := Finset.mem_range.1 hk; lia)
        linarith
      have h3 := abs_eval_newmanPoly_neg_le n hx0
      rw [abs_of_nonneg h2] at h3 ⊢
      rw [h1] at h
      calc 2 * x * (newmanPoly n).eval (-x)
          ≤ x * ((newmanPoly n).eval x + (newmanPoly n).eval (-x)) := by nlinarith
        _ ≤ 3 * Real.exp (-√n) * ((newmanPoly n).eval x + (newmanPoly n).eval (-x)) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have h1 := abs_eval_newmanPoly_neg_le_exp hn h hx1
      have h2 : Real.exp (-√n) ≤ 1 / 3 := by
        have h4 : (2 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hn
          linarith)
        have h5 := Real.quadratic_le_exp_of_nonneg hn0.le
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        nlinarith
      set A := (newmanPoly n).eval x with hA
      set B := (newmanPoly n).eval (-x) with hB
      set E := Real.exp (-√n) with hEdef
      have h6 : 2 * x * |B| ≤ 2 * (E * A) := by nlinarith [abs_nonneg B]
      have h7 : -(E * A) ≤ B := by linarith [neg_abs_le B]
      nlinarith [mul_pos hE hP]
  intro x hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact key x h hx.2
  · have := key (-x) (by linarith) (by linarith [hx.1])
    rwa [hnumneg, hdenneg, ← abs_of_nonpos h] at this

end Math3.N23
