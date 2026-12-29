/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch01Gamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# N23 Chapter 1: Gauss's multiplication formula and products of rational functions

The formula for `∏_{k < m} Γ(z + k / m)`, and the value of an infinite product of a rational
function of `n` in terms of the gamma function.
-/

namespace Math3.N23

open Set Filter Topology Asymptotics
open scoped Real

/-! ## The multiplication formula on the positive real line -/

theorem convexOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ D (g i)) : ConvexOn ℝ D fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hD
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- The product `P = ∏_{1 ≤ k < m} Γ(k / m)`. -/
noncomputable def gammaProduct (m : ℕ) : ℝ := ∏ k ∈ Finset.Ico 1 m, Real.Gamma (k / m)

theorem gammaProduct_pos (m : ℕ) : 0 < gammaProduct m := by
  refine Finset.prod_pos fun k hk => Real.Gamma_pos_of_pos ?_
  have h := Finset.mem_Ico.1 hk
  have h1 : (0 : ℝ) < k := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by lia)
  positivity

/-- `P ^ 2 = (2 π) ^ (m - 1) / m`, by the reflection formula and the product of sines. -/
theorem gammaProduct_sq {m : ℕ} (hm : 1 ≤ m) :
    gammaProduct m ^ 2 = (2 * π) ^ (m - 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : gammaProduct m = ∏ k ∈ Finset.Ico 1 m, Real.Gamma (1 - k / m) := by
    refine Finset.prod_nbij' (fun k => m - k) (fun k => m - k) ?_ ?_ ?_ ?_ ?_ <;>
      intro k hk <;> have h := Finset.mem_Ico.1 hk
    · exact Finset.mem_Ico.2 (by lia)
    · exact Finset.mem_Ico.2 (by lia)
    · lia
    · lia
    · rw [Nat.cast_sub h.2.le, sub_div, div_self hm'.ne', sub_sub_cancel]
  rw [sq]
  nth_rewrite 2 [h1]
  have h2 : ∀ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) / m) * Real.Gamma (1 - (k : ℝ) / m) =
      π / Real.sin (π * ((k : ℝ) / m)) := fun k _ => Real.Gamma_mul_Gamma_one_sub _
  rw [gammaProduct, ← Finset.prod_mul_distrib, Finset.prod_congr rfl h2, Finset.prod_div_distrib,
    Finset.prod_const, Nat.card_Ico]
  simp only [← mul_div_assoc]
  rw [gmfn_sine_product hm, mul_pow]
  field_simp

/-- `m ^ x ∏_{k < m} Γ((x + k) / m) = m P Γ(x)` for `x > 0`, by the theorem of Bohr and
Mollerup. -/
theorem rpow_mul_prod_Gamma {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (m : ℝ) ^ x * ∏ k ∈ Finset.range m, Real.Gamma ((x + k) / m) =
      m * gammaProduct m * Real.Gamma x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hP := gammaProduct_pos m
  have hpos (y : ℝ) (hy : 0 < y) (k : ℕ) : 0 < Real.Gamma ((y + k) / m) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hone : (m : ℝ) ^ (1 : ℝ) * ∏ k ∈ Finset.range m, Real.Gamma ((1 + k) / m) =
      m * gammaProduct m := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    rw [Real.rpow_one, Finset.prod_range_succ, gammaProduct, Finset.prod_Ico_eq_prod_range,
      Nat.add_sub_cancel]
    have h1 : (1 + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      rw [add_comm]
      exact div_self (by positivity)
    rw [h1, Real.Gamma_one, mul_one]
    push_cast
    rfl
  set f : ℝ → ℝ := fun y => (m * gammaProduct m)⁻¹ * ((m : ℝ) ^ y *
    ∏ k ∈ Finset.range m, Real.Gamma ((y + k) / m)) with hf
  have hlog : ∀ y ∈ Ioi (0 : ℝ), (Real.log ∘ f) y = Real.log (m * gammaProduct m)⁻¹ +
      (y * Real.log m + ∑ k ∈ Finset.range m, Real.log (Real.Gamma ((y + k) / m))) := by
    intro y hy
    have h1 : 0 < ∏ k ∈ Finset.range m, Real.Gamma ((y + k) / m) :=
      Finset.prod_pos fun k _ => hpos y hy k
    have h2 : 0 < (m : ℝ) ^ y := Real.rpow_pos_of_pos hm' y
    rw [Function.comp_apply, hf]
    simp only
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h2.ne' h1.ne',
      Real.log_rpow hm', Real.log_prod fun k _ => (hpos y hy k).ne']
  have hconv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    refine ConvexOn.congr ?_ fun y hy => (hlog y hy).symm
    refine (convexOn_const _ (convex_Ioi 0)).add (ConvexOn.add ?_ ?_)
    · refine ⟨convex_Ioi 0, fun u _ v _ a b _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      ring
    · refine convexOn_finset_sum _ (convex_Ioi 0) fun k _ => ⟨convex_Ioi 0, ?_⟩
      intro u hu v hv a b ha hb hab
      have hu' : 0 < (u + k) / m := div_pos (add_pos_of_pos_of_nonneg hu k.cast_nonneg) hm'
      have hv' : 0 < (v + k) / m := div_pos (add_pos_of_pos_of_nonneg hv k.cast_nonneg) hm'
      have h := Real.convexOn_log_Gamma.2 (mem_Ioi.2 hu') (mem_Ioi.2 hv') ha hb hab
      simp only [smul_eq_mul, Function.comp_apply] at h ⊢
      rwa [show a * ((u + k) / m) + b * ((v + k) / m) = (a * u + b * v + k) / m by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        congr 1
        linear_combination (k : ℝ) * hab] at h
  have hfpos (y : ℝ) (hy : 0 < y) : 0 < f y :=
    mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos hm' y)
      (Finset.prod_pos fun k _ => hpos y hy k))
  have h := gmfn_bohr_mollerup (f := f) ⟨hfpos, hconv⟩ ?_ ?_ x hx
  · rw [← h, hf]
    simp only
    rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [hf]
    simp only
    rw [hone, inv_mul_cancel₀ (by positivity)]
  · intro y hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    have h1 : Real.Gamma ((y + 1 + n) / ((n + 1 : ℕ) : ℝ)) =
        y / ((n + 1 : ℕ) : ℝ) * Real.Gamma (y / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.Gamma_add_one (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hf]
    simp only
    rw [Real.rpow_add hm', Real.rpow_one, Finset.prod_range_succ, h1, Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have h2 : ∀ k ∈ Finset.range n, Real.Gamma ((y + 1 + k) / ((n + 1 : ℕ) : ℝ)) =
        Real.Gamma ((y + ((k + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := fun k _ => by
      congr 2
      push_cast
      ring
    rw [Finset.prod_congr rfl h2]
    field_simp

/-! ## The multiplication formula in the complex plane -/

/-- `∏_{k < m} 1 / Γ(z + k / m) · m P = m ^ (m z) / Γ(m z)` for all `z ∈ ℂ`. Both sides are entire
functions. -/
theorem prod_inv_Gamma_mul {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    (∏ k ∈ Finset.range m, (Complex.Gamma (z + k / m))⁻¹) * (m * gammaProduct m : ℝ) =
      (m : ℂ) ^ ((m : ℂ) * z) * (Complex.Gamma (m * z))⁻¹ := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by lia)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ => (∏ k ∈ Finset.range m,
      (Complex.Gamma (z + k / m))⁻¹) * ((m * gammaProduct m : ℝ) : ℂ)) univ := by
    refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
    refine Differentiable.mul_const (Differentiable.fun_finsetProd fun k _ => ?_) _
    exact Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ =>
      (m : ℂ) ^ ((m : ℂ) * z) * (Complex.Gamma (m * z))⁻¹) univ := by
    refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
    refine Differentiable.mul (fun t => ?_)
      (Complex.differentiable_one_div_Gamma.comp (differentiable_id.const_mul _))
    exact DifferentiableAt.const_cpow (differentiableAt_id.const_mul _) (Or.inl hm0)
  have h3 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt
    · exact eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t ht => Complex.ofReal_ne_one.2 ht)
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq h1 h2 (h3.frequently ?_)) z
  refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
  filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
  have hmt : 0 < (m : ℝ) * t := by positivity
  have h4 := rpow_mul_prod_Gamma hm hmt
  have h5 : ∀ k ∈ Finset.range m, (Complex.Gamma ((t : ℂ) + k / m))⁻¹ =
      ((Real.Gamma ((m * t + k) / m))⁻¹ : ℝ) := fun k _ => by
    rw [show (t : ℂ) + k / m = ((t + k / m : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      add_div, mul_div_cancel_left₀ t hm'.ne', Complex.ofReal_inv]
  rw [Finset.prod_congr rfl h5, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    show (m : ℂ) * t = ((m * t : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hm'.le,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_inv_distrib]
  have h6 : 0 < ∏ k ∈ Finset.range m, Real.Gamma ((m * t + k) / m) :=
    Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (by positivity)
  have h7 := Real.Gamma_pos_of_pos hmt
  field_simp
  linarith

/-- *Gauss's multiplication formula.* Let `m ≥ 1` be an integer, and let `z` be a complex number
such that `m z` is not one of `0, -1, -2, …`. Then
`∏_{k = 0}^{m - 1} Γ(z + k / m) = (2 π) ^ ((m - 1) / 2) m ^ (1 / 2 - m z) Γ(m z)`. -/
@[book "thm:gmfn-multiplication"]
theorem gmfn_multiplication {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ∀ n : ℕ, (m : ℂ) * z ≠ -(n : ℂ)) :
    ∏ k ∈ Finset.range m, Complex.Gamma (z + k / m) =
      (2 * π : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - m * z) *
        Complex.Gamma (m * z) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by lia)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hP := gammaProduct_pos m
  have hG := Complex.Gamma_ne_zero hz
  have hc : (m : ℂ) ^ ((m : ℂ) * z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hm0]
    exact Complex.exp_ne_zero _
  have h := prod_inv_Gamma_mul hm z
  -- The constant.
  have hconst : (m : ℝ) * gammaProduct m =
      (2 * π) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : 0 < (2 * π) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
    refine (sq_eq_sq₀ (by positivity) h2.le).1 ?_
    rw [mul_pow, gammaProduct_sq hm, mul_pow ((2 * π) ^ (((m : ℝ) - 1) / 2)),
      ← Real.rpow_natCast ((2 * π) ^ (((m : ℝ) - 1) / 2)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity)]
    have h3 : ((m : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      push_cast
      ring
    have h4 : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h3, h4, Real.rpow_natCast, Real.rpow_one]
    field_simp
  have hconst' : ((m * gammaProduct m : ℝ) : ℂ) =
      (2 * π : ℂ) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [hconst, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_cpow hm'.le]
    push_cast
    rfl
  rw [Finset.prod_inv_distrib] at h
  set A := ∏ k ∈ Finset.range m, Complex.Gamma (z + k / m) with hA
  have hA0 : A ≠ 0 := by
    intro h0
    rw [h0, inv_zero, zero_mul] at h
    exact mul_ne_zero hc (inv_ne_zero hG) h.symm
  rw [Complex.cpow_sub _ _ hm0, ← mul_div_assoc, ← hconst']
  field_simp at h ⊢
  linear_combination -h

/-! ## Products of rational functions -/

/-- `Γ_N(s)⁻¹ → 1 / Γ(s)` for each complex number `s`, where `1 / Γ(s)` is `0` at the poles. -/
theorem tendsto_inv_GammaSeq (s : ℂ) :
    Tendsto (fun N => (Complex.GammaSeq s N)⁻¹) atTop (𝓝 (Complex.Gamma s)⁻¹) := by
  by_cases h : Complex.Gamma s = 0
  · obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff s).1 h
    rw [h, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [Complex.GammaSeq, Finset.prod_eq_zero (Finset.mem_range.2 (by lia : m < N + 1))
      (by ring), div_zero, inv_zero]
  · exact (Complex.GammaSeq_tendsto_Gamma s).inv₀ h

theorem isBigO_inv_natCast_add (b : ℂ) :
    (fun n : ℕ => ((n : ℂ) + b)⁻¹) =O[atTop] fun n : ℕ => ((n : ℝ))⁻¹ := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (⌈2 * ‖b‖⌉₊ + 1)] with n hn
  have h1 : 2 * ‖b‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by lia : _ ≤ n))
  have h2 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  have h3 : (n : ℝ) / 2 ≤ ‖(n : ℂ) + b‖ := by
    have h4 := norm_sub_le ((n : ℂ) + b) b
    rw [add_sub_cancel_right, Complex.norm_natCast] at h4
    linarith
  rw [norm_inv, norm_inv, Real.norm_of_nonneg h2.le]
  calc ‖(n : ℂ) + b‖⁻¹ ≤ ((n : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) h3
    _ = 2 * (n : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]

theorem isBigO_inv_natCast :
    (fun n : ℕ => ((n : ℂ))⁻¹) =O[atTop] fun n : ℕ => ((n : ℝ))⁻¹ := by
  simpa using isBigO_inv_natCast_add 0

/-- One factor is `1 + (a - b) / n + O(1 / n ^ 2)`. -/
theorem isBigO_factor (a b : ℂ) :
    (fun n : ℕ => ((n : ℂ) + a) / (n + b) - 1 - (a - b) * (n : ℂ)⁻¹) =O[atTop]
      fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ))⁻¹ := by
  refine (((isBigO_inv_natCast_add b).mul isBigO_inv_natCast).const_mul_left
    (-((a - b) * b))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (⌈‖b‖⌉₊ + 1)] with n hn
  have h1 : ‖b‖ < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast (by lia : _ < n))
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
  have h3 : (n : ℂ) + b ≠ 0 := by
    intro h
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, Complex.norm_natCast] at h1
    exact lt_irrefl _ h1
  field_simp
  ring

theorem isBigO_inv_mul_inv_one :
    (fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ))⁻¹) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have h2 : 0 ≤ ((n : ℝ))⁻¹ := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg h2 h2), norm_one, one_mul]
  exact (mul_le_mul h1 h1 h2 zero_le_one).trans_eq (one_mul 1)

theorem isBigO_one_add_mul_inv (c : ℂ) :
    (fun n : ℕ => 1 + c * (n : ℂ)⁻¹) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
  refine IsBigO.of_bound (1 + ‖c‖) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  rw [norm_one, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_inv, Complex.norm_natCast]
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
  linarith

/-- A product of factors is `1 + ∑_i (a_i - b_i) / n + O(1 / n ^ 2)`. -/
theorem isBigO_prod_factor {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (fun n : ℕ => ∏ i ∈ s, ((n : ℂ) + a i) / (n + b i) - 1 - (∑ i ∈ s, (a i - b i)) * (n : ℂ)⁻¹)
      =O[atTop] fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero _ _
  | insert i s hi ih =>
    have h1 := isBigO_factor (a i) (b i)
    have h2 : (fun n : ℕ => ∏ j ∈ s, ((n : ℂ) + a j) / (n + b j)) =O[atTop]
        fun _ : ℕ => (1 : ℝ) := by
      refine ((ih.trans isBigO_inv_mul_inv_one).add
        (isBigO_one_add_mul_inv (∑ j ∈ s, (a j - b j)))).congr_left fun n => ?_
      ring
    have h3 := h1.mul h2
    have h4 := (isBigO_one_add_mul_inv (a i - b i)).mul ih
    have h5 := (isBigO_inv_natCast.mul isBigO_inv_natCast).const_mul_left
      ((a i - b i) * ∑ j ∈ s, (a j - b j))
    simp only [mul_one, one_mul] at h3 h4
    refine ((h3.add h4).add h5).congr_left fun n => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    ring

/-- *Products of rational functions.* Let `a_1, …, a_r` and `b_1, …, b_r` be complex numbers with
`∑ a_i = ∑ b_i`, and let no `b_i` be one of `0, -1, -2, …`. Then
`∏_{n ≥ 0} ∏_i (n + a_i) / (n + b_i) = ∏_i Γ(b_i) / Γ(a_i)`, and the infinite product over `n`
converges absolutely: with the factor `1 + c_n` for the number `n`, the sum `∑ |c_n|` is finite. At
the points `0, -1, -2, …` the function `1 / Γ` has the value `0`, and this is also the value in
Lean. -/
@[book "thm:gmfn-rational-product"]
theorem gmfn_rational_product {r : ℕ} (a b : Fin r → ℂ) (hab : ∑ i, a i = ∑ i, b i)
    (_hb : ∀ i, ∀ m : ℕ, b i ≠ -(m : ℂ)) :
    (Summable fun n : ℕ => ‖∏ i, ((n : ℂ) + a i) / (n + b i) - 1‖) ∧
    HasProd (fun n : ℕ => ∏ i, ((n : ℂ) + a i) / (n + b i))
      (∏ i, Complex.Gamma (b i) / Complex.Gamma (a i)) := by
  have hs : Summable fun n : ℕ => ‖∏ i, ((n : ℂ) + a i) / (n + b i) - 1‖ := by
    have h1 := isBigO_prod_factor Finset.univ a b
    rw [Finset.sum_sub_distrib, hab, sub_self] at h1
    simp only [zero_mul, sub_zero] at h1
    refine summable_of_isBigO_nat (g := fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ))⁻¹) ?_ h1.norm_left
    refine (Real.summable_nat_pow_inv.2 one_lt_two).congr fun n => ?_
    rw [sq, mul_inv]
  refine ⟨hs, ?_⟩
  have hm : Multipliable fun n : ℕ => ∏ i, ((n : ℂ) + a i) / (n + b i) := by
    have := multipliable_one_add_of_summable hs
    simpa only [add_sub_cancel] using this
  refine (hm.hasProd_iff_tendsto_nat).2 ((tendsto_add_atTop_iff_nat 1).1 ?_)
  have h1 : Tendsto (fun N => ∏ i, (Complex.GammaSeq (b i) N * (Complex.GammaSeq (a i) N)⁻¹)) atTop
      (𝓝 (∏ i, Complex.Gamma (b i) / Complex.Gamma (a i))) := by
    simp only [div_eq_mul_inv]
    exact tendsto_finsetProd _ fun i _ =>
      (Complex.GammaSeq_tendsto_Gamma (b i)).mul (tendsto_inv_GammaSeq (a i))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by lia)
  have hf : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h2 : ∀ i ∈ Finset.univ, Complex.GammaSeq (b i) N * (Complex.GammaSeq (a i) N)⁻¹ =
      Complex.exp (Complex.log N * (b i - a i)) *
        ∏ n ∈ Finset.range (N + 1), ((n : ℂ) + a i) / (n + b i) := fun i _ => by
    rw [Complex.GammaSeq, Complex.GammaSeq, inv_div, Finset.prod_div_distrib, mul_sub,
      Complex.exp_sub, Complex.cpow_def_of_ne_zero hN0, Complex.cpow_def_of_ne_zero hN0]
    simp only [add_comm (a i), add_comm (b i)]
    have h3 := Complex.exp_ne_zero (Complex.log N * a i)
    field_simp
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hab, sub_self, mul_zero, Complex.exp_zero, one_mul, Finset.prod_comm]

end Math3.N23
