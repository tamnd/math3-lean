/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Math3.N23.Ch13Jackson

/-!
# N23 Chapter 13: Inverse theorems

A function whose errors `E_n^*(f)` fall like a power of `n` is a sum of blocks of the degrees
`2 ^ k`. Bernstein's inequality for the blocks then gives the smoothness of the function. Together
with the theorems of Jackson and Favard this is a characterization of the Hölder classes, of the
Zygmund class, and of the same classes for a derivative.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Asymptotics

/-! ## Bernstein's inequality for real functions -/

theorem realTrigPoly_mono {n m : ℕ} (h : n ≤ m) : realTrigPoly n ≤ realTrigPoly m :=
  fun _ hT => mem_realTrigPoly.2 (trigPoly_mono h (mem_realTrigPoly.1 hT))

theorem abs_deriv_le_of_mem_realTrigPoly {n : ℕ} {T : ℝ → ℝ} (hT : T ∈ realTrigPoly n) {M : ℝ}
    (hM : ∀ t, |T t| ≤ M) (t : ℝ) : |deriv T t| ≤ n * M := by
  have h1 := norm_deriv_le_of_mem_trigPoly (mem_realTrigPoly.1 hT) (M := M)
    (fun s => by rw [Complex.norm_real]; exact hM s) t
  have h2 : HasDerivAt (fun s => (T s : ℂ)) ((deriv T t : ℝ) : ℂ) t :=
    (differentiable_of_mem_realTrigPoly hT t).hasDerivAt.ofReal_comp
  rwa [h2.deriv, Complex.norm_real] at h1

theorem abs_sub_le_of_deriv_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {L : ℝ}
    (hL : ∀ t, |deriv g t| ≤ L) (x y : ℝ) : |g x - g y| ≤ L * |x - y| :=
  Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun t _ => hg t) (fun t _ => hL t)
    convex_univ (mem_univ y) (mem_univ x)

/-- The second difference of a function with a bounded second derivative. -/
theorem abs_second_difference_le_of_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) {L : ℝ} (hL : ∀ t, |deriv (deriv g) t| ≤ L) {h : ℝ}
    (hh : 0 ≤ h) (x : ℝ) : |g (x + h) - 2 * g x + g (x - h)| ≤ L * h ^ 2 := by
  have h1 (y : ℝ) : HasDerivAt (fun y => g (y + h) - g y) (deriv g (y + h) - deriv g y) y :=
    ((hg (y + h)).hasDerivAt.comp_add_const y h).fun_sub (hg y).hasDerivAt
  have h2 (y : ℝ) : |deriv (fun y => g (y + h) - g y) y| ≤ L * h := by
    rw [(h1 y).deriv]
    have := abs_sub_le_of_deriv_le hg' hL (y + h) y
    rwa [add_sub_cancel_left, abs_of_nonneg hh] at this
  have h3 := abs_sub_le_of_deriv_le (fun y => (h1 y).differentiableAt) h2 x (x - h)
  rw [sub_sub_cancel, abs_of_nonneg hh, sub_add_cancel] at h3
  calc |g (x + h) - 2 * g x + g (x - h)| = |g (x + h) - g x - (g x - g (x - h))| := by
        congr 1
        ring
    _ ≤ L * h * h := h3
    _ = L * h ^ 2 := by ring

/-! ## Sums of blocks -/

/-- `f` is the sum of blocks `P k`: trigonometric polynomials of degree at most `2 ^ k` with the
bound `A q ^ k`. -/
structure IsBlockSum (q A : ℝ) (P : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  /-- The degree of the block. -/
  mem : ∀ k, P k ∈ realTrigPoly (2 ^ k)
  /-- The size of the block. -/
  bound : ∀ k t, |P k t| ≤ A * q ^ k
  /-- The sum of the blocks. -/
  hasSum : ∀ t, HasSum (fun k => P k t) (f t)

/-- A sum with one bound for the first terms and a geometric bound for the other terms. -/
theorem abs_le_of_hasSum {u c : ℕ → ℝ} {s q B : ℝ} (hu : HasSum u s) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) (hc : ∀ k < N, |u k| ≤ c k) (hB : ∀ k, |u k| ≤ B * q ^ k) :
    |s| ≤ ∑ k ∈ Finset.range N, c k + B * q ^ N / (1 - q) := by
  rw [← hu.tsum_eq, ← hu.summable.sum_add_tsum_nat_add N]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.1 hk))
  · have h1 : HasSum (fun k : ℕ => B * q ^ N * q ^ k) (B * q ^ N / (1 - q)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    refine tsum_of_norm_bounded (f := fun k => u (k + N)) h1 fun k => ?_
    refine (hB (k + N)).trans_eq ?_
    ring

section BlockSum

variable {q A : ℝ} {P : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem IsBlockSum.nonneg (hf : IsBlockSum q A P f) : 0 ≤ A := by
  have := (abs_nonneg _).trans (hf.bound 0 0)
  rwa [pow_zero, mul_one] at this

theorem IsBlockSum.continuous (hf : IsBlockSum q A P f) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Continuous f := by
  have h1 : f = fun t => ∑' k, P k t := funext fun t => (hf.hasSum t).tsum_eq.symm
  rw [h1]
  exact continuous_tsum (fun k => continuous_of_mem_realTrigPoly (hf.mem k))
    ((summable_geometric_of_lt_one hq0 hq1).mul_left A) hf.bound

theorem IsBlockSum.abs_le (hf : IsBlockSum q A P f) (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℝ) :
    |f t| ≤ A / (1 - q) := by
  have h1 := abs_le_of_hasSum (c := 0) (hf.hasSum t) hq0 hq1 0 (by simp) (hf.bound · t)
  simpa using h1

theorem IsBlockSum.abs_deriv_le (hf : IsBlockSum q A P f) (k : ℕ) (t : ℝ) :
    |deriv (P k) t| ≤ A * (2 * q) ^ k := by
  refine (abs_deriv_le_of_mem_realTrigPoly (hf.mem k) (hf.bound k) t).trans_eq ?_
  push_cast
  ring

/-- The derivative of a sum of blocks is a sum of blocks. -/
theorem IsBlockSum.deriv (hf : IsBlockSum q A P f) (hq0 : 0 ≤ q) (hq1 : 2 * q < 1) :
    Differentiable ℝ f ∧ IsBlockSum (2 * q) A (fun k => deriv (P k)) (deriv f) := by
  have h1 : f = fun t => ∑' k, P k t := funext fun t => (hf.hasSum t).tsum_eq.symm
  have h2 : Summable fun k : ℕ => A * (2 * q) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hq1).mul_left A
  have h3 (t : ℝ) : HasDerivAt f (∑' k, _root_.deriv (P k) t) t := by
    rw [h1]
    exact hasDerivAt_tsum h2
      (fun k s => (differentiable_of_mem_realTrigPoly (hf.mem k) s).hasDerivAt)
      hf.abs_deriv_le (hf.hasSum 0).summable t
  refine ⟨fun t => (h3 t).differentiableAt, fun k => deriv_mem_realTrigPoly (hf.mem k),
    hf.abs_deriv_le, fun t => ?_⟩
  rw [(h3 t).deriv]
  exact (Summable.of_norm_bounded h2 fun k => hf.abs_deriv_le k t).hasSum

/-- The first estimate of the proof: the derivative for the small `k` and the size for the large
`k`. -/
theorem IsBlockSum.abs_sub_le (hf : IsBlockSum q A P f) (hq0 : 0 < q) (hq1 : q < 1)
    (hr : 1 < 2 * q) {h : ℝ} (h0 : 0 ≤ h) {m : ℕ} (hm : 2 ^ m * h ≤ 1) {x y : ℝ}
    (hxy : |x - y| ≤ h) :
    |f x - f y| ≤ (2 / (2 * q - 1) + 2 / (1 - q)) * A * q ^ (m + 1) := by
  have hA := hf.nonneg
  have h1 := abs_le_of_hasSum (c := fun k => h * A * (2 * q) ^ k) (B := 2 * A)
    ((hf.hasSum x).sub (hf.hasSum y)) hq0.le hq1 (m + 1) (fun k _ => ?_) fun k => ?_
  · refine h1.trans ?_
    have h2 : 0 < 2 * q - 1 := by linarith
    have h3 : 0 < 1 - q := by linarith
    have h4 : 0 ≤ A * q ^ (m + 1) := by positivity
    have h5 : ∑ k ∈ Finset.range (m + 1), h * A * (2 * q) ^ k ≤
        2 / (2 * q - 1) * A * q ^ (m + 1) := by
      rw [← Finset.mul_sum, geom_sum_eq hr.ne', ← mul_div_assoc, div_mul_eq_mul_div,
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h2.le
      calc h * A * ((2 * q) ^ (m + 1) - 1) ≤ h * A * (2 * q) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (2 ^ m * h) * (A * q ^ (m + 1)) := by ring
        _ ≤ 2 * 1 * (A * q ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two) h4
        _ = 2 * A * q ^ (m + 1) := by ring
    refine (add_le_add_left h5 _).trans_eq ?_
    ring
  · refine (abs_sub_le_of_deriv_le (differentiable_of_mem_realTrigPoly (hf.mem k))
      (hf.abs_deriv_le k) x y).trans ?_
    refine (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq ?_
    ring
  · refine (abs_sub _ _).trans ((add_le_add (hf.bound k x) (hf.bound k y)).trans_eq ?_)
    ring

/-- The second estimate of the proof, for second differences. -/
theorem IsBlockSum.abs_second_difference_le (hf : IsBlockSum (1 / 2) A P f) {h : ℝ} (h0 : 0 < h)
    (x : ℝ) : |f (x + h) - 2 * f x + f (x - h)| ≤ 10 * A * h := by
  have hA := hf.nonneg
  have hS := ((hf.hasSum (x + h)).sub ((hf.hasSum x).mul_left 2)).add (hf.hasSum (x - h))
  have hB (k : ℕ) : |P k (x + h) - 2 * P k x + P k (x - h)| ≤ 4 * A * (1 / 2) ^ k := by
    have h1 := _root_.abs_le.1 (hf.bound k (x + h))
    have h2 := _root_.abs_le.1 (hf.bound k x)
    have h3 := _root_.abs_le.1 (hf.bound k (x - h))
    exact _root_.abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_or_gt h 1 with h1 | h1
  · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ((one_le_div h0).2 h1) one_lt_two
    rw [le_div_iff₀ h0] at hm1
    rw [div_lt_iff₀ h0] at hm2
    have h2 := abs_le_of_hasSum (c := fun k => A * h ^ 2 * 2 ^ k) (B := 4 * A) hS (by norm_num)
      (by norm_num) (m + 1) (fun k _ => ?_) hB
    · refine h2.trans ?_
      have h3 : ∑ k ∈ Finset.range (m + 1), A * h ^ 2 * 2 ^ k ≤ 2 * A * h := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
        calc A * h ^ 2 * ((2 ^ (m + 1) - 1) / (2 - 1)) ≤ A * h ^ 2 * 2 ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = 2 * A * h * (2 ^ m * h) := by ring
          _ ≤ 2 * A * h * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = 2 * A * h := mul_one _
      have h4 : (1 / 2 : ℝ) ^ (m + 1) ≤ h := by
        rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
        exact hm2.le
      have h5 : 4 * A * (1 / 2) ^ (m + 1) / (1 - 1 / 2) ≤ 8 * A * h := by
        rw [div_le_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * A)
        linarith
      linarith
    · have h3 := differentiable_of_mem_realTrigPoly (hf.mem k)
      have h4 := deriv_mem_realTrigPoly (hf.mem k)
      refine (abs_second_difference_le_of_deriv h3 (differentiable_of_mem_realTrigPoly h4)
        (abs_deriv_le_of_mem_realTrigPoly h4 (hf.abs_deriv_le k)) h0.le x).trans_eq ?_
      push_cast
      rw [mul_one_div_cancel two_ne_zero, one_pow]
      ring
  · have h2 := abs_le_of_hasSum (c := 0) hS (by norm_num) (by norm_num) 0 (by simp) hB
    refine h2.trans ?_
    rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
      div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h1.le hA
    linarith

end BlockSum

/-! ## Powers of 2 -/

theorem two_rpow_pow (s : ℝ) (k : ℕ) : (2 : ℝ) ^ (-(k * s)) = ((2 : ℝ) ^ (-s)) ^ k := by
  rw [← Real.rpow_mul_natCast zero_le_two]
  congr 1
  ring

theorem natCast_two_pow_rpow (s : ℝ) (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ k := by
  rw [Real.rpow_pow_comm zero_le_two]
  push_cast
  rfl

theorem two_rpow_neg_lt_one {s : ℝ} (hs : 0 < s) : (2 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs)

theorem two_rpow_neg_pow_le {s h : ℝ} (hs : 0 ≤ s) {m : ℕ} (_h0 : 0 < h) (hm : 1 < 2 ^ m * h) :
    ((2 : ℝ) ^ (-s)) ^ m ≤ h ^ s := by
  rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two, Real.rpow_pow_comm (by norm_num)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  exact hm.le

/-- The constant of `blocks` for an exponent below 1. -/
noncomputable def blockConst (α : ℝ) : ℝ :=
  2 / (2 * (2 : ℝ) ^ (-α) - 1) + 2 / (1 - (2 : ℝ) ^ (-α))

theorem IsBlockSum.modulus_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {A : ℝ} {P : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hf : IsBlockSum ((2 : ℝ) ^ (-α)) A P f) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    modulus univ f h ≤ blockConst α * A * h ^ α := by
  have hq0 : 0 < (2 : ℝ) ^ (-α) := by positivity
  have hq1 := two_rpow_neg_lt_one hα0
  have hr : 1 < 2 * (2 : ℝ) ^ (-α) := by
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hα1)
    rw [Real.rpow_neg_one] at this
    linarith
  have hC : 0 ≤ blockConst α * A := by
    have h2 : 0 < 2 * (2 : ℝ) ^ (-α) - 1 := by linarith
    have h3 : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
    have := hf.nonneg
    unfold blockConst
    positivity
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ((one_le_div h0).2 h1) one_lt_two
  rw [le_div_iff₀ h0] at hm1
  rw [div_lt_iff₀ h0] at hm2
  refine Math3.N23.modulus_le (by positivity) fun x _ y _ hxy => ?_
  exact (hf.abs_sub_le hq0 hq1 hr h0.le hm1 hxy).trans
    (mul_le_mul_of_nonneg_left (two_rpow_neg_pow_le hα0.le h0 hm2) hC)

/-- **Sums of blocks.** Let `0 < α ≤ 1` and `A ≥ 0`. For `k ≥ 0` let `P_k` be a trigonometric
polynomial of degree at most `2 ^ k` with `‖P_k‖ ≤ A 2 ^ (-k α)`. Then `g = ∑ P_k` is continuous. If
`α < 1`, there is a `C` that depends only on `α` with `ω(g, h) ≤ C A h ^ α` for `0 < h ≤ 1`. If
`α = 1`, then `ω₂(g, h) ≤ 10 A h` for `h > 0`. -/
@[book "lem:jkbn-blocks"]
theorem blocks {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    (∀ A : ℝ, 0 ≤ A → ∀ P : ℕ → ℝ → ℝ, (∀ k, P k ∈ realTrigPoly (2 ^ k)) →
      (∀ k t, |P k t| ≤ A * (2 : ℝ) ^ (-(k * α))) →
        (∀ t, Summable fun k => P k t) ∧ Continuous fun t => ∑' k, P k t) ∧
    (α < 1 → ∃ C : ℝ, ∀ A : ℝ, 0 ≤ A → ∀ P : ℕ → ℝ → ℝ, (∀ k, P k ∈ realTrigPoly (2 ^ k)) →
      (∀ k t, |P k t| ≤ A * (2 : ℝ) ^ (-(k * α))) →
        ∀ h, 0 < h → h ≤ 1 → modulus univ (fun t => ∑' k, P k t) h ≤ C * A * h ^ α) ∧
    (α = 1 → ∀ A : ℝ, 0 ≤ A → ∀ P : ℕ → ℝ → ℝ, (∀ k, P k ∈ realTrigPoly (2 ^ k)) →
      (∀ k t, |P k t| ≤ A * (2 : ℝ) ^ (-(k * α))) →
        ∀ h > 0, secondModulus univ (fun t => ∑' k, P k t) h ≤ 10 * A * h) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 := two_rpow_neg_lt_one h0
  have key (A : ℝ) (P : ℕ → ℝ → ℝ) (hP : ∀ k, P k ∈ realTrigPoly (2 ^ k))
      (hA : ∀ k t, |P k t| ≤ A * (2 : ℝ) ^ (-(k * α))) :
      IsBlockSum ((2 : ℝ) ^ (-α)) A P fun t => ∑' k, P k t := by
    have hA' (k : ℕ) (t : ℝ) : |P k t| ≤ A * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [← two_rpow_pow]
      exact hA k t
    exact ⟨hP, hA', fun t => (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0 hq1).mul_left A) fun k => hA' k t).hasSum⟩
  refine ⟨fun A _ P hP hA => ⟨fun t => ((key A P hP hA).hasSum t).summable,
    (key A P hP hA).continuous hq0 hq1⟩,
    fun hα => ⟨blockConst α, fun A _ P hP hA h h2 h3 =>
      (key A P hP hA).modulus_le h0 hα h2 h3⟩, ?_⟩
  rintro rfl A hA0 P hP hA h h2
  have h3 := key A P hP hA
  rw [Real.rpow_neg_one, ← one_div] at h3
  refine secondModulus_le (by positivity) fun s hs hsh x _ _ => ?_
  exact (h3.abs_second_difference_le hs x).trans
    (mul_le_mul_of_nonneg_left hsh (by positivity))

/-! ## From the rate to the blocks -/

theorem exists_isBlockSum {f : ℝ → ℝ} (hb : IsBoundedFun univ f) {s : ℝ} (hs : 0 < s)
    (hO : (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-s)) :
    ∃ A P, IsBlockSum ((2 : ℝ) ^ (-s)) A P f := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_univ _))
  obtain ⟨c, hc0, hc⟩ := hO.exists_nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc.bound
  set q := (2 : ℝ) ^ (-s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := two_rpow_neg_lt_one hs
  set C := c + B * ((N : ℝ) ^ (-s))⁻¹ + 1 with hC
  have hC0 : 0 < C := by positivity
  have h1 (k : ℕ) : trigError (2 ^ k) f < C * q ^ k := by
    have hk : 0 < q ^ k := pow_pos hq0 k
    have h3 : 0 ≤ B * ((N : ℝ) ^ (-s))⁻¹ := by positivity
    rcases le_total N (2 ^ k) with h2 | h2
    · have h4 := hN _ h2
      rw [natCast_two_pow_rpow, Real.norm_of_nonneg (trigError_nonneg _ _),
        Real.norm_of_nonneg hk.le] at h4
      refine h4.trans_lt (mul_lt_mul_of_pos_right ?_ hk)
      linarith
    · have h4 : trigError (2 ^ k) f ≤ B :=
        trigError_le (Submodule.zero_mem _) fun t => by simpa using hB t (mem_univ t)
      have h5 : (N : ℝ) ^ (-s) ≤ q ^ k := by
        rw [← natCast_two_pow_rpow]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h2)
          (neg_nonpos.2 hs.le)
      have hN0 : 0 < (N : ℝ) := by
        exact_mod_cast (Nat.two_pow_pos k).trans_le h2
      have h6 : 0 < (N : ℝ) ^ (-s) := Real.rpow_pos_of_pos hN0 _
      calc trigError (2 ^ k) f ≤ B * ((N : ℝ) ^ (-s))⁻¹ * (N : ℝ) ^ (-s) := by
            rwa [mul_assoc, inv_mul_cancel₀ h6.ne', mul_one]
        _ ≤ B * ((N : ℝ) ^ (-s))⁻¹ * q ^ k := mul_le_mul_of_nonneg_left h5 h3
        _ < C * q ^ k := mul_lt_mul_of_pos_right (by linarith) hk
  choose S hS hS' using fun k => exists_lt_of_trigError_lt ⟨B, hB⟩ (h1 k)
  refine ⟨C * (1 + q⁻¹) + B, fun k => k.casesOn (S 0) fun j => S (j + 1) - S j, ?_⟩
  have hbound (k : ℕ) (t : ℝ) : |(k.casesOn (S 0) fun j => S (j + 1) - S j : ℝ → ℝ) t| ≤
      (C * (1 + q⁻¹) + B) * q ^ k := by
    cases k with
    | zero =>
      have h2 := hS' 0 t
      have h3 := hB t (mem_univ t)
      have h4 : 0 ≤ C * q⁻¹ := by positivity
      rw [pow_zero, mul_one] at h2 ⊢
      calc |S 0 t| = |f t - (f t - S 0 t)| := by rw [sub_sub_cancel]
        _ ≤ |f t| + |f t - S 0 t| := abs_sub _ _
        _ ≤ C * (1 + q⁻¹) + B := by linarith
    | succ j =>
      have h2 := hS' (j + 1) t
      have h3 := hS' j t
      have h4 : 0 ≤ B * q ^ (j + 1) := by positivity
      calc |S (j + 1) t - S j t| = |f t - S j t - (f t - S (j + 1) t)| := by
            congr 1
            ring
        _ ≤ |f t - S j t| + |f t - S (j + 1) t| := abs_sub _ _
        _ ≤ C * q ^ j + C * q ^ (j + 1) := add_le_add h3.le h2.le
        _ = C * (1 + q⁻¹) * q ^ (j + 1) := by
            field_simp
            ring
        _ ≤ (C * (1 + q⁻¹) + B) * q ^ (j + 1) := by linarith
  refine ⟨fun k => ?_, hbound, fun t => ?_⟩
  · cases k with
    | zero => exact hS 0
    | succ j =>
      exact Submodule.sub_mem _ (hS (j + 1))
        (realTrigPoly_mono (Nat.pow_le_pow_right two_pos j.le_succ) (hS j))
  · have h2 : Summable fun k : ℕ => (k.casesOn (S 0) fun j => S (j + 1) - S j : ℝ → ℝ) t :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left
        (C * (1 + q⁻¹) + B)) fun k => hbound k t
    rw [h2.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    have h3 (n : ℕ) : ∑ k ∈ Finset.range (n + 1),
        (k.casesOn (S 0) fun j => S (j + 1) - S j : ℝ → ℝ) t = S n t := by
      rw [Finset.sum_range_succ']
      change ∑ k ∈ Finset.range n, (S (k + 1) t - S k t) + S 0 t = S n t
      rw [Finset.sum_range_sub (fun k => S k t), sub_add_cancel]
    simp_rw [h3]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C)
    rw [norm_sub_rev]
    exact (hS' n t).le

/-! ## The two theorems together -/

theorem trigError_le_add {n : ℕ} {f F : ℝ → ℝ} (hF : IsBoundedFun univ F) {a : ℝ}
    (h : ∀ t, |f t - F t| ≤ a) : trigError n f ≤ a + trigError n F := by
  rw [← sub_le_iff_le_add']
  refine le_trigError hF fun T hT M hM => ?_
  rw [sub_le_iff_le_add']
  refine trigError_le hT fun t => ?_
  calc |f t - T t| = |f t - F t + (F t - T t)| := by rw [sub_add_sub_cancel]
    _ ≤ a + M := (abs_add_le _ _).trans (add_le_add (h t) (hM t))

/-- Jackson's theorem with the second modulus: `E_n^*(f) ≤ 3/2 ω₂(f, π / (2 (n + 1)))`. -/
theorem second_jackson (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    trigError n f ≤ 3 / 2 * secondModulus univ f (Real.pi / (2 * ((n : ℝ) + 1))) := by
  set q := Real.pi / (2 * ((n : ℝ) + 1)) with hq
  have hq0 : 0 < q := by
    have := Real.pi_pos
    positivity
  obtain ⟨-, h1, h2, h3⟩ := steklov_bounds hf hp hq0
  set F := steklov q (steklov q f)
  have hFp : Function.Periodic F (2 * Real.pi) := periodic_steklov (periodic_steklov hp q) q
  have h4 : ContDiff ℝ 1 (deriv F) := by
    have h5 : ContDiff ℝ (1 + 1) F := by
      rw [one_add_one_eq_two]
      exact h1
    exact (contDiff_succ_iff_deriv.1 h5).2.2
  have h5 := (favard_step (n := n) hFp fun a b =>
    ((h1.of_le one_le_two).contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval).2
      h4.continuous
  have h6 := favard (n := n) (periodic_deriv hFp)
    (fun a b => (h4.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval)
    (Eventually.of_forall h3)
  rw [← hq] at h5 h6
  have h7 := trigError_le_add (n := n)
    (isBoundedFun_periodic h1.continuous Real.two_pi_pos hFp) h2
  have h8 := h5.trans (mul_le_mul_of_nonneg_left h6 hq0.le)
  have h9 : q * (q * (1 / q ^ 2 * secondModulus univ f q)) = secondModulus univ f q := by
    field_simp
  rw [h9] at h8
  linarith

theorem halfStep_div_two_le {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / (2 * ((n : ℝ) + 1)) ≤ 2 * (n : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity), ← sub_nonneg]
  have h2 : 2 * (n : ℝ)⁻¹ * (2 * ((n : ℝ) + 1)) = 4 + 4 * (n : ℝ)⁻¹ := by
    field_simp
    norm_num
  rw [h2]
  have := Real.pi_le_four
  have : 0 < (n : ℝ)⁻¹ := by positivity
  linarith

theorem isBigO_of_holder {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) {α : ℝ} (hα : 0 < α) {C : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C * |x - y| ^ α) :
    (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-α) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 1 0)
    rwa [sub_zero, abs_one, Real.one_rpow, mul_one] at this
  refine IsBigO.of_bound (2 * (C * 2 ^ α)) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by
    have := Real.pi_pos
    positivity
  rw [Real.norm_of_nonneg (trigError_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  refine (jackson n hf hp).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (modulus_le (by positivity) fun x _ y _ hxy => ?_) zero_le_two
  refine (hC x y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [Real.rpow_neg h1.le, ← Real.inv_rpow h1.le, ← Real.mul_rpow zero_le_two (by positivity)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hxy.trans (halfStep_div_two_le hn)) hα.le

theorem isBigO_of_zygmund {f : ℝ → ℝ} (hf : IsZygmund f) :
    (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  obtain ⟨hc, hp, C, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have := (secondModulus_nonneg _ _ _).trans (hC 1 one_pos)
    rwa [mul_one] at this
  refine IsBigO.of_bound (3 / 2 * (C * 2)) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h2 : 0 < Real.pi / (2 * ((n : ℝ) + 1)) := by
    have := Real.pi_pos
    positivity
  rw [Real.norm_of_nonneg (trigError_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  refine (second_jackson n hc hp).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC _ h2).trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (halfStep_div_two_le hn) hC0

theorem IsBlockSum.holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {A : ℝ} {P : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hf : IsBlockSum ((2 : ℝ) ^ (-α)) A P f) :
    ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * |x - y| ^ α := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 := two_rpow_neg_lt_one hα0
  have hb := hf.abs_le hq0 hq1
  set B := A / (1 - (2 : ℝ) ^ (-α))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hbd : IsBoundedFun univ f := ⟨B, fun t _ => hb t⟩
  have hCA : 0 ≤ blockConst α * A := by
    have := (modulus_nonneg _ _ _).trans (hf.modulus_le hα0 hα1 one_pos le_rfl)
    rwa [Real.one_rpow, mul_one] at this
  refine ⟨blockConst α * A + 2 * B, fun x y => ?_⟩
  rcases (abs_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [sub_eq_zero.1 (abs_eq_zero.1 h0.symm), sub_self, abs_zero]
    positivity
  have h2 : 0 ≤ |x - y| ^ α := by positivity
  rcases le_or_gt |x - y| 1 with h1 | h1
  · refine ((abs_sub_le_modulus hbd (mem_univ x) (mem_univ y) le_rfl).trans
      (hf.modulus_le hα0 hα1 h0 h1)).trans (mul_le_mul_of_nonneg_right ?_ h2)
    linarith
  · have h3 : 1 ≤ |x - y| ^ α := Real.one_le_rpow h1.le hα0.le
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hb x, hb y]
      _ ≤ (blockConst α * A + 2 * B) * 1 := by linarith
      _ ≤ (blockConst α * A + 2 * B) * |x - y| ^ α :=
          mul_le_mul_of_nonneg_left h3 (by positivity)

theorem IsBlockSum.zygmund {A : ℝ} {P : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : IsBlockSum (1 / 2) A P f) :
    IsZygmund f := by
  have hA := hf.nonneg
  refine ⟨hf.continuous (by norm_num) (by norm_num), fun t => ?_, 10 * A, fun h h0 => ?_⟩
  · rw [← (hf.hasSum t).tsum_eq, ← (hf.hasSum (t + 2 * Real.pi)).tsum_eq]
    exact tsum_congr fun k => periodic_of_mem_realTrigPoly (hf.mem k) t
  · refine secondModulus_le (by positivity) fun s hs hsh x _ _ => ?_
    exact (hf.abs_second_difference_le hs x).trans
      (mul_le_mul_of_nonneg_left hsh (by positivity))

/-- **The theorem of Bernstein and Zygmund.** Let `f` be continuous of period `2π`.

1. Let `0 < α < 1`. Then `E_n^*(f) = O(n ^ (-α))` for `n → ∞` if and only if `f` is Hölder
continuous with the exponent `α`.
2. `E_n^*(f) = O(n ^ (-1))` for `n → ∞` if and only if `f` is in the Zygmund class. -/
@[book "thm:jkbn-inverse"]
theorem bernstein_zygmund {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    (∀ α : ℝ, 0 < α → α < 1 →
      ((fun n => trigError n f) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-α)) ↔
        ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * |x - y| ^ α)) ∧
    ((fun n => trigError n f) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) ↔ IsZygmund f) := by
  have hb : IsBoundedFun univ f := isBoundedFun_periodic hf Real.two_pi_pos hp
  refine ⟨fun α h0 h1 => ⟨fun h => ?_, fun ⟨C, hC⟩ => isBigO_of_holder hf hp h0 hC⟩,
    fun h => ?_, isBigO_of_zygmund⟩
  · obtain ⟨A, P, hP⟩ := exists_isBlockSum hb h0 h
    exact hP.holder h0 h1
  · have h2 : (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
      simpa only [Real.rpow_neg_one] using h
    obtain ⟨A, P, hP⟩ := exists_isBlockSum hb one_pos h2
    rw [Real.rpow_neg_one, ← one_div] at hP
    exact hP.zygmund

/-! ## Higher derivatives -/

theorem periodic_iteratedDeriv {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f c) (r : ℕ) :
    Function.Periodic (iteratedDeriv r f) c := by
  induction r with
  | zero => rwa [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih

/-- `r` steps of Favard's theorem. -/
theorem trigError_le_iteratedDeriv (n r : ℕ) {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ r f) :
    trigError n f ≤
      (Real.pi / (2 * ((n : ℝ) + 1))) ^ r * trigError n (iteratedDeriv r f) := by
  induction r generalizing f with
  | zero => rw [pow_zero, one_mul, iteratedDeriv_zero]
  | succ r ih =>
    have h1 : ContDiff ℝ ((r : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
    have h2 : ContDiff ℝ r (deriv f) := (contDiff_succ_iff_deriv.1 h1).2.2
    have h3 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos r)
    have h4 := (favard_step (n := n) hp fun a b =>
      (h3.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval).2 h2.continuous
    have hK : 0 ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by
      have := Real.pi_pos
      positivity
    rw [iteratedDeriv_succ']
    refine h4.trans ((mul_le_mul_of_nonneg_left (ih (periodic_deriv hp) h2) hK).trans_eq ?_)
    ring

/-- The derivatives of a sum of blocks. -/
theorem IsBlockSum.iteratedDeriv (r : ℕ) {q A : ℝ} {P : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : IsBlockSum q A P f) (hq0 : 0 ≤ q) (hq1 : 2 ^ r * q < 1) :
    ContDiff ℝ r f ∧ ∃ Q, IsBlockSum (2 ^ r * q) A Q (iteratedDeriv r f) := by
  induction r generalizing q P f with
  | zero =>
    rw [pow_zero, one_mul] at hq1 ⊢
    rw [iteratedDeriv_zero]
    exact ⟨contDiff_zero.2 (hf.continuous hq0 hq1), P, hf⟩
  | succ r ih =>
    have h1 : 2 * q ≤ 2 ^ (r + 1) * q := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hq0 (one_le_pow₀ one_le_two)) zero_le_two
    obtain ⟨h2, h3⟩ := hf.deriv hq0 (h1.trans_lt hq1)
    have h4 : (2 : ℝ) ^ (r + 1) * q = 2 ^ r * (2 * q) := by ring
    rw [h4] at hq1 ⊢
    obtain ⟨h5, h6⟩ := ih h3 (by positivity) hq1
    rw [iteratedDeriv_succ']
    refine ⟨?_, h6⟩
    have h7 : ContDiff ℝ ((r : WithTop ℕ∞) + 1) f :=
      contDiff_succ_iff_deriv.2 ⟨h2, fun h => by simp at h, h5⟩
    exact_mod_cast h7

/-- The rate of a function whose `r`-th derivative has a rate. -/
theorem isBigO_of_iteratedDeriv {r : ℕ} {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hf : ContDiff ℝ r f) {α : ℝ}
    (h : (fun n => trigError n (iteratedDeriv r f)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-α)) :
    (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-((r : ℝ) + α)) := by
  have h1 : (fun n : ℕ => (Real.pi / (2 * ((n : ℝ) + 1))) ^ r) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(r : ℝ)) := by
    refine IsBigO.of_bound (2 ^ r) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have h2 : 0 ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by
      have := Real.pi_pos
      positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ h2 (halfStep_div_two_le hn) r
  have h2 : (fun n => trigError n f) =O[atTop] fun n : ℕ =>
      (Real.pi / (2 * ((n : ℝ) + 1))) ^ r * trigError n (iteratedDeriv r f) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [one_mul, Real.norm_of_nonneg (trigError_nonneg _ _)]
    exact (trigError_le_iteratedDeriv n r hp hf).trans (Real.le_norm_self _)
  refine (h2.trans (h1.mul h)).congr' EventuallyEq.rfl
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [neg_add, Real.rpow_add h3]

/-- **Rates with derivatives.** Let `f` be continuous of period `2π`, let `r ≥ 1` be an integer and
`0 < α ≤ 1`. Then `E_n^*(f) = O(n ^ (-r-α))` for `n → ∞` if and only if `f` has a continuous
derivative `f^(r)` that is Hölder continuous with the exponent `α` (for `α < 1`) or in the Zygmund
class (for `α = 1`). -/
@[book "cor:jkbn-inverse-smooth"]
theorem inverse_smooth {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    {r : ℕ} (_hr : 1 ≤ r) :
    (∀ α : ℝ, 0 < α → α < 1 →
      ((fun n => trigError n f) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-((r : ℝ) + α))) ↔
        ContDiff ℝ r f ∧ ∃ C : ℝ, ∀ x y,
          |iteratedDeriv r f x - iteratedDeriv r f y| ≤ C * |x - y| ^ α)) ∧
    ((fun n => trigError n f) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-((r : ℝ) + 1))) ↔
      ContDiff ℝ r f ∧ IsZygmund (iteratedDeriv r f)) := by
  have hb : IsBoundedFun univ f := isBoundedFun_periodic hf Real.two_pi_pos hp
  have hpr := periodic_iteratedDeriv hp r
  have key (α : ℝ) (h0 : 0 < α)
      (h : (fun n => trigError n f) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-((r : ℝ) + α))) :
      ContDiff ℝ r f ∧ ∃ A Q, IsBlockSum ((2 : ℝ) ^ (-α)) A Q (iteratedDeriv r f) := by
    obtain ⟨A, P, hP⟩ := exists_isBlockSum hb (by positivity) h
    have h1 : (2 : ℝ) ^ r * (2 : ℝ) ^ (-((r : ℝ) + α)) = (2 : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      congr 1
      ring
    have h2 := hP.iteratedDeriv r (by positivity)
      (by rw [h1]; exact two_rpow_neg_lt_one h0)
    rw [h1] at h2
    exact ⟨h2.1, A, h2.2⟩
  refine ⟨fun α h0 h1 => ⟨fun h => ?_, fun ⟨h, C, hC⟩ => ?_⟩, fun h => ?_, fun ⟨h, hZ⟩ => ?_⟩
  · obtain ⟨h2, A, Q, hQ⟩ := key α h0 h
    exact ⟨h2, hQ.holder h0 h1⟩
  · exact isBigO_of_iteratedDeriv hp h
      (isBigO_of_holder (h.continuous_iteratedDeriv r le_rfl) hpr h0 hC)
  · obtain ⟨h2, A, Q, hQ⟩ := key 1 one_pos h
    rw [Real.rpow_neg_one, ← one_div] at hQ
    exact ⟨h2, hQ.zygmund⟩
  · refine isBigO_of_iteratedDeriv hp h ?_
    simpa only [Real.rpow_neg_one] using isBigO_of_zygmund hZ

end Math3.N23
