/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Definition
import Math3.P3.Ch13Walk
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Probability.HasLawExists
import Mathlib.Topology.UnitInterval

/-!
# P3 Chapter 13: Lévy's construction of Brownian motion

This module states and proves results of Chapter 13 of the volume P3.

* The Schauder functions and the sum of their products.
* The Gaussian tail bound.
* Lévy's construction on `[0, 1]`.
* Brownian motion on `[0, ∞)` and the Wiener measure exist.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### The Schauder functions -/

/-- **Definition (Schauder functions).** The Schauder functions on `[0, 1]` are `s₀(t) = t` and, for
`n ≥ 1` and odd `k` with `1 ≤ k < 2^n`, the tents `s_{n,k}`. This is `s₀`. -/
@[book "def:brown-schauder"]
def brownSchauderZero (t : ℝ) : ℝ := t

/-- **Definition (Schauder functions).** The tent `s_{n,k}` is `0` outside
`[(k-1) 2^{-n}, (k+1) 2^{-n}]`, is linear on each half of that interval, and has the value
`2^{-(n+1)/2}` at its centre `k 2^{-n}`.

In Lean: the tent is written as one formula, with `1 / (√2)^{n+1}` for the height. The theorem
`brown_schauder_tent` proves the description of the book. -/
@[book "def:brown-schauder"]
noncomputable def brownSchauder (n k : ℕ) (t : ℝ) : ℝ :=
  (√2 ^ (n + 1))⁻¹ * max 0 (1 - |2 ^ n * t - k|)

/-- The tent `s_{n,k}` is `0` outside its interval, is linear on each half, and has the height
`1 / (√2)^{n+1}` at its centre. -/
theorem brown_schauder_tent (n k : ℕ) :
    (∀ t, t ∉ Icc (((k : ℝ) - 1) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) → brownSchauder n k t = 0) ∧
    (∀ t ∈ Icc (((k : ℝ) - 1) / 2 ^ n) ((k : ℝ) / 2 ^ n),
      brownSchauder n k t = (√2 ^ (n + 1))⁻¹ * (2 ^ n * t - (k - 1))) ∧
    (∀ t ∈ Icc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n),
      brownSchauder n k t = (√2 ^ (n + 1))⁻¹ * (k + 1 - 2 ^ n * t)) ∧
    brownSchauder n k ((k : ℝ) / 2 ^ n) = (√2 ^ (n + 1))⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h1 : 1 ≤ |2 ^ n * t - k| := by
      by_contra h3
      have h4 := abs_lt.1 (not_le.1 h3)
      refine ht ⟨(div_le_iff₀ h2).2 ?_, (le_div_iff₀ h2).2 ?_⟩
      · linarith [h4.1]
      · linarith [h4.2]
    rw [brownSchauder, max_eq_left (by linarith), mul_zero]
  · have h3 := (div_le_iff₀ h2).1 ht.1
    have h4 := (le_div_iff₀ h2).1 ht.2
    rw [brownSchauder, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · have h3 := (div_le_iff₀ h2).1 ht.1
    have h4 := (le_div_iff₀ h2).1 ht.2
    rw [brownSchauder, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [brownSchauder, mul_div_cancel₀ _ h2.ne', sub_self, abs_zero, sub_zero,
      max_eq_right zero_le_one, mul_one]

theorem brown_schauder_continuous (n k : ℕ) : Continuous (brownSchauder n k) := by
  unfold brownSchauder
  fun_prop

theorem brown_schauder_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ brownSchauder n k t := by
  unfold brownSchauder
  positivity

/-- The tent of height `1/2` on `[0, 1]`. -/
noncomputable def brownTent (x : ℝ) : ℝ := max 0 (min x (1 - x))

theorem brown_tent_out {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : brownTent x = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem brown_tent_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : brownTent x = x := by
  rw [brownTent, min_eq_left (by linarith), max_eq_right h0]

theorem brown_tent_high {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : brownTent x = 1 - x := by
  rw [brownTent, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem brown_tent_nonneg (x : ℝ) : 0 ≤ brownTent x := le_max_left _ _

theorem brown_schauder_eq_tent (n j : ℕ) (t : ℝ) :
    brownSchauder (n + 1) (2 * j + 1) t =
      (√2 ^ (n + 2))⁻¹ * (2 * brownTent (2 ^ n * t - j)) := by
  have e : (2 : ℝ) ^ (n + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * (2 ^ n * t - j) - 1 := by
    push_cast
    ring
  rw [brownSchauder, e]
  congr 1
  generalize (2 : ℝ) ^ n * t - j = x
  rcases le_total x 0 with h0 | h0
  · rw [brown_tent_out (Or.inl h0), abs_of_nonpos (by linarith), max_eq_left (by linarith),
      mul_zero]
  rcases le_total 1 x with h1 | h1
  · rw [brown_tent_out (Or.inr h1), abs_of_nonneg (by linarith), max_eq_left (by linarith),
      mul_zero]
  rcases le_total x (1 / 2) with h2 | h2
  · rw [brown_tent_low h0 h2, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rw [brown_tent_high h2 h1, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring

/-- The product of the positive parts of `min x y` and `1 - max x y`. On `[0, 1]` it is
`min x y - x y`. -/
noncomputable def brownBridge (x y : ℝ) : ℝ := max 0 (min x y) * max 0 (1 - max x y)

theorem brown_bridge_of_le {x y : ℝ} (h : x ≤ y) :
    brownBridge x y = max 0 x * max 0 (1 - y) := by
  rw [brownBridge, min_eq_left h, max_eq_right h]

theorem brown_bridge_comm (x y : ℝ) : brownBridge x y = brownBridge y x := by
  rw [brownBridge, brownBridge, min_comm, max_comm x y]

/-- The bridge kernel is a tent product plus two half size copies of itself. -/
theorem brown_bridge_step (x y : ℝ) :
    brownBridge x y = brownTent x * brownTent y +
      1 / 2 * (brownBridge (2 * x) (2 * y) + brownBridge (2 * x - 1) (2 * y - 1)) := by
  wlog h : x ≤ y generalizing x y with H
  · rw [brown_bridge_comm x y, H y x (not_le.1 h).le, mul_comm (brownTent y),
      brown_bridge_comm (2 * y), brown_bridge_comm (2 * y - 1)]
  rw [brown_bridge_of_le h, brown_bridge_of_le (by linarith), brown_bridge_of_le (by linarith)]
  rcases le_total x 0 with h0 | h0
  · rw [brown_tent_out (Or.inl h0), max_eq_left h0, max_eq_left (show 2 * x ≤ 0 by linarith),
      max_eq_left (show 2 * x - 1 ≤ 0 by linarith)]
    ring
  rcases le_total 1 y with h1 | h1
  · rw [brown_tent_out (Or.inr h1), max_eq_left (show 1 - y ≤ 0 by linarith),
      max_eq_left (show 1 - 2 * y ≤ 0 by linarith),
      max_eq_left (show 1 - (2 * y - 1) ≤ 0 by linarith)]
    ring
  rw [max_eq_right h0, max_eq_right (show 0 ≤ 1 - y by linarith),
    max_eq_right (show 0 ≤ 2 * x by linarith),
    max_eq_right (show 0 ≤ 1 - (2 * y - 1) by linarith)]
  rcases le_total y (1 / 2) with h2 | h2
  · rw [brown_tent_low h0 (h.trans h2), brown_tent_low (h0.trans h) h2,
      max_eq_right (show 0 ≤ 1 - 2 * y by linarith),
      max_eq_left (show 2 * x - 1 ≤ 0 by linarith)]
    ring
  rw [brown_tent_high h2 h1, max_eq_left (show 1 - 2 * y ≤ 0 by linarith)]
  rcases le_total x (1 / 2) with h3 | h3
  · rw [brown_tent_low h0 h3, max_eq_left (show 2 * x - 1 ≤ 0 by linarith)]
    ring
  · rw [brown_tent_high h3 (h.trans h1), max_eq_right (show 0 ≤ 2 * x - 1 by linarith)]
    ring

theorem brown_sum_double (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem brown_bridge_iter (x y : ℝ) (N : ℕ) :
    brownBridge x y =
      ∑ n ∈ Finset.range N, ((2 : ℝ) ^ n)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n), brownTent (2 ^ n * x - j) * brownTent (2 ^ n * y - j) +
      ((2 : ℝ) ^ N)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ N), brownBridge (2 ^ N * x - j) (2 ^ N * y - j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∑ j ∈ Finset.range (2 ^ N), brownBridge (2 ^ N * x - j) (2 ^ N * y - j) =
        ∑ j ∈ Finset.range (2 ^ N), brownTent (2 ^ N * x - j) * brownTent (2 ^ N * y - j) +
          1 / 2 * ∑ j ∈ Finset.range (2 ^ (N + 1)),
            brownBridge (2 ^ (N + 1) * x - j) (2 ^ (N + 1) * y - j) := by
      rw [show 2 ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ, mul_comm],
        brown_sum_double (fun j => brownBridge (2 ^ (N + 1) * x - j) (2 ^ (N + 1) * y - j)),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [brown_bridge_step]
      have e1 : ∀ z : ℝ, 2 * (2 ^ N * z - (j : ℝ)) = 2 ^ (N + 1) * z - ((2 * j : ℕ) : ℝ) :=
        fun z => by push_cast; ring
      have e2 : ∀ z : ℝ, 2 ^ (N + 1) * z - ((2 * j : ℕ) : ℝ) - 1 =
          2 ^ (N + 1) * z - ((2 * j + 1 : ℕ) : ℝ) := fun z => by push_cast; ring
      rw [e1, e1, e2, e2]
    rw [Finset.sum_range_succ, ih, e]
    have e3 : ((2 : ℝ) ^ (N + 1))⁻¹ = (2 ^ N)⁻¹ * (1 / 2) := by
      rw [pow_succ, mul_inv, one_div]
    rw [e3]
    ring

/-- A function that is `0` outside `(0, 1)` and at most `1 - x` inside: the sum of its translates
is at most `1`. -/
theorem brown_translate_sum {q : ℝ → ℝ} (h0 : ∀ x, x ≤ 0 ∨ 1 ≤ x → q x = 0)
    (h1 : ∀ x, 0 ≤ x → x ≤ 1 → q x ≤ 1 - x) (u : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, q (u - j) ≤ 1 := by
  let h : ℝ → ℝ := fun x => max 0 (min x 1)
  have hmono : Monotone h := fun x y hxy => max_le_max_left 0 (min_le_min_right 1 hxy)
  have h2 : ∀ x, q x ≤ h (x + 1) - h x := by
    intro x
    by_cases hx : x ≤ 0 ∨ 1 ≤ x
    · rw [h0 x hx]
      exact sub_nonneg.2 (hmono (by linarith))
    · rw [not_or, not_le, not_le] at hx
      have e1 : h (x + 1) = 1 := by
        change max 0 (min (x + 1) 1) = 1
        rw [min_eq_right (by linarith), max_eq_right zero_le_one]
      have e2 : h x = x := by
        change max 0 (min x 1) = x
        rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
      rw [e1, e2]
      exact h1 x hx.1.le hx.2.le
  have h3 : ∀ j ∈ Finset.range M, q (u - j) ≤ h (u - j + 1) - h (u - (j + 1 : ℕ) + 1) :=
    fun j _ => by
      have e : u - ((j + 1 : ℕ) : ℝ) + 1 = u - j := by push_cast; ring
      rw [e]
      exact h2 _
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_range_sub' fun j : ℕ => h (u - j + 1)]
  have h4 : h (u - (0 : ℕ) + 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h5 : 0 ≤ h (u - M + 1) := le_max_left _ _
  linarith

theorem brown_tent_sum_le (u : ℝ) (M : ℕ) : ∑ j ∈ Finset.range M, brownTent (u - j) ≤ 1 :=
  brown_translate_sum (fun _ => brown_tent_out)
    (fun x _ hx => max_le (by linarith) (min_le_right _ _)) u M

theorem brown_bridge_nonneg (x y : ℝ) : 0 ≤ brownBridge x y :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

theorem brown_bridge_sum_le (u v : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, brownBridge (u - j) (v - j) ≤ 1 := by
  have h1 := brown_translate_sum (q := fun x => brownBridge x (x + (v - u))) (fun x hx => ?_)
    (fun x hx0 hx1 => ?_) u M
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h1
    congr 1
    ring
  · change max 0 (min x (x + (v - u))) * max 0 (1 - max x (x + (v - u))) = 0
    rcases hx with hx | hx
    · rw [max_eq_left ((min_le_left _ _).trans hx), zero_mul]
    · have h2 := le_max_left x (x + (v - u))
      rw [max_eq_left (show 1 - max x (x + (v - u)) ≤ 0 by linarith), mul_zero]
  · change max 0 (min x (x + (v - u))) * max 0 (1 - max x (x + (v - u))) ≤ 1 - x
    have h2 := le_max_left x (x + (v - u))
    have h3 : max 0 (min x (x + (v - u))) ≤ 1 := max_le zero_le_one ((min_le_left _ _).trans hx1)
    have h4 : max 0 (1 - max x (x + (v - u))) ≤ 1 - x := max_le (by linarith) (by linarith)
    exact (mul_le_of_le_one_left (le_max_left _ _) h3).trans h4

/-- The products of the Schauder functions of the levels up to `N`, summed. -/
noncomputable def brownKernel (N : ℕ) (x y : ℝ) : ℝ :=
  x * y + ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ n),
    brownSchauder (n + 1) (2 * j + 1) x * brownSchauder (n + 1) (2 * j + 1) y

theorem brown_kernel_eq (N : ℕ) (x y : ℝ) :
    brownKernel N x y = x * y + brownBridge x y - ((2 : ℝ) ^ N)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ N), brownBridge (2 ^ N * x - j) (2 ^ N * y - j) := by
  have e : ∀ n : ℕ, ∑ j ∈ Finset.range (2 ^ n),
      brownSchauder (n + 1) (2 * j + 1) x * brownSchauder (n + 1) (2 * j + 1) y =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n), brownTent (2 ^ n * x - j) * brownTent (2 ^ n * y - j) := by
    intro n
    have hs : √2 ^ (n + 2) * √2 ^ (n + 2) = (2 : ℝ) ^ (n + 2) := by
      rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [brown_schauder_eq_tent, brown_schauder_eq_tent]
    have e1 : (√2 ^ (n + 2))⁻¹ * (√2 ^ (n + 2))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * (1 / 4) := by
      rw [← mul_inv, hs, pow_add, mul_inv]
      norm_num
    calc _ = (√2 ^ (n + 2))⁻¹ * (√2 ^ (n + 2))⁻¹ *
          (4 * (brownTent (2 ^ n * x - j) * brownTent (2 ^ n * y - j))) := by ring
      _ = _ := by rw [e1]; ring
  rw [brownKernel, Finset.sum_congr rfl fun n _ => e n]
  have h1 := brown_bridge_iter x y N
  linarith

/-- The sum of the products of the Schauder functions is `min(x, y)` on `[0, 1]`. -/
theorem brown_kernel_tendsto {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N => brownKernel N x y) atTop (𝓝 (min x y)) := by
  have h1 : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹ *
      ∑ j ∈ Finset.range (2 ^ N), brownBridge (2 ^ N * x - j) (2 ^ N * y - j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => brown_bridge_nonneg _ _)) (fun N => ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))))
    exact mul_le_of_le_one_right (by positivity) (brown_bridge_sum_le _ _ _)
  have h2 : x * y + brownBridge x y = min x y := by
    rcases le_total x y with h | h
    · rw [brown_bridge_of_le h, max_eq_right hx.1, max_eq_right (by linarith [hy.2]),
        min_eq_left h]
      ring
    · rw [brown_bridge_comm, brown_bridge_of_le h, max_eq_right hy.1,
        max_eq_right (by linarith [hx.2]), min_eq_right h]
      ring
  have h3 := h1.const_sub (x * y + brownBridge x y)
  rw [sub_zero] at h3
  rw [← h2]
  exact h3.congr fun N => (brown_kernel_eq N x y).symm

/-- The tents of one level add up to at most twice their height. -/
theorem brown_schauder_sum_le (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (2 ^ n), brownSchauder (n + 1) (2 * j + 1) t ≤ 2 * (√2 ^ (n + 2))⁻¹ := by
  have e : ∑ j ∈ Finset.range (2 ^ n), brownSchauder (n + 1) (2 * j + 1) t =
      2 * (√2 ^ (n + 2))⁻¹ * ∑ j ∈ Finset.range (2 ^ n), brownTent (2 ^ n * t - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [brown_schauder_eq_tent]
    ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (brown_tent_sum_le _ _)

/-! ### The Gaussian tail bound -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition (Gaussian tail bound).** Let `Z ∼ N(0, 1)` and `φ(x) = e^{-x²/2} / √(2π)`. For
`x > 0`, `P(Z ≥ x) ≤ φ(x) / x`. -/
@[book "prop:brown-gaussian-tail"]
theorem brown_gaussian_tail {Z : Ω → ℝ} (hZ : Measurable Z) (hlaw : P.map Z = gaussianReal 0 1)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ Z ω} ≤ Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) / x := by
  let φ : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 2) / √(2 * Real.pi)
  have hpdf : ∀ u, gaussianPDFReal 0 1 u = φ u := fun u => by
    change (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(u - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) =
      Real.exp (-u ^ 2 / 2) / √(2 * Real.pi)
    rw [NNReal.coe_one, mul_one, mul_one, sub_zero, div_eq_inv_mul (Real.exp _)]
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => by positivity
  have hd : ∀ u : ℝ, HasDerivAt (fun u => -(φ u / x)) (u / x * φ u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-u) u := by
      have h2 := ((hasDerivAt_pow 2 u).neg).div_const 2
      refine h2.congr_deriv ?_
      push_cast
      ring
    have h2 : HasDerivAt φ (Real.exp (-u ^ 2 / 2) * -u / √(2 * Real.pi)) u :=
      h1.exp.div_const _
    refine (h2.div_const x).neg.congr_deriv ?_
    change _ = u / x * (Real.exp (-u ^ 2 / 2) / √(2 * Real.pi))
    ring
  have hlim : Tendsto (fun u => -(φ u / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(u ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two)
    have h2 : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 := ((h2.div_const (√(2 * Real.pi))).div_const x).neg
    rw [zero_div, zero_div, neg_zero] at h3
    refine h3.congr fun u => ?_
    change -(Real.exp (-(u ^ 2 / 2)) / √(2 * Real.pi) / x) =
      -(Real.exp (-u ^ 2 / 2) / √(2 * Real.pi) / x)
    rw [neg_div]
  have hpos : ∀ u ∈ Ioi x, 0 ≤ u / x * φ u := fun u hu =>
    mul_nonneg (div_nonneg (hx.trans hu).le hx.le) (hφ0 u)
  have hint : IntegrableOn (fun u => u / x * φ u) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hd u) hpos hlim
  have hval : ∫ u in Ioi x, u / x * φ u = φ x / x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hint hlim]
    ring
  have hφi : IntegrableOn φ (Ioi x) := by
    have h1 : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
    exact (h1.congr (ae_of_all _ hpdf)).integrableOn
  have h1 : P.real {ω | x ≤ Z ω} = ∫ u in Ioi x, φ u := by
    have h2 : P {ω | x ≤ Z ω} = gaussianReal 0 1 (Ici x) := by
      rw [← hlaw, Measure.map_apply hZ measurableSet_Ici]
      rfl
    rw [measureReal_def, h2, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
      (integral_nonneg fun u => gaussianPDFReal_nonneg 0 1 u), integral_Ici_eq_integral_Ioi]
    exact integral_congr_ae (ae_of_all _ hpdf)
  rw [h1]
  refine le_of_le_of_eq ?_ hval
  refine setIntegral_mono_on hφi hint measurableSet_Ioi fun u hu => ?_
  exact le_mul_of_one_le_left (hφ0 u) ((one_le_div hx).2 (le_of_lt hu))

/-- A two-sided form of the tail bound, for `x ≥ 1`. -/
theorem brown_gaussian_tail_abs [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hlaw : P.map Z = gaussianReal 0 1) {x : ℝ} (hx : 1 ≤ x) :
    P.real {ω | x < |Z ω|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
  have hx0 : 0 < x := by linarith
  have hneg : P.map (fun ω => -Z ω) = gaussianReal 0 1 := by
    have h1 : P.map (fun ω => -Z ω) = (P.map Z).map fun y => -y :=
      (Measure.map_map measurable_neg hZ).symm
    rw [h1, hlaw, gaussianReal_map_neg, neg_zero]
  have hb : Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) / x ≤ Real.exp (-x ^ 2 / 2) := by
    have h1 : 1 ≤ √(2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    rw [div_div]
    refine div_le_self (Real.exp_pos _).le ?_
    exact one_le_mul_of_one_le_of_one_le h1 hx
  have h2 := (brown_gaussian_tail hZ hlaw hx0).trans hb
  have h3 : P.real {ω | x ≤ -Z ω} ≤ Real.exp (-x ^ 2 / 2) :=
    (brown_gaussian_tail hZ.neg hneg hx0).trans hb
  have h4 : {ω | x < |Z ω|} ⊆ {ω | x ≤ Z ω} ∪ {ω | x ≤ -Z ω} := fun ω hω => by
    rcases lt_abs.1 (show x < |Z ω| from hω) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc P.real {ω | x < |Z ω|} ≤ P.real ({ω | x ≤ Z ω} ∪ {ω | x ≤ -Z ω}) := measureReal_mono h4
    _ ≤ P.real {ω | x ≤ Z ω} + P.real {ω | x ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-x ^ 2 / 2) := by linarith

end Tail

/-! ### Lévy's series -/

/-- The indices of the normal variables: `none` for `Z₀`, and `⟨n, j⟩` for `Z_{n+1, 2j+1}`. -/
abbrev BrownIndex : Type := Option (Σ n : ℕ, Fin (2 ^ n))

section Levy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The levels of the series of Lévy: `F₀(t) = Z₀ s₀(t)` and `F_n(t) = ∑_{k odd} Z_{n,k} s_{n,k}(t)`
for `n ≥ 1`. The odd `k < 2^{n+1}` are the numbers `2j + 1` with `j < 2^n`. -/
noncomputable def brownLevel (Z : BrownIndex → Ω → ℝ) : ℕ → ℝ → Ω → ℝ
  | 0, t, ω => Z none ω * brownSchauderZero t
  | n + 1, t, ω => ∑ j : Fin (2 ^ n), Z (some ⟨n, j⟩) ω * brownSchauder (n + 1) (2 * j + 1) t

/-- The coefficient of a normal variable at the time `t`. -/
noncomputable def brownCoeff (t : ℝ) : BrownIndex → ℝ
  | none => t
  | some ⟨n, j⟩ => brownSchauder (n + 1) (2 * j + 1) t

/-- The indices of the first levels. -/
abbrev BrownIndexTo (N : ℕ) : Type := Option (Σ n : Fin N, Fin (2 ^ (n : ℕ)))

/-- The indices of the first levels, as indices. -/
def brownIndexIncl (N : ℕ) : BrownIndexTo N → BrownIndex
  | none => none
  | some ⟨n, j⟩ => some ⟨n, j⟩

theorem brown_indexIncl_injective (N : ℕ) : Function.Injective (brownIndexIncl N) := by
  rintro (_ | ⟨⟨n, hn⟩, j⟩) (_ | ⟨⟨n', hn'⟩, j'⟩) h
  · rfl
  · cases h
  · cases h
  · cases h
    rfl

omit [MeasurableSpace Ω] in
theorem brown_partial_eq (Z : BrownIndex → Ω → ℝ) (N : ℕ) (t : ℝ) (ω : Ω) :
    ∑ n ∈ Finset.range (N + 1), brownLevel Z n t ω =
      ∑ e : BrownIndexTo N, brownCoeff t (brownIndexIncl N e) * Z (brownIndexIncl N e) ω := by
  rw [Finset.sum_range_succ', Fintype.sum_option, add_comm, Fintype.sum_sigma,
    Finset.sum_range fun n => brownLevel Z (n + 1) t ω]
  refine congrArg₂ (· + ·) (mul_comm _ _) ?_
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem brown_coeff_sum (N : ℕ) (x y : ℝ) :
    ∑ e : BrownIndexTo N, brownCoeff x (brownIndexIncl N e) * brownCoeff y (brownIndexIncl N e) =
      brownKernel N x y := by
  rw [Fintype.sum_option, Fintype.sum_sigma, brownKernel,
    Finset.sum_range fun n => ∑ j ∈ Finset.range (2 ^ n),
      brownSchauder (n + 1) (2 * j + 1) x * brownSchauder (n + 1) (2 * j + 1) y]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_range fun j : ℕ =>
    brownSchauder (n + 1) (2 * j + 1) x * brownSchauder (n + 1) (2 * j + 1) y]
  rfl

theorem brown_level_measurable {Z : BrownIndex → Ω → ℝ} (hZ : ∀ e, Measurable (Z e)) (n : ℕ)
    (t : ℝ) : Measurable (brownLevel Z n t) := by
  cases n with
  | zero => exact (hZ none).mul_const _
  | succ n => exact Finset.measurable_fun_sum _ fun j _ => (hZ _).mul_const _

omit [MeasurableSpace Ω] in
theorem brown_level_continuous (Z : BrownIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Continuous fun t => brownLevel Z n t ω := by
  cases n with
  | zero => exact continuous_const.mul continuous_id
  | succ n =>
    change Continuous fun t : ℝ => ∑ j : Fin (2 ^ n),
      Z (some ⟨n, j⟩) ω * brownSchauder (n + 1) (2 * j + 1) t
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous (brownSchauder (n + 1) (2 * j + 1)) := brown_schauder_continuous _ _
    have h2 : Continuous fun _ : ℝ => Z (some ⟨n, j⟩) ω := continuous_const
    exact h2.mul h1

/-- The characteristic function of a weighted sum of independent `N(0, 1)` variables. -/
theorem brown_chf_normal_sum [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ e, Measurable (Y e)) (hind : iIndepFun Y P)
    (hlaw : ∀ e, P.map (Y e) = gaussianReal 0 1) (w : ι → ℝ) :
    chf P (fun ω => ∑ e, w e * Y e ω) 1 =
      ((Real.exp (-((∑ e, w e ^ 2) / 2)) : ℝ) : ℂ) := by
  have hm : ∀ e, Measurable fun ω => w e * Y e ω := fun e => (hY e).const_mul _
  have hind' : iIndepFun (fun e ω => w e * Y e ω) P :=
    hind.comp (fun e (x : ℝ) => w e * x) fun e => measurable_const_mul (w e)
  have h1 : ∀ e, charFun (P.map fun ω => w e * Y e ω) 1 =
      ((Real.exp (-(w e ^ 2 / 2)) : ℝ) : ℂ) := by
    intro e
    have h2 : P.map (fun ω => w e * Y e ω) =
        gaussianReal (w e * 0) (NNReal.mk (w e ^ 2) (sq_nonneg _) * 1) := by
      rw [← gaussianReal_map_const_mul, ← hlaw e, Measure.map_map (measurable_const_mul _) (hY e)]
      rfl
    rw [h2, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [chf_eq_charFun (Finset.measurable_fun_sum _ fun e _ => hm e),
    hind'.charFun_map_fun_sum_eq_prod fun e => (hm e).aemeasurable, Finset.prod_apply,
    Finset.prod_congr rfl fun e _ => h1 e, ← Complex.ofReal_prod, ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.sum_div]

/-- The characteristic functions converge when the variables converge almost surely. -/
theorem brown_chf_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    {Y' : Ω → ℝ} (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω))) (t : ℝ) :
    Tendsto (fun n => chf P (Y n) t) atTop (𝓝 (chf P Y' t)) := by
  unfold chf
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun ω => (chf_norm_exp t _).le) ?_
  · exact (chf_integrable (hY n) t).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * t * x) := by fun_prop
    exact (hc.tendsto _).comp hω

/-- The limit of the series of Lévy at finitely many times is a Gaussian vector. -/
theorem brown_levy_vector [IsProbabilityMeasure P] {Z : BrownIndex → Ω → ℝ}
    (hZ : ∀ e, Measurable (Z e)) (hind : iIndepFun Z P)
    (hlaw : ∀ e, P.map (Z e) = gaussianReal 0 1) {B : unitInterval → Ω → ℝ}
    (hB : ∀ t, Measurable (B t))
    (hlim : ∀ᵐ ω ∂P, ∀ t : unitInterval,
      Tendsto (fun N => ∑ n ∈ Finset.range N, brownLevel Z n t ω) atTop (𝓝 (B t ω)))
    {m : ℕ} (t : Fin m → unitInterval) :
    LindGaussianVector P (fun ω => WithLp.toLp 2 fun i => B (t i) ω) 0
      (brownMinMatrix fun i => unitInterval.toNNReal (t i)) := by
  refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => hB (t i)),
    brown_minMatrix_posSemidef _, fun u => ?_⟩
  have h1 := chf_linear_form P (fun ω => WithLp.toLp 2 fun i => B (t i) ω) u 1
  rw [one_smul] at h1
  rw [← h1]
  let w : ∀ N, BrownIndexTo N → ℝ := fun N e => ∑ i, u i * brownCoeff (t i) (brownIndexIncl N e)
  -- the partial sums
  have h2 : ∀ N ω, ∑ i, u i * ∑ n ∈ Finset.range (N + 1), brownLevel Z n (t i) ω =
      ∑ e, w N e * Z (brownIndexIncl N e) ω := by
    intro N ω
    simp only [brown_partial_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    change _ = (∑ i, u i * brownCoeff (t i) (brownIndexIncl N e)) * Z (brownIndexIncl N e) ω
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have h3 : ∀ N, chf P (fun ω => ∑ i, u i * ∑ n ∈ Finset.range (N + 1),
      brownLevel Z n (t i) ω) 1 = ((Real.exp (-((∑ e, w N e ^ 2) / 2)) : ℝ) : ℂ) := by
    intro N
    rw [funext (h2 N)]
    exact brown_chf_normal_sum (fun e => hZ _) (hind.precomp (brown_indexIncl_injective N))
      (fun e => hlaw _) (w N)
  have h4 : ∀ N, ∑ e, w N e ^ 2 = ∑ i, ∑ j, u i * u j * brownKernel N (t i) (t j) := by
    intro N
    have e1 : ∀ e, w N e ^ 2 = ∑ i, ∑ j, u i * u j *
        (brownCoeff (t i) (brownIndexIncl N e) * brownCoeff (t j) (brownIndexIncl N e)) := by
      intro e
      change (∑ i, u i * brownCoeff (t i) (brownIndexIncl N e)) ^ 2 = _
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, brown_coeff_sum]
  have h5 : Tendsto (fun N => ∑ e, w N e ^ 2) atTop
      (𝓝 (∑ i, ∑ j, u i * u j * min (t i : ℝ) (t j))) := by
    refine Tendsto.congr (fun N => (h4 N).symm) ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (brown_kernel_tendsto (t i).2 (t j).2).const_mul _
  have h6 : Tendsto (fun N => ((Real.exp (-((∑ e, w N e ^ 2) / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-((∑ i, ∑ j, u i * u j * min (t i : ℝ) (t j)) / 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (h5.div_const 2).neg)
  have h7 : Tendsto (fun N => chf P (fun ω => ∑ i, u i * ∑ n ∈ Finset.range (N + 1),
      brownLevel Z n (t i) ω) 1) atTop (𝓝 (chf P (fun ω => ∑ i, u i * B (t i) ω) 1)) := by
    refine brown_chf_tendsto (fun N => Finset.measurable_fun_sum _ fun i _ =>
      (Finset.measurable_fun_sum _ fun n _ => brown_level_measurable hZ n _).const_mul _) ?_ 1
    filter_upwards [hlim] with ω hω
    exact tendsto_finsetSum _ fun i _ =>
      ((hω (t i)).comp (tendsto_add_atTop_nat 1)).const_mul _
  have h8 := tendsto_nhds_unique h7 (h6.congr fun N => (h3 N).symm)
  refine h8.trans ?_
  have e2 : u.ofLp ⬝ᵥ Matrix.mulVec (brownMinMatrix fun i => unitInterval.toNNReal (t i)) u.ofLp =
      ∑ i, ∑ j, u i * u j * min (t i : ℝ) (t j) := by
    unfold dotProduct Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change u i * (min (t i : ℝ) (t j) * u j) = _
    ring
  have e3 : u.ofLp ⬝ᵥ (0 : EuclideanSpace ℝ (Fin m)).ofLp = 0 := dotProduct_zero _
  rw [e2, e3, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The event that the normal variables of the high levels are small. -/
def brownGoodSet (Z : BrownIndex → Ω → ℝ) : Set Ω :=
  {ω | ∃ N : ℕ, ∀ n ≥ N, ∀ j : Fin (2 ^ n), |Z (some ⟨n, j⟩) ω| ≤ 2 * √(n + 1)}

theorem brown_goodSet_measurable {Z : BrownIndex → Ω → ℝ} (hZ : ∀ e, Measurable (Z e)) :
    MeasurableSet (brownGoodSet Z) := by
  have e : brownGoodSet Z = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : n ≥ N, ⋂ j : Fin (2 ^ n),
      {ω | |Z (some ⟨n, j⟩) ω| ≤ 2 * √(n + 1)} := by
    ext ω
    simp only [brownGoodSet, Set.mem_iUnion, Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => ?_
  have h1 : Measurable fun ω => |Z (some ⟨n, j⟩) ω| := continuous_abs.measurable.comp (hZ _)
  exact h1 measurableSet_Iic

/-- By the tail bound and the first lemma of Borel and Cantelli, the event has the probability
`1`. -/
theorem brown_goodSet_ae [IsProbabilityMeasure P] {Z : BrownIndex → Ω → ℝ}
    (hZ : ∀ e, Measurable (Z e)) (hlaw : ∀ e, P.map (Z e) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, ω ∈ brownGoodSet Z := by
  let bad : ℕ → Set Ω := fun n => ⋃ j : Fin (2 ^ n), {ω | 2 * √(n + 1) < |Z (some ⟨n, j⟩) ω|}
  let r : ℝ := 2 * Real.exp (-2)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    change 2 * Real.exp (-2) < 1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith
  have h1 : ∀ n, P (bad n) ≤ ENNReal.ofReal (r ^ (n + 1)) := by
    intro n
    have h2 : P.real (bad n) ≤ r ^ (n + 1) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hs : (1 : ℝ) ≤ √((n : ℝ) + 1) := by
        rw [Real.one_le_sqrt]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h3 : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ n))),
          P.real {ω | 2 * √((n : ℝ) + 1) < |Z (some ⟨n, j⟩) ω|} ≤
            2 * Real.exp (-2) ^ (n + 1) := by
        intro j _
        refine (brown_gaussian_tail_abs (hZ _) (hlaw _) (by linarith)).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]
        congr 2
        rw [neg_div, mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        ring
      refine (Finset.sum_le_card_nsmul _ _ _ h3).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = (2 * Real.exp (-2)) ^ (n + 1)
      rw [mul_pow]
      push_cast
      ring
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h2
  have h2 : ∑' n, P (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (Pi.le_def.2 h1))
    exact ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0 hr1)).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h2] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N, fun n hn j => ?_⟩
  by_contra h3
  exact hN n hn (Set.mem_iUnion.2 ⟨j, not_le.1 h3⟩)

omit [MeasurableSpace Ω] in
/-- On the good event the series of Lévy converges uniformly on `[0, 1]`. -/
theorem brown_levy_uniform (Z : BrownIndex → Ω → ℝ) {ω : Ω} (hω : ω ∈ brownGoodSet Z) :
    TendstoUniformly (fun N (t : unitInterval) => ∑ n ∈ Finset.range N, brownLevel Z n t ω)
      (fun t : unitInterval => ∑' n, brownLevel Z n t ω) atTop := by
  obtain ⟨N, hN⟩ := hω
  let q : ℝ := (√2)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    refine inv_lt_one_of_one_lt₀ ?_
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsum : Summable fun n : ℕ => 4 * ((n : ℝ) ^ 1 * q ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left 4
  rw [← tendstoUniformlyOn_univ]
  refine tendstoUniformlyOn_tsum_nat_eventually hsum ?_
  refine eventually_atTop.2 ⟨N + 1, fun n hn t _ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnN : n ≥ N := by omega
  have h1 : ‖brownLevel Z (n + 1) t ω‖ ≤
      ∑ j : Fin (2 ^ n), 2 * √((n : ℝ) + 1) * brownSchauder (n + 1) (2 * j + 1) t := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (brown_schauder_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (hN n hnN j) (brown_schauder_nonneg _ _ _)
  refine h1.trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_range fun j : ℕ => brownSchauder (n + 1) (2 * j + 1) t]
  have h2 : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : (√2 ^ (n + 2))⁻¹ ≤ q ^ (n + 1) := by
    change (√2 ^ (n + 2))⁻¹ ≤ (√2)⁻¹ ^ (n + 1)
    rw [← inv_pow]
    refine pow_le_pow_of_le_one hq0 ?_ (by omega)
    exact (le_of_eq (abs_of_nonneg hq0).symm).trans hq1.le
  calc 2 * √((n : ℝ) + 1) * ∑ j ∈ Finset.range (2 ^ n), brownSchauder (n + 1) (2 * j + 1) t
      ≤ 2 * ((n : ℝ) + 1) * (2 * q ^ (n + 1)) := by
        refine mul_le_mul (by linarith) ?_
          (Finset.sum_nonneg fun j _ => brown_schauder_nonneg _ _ _) (by positivity)
        exact (brown_schauder_sum_le n t).trans (by linarith)
    _ = 4 * (((n + 1 : ℕ) : ℝ) ^ 1 * q ^ (n + 1)) := by
        push_cast
        ring

/-- **Theorem (Lévy's construction).** Let `Z₀` and `Z_{n,k}` be independent `N(0, 1)` variables.
Almost surely, the series `∑ F_n(t)` converges uniformly on `[0, 1]`. Its sum `B(t)` is a Brownian
motion on `[0, 1]`: `B` is a Gaussian process with the mean `0` and the covariance `min(s, t)` on
`[0, 1]`, and every path is continuous.

In Lean: `F_n` is `brownLevel Z n`. As in the proof of the book, `B` is `0` on the null set where
the series fails to converge. -/
@[book "thm:brown-levy-construction"]
theorem brown_levy_construction [IsProbabilityMeasure P] {Z : BrownIndex → Ω → ℝ}
    (hZ : ∀ e, Measurable (Z e)) (hind : iIndepFun Z P)
    (hlaw : ∀ e, P.map (Z e) = gaussianReal 0 1) :
    ∃ B : unitInterval → Ω → ℝ,
      (∀ᵐ ω ∂P, TendstoUniformly
        (fun N (t : unitInterval) => ∑ n ∈ Finset.range N, brownLevel Z n t ω)
        (fun t => B t ω) atTop) ∧
      (∀ ω, Continuous fun t => B t ω) ∧
      BrownGaussianProcess B P ∧ (∀ t, brownMean B P t = 0) ∧
      ∀ s t, brownCov B P s t = min (s : ℝ) t := by
  classical
  let B : unitInterval → Ω → ℝ := fun t =>
    (brownGoodSet Z).indicator fun ω => ∑' n, brownLevel Z n t ω
  have hin : ∀ ω ∈ brownGoodSet Z, (fun t => B t ω) = fun t : unitInterval =>
      ∑' n, brownLevel Z n t ω := fun ω hω => funext fun t => Set.indicator_of_mem hω _
  have hout : ∀ ω ∉ brownGoodSet Z, (fun t => B t ω) = fun _ => 0 := fun ω hω =>
    funext fun t => Set.indicator_of_notMem hω _
  have hunif : ∀ ω ∈ brownGoodSet Z, TendstoUniformly
      (fun N (t : unitInterval) => ∑ n ∈ Finset.range N, brownLevel Z n t ω)
      (fun t => B t ω) atTop := fun ω hω => by
    rw [hin ω hω]
    exact brown_levy_uniform Z hω
  have hcont : ∀ ω, Continuous fun t => B t ω := by
    intro ω
    by_cases hω : ω ∈ brownGoodSet Z
    · refine (hunif ω hω).continuous (Eventually.of_forall fun N => ?_).frequently
      exact continuous_finsetSum _ fun n _ =>
        (brown_level_continuous Z n ω).comp continuous_subtype_val
    · rw [hout ω hω]
      exact continuous_const
  have hmeas : ∀ t, Measurable (B t) := by
    intro t
    refine measurable_of_tendsto_metrizable (f := fun N => (brownGoodSet Z).indicator fun ω =>
      ∑ n ∈ Finset.range N, brownLevel Z n t ω) (fun N => ?_) ?_
    · exact (Finset.measurable_fun_sum _ fun n _ => brown_level_measurable hZ n _).indicator
        (brown_goodSet_measurable hZ)
    · refine tendsto_pi_nhds.2 fun ω => ?_
      by_cases hω : ω ∈ brownGoodSet Z
      · refine ((hunif ω hω).tendsto_at t).congr fun N => ?_
        exact (Set.indicator_of_mem hω fun ω => ∑ n ∈ Finset.range N, brownLevel Z n t ω).symm
      · have h1 : B t ω = 0 := congrFun (hout ω hω) t
        rw [h1]
        refine tendsto_const_nhds.congr fun N => ?_
        exact (Set.indicator_of_notMem hω fun ω => ∑ n ∈ Finset.range N, brownLevel Z n t ω).symm
  have hgood := brown_goodSet_ae hZ hlaw
  have hV : ∀ {m : ℕ} (t : Fin m → unitInterval),
      LindGaussianVector P (fun ω => WithLp.toLp 2 fun i => B (t i) ω) 0
        (brownMinMatrix fun i => unitInterval.toNNReal (t i)) := fun t =>
    brown_levy_vector hZ hind hlaw hmeas
      (hgood.mono fun ω hω t => (hunif ω hω).tendsto_at t) t
  refine ⟨B, hgood.mono fun ω hω => hunif ω hω, hcont, fun m t => ⟨_, _, hV t⟩, fun t => ?_,
    fun s t => ?_⟩
  · exact (lind_gaussian_moments (hV fun _ : Fin 1 => t)).1 0
  · exact (lind_gaussian_moments (hV ![s, t])).2 0 1

end Levy

/-! ### Brownian motion on `[0, ∞)` and the Wiener measure exist -/

/-- The time change `t ↦ t / (1 + t)` from `[0, ∞)` to `[0, 1)`. -/
noncomputable def brownTimeChange (t : ℝ≥0) : unitInterval :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.2 (by positivity), (div_le_one (by positivity)).2 (by simp)⟩

theorem brown_timeChange_continuous : Continuous brownTimeChange := by
  refine Continuous.subtype_mk ?_ _
  exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by
    positivity

/-- **Brownian motion exists.** The motion `B` on `[0, 1]` gives the motion
`W_t = (1 + t) (B(t/(1+t)) - t/(1+t) · B(1))` on `[0, ∞)`. Every path is continuous. -/
theorem brown_motion_exists : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ BrownMotion W P ∧
      ∀ ω, Continuous fun t => W t ω := by
  obtain ⟨Ω, _, P, Z, hZ, hlaw, hind, hP⟩ := exists_iid BrownIndex (gaussianReal 0 1)
  obtain ⟨B, -, hc, hG, hmean, hcov⟩ :=
    brown_levy_construction hZ hind fun e => (hlaw e).map_eq
  have hm := hG.measurable
  have hG' := (brown_gaussian_process_iff.1 hG).2
  have h2 : ∀ t, MemLp (B t) 2 P := fun t => (hG'.hasGaussianLaw_eval t).memLp_two
  have hi : ∀ t, Integrable (B t) P := fun t => (h2 t).integrable one_le_two
  let a : ℝ≥0 → unitInterval := brownTimeChange
  let W : ℝ≥0 → Ω → ℝ := fun t ω => (1 + (t : ℝ)) * (B (a t) ω - (a t : ℝ) * B 1 ω)
  have hWm : ∀ t, Measurable (W t) := fun t =>
    ((hm _).sub ((hm 1).const_mul _)).const_mul _
  have hWG : IsGaussianProcess W P := by
    refine hG'.of_isGaussianProcess fun s => ?_
    classical
    refine ⟨{a s, 1}, (1 + (s : ℝ)) • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ({a s, 1} : Finset unitInterval) => ℝ) ⟨a s, by simp⟩ -
        (a s : ℝ) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({a s, 1} : Finset unitInterval) => ℝ) ⟨1, by simp⟩), fun ω => rfl⟩
  have hWmean : ∀ t, ∫ ω, W t ω ∂P = 0 := by
    intro t
    have h3 : ∫ ω, B (a t) ω ∂P = 0 := hmean _
    have h4 : ∫ ω, B 1 ω ∂P = 0 := hmean _
    change ∫ ω, (1 + (t : ℝ)) * (B (a t) ω - (a t : ℝ) * B 1 ω) ∂P = 0
    rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul _), integral_const_mul, h3, h4]
    ring
  have hWcov : ∀ s t : ℝ≥0, s ≤ t → cov[W s, W t; P] = s := by
    intro s t hst
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    have hs0 : (0 : ℝ) < 1 + s := by positivity
    have ht0 : (0 : ℝ) < 1 + t := by positivity
    have hab : (a s : ℝ) ≤ a t := by
      change (s : ℝ) / (1 + s) ≤ t / (1 + t)
      rw [div_le_div_iff₀ hs0 ht0]
      linarith
    have h1 : ∀ x : unitInterval, MemLp (fun ω => (x : ℝ) * B 1 ω) 2 P := fun x =>
      (h2 1).const_mul _
    change cov[fun ω => (1 + (s : ℝ)) * (B (a s) ω - (a s : ℝ) * B 1 ω),
      fun ω => (1 + (t : ℝ)) * (B (a t) ω - (a t : ℝ) * B 1 ω); P] = s
    have c : ∀ x y, cov[B x, B y; P] = min (x : ℝ) y := hcov
    have e1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sub_fun_sub (h2 _) (h1 _) (h2 _) (h1 _), covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right, c, c, c, c,
      e1, min_eq_left hab, min_eq_left (a s).2.2, min_eq_right (a t).2.2, min_self]
    change (1 + (s : ℝ)) * ((1 + (t : ℝ)) * ((s : ℝ) / (1 + s) - (t : ℝ) / (1 + t) *
      ((s : ℝ) / (1 + s)) - (s : ℝ) / (1 + s) * ((t : ℝ) / (1 + t)) +
        (s : ℝ) / (1 + s) * ((t : ℝ) / (1 + t) * 1))) = s
    field_simp
    ring
  have hWc : ∀ ω, Continuous fun t => W t ω := by
    intro ω
    have h3 : Continuous fun t : ℝ≥0 => B (a t) ω := (hc ω).comp brown_timeChange_continuous
    have h4 : Continuous fun t : ℝ≥0 => (a t : ℝ) :=
      continuous_subtype_val.comp brown_timeChange_continuous
    exact (continuous_const.add NNReal.continuous_coe).mul (h3.sub (h4.mul continuous_const))
  exact ⟨Ω, _, P, W, hP, ⟨brown_laws_iff.2
    ⟨hWm, hWG.isPreBrownianReal_of_covariance hWmean hWcov⟩, ae_of_all _ hWc⟩, hWc⟩

/-- **The Wiener measure exists.** It is the image law of a Brownian motion with continuous
paths. -/
theorem brown_wiener_exists : ∃ W : Measure C(ℝ≥0, ℝ), BrownWiener W := by
  obtain ⟨Ω, _, P, B, hP, hB, hc⟩ := brown_motion_exists
  have hm := hB.laws.gaussian.measurable
  let F : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => B t ω, hc ω⟩
  have hF : Measurable F := by
    refine Measurable.of_le_map (le_of_eq_of_le brown_borel_eq_coordinates ?_)
    exact iSup_le fun t => MeasurableSpace.comap_le_iff_le_map.2 (hm t)
  have h1 : ∀ t : ℝ≥0, Measurable fun w : C(ℝ≥0, ℝ) => w t := fun t =>
    ContinuousMap.measurable_eval t
  have hPm : IsProbabilityMeasure (P.map F) := inferInstance
  refine ⟨P.map F, hPm, ⟨?_, ae_of_all _ fun w => w.continuous⟩⟩
  refine brown_laws_iff.2 ⟨h1, ⟨fun I => ?_⟩⟩
  have h2 := (brown_laws_iff.1 hB.laws).2.hasLaw I
  have h3 : Measurable fun w : C(ℝ≥0, ℝ) => I.restrict fun t => w t :=
    Measurable.of_eval fun t => h1 t
  refine ⟨h3.aemeasurable, ?_⟩
  rw [Measure.map_map h3 hF]
  exact h2.map_eq

end Math3.P3
