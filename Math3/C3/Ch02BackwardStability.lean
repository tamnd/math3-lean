/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Math3.C1.Ch01FloatingPoint
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 2: Backward stability

This file states the chapter on the analysis of rounding errors in the basic operations of
linear algebra. It covers:

* Welford's update of the mean and of the sum of squares;
* the rules for the constants `γ_n = n u / (1 - n u)`, which are `Math3.C1.flpGamma u n`.

Not stated here: the error of an inner product in any order, of a matrix product and of
Strassen's method, the notions of stability, the backward errors and the theorems of Rigal and
Gaches and of Oettli and Prager, the forward error of substitution, and the running and
probabilistic bounds. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset

namespace Math3.C3

open Math3.C1

/-- The mean `m_k = (x_1 + ⋯ + x_k) / k` of the first `k` values. -/
noncomputable def bksMean (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 k, x i) / k

/-- The sum of squares `S_k = ∑_{i=1}^k (x_i - m_k)^2` of the first `k` values. -/
noncomputable def bksSS (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 k, (x i - bksMean x k) ^ 2

theorem bksSS_eq (x : ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    bksSS x k = ∑ i ∈ Icc 1 k, x i ^ 2 - (∑ i ∈ Icc 1 k, x i) ^ 2 / k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have key : ∀ s : ℝ, ∑ i ∈ Icc 1 k, (x i - s / k) ^ 2 =
      ∑ i ∈ Icc 1 k, x i ^ 2 - 2 * (s / k) * ∑ i ∈ Icc 1 k, x i + k * (s / k) ^ 2 := by
    intro s
    have e : ∀ i ∈ Icc 1 k, (x i - s / k) ^ 2 = x i ^ 2 - 2 * (s / k) * x i + (s / k) ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  unfold bksSS bksMean
  rw [key]
  have hm : (k : ℝ) * ((∑ i ∈ Icc 1 k, x i) / k) = ∑ i ∈ Icc 1 k, x i :=
    mul_div_cancel₀ _ hk'
  linear_combination ((∑ i ∈ Icc 1 k, x i) / k) * hm

theorem bks_sum_succ (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Icc 1 (k + 1), f i = ∑ i ∈ Icc 1 k, f i + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

/-- **Welford's update.** Let $m_1 = x_1$ and $S_1 = 0$. For $k = 2, \dots, n$ let
$d_k = x_k - m_{k - 1}$. Then $m_k = m_{k - 1} + d_k / k$ and
$S_k = S_{k - 1} + d_k (x_k - m_k) = S_{k - 1} + \frac{k - 1}{k} d_k^2$.

In Lean: `m_k` is `bksMean x k` and `S_k` is `bksSS x k`, the mean and the sum of squares of
`x_1, …, x_k`. The update is stated for the step from `k` to `k + 1` with `k ≥ 1`. -/
@[book "prop:bks-welford"]
theorem bks_welford (x : ℕ → ℝ) :
    bksMean x 1 = x 1 ∧ bksSS x 1 = 0 ∧
      ∀ k : ℕ, 1 ≤ k →
        bksMean x (k + 1) = bksMean x k + (x (k + 1) - bksMean x k) / (k + 1) ∧
        bksSS x (k + 1) =
          bksSS x k + (x (k + 1) - bksMean x k) * (x (k + 1) - bksMean x (k + 1)) ∧
        bksSS x (k + 1) = bksSS x k + k / (k + 1) * (x (k + 1) - bksMean x k) ^ 2 := by
  refine ⟨by simp [bksMean], by simp [bksSS, bksMean], fun k hk => ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [bksSS_eq x (show k + 1 ≠ 0 by omega), bksSS_eq x (show k ≠ 0 by omega)]
  simp only [bksMean, bks_sum_succ]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- A quantity `θ` of the form `∏_{i=1}^k (1 + δ_i)^{ρ_i} - 1` with `|δ_i| ≤ u` and
`ρ_i = ± 1`. -/
def BksTheta (u : ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ (δ : Fin k → ℝ) (ρ : Fin k → ℤ), (∀ i, |δ i| ≤ u) ∧ (∀ i, ρ i = 1 ∨ ρ i = -1) ∧
    t = ∏ i, (1 + δ i) ^ ρ i - 1

theorem bks_gamma_eq {u : ℝ} {m : ℕ} (hm : (m : ℝ) * u < 1) :
    flpGamma u m = (1 - m * u)⁻¹ - 1 := by
  have hne : 1 - (m : ℝ) * u ≠ 0 := by linarith
  unfold flpGamma
  rw [div_eq_iff hne, sub_mul, inv_mul_cancel₀ hne]
  ring

theorem bks_theta_bound {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : (n : ℝ) * u < 1) {t : ℝ}
    (ht : BksTheta u n t) : |t| ≤ flpGamma u n := by
  obtain ⟨δ, ρ, hδ, hρ, rfl⟩ := ht
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [flpGamma]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hu1 : u < 1 := by nlinarith
  have h1u : 0 < 1 - u := by linarith
  have hpos : 0 < 1 - n * u := by linarith
  have hfac : ∀ i, 1 - u ≤ (1 + δ i) ^ ρ i ∧ (1 + δ i) ^ ρ i ≤ (1 - u)⁻¹ := by
    intro i
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hδ i)
    have hd : 0 < 1 + δ i := by linarith
    have hup : 1 + u ≤ (1 - u)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1u]
      nlinarith
    rcases hρ i with h | h
    · rw [h, zpow_one]
      exact ⟨by linarith, by linarith⟩
    · rw [h, zpow_neg_one]
      refine ⟨?_, inv_anti₀ h1u (by linarith)⟩
      rw [← one_div, le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hhi h1u.le]
  have hlo : (1 - u) ^ n ≤ ∏ i, (1 + δ i) ^ ρ i := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => h1u.le) (fun i _ => (hfac i).1)
  have hhi : ∏ i, (1 + δ i) ^ ρ i ≤ ((1 - u) ^ n)⁻¹ := by
    rw [← inv_pow, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => h1u.le.trans (hfac i).1) (fun i _ => (hfac i).2)
  have hbern : 1 - n * u ≤ (1 - u) ^ n := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) n
    rw [← sub_eq_add_neg] at h
    linarith
  have hinv : ((1 - u) ^ n)⁻¹ ≤ (1 - n * u)⁻¹ := inv_anti₀ hpos hbern
  have hg : n * u ≤ flpGamma u n := by
    unfold flpGamma
    rw [le_div_iff₀ hpos]
    have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
    nlinarith [mul_nonneg hnu hnu]
  rw [bks_gamma_eq hn] at hg ⊢
  rw [abs_le]
  constructor <;> linarith

theorem bks_theta_append {u : ℝ} {k j : ℕ} {a b : ℝ} (ha : BksTheta u k a)
    (hb : BksTheta u j b) :
    BksTheta u (k + j) ((1 + a) * (1 + b) - 1) ∧ BksTheta u (k + j) ((1 + a) / (1 + b) - 1) := by
  obtain ⟨δ₁, ρ₁, hδ₁, hρ₁, rfl⟩ := ha
  obtain ⟨δ₂, ρ₂, hδ₂, hρ₂, rfl⟩ := hb
  have hδ : ∀ i, |Fin.append δ₁ δ₂ i| ≤ u := by
    intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact hδ₁ i
    | right i => simp only [Fin.append_right]; exact hδ₂ i
  refine ⟨⟨Fin.append δ₁ δ₂, Fin.append ρ₁ ρ₂, hδ, ?_, ?_⟩,
    ⟨Fin.append δ₁ δ₂, Fin.append ρ₁ (-ρ₂), hδ, ?_, ?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact hρ₁ i
    | right i => simp only [Fin.append_right]; exact hρ₂ i
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, add_sub_cancel]
  · intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact hρ₁ i
    | right i =>
      simp only [Fin.append_right, Pi.neg_apply]
      rcases hρ₂ i with h | h
      · right; rw [h]
      · left; rw [h, neg_neg]
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, zpow_neg,
      Finset.prod_inv_distrib, add_sub_cancel, div_eq_mul_inv]

theorem bks_gamma_add {u : ℝ} (hu : 0 ≤ u) {k j : ℕ} (hkj : ((k + j : ℕ) : ℝ) * u < 1) :
    flpGamma u k + flpGamma u j + flpGamma u k * flpGamma u j ≤ flpGamma u (k + j) := by
  have hkj' : ((k : ℝ) + j) * u < 1 := by exact_mod_cast hkj
  have hk0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hj0 : 0 ≤ (j : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hk : (k : ℝ) * u < 1 := by nlinarith
  have hj : (j : ℝ) * u < 1 := by nlinarith
  rw [bks_gamma_eq hk, bks_gamma_eq hj, bks_gamma_eq hkj]
  push_cast
  have hC : 0 < 1 - ((k : ℝ) + j) * u := by linarith
  have hCAB : 1 - ((k : ℝ) + j) * u ≤ (1 - k * u) * (1 - j * u) := by
    nlinarith [mul_nonneg hk0 hj0]
  have h := inv_anti₀ hC hCAB
  rw [mul_inv] at h
  calc (1 - (k : ℝ) * u)⁻¹ - 1 + ((1 - j * u)⁻¹ - 1) + ((1 - k * u)⁻¹ - 1) * ((1 - j * u)⁻¹ - 1)
      = (1 - (k : ℝ) * u)⁻¹ * (1 - j * u)⁻¹ - 1 := by ring
    _ ≤ (1 - ((k : ℝ) + j) * u)⁻¹ - 1 := by linarith

theorem bks_gamma_mul {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : ((j * k : ℕ) : ℝ) * u < 1) : (j : ℝ) * flpGamma u k ≤ flpGamma u (j * k) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hle : 1 - (j : ℝ) * k * u ≤ 1 - k * u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hk0]
  have hjk' : (j : ℝ) * k * u < 1 := by exact_mod_cast hjk
  have hC : 0 < 1 - (j : ℝ) * k * u := by linarith
  have hA : 0 < 1 - (k : ℝ) * u := by linarith
  unfold flpGamma
  push_cast
  calc (j : ℝ) * (k * u / (1 - k * u)) = j * k * u / (1 - k * u) := by ring
    _ ≤ j * k * u / (1 - j * k * u) := by
      rw [div_le_div_iff₀ hA hC]
      exact mul_le_mul_of_nonneg_left hle
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu)

theorem bks_gamma_succ {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) * u < 1) :
    flpGamma u k + u ≤ flpGamma u (k + 1) := by
  have hk' : ((k : ℝ) + 1) * u < 1 := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hku : (k : ℝ) * u < 1 := by nlinarith
  rw [bks_gamma_eq hku, bks_gamma_eq hk]
  push_cast
  have hA : 0 < 1 - (k : ℝ) * u := by linarith
  have hC : 0 < 1 - ((k : ℝ) + 1) * u := by linarith
  have hAinv : (1 - (k : ℝ) * u) * (1 - k * u)⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  have hCinv : (1 - ((k : ℝ) + 1) * u) * (1 - (k + 1) * u)⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
  have hid : (1 - ((k : ℝ) + 1) * u)⁻¹ - (1 - k * u)⁻¹ =
      u * ((1 - (k : ℝ) * u)⁻¹ * (1 - (k + 1) * u)⁻¹) := by
    linear_combination (-(1 - ((k : ℝ) + 1) * u)⁻¹) * hAinv + (1 - (k : ℝ) * u)⁻¹ * hCinv
  have hge : 1 ≤ (1 - (k : ℝ) * u)⁻¹ * (1 - (k + 1) * u)⁻¹ := by
    rw [← mul_inv]
    exact (one_le_inv₀ (mul_pos hA hC)).mpr (by nlinarith)
  have := mul_le_mul_of_nonneg_left hge hu
  linarith

/-- **Rules for γ_n.** Let $\lvert \delta_i \rvert \le u$ and $\rho_i = \pm 1$ for
$i = 1, \dots, n$, and let $nu < 1$. Then
1. $\prod_{i = 1}^{n} (1 + \delta_i)^{\rho_i} = 1 + \theta_n$ with
   $\lvert \theta_n \rvert \le \gamma_n$;
2. $(1 + \theta_k)(1 + \theta_j) = 1 + \theta_{k + j}$ and
   $(1 + \theta_k)/(1 + \theta_j) = 1 + \theta_{k + j}$;
3. $\gamma_k + \gamma_j + \gamma_k \gamma_j \le \gamma_{k + j}$;
4. $j \gamma_k \le \gamma_{jk}$ for every integer $j \ge 1$, and $\gamma_k + u \le \gamma_{k + 1}$;
where in 2 to 4 all the indices that appear satisfy $(\text{index}) \cdot u < 1$.

In Lean: `u ≥ 0`, `γ_n` is `flpGamma u n`, and `BksTheta u k θ` says that `θ` has the form
`∏_{i=1}^k (1 + δ_i)^{ρ_i} - 1` of part 1. Part 2 says that the product and the quotient again
have this form with `k + j` factors, and then part 1 bounds them by `γ_{k+j}`. In part 3 only the
largest index needs the hypothesis. -/
@[book "lem:bks-gamma-rules"]
theorem bks_gamma_rules {u : ℝ} (hu : 0 ≤ u) :
    (∀ (n : ℕ) (t : ℝ), (n : ℝ) * u < 1 → BksTheta u n t → |t| ≤ flpGamma u n) ∧
    (∀ (k j : ℕ) (a b : ℝ), BksTheta u k a → BksTheta u j b →
      BksTheta u (k + j) ((1 + a) * (1 + b) - 1) ∧
        BksTheta u (k + j) ((1 + a) / (1 + b) - 1)) ∧
    (∀ k j : ℕ, ((k + j : ℕ) : ℝ) * u < 1 →
      flpGamma u k + flpGamma u j + flpGamma u k * flpGamma u j ≤ flpGamma u (k + j)) ∧
    (∀ j k : ℕ, 1 ≤ j → ((j * k : ℕ) : ℝ) * u < 1 →
      (j : ℝ) * flpGamma u k ≤ flpGamma u (j * k)) ∧
    (∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * u < 1 → flpGamma u k + u ≤ flpGamma u (k + 1)) :=
  ⟨fun _ _ hn ht => bks_theta_bound hu hn ht, fun _ _ _ _ ha hb => bks_theta_append ha hb,
    fun _ _ h => bks_gamma_add hu h, fun _ _ hj h => bks_gamma_mul hu hj h,
    fun _ h => bks_gamma_succ hu h⟩

end Math3.C3
