/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.Cofinite

/-!
# N23 Chapter 2: the divergence of the Stirling series and its least term

The numbers `|B_{2j}|` are `2 (2j)! / (2π)^{2j}` times `ζ(2j)`. So a term of the Stirling series is
`ζ(2j) / π` times `(2j - 2)! / (2πx)^{2j-1}`, and Stirling's formula gives the least term.
-/

namespace Math3.N23

open Filter Topology Set
open scoped Nat Real

/-! ## The absolute value of the Bernoulli numbers -/

/-- The number `ζ(2j)` as a sum of real numbers. -/
private noncomputable def zetaEven (j : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * j)

private theorem abs_bernoulli_eq {j : ℕ} (hj : j ≠ 0) :
    |(bernoulli (2 * j) : ℝ)| = zetaEven j * (2 * ((2 * j)! : ℝ) / (2 * π) ^ (2 * j)) := by
  have h0 : 0 ≤ zetaEven j := tsum_nonneg fun n => by positivity
  have h1 : zetaEven j = 2 ^ (2 * j - 1) * π ^ (2 * j) * |(bernoulli (2 * j) : ℝ)| /
      ((2 * j)! : ℝ) := by
    have h := congrArg abs (hasSum_zeta_nat hj).tsum_eq
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * j - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * j)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * j)! : ℝ))] at h
    exact (abs_of_nonneg h0).symm.trans h
  have h2 : (2 : ℝ) ^ (2 * j) = 2 * 2 ^ (2 * j - 1) := by
    rw [← pow_succ']
    congr 1
    lia
  have h3 : ((2 * j)! : ℝ) ≠ 0 := by positivity
  have h4 : π ^ (2 * j) ≠ 0 := by positivity
  have h5 : (2 : ℝ) ^ (2 * j - 1) ≠ 0 := by positivity
  rw [h1, mul_pow, h2]
  field_simp

private theorem one_le_zetaEven {j : ℕ} (hj : j ≠ 0) : 1 ≤ zetaEven j := by
  have h := (hasSum_zeta_nat hj).summable.le_tsum 1 fun n _ => by positivity
  simpa [zetaEven] using h

private theorem zetaEven_le (i : ℕ) : zetaEven (i + 1) ≤ 1 + (1 / 4) ^ i * zetaEven 1 := by
  have h1 : HasSum (fun n : ℕ => (if n = 1 then (1 : ℝ) else 0) +
      (1 / 4) ^ i * (1 / (n : ℝ) ^ (2 * 1))) (1 + (1 / 4) ^ i * zetaEven 1) :=
    (hasSum_ite_eq 1 1).add ((hasSum_zeta_nat one_ne_zero).summable.hasSum.mul_left _)
  refine hasSum_le (fun n => ?_) (hasSum_zeta_nat i.succ_ne_zero).summable.hasSum h1
  by_cases h2 : n = 0
  · subst h2
    simp
  by_cases h3 : n = 1
  · subst h3
    have : (0 : ℝ) ≤ (1 / 4) ^ i := by positivity
    simp
  have h4 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by lia
    exact_mod_cast this
  have h5 : 1 / (n : ℝ) ^ (2 * (i + 1)) = (1 / (n : ℝ) ^ 2) ^ i * (1 / (n : ℝ) ^ (2 * 1)) := by
    rw [mul_add, pow_add, div_pow, one_pow, ← pow_mul, one_div_mul_one_div]
  rw [ite_eq_right h3, zero_add, h5]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ i) (by positivity)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

private theorem tendsto_zetaEven : Tendsto zetaEven atTop (𝓝 1) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h1 : Tendsto (fun i : ℕ => 1 + (1 / 4 : ℝ) ^ i * zetaEven 1) atTop
      (𝓝 (1 + 0 * zetaEven 1)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add 1
  rw [zero_mul, add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun i => one_le_zetaEven i.succ_ne_zero) zetaEven_le

/-! ## The terms of the Stirling series -/

/-- The absolute value `|B_{2j}| / (2j (2j - 1) x^{2j-1})` of a term of the Stirling series. -/
noncomputable def stirlingTerm (j : ℕ) (x : ℝ) : ℝ :=
  |(bernoulli (2 * j) : ℝ)| / (2 * j * (2 * j - 1) * x ^ (2 * j - 1))

/-- The number `m! / y^{m+1}`. -/
private noncomputable def factPow (m : ℕ) (y : ℝ) : ℝ := (m ! : ℝ) / y ^ (m + 1)

private theorem factPow_pos (m : ℕ) {y : ℝ} (hy : 0 < y) : 0 < factPow m y := by
  rw [factPow]
  positivity

private theorem factPow_succ (m : ℕ) {y : ℝ} (hy : 0 < y) :
    factPow (m + 1) y = factPow m y * ((m + 1) / y) := by
  rw [factPow, factPow, Nat.factorial_succ, pow_succ y (m + 1)]
  push_cast
  field_simp

private theorem stirlingTerm_eq (i : ℕ) {x : ℝ} (hx : 0 < x) :
    stirlingTerm (i + 1) x = zetaEven (i + 1) * (π⁻¹ * factPow (2 * i) (2 * π * x)) := by
  have h1 : ((2 * (i + 1))! : ℝ) = (2 * i + 2) * (2 * i + 1) * ((2 * i)! : ℝ) := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h2 : (2 * ((i + 1 : ℕ) : ℝ)) * (2 * ((i + 1 : ℕ) : ℝ) - 1) = (2 * i + 2) * (2 * i + 1) := by
    push_cast
    ring
  have h3 : 2 * (i + 1) - 1 = 2 * i + 1 := by lia
  have h4 : (2 * π) ^ (2 * (i + 1)) = (2 * π) ^ (2 * i + 1) * (2 * π) := by
    rw [← pow_succ]
    congr 1
  have h5 : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
  have h6 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  have h7 : (2 * π) ^ (2 * i + 1) ≠ 0 := by positivity
  have h8 : x ^ (2 * i + 1) ≠ 0 := by positivity
  rw [stirlingTerm, abs_bernoulli_eq i.succ_ne_zero, h1, h2, h3, h4, factPow, mul_pow (2 * π) x]
  field_simp

private theorem tendsto_factPow {y : ℝ} (hy : 0 < y) :
    Tendsto (fun m : ℕ => factPow m y) atTop atTop := by
  have h1 : Tendsto (fun m : ℕ => y ^ m / (m ! : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨FloorSemiring.tendsto_pow_div_factorial_atTop y,
      Eventually.of_forall fun m => mem_Ioi.2 (by positivity)⟩
  refine ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (inv_pos.2 hy)).congr fun m => ?_
  change y⁻¹ * (y ^ m / (m ! : ℝ))⁻¹ = _
  rw [factPow, pow_succ, inv_div]
  field_simp

private theorem tendsto_two_mul : Tendsto (fun i : ℕ => 2 * i) atTop atTop :=
  tendsto_atTop_mono (fun i => (by lia : i ≤ 2 * i)) tendsto_id

private theorem le_stirlingTerm (i : ℕ) {x : ℝ} (hx : 0 < x) :
    π⁻¹ * factPow (2 * i) (2 * π * x) ≤ stirlingTerm (i + 1) x := by
  rw [stirlingTerm_eq i hx]
  refine le_mul_of_one_le_left ?_ (one_le_zetaEven i.succ_ne_zero)
  exact mul_nonneg (by positivity) (factPow_pos _ (by positivity)).le

private theorem tendsto_stirlingTerm {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i : ℕ => stirlingTerm (i + 1) x) atTop atTop := by
  have h1 : Tendsto (fun i : ℕ => π⁻¹ * factPow (2 * i) (2 * π * x)) atTop atTop :=
    ((tendsto_factPow (by positivity)).comp tendsto_two_mul).const_mul_atTop (by positivity)
  exact tendsto_atTop_mono (fun i => le_stirlingTerm i hx) h1

/-! ## The least term -/

private theorem factPow_floor_le {y : ℝ} (hy : 0 < y) (m : ℕ) :
    factPow ⌊y⌋₊ y ≤ factPow m y := by
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  rcases le_total ⌊y⌋₊ m with h | h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine ih.trans ?_
      rw [factPow_succ m hy]
      refine le_mul_of_one_le_right (factPow_pos m hy).le ((one_le_div hy).2 ?_)
      have : (⌊y⌋₊ : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  · have h3 : ∀ k ≤ ⌊y⌋₊, factPow ⌊y⌋₊ y ≤ factPow (⌊y⌋₊ - k) y := by
      intro k
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih =>
        intro hk
        refine (ih (by lia)).trans ?_
        obtain ⟨p, hp⟩ : ∃ p, ⌊y⌋₊ - (k + 1) = p := ⟨_, rfl⟩
        have h4 : ⌊y⌋₊ - k = p + 1 := by lia
        rw [hp, h4, factPow_succ p hy]
        refine mul_le_of_le_one_right (factPow_pos p hy).le ((div_le_one hy).2 ?_)
        have h5 : p + 1 ≤ ⌊y⌋₊ := by lia
        have h6 : (p : ℝ) + 1 ≤ ⌊y⌋₊ := by exact_mod_cast h5
        linarith
    have h7 := h3 (⌊y⌋₊ - m) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self h] at h7

/-- The factor that remains when Stirling's formula is put into `n! / y^{n+1}` with `n = ⌊y⌋`. -/
private noncomputable def floorFactor (y : ℝ) : ℝ :=
  ((⌊y⌋₊ : ℝ) / y) ^ ⌊y⌋₊ * Real.exp (y - ⌊y⌋₊)

private theorem one_le_floorFactor {y : ℝ} (hy : 1 ≤ y) : 1 ≤ floorFactor y := by
  have hn : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy
  have hy0 : 0 < y := by linarith
  have h1 : (y / ⌊y⌋₊) ^ ⌊y⌋₊ ≤ Real.exp (y - ⌊y⌋₊) := by
    have h2 : y / ⌊y⌋₊ ≤ Real.exp (y / ⌊y⌋₊ - 1) := by
      have := Real.add_one_le_exp (y / ⌊y⌋₊ - 1)
      linarith
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  calc (1 : ℝ) = ((⌊y⌋₊ : ℝ) / y) ^ ⌊y⌋₊ * (y / ⌊y⌋₊) ^ ⌊y⌋₊ := by
        rw [← mul_pow, div_mul_div_cancel₀ hy0.ne', div_self hn.ne', one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem floorFactor_le {y : ℝ} (hy : 1 ≤ y) : floorFactor y ≤ Real.exp y⁻¹ := by
  have hy0 : 0 < y := by linarith
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h3 : ((⌊y⌋₊ : ℝ) / y) ^ ⌊y⌋₊ ≤ Real.exp (⌊y⌋₊ * ((⌊y⌋₊ : ℝ) / y - 1)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := Real.add_one_le_exp ((⌊y⌋₊ : ℝ) / y - 1)
    linarith
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) / y - 1) + (y - ⌊y⌋₊) = (y - ⌊y⌋₊) ^ 2 * y⁻¹ := by
    field_simp
    ring
  rw [h4]
  refine mul_le_of_le_one_left (by positivity) ?_
  nlinarith

private theorem tendsto_floorFactor : Tendsto floorFactor atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp y⁻¹) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rwa [Real.exp_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    ((eventually_ge_atTop 1).mono fun y hy => one_le_floorFactor hy)
    ((eventually_ge_atTop 1).mono fun y hy => floorFactor_le hy)

private theorem factPow_floor_eq {y : ℝ} (hy : 1 ≤ y) :
    factPow ⌊y⌋₊ y / (√(2 * π / y) * Real.exp (-y)) =
      Stirling.stirlingSeq ⌊y⌋₊ / √π * √((⌊y⌋₊ : ℝ) / y) * floorFactor y := by
  have hn : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy
  have hy0 : 0 < y := by linarith
  rw [factPow, floorFactor, Stirling.stirlingSeq, Real.exp_neg, Real.exp_sub, div_pow, div_pow,
    ← Real.exp_nat_mul, mul_one, Real.sqrt_div (by positivity : 0 ≤ 2 * π), Real.sqrt_div hn.le,
    Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, pow_succ]
  have h1 : √y ≠ 0 := by positivity
  have h2 : √(⌊y⌋₊ : ℝ) ≠ 0 := by positivity
  have h3 : √π ≠ 0 := by positivity
  have h4 : √(2 : ℝ) ≠ 0 := by positivity
  have h5 : (⌊y⌋₊ : ℝ) ^ ⌊y⌋₊ ≠ 0 := by positivity
  have h6 : y ^ ⌊y⌋₊ ≠ 0 := by positivity
  have h7 := Real.exp_ne_zero y
  have h8 := Real.exp_ne_zero (⌊y⌋₊ : ℝ)
  have h9 : √y * √y = y := Real.mul_self_sqrt hy0.le
  generalize ⌊y⌋₊ = n at *
  generalize √y = r at *
  subst h9
  field_simp

private theorem tendsto_factPow_floor :
    Tendsto (fun y : ℝ => factPow ⌊y⌋₊ y / (√(2 * π / y) * Real.exp (-y))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => Stirling.stirlingSeq ⌊y⌋₊ / √π) atTop (𝓝 (√π / √π)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp tendsto_nat_floor_atTop).div_const _
  have h2 : Tendsto (fun y : ℝ => √((⌊y⌋₊ : ℝ) / y)) atTop (𝓝 √1) :=
    (Real.continuous_sqrt.tendsto 1).comp tendsto_nat_floor_div_atTop
  have h3 := (h1.mul h2).mul tendsto_floorFactor
  rw [div_self (by positivity), Real.sqrt_one, one_mul, one_mul] at h3
  exact h3.congr' ((eventually_ge_atTop 1).mono fun y hy => (factPow_floor_eq hy).symm)

private theorem leastTerm_scale {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * π * x) / (π * √x) =
      π⁻¹ * (√(2 * π / (2 * π * x)) * Real.exp (-(2 * π * x))) := by
  have h1 : 2 * π / (2 * π * x) = 1 / x := by field_simp
  have h2 : -2 * π * x = -(2 * π * x) := by ring
  rw [h1, h2, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h3 : √x ≠ 0 := by positivity
  field_simp

private theorem tendsto_least_term {A : ℝ → ℝ}
    (hA : ∀ x : ℝ, 0 < x → IsLeast ((fun j : ℕ => stirlingTerm j x) '' Ici 1) (A x)) :
    Tendsto (fun x : ℝ => A x / (Real.exp (-2 * π * x) / (π * √x))) atTop (𝓝 1) := by
  have hy : Tendsto (fun x : ℝ => 2 * π * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h1 := tendsto_factPow_floor.comp hy
  have h2 : Tendsto (fun x : ℝ => ((⌊2 * π * x⌋₊ : ℝ) + 1) / (2 * π * x)) atTop (𝓝 1) := by
    have h3 := (tendsto_nat_floor_div_atTop.comp hy).add (tendsto_inv_atTop_zero.comp hy)
    rw [add_zero] at h3
    refine h3.congr fun x => ?_
    change (⌊2 * π * x⌋₊ : ℝ) / (2 * π * x) + (2 * π * x)⁻¹ = _
    rw [add_div, one_div]
  have h4 : Tendsto (fun x : ℝ => (⌊2 * π * x⌋₊ + 1) / 2 + 1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(tendsto_nat_floor_atTop.comp hy).eventually_ge_atTop (2 * N)] with x hx
    have hx' : 2 * N ≤ ⌊2 * π * x⌋₊ := hx
    lia
  have h5 := ((tendsto_zetaEven.comp h4).mul h1).mul h2
  rw [one_mul, one_mul] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h5 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    obtain ⟨⟨j, hj, hjA⟩, -⟩ := hA x hx
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : 1 ≤ j := hj; lia⟩
    have hjA' : stirlingTerm (i + 1) x = A x := hjA
    have hy0 : 0 < 2 * π * x := by positivity
    change factPow ⌊2 * π * x⌋₊ (2 * π * x) /
      (√(2 * π / (2 * π * x)) * Real.exp (-(2 * π * x))) ≤ _
    rw [leastTerm_scale hx, ← hjA', ← mul_div_mul_left _ _ (inv_ne_zero Real.pi_ne_zero)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (le_stirlingTerm i hx)
    exact mul_le_mul_of_nonneg_left (factPow_floor_le hy0 _) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hy0 : 0 < 2 * π * x := by positivity
    set n := ⌊2 * π * x⌋₊ with hn
    have hn1 : 2 * π * x < n + 1 := Nat.lt_floor_add_one _
    have h6 : factPow (2 * ((n + 1) / 2)) (2 * π * x) ≤
        factPow n (2 * π * x) * ((n + 1) / (2 * π * x)) := by
      rcases (show 2 * ((n + 1) / 2) = n ∨ 2 * ((n + 1) / 2) = n + 1 by lia) with h | h
      · rw [h]
        exact le_mul_of_one_le_right (factPow_pos n hy0).le ((one_le_div hy0).2 hn1.le)
      · rw [h, factPow_succ n hy0]
    have h7 : A x ≤ stirlingTerm ((n + 1) / 2 + 1) x :=
      (hA x hx).2 ⟨_, mem_Ici.2 (Nat.le_add_left _ _), rfl⟩
    rw [stirlingTerm_eq _ hx] at h7
    have h8 : 0 ≤ zetaEven ((n + 1) / 2 + 1) :=
      zero_le_one.trans (one_le_zetaEven (Nat.succ_ne_zero _))
    have h9 : A x ≤ zetaEven ((n + 1) / 2 + 1) *
        (π⁻¹ * (factPow n (2 * π * x) * ((n + 1) / (2 * π * x)))) :=
      h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) h8)
    change _ ≤ zetaEven ((n + 1) / 2 + 1) * (factPow n (2 * π * x) /
      (√(2 * π / (2 * π * x)) * Real.exp (-(2 * π * x)))) * ((n + 1) / (2 * π * x))
    rw [leastTerm_scale hx]
    refine (div_le_div_of_nonneg_right h9 (by positivity)).trans (le_of_eq ?_)
    rw [show zetaEven ((n + 1) / 2 + 1) * (π⁻¹ * (factPow n (2 * π * x) *
        ((n + 1) / (2 * π * x)))) = π⁻¹ * (zetaEven ((n + 1) / 2 + 1) *
          factPow n (2 * π * x) * ((n + 1) / (2 * π * x))) by ring,
      mul_div_mul_left _ _ (inv_ne_zero Real.pi_ne_zero)]
    ring

/-! ## The statement -/

private theorem norm_stirling_term (j : ℕ) (z : ℂ) :
    ‖(bernoulli (2 * (j + 1)) : ℂ) / (2 * ((j + 1 : ℕ) : ℂ) * (2 * ((j + 1 : ℕ) : ℂ) - 1) *
      z ^ (2 * (j + 1) - 1))‖ = stirlingTerm (j + 1) ‖z‖ := by
  have h1 : (bernoulli (2 * (j + 1)) : ℂ) = ((bernoulli (2 * (j + 1)) : ℝ) : ℂ) := by norm_cast
  have h2 : (2 * ((j + 1 : ℕ) : ℂ) * (2 * ((j + 1 : ℕ) : ℂ) - 1)) =
      ((2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by push_cast; ring
  have h3 : (0 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1) := by
    have h4 : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) - 1 = 2 * j + 1 := by
      push_cast
      ring
    rw [h4]
    positivity
  rw [h1, h2, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg h3, stirlingTerm]

/-- 1. As `j → ∞`, `|B_{2j}| / (2 (2j)! / (2π)^{2j}) → 1`. The Stirling series
`∑_{j ≥ 1} B_{2j} / (2j (2j - 1) z^{2j-1})` diverges for each `z ≠ 0`, and its terms are not
bounded.
2. For `x > 0` let `A(x)` be the least number `|B_{2j}| / (2j (2j - 1) x^{2j-1})`, `j ≥ 1`. The
least number exists, and `A(x) / (e^{-2πx} / (π √x)) → 1` as `x → ∞`. -/
@[book "prop:eums-divergence"]
theorem eums_divergence :
    (Tendsto (fun j : ℕ => |(bernoulli (2 * j) : ℝ)| /
        (2 * ((2 * j)! : ℝ) / (2 * π) ^ (2 * j))) atTop (𝓝 1) ∧
      ∀ z : ℂ, z ≠ 0 →
        (¬ ∃ s : ℂ, Tendsto (fun N : ℕ => ∑ j ∈ Finset.Icc 1 N,
          (bernoulli (2 * j) : ℂ) / (2 * (j : ℂ) * (2 * (j : ℂ) - 1) * z ^ (2 * j - 1)))
            atTop (𝓝 s)) ∧
        ¬ ∃ K : ℝ, ∀ j : ℕ, 1 ≤ j →
          ‖(bernoulli (2 * j) : ℂ) / (2 * (j : ℂ) * (2 * (j : ℂ) - 1) * z ^ (2 * j - 1))‖ ≤ K) ∧
    (∀ x : ℝ, 0 < x → ∃ m : ℝ, IsLeast ((fun j : ℕ => stirlingTerm j x) '' Ici 1) m) ∧
    ∀ A : ℝ → ℝ, (∀ x : ℝ, 0 < x → IsLeast ((fun j : ℕ => stirlingTerm j x) '' Ici 1) (A x)) →
      Tendsto (fun x : ℝ => A x / (Real.exp (-2 * π * x) / (π * √x))) atTop (𝓝 1) := by
  refine ⟨⟨?_, fun z hz => ?_⟩, fun x hx => ?_, fun A hA => tendsto_least_term hA⟩
  · refine tendsto_zetaEven.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with j hj
    rw [abs_bernoulli_eq hj, mul_div_cancel_right₀ _ (by positivity)]
  · have h1 := tendsto_stirlingTerm (norm_pos_iff.2 hz)
    have h2 : ¬ ∃ K : ℝ, ∀ j : ℕ, 1 ≤ j →
        ‖(bernoulli (2 * j) : ℂ) / (2 * (j : ℂ) * (2 * (j : ℂ) - 1) * z ^ (2 * j - 1))‖ ≤ K := by
      rintro ⟨K, hK⟩
      obtain ⟨j, hj⟩ := (h1.eventually_gt_atTop K).exists
      have h3 := hK (j + 1) (Nat.le_add_left _ _)
      rw [norm_stirling_term] at h3
      exact absurd h3 (not_le.2 hj)
    refine ⟨?_, h2⟩
    rintro ⟨s, hs⟩
    have h4 := (((tendsto_add_atTop_iff_nat 1).2 hs).sub hs).norm
    obtain ⟨K, hK⟩ := h4.bddAbove_range
    refine h2 ⟨K, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
    have h5 := hK ⟨i, rfl⟩
    beta_reduce at h5
    rwa [Finset.sum_Icc_succ_top (Nat.le_add_left 1 i), add_sub_cancel_left] at h5
  · have h1 : Tendsto (fun i : ℕ => stirlingTerm (i + 1) x) cofinite atTop := by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_stirlingTerm hx
    obtain ⟨i, hi⟩ := h1.exists_forall_le
    refine ⟨_, ⟨i + 1, mem_Ici.2 (Nat.le_add_left _ _), rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have : 1 ≤ j := hj; lia⟩
    exact hi k

end Math3.N23
