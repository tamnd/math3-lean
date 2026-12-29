/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Quadratic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# N23 Chapter 7: theta functions and the arithmetic-geometric mean

The theta functions `ϑ₂`, `ϑ₃`, `ϑ₄` of the nome `q`, their values at `q²`, the
arithmetic-geometric mean of `ϑ₃(q)²` and `ϑ₄(q)²`, and the complete elliptic integral with the
modulus `ϑ₂(q)² / ϑ₃(q)²`.
-/

namespace Math3.N23

open Filter Topology

/-- The theta function `ϑ₂(q) = ∑ q ^ ((n + 1/2) ^ 2)`, a sum over all integers `n`. -/
noncomputable def thetaTwo (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2)

/-- The theta function `ϑ₃(q) = ∑ q ^ (n ^ 2)`, a sum over all integers `n`. -/
noncomputable def thetaThree (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((n : ℝ) ^ 2)

/-- The theta function `ϑ₄(q) = ∑ (-1) ^ n q ^ (n ^ 2)`, a sum over all integers `n`. -/
noncomputable def thetaFour (q : ℝ) : ℝ := ∑' n : ℤ, (-1) ^ n * q ^ ((n : ℝ) ^ 2)

/-! ## Convergence -/

private theorem summable_theta {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (c : ℝ) :
    Summable fun n : ℤ => q ^ (((n : ℝ) + c) ^ 2) := by
  have hs : Summable fun n : ℤ => q ^ |(n : ℝ)| := by
    have hg := summable_geometric_of_lt_one h0.le h1
    refine Summable.of_nat_of_neg (hg.congr fun n => ?_) (hg.congr fun n => ?_)
    · rw [Int.cast_natCast, Nat.abs_cast, Real.rpow_natCast]
    · rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast, Real.rpow_natCast]
  refine Summable.of_nonneg_of_le (fun n => (Real.rpow_pos_of_pos h0 _).le) (fun n => ?_)
    (hs.mul_right (q ^ (-(|c| + 1 / 4))))
  rw [← Real.rpow_add h0]
  refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
  have h2 : |(n : ℝ)| ≤ |(n : ℝ) + c| + |c| := by
    have h3 := abs_add_le ((n : ℝ) + c) (-c)
    rwa [add_neg_cancel_right, abs_neg] at h3
  nlinarith [sq_abs ((n : ℝ) + c), sq_nonneg (|(n : ℝ) + c| - 1 / 2)]

private theorem abs_neg_one_zpow_mul (n : ℤ) (x : ℝ) : ‖(-1) ^ n * x‖ = ‖x‖ := by
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private theorem summable_two {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable fun n : ℤ => ‖q ^ (((n : ℝ) + 1 / 2) ^ 2)‖ := (summable_theta h0 h1 _).norm

private theorem summable_three {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable fun n : ℤ => ‖q ^ ((n : ℝ) ^ 2)‖ :=
  (summable_theta h0 h1 0).norm.congr fun n => by rw [add_zero]

private theorem summable_four {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable fun n : ℤ => ‖(-1) ^ n * q ^ ((n : ℝ) ^ 2)‖ :=
  (summable_three h0 h1).congr fun n => (abs_neg_one_zpow_mul n _).symm

private theorem summable_five {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable fun n : ℤ => ‖(-1) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)‖ :=
  (summable_two h0 h1).congr fun n => (abs_neg_one_zpow_mul n _).symm

/-! ## The pairs of integers with an even and with an odd sum -/

private def parityMap : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | .inl x => (x.1 + x.2, x.1 - x.2)
  | .inr x => (x.1 + x.2 + 1, x.1 - x.2)

private theorem parityMap_bijective : Function.Bijective parityMap := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h
    · have h1 : a + b = c + d := congrArg Prod.fst h
      have h2 : a - b = c - d := congrArg Prod.snd h
      obtain rfl : a = c := by lia
      obtain rfl : b = d := by lia
      rfl
    · have h1 : a + b = c + d + 1 := congrArg Prod.fst h
      have h2 : a - b = c - d := congrArg Prod.snd h
      lia
    · have h1 : a + b + 1 = c + d := congrArg Prod.fst h
      have h2 : a - b = c - d := congrArg Prod.snd h
      lia
    · have h1 : a + b + 1 = c + d + 1 := congrArg Prod.fst h
      have h2 : a - b = c - d := congrArg Prod.snd h
      obtain rfl : a = c := by lia
      obtain rfl : b = d := by lia
      rfl
  · rintro ⟨m, n⟩
    obtain ⟨u, hu | hu⟩ := Int.even_or_odd' (m + n)
    · refine ⟨.inl (u, m - u), Prod.ext ?_ ?_⟩
      · change u + (m - u) = m
        lia
      · change u - (m - u) = n
        lia
    · refine ⟨.inr (u, m - 1 - u), Prod.ext ?_ ?_⟩
      · change u + (m - 1 - u) + 1 = m
        lia
      · change u - (m - 1 - u) = n
        lia

private theorem mul_eq_parity {f g : ℤ → ℝ} (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) :
    (∑' n, f n) * ∑' n, g n = ∑' x : ℤ × ℤ, f (x.1 + x.2) * g (x.1 - x.2) +
      ∑' x : ℤ × ℤ, f (x.1 + x.2 + 1) * g (x.1 - x.2) := by
  have hs := summable_mul_of_summable_norm hf hg
  let e := Equiv.ofBijective parityMap parityMap_bijective
  have h1 : Summable ((fun x : ℤ × ℤ => f x.1 * g x.2) ∘ e) := e.summable_iff.2 hs
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← e.tsum_eq (fun x : ℤ × ℤ => f x.1 * g x.2)]
  exact Summable.tsum_sum (f := (fun x : ℤ × ℤ => f x.1 * g x.2) ∘ e)
    (h1.comp_injective Sum.inl_injective) (h1.comp_injective Sum.inr_injective)

private theorem rpow_mul_rpow_eq {q : ℝ} (h0 : 0 < q) {x y z w : ℝ} (h : x + y = 2 * z + 2 * w) :
    q ^ x * q ^ y = (q ^ 2) ^ z * (q ^ 2) ^ w := by
  have h1 : ∀ t : ℝ, (q ^ 2) ^ t = q ^ (2 * t) := fun t => by
    rw [Real.rpow_mul h0.le, Real.rpow_two]
  rw [← Real.rpow_add h0, h1, h1, ← Real.rpow_add h0, h]

private theorem neg_one_zpow_two_mul (u : ℤ) : (-1 : ℝ) ^ (2 * u) = 1 := by
  rw [zpow_mul]
  norm_num

/-! ## The values at `q²` -/

section

variable {q : ℝ} (h0 : 0 < q) (h1 : q < 1)

include h0 h1

private theorem sq_mem : 0 < q ^ 2 ∧ q ^ 2 < 1 := ⟨by positivity, pow_lt_one₀ h0.le h1 two_ne_zero⟩

private theorem thetaThree_sq :
    thetaThree q ^ 2 = thetaThree (q ^ 2) ^ 2 + thetaTwo (q ^ 2) ^ 2 := by
  obtain ⟨h2, h3⟩ := sq_mem h0 h1
  rw [sq, sq (thetaThree (q ^ 2)), sq (thetaTwo (q ^ 2)), thetaThree,
    mul_eq_parity (summable_three h0 h1) (summable_three h0 h1), thetaThree, thetaTwo,
    tsum_mul_tsum_of_summable_norm (summable_three h2 h3) (summable_three h2 h3),
    tsum_mul_tsum_of_summable_norm (summable_two h2 h3) (summable_two h2 h3)]
  congr 1
  · refine tsum_congr fun x => rpow_mul_rpow_eq h0 ?_
    push_cast
    ring
  · refine tsum_congr fun x => rpow_mul_rpow_eq h0 ?_
    push_cast
    ring

private theorem thetaFour_sq :
    thetaFour q ^ 2 = thetaThree (q ^ 2) ^ 2 - thetaTwo (q ^ 2) ^ 2 := by
  obtain ⟨h2, h3⟩ := sq_mem h0 h1
  rw [sq, sq (thetaThree (q ^ 2)), sq (thetaTwo (q ^ 2)), thetaFour,
    mul_eq_parity (summable_four h0 h1) (summable_four h0 h1), thetaThree, thetaTwo,
    tsum_mul_tsum_of_summable_norm (summable_three h2 h3) (summable_three h2 h3),
    tsum_mul_tsum_of_summable_norm (summable_two h2 h3) (summable_two h2 h3), sub_eq_add_neg,
    ← tsum_neg]
  congr 1
  · refine tsum_congr fun x => ?_
    have h4 : (-1 : ℝ) ^ (x.1 + x.2) * (-1) ^ (x.1 - x.2) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        show x.1 + x.2 + (x.1 - x.2) = 2 * x.1 by ring, neg_one_zpow_two_mul]
    rw [mul_mul_mul_comm, h4, one_mul]
    refine rpow_mul_rpow_eq h0 ?_
    push_cast
    ring
  · refine tsum_congr fun x => ?_
    have h4 : (-1 : ℝ) ^ (x.1 + x.2 + 1) * (-1) ^ (x.1 - x.2) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        show x.1 + x.2 + 1 + (x.1 - x.2) = 2 * x.1 + 1 by ring,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_two_mul, zpow_one, one_mul]
    rw [mul_mul_mul_comm, h4, neg_one_mul, neg_inj]
    refine rpow_mul_rpow_eq h0 ?_
    push_cast
    ring

omit h0 h1 in
private theorem tsum_five_eq_zero (q : ℝ) :
    ∑' n : ℤ, (-1) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2) = 0 := by
  have h2 := (Equiv.subLeft (-1 : ℤ)).tsum_eq fun n : ℤ => (-1) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)
  have h3 : ∀ n : ℤ, (-1 : ℝ) ^ (Equiv.subLeft (-1 : ℤ) n) *
      q ^ (((Equiv.subLeft (-1 : ℤ) n : ℤ) + 1 / 2 : ℝ) ^ 2) =
      -((-1) ^ n * q ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    intro n
    have h4 : (-1 : ℝ) ^ (-1 - n) = -(-1) ^ n := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv, ← inv_zpow]
      norm_num
    have h5 : (((-1 - n : ℤ) : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by
      push_cast
      ring
    rw [Equiv.subLeft_apply, h4, h5, neg_mul]
  rw [tsum_congr h3, tsum_neg] at h2
  linarith

private theorem thetaFour_sq_sq : thetaFour (q ^ 2) ^ 2 = thetaThree q * thetaFour q := by
  obtain ⟨h2, h3⟩ := sq_mem h0 h1
  have h4 : ∑' x : ℤ × ℤ, (q ^ (((x.1 + x.2 + 1 : ℤ) : ℝ) ^ 2)) *
      ((-1) ^ (x.1 - x.2) * q ^ (((x.1 - x.2 : ℤ) : ℝ) ^ 2)) = 0 := by
    have h5 := tsum_mul_tsum_of_summable_norm (summable_five h2 h3) (summable_five h2 h3)
    rw [tsum_five_eq_zero, zero_mul] at h5
    rw [h5]
    refine tsum_congr fun x => ?_
    have h6 : (-1 : ℝ) ^ (x.1 - x.2) = (-1) ^ x.1 * (-1) ^ x.2 := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), div_eq_mul_inv, ← inv_zpow]
      norm_num
    have h7 : q ^ (((x.1 + x.2 + 1 : ℤ) : ℝ) ^ 2) * q ^ (((x.1 - x.2 : ℤ) : ℝ) ^ 2) =
        (q ^ 2) ^ (((x.1 : ℝ) + 1 / 2) ^ 2) * (q ^ 2) ^ (((x.2 : ℝ) + 1 / 2) ^ 2) :=
      rpow_mul_rpow_eq h0 (by push_cast; ring)
    rw [h6]
    linear_combination (-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.2 * h7
  rw [sq, thetaThree, thetaFour, thetaFour,
    mul_eq_parity (summable_three h0 h1) (summable_four h0 h1), h4, add_zero,
    tsum_mul_tsum_of_summable_norm (summable_four h2 h3) (summable_four h2 h3)]
  refine tsum_congr fun x => ?_
  have h6 : (-1 : ℝ) ^ (x.1 - x.2) = (-1) ^ x.1 * (-1) ^ x.2 := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), div_eq_mul_inv, ← inv_zpow]
    norm_num
  have h7 : q ^ (((x.1 + x.2 : ℤ) : ℝ) ^ 2) * q ^ (((x.1 - x.2 : ℤ) : ℝ) ^ 2) =
      (q ^ 2) ^ ((x.1 : ℝ) ^ 2) * (q ^ 2) ^ ((x.2 : ℝ) ^ 2) :=
    rpow_mul_rpow_eq h0 (by push_cast; ring)
  rw [h6]
  linear_combination -((-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.2) * h7

private theorem thetaTwo_sq : thetaTwo q ^ 2 = 2 * (thetaTwo (q ^ 2) * thetaThree (q ^ 2)) := by
  obtain ⟨h2, h3⟩ := sq_mem h0 h1
  have h5 : thetaThree (q ^ 2) = ∑' n : ℤ, (q ^ 2) ^ (((n + 1 : ℤ) : ℝ) ^ 2) :=
    ((Equiv.addRight (1 : ℤ)).tsum_eq fun n : ℤ => (q ^ 2) ^ ((n : ℝ) ^ 2)).symm
  have h6 : Summable fun n : ℤ => ‖(q ^ 2) ^ (((n + 1 : ℤ) : ℝ) ^ 2)‖ :=
    (Equiv.addRight (1 : ℤ)).summable_iff.2 (summable_three h2 h3)
  rw [two_mul]
  nth_rewrite 2 [mul_comm]
  nth_rewrite 2 [h5]
  rw [sq, thetaTwo, mul_eq_parity (summable_two h0 h1) (summable_two h0 h1), thetaTwo, thetaThree,
    tsum_mul_tsum_of_summable_norm (summable_two h2 h3) (summable_three h2 h3),
    tsum_mul_tsum_of_summable_norm h6 (summable_two h2 h3)]
  congr 1
  · refine tsum_congr fun x => rpow_mul_rpow_eq h0 ?_
    push_cast
    ring
  · refine tsum_congr fun x => rpow_mul_rpow_eq h0 ?_
    push_cast
    ring

private theorem theta_pow_four :
    thetaThree q ^ 4 = thetaTwo q ^ 4 + thetaFour q ^ 4 := by
  have h2 := thetaThree_sq h0 h1
  have h3 := thetaFour_sq h0 h1
  have h4 := thetaTwo_sq h0 h1
  have h5 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  rw [h5, h5 (thetaTwo q), h5 (thetaFour q), h2, h3, h4]
  ring

/-! ## Positive values and the limits at 0 -/

private theorem thetaThree_pos : 0 < thetaThree q :=
  (summable_three h0 h1).of_norm.tsum_pos (fun _ => (Real.rpow_pos_of_pos h0 _).le) 0
    (Real.rpow_pos_of_pos h0 _)

private theorem thetaTwo_pos : 0 < thetaTwo q :=
  (summable_two h0 h1).of_norm.tsum_pos (fun _ => (Real.rpow_pos_of_pos h0 _).le) 0
    (Real.rpow_pos_of_pos h0 _)

private theorem pow_two_pow_mem (k : ℕ) :
    0 < q ^ 2 ^ k ∧ q ^ 2 ^ k < 1 ∧ q ^ 2 ^ k ≤ q :=
  ⟨by positivity, pow_lt_one₀ h0.le h1 (by positivity),
    pow_le_of_le_one h0.le h1.le (by positivity)⟩

private theorem tendsto_rpow_sq (n : ℤ) :
    Tendsto (fun k : ℕ => (q ^ 2 ^ k) ^ ((n : ℝ) ^ 2)) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  by_cases hn : n = 0
  · rw [ite_eq_left hn, hn]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [Int.cast_zero, zero_pow two_ne_zero, Real.rpow_zero]
  · rw [ite_eq_right hn]
    have hn' : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.2 hn)
    have h2 : Tendsto (fun k : ℕ => q ^ 2 ^ k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h3 := ((Real.continuous_rpow_const (sq_nonneg (n : ℝ))).tendsto 0).comp h2
    rwa [Real.zero_rpow hn'] at h3

private theorem norm_rpow_sq_le (k : ℕ) (n : ℤ) :
    ‖(q ^ 2 ^ k) ^ ((n : ℝ) ^ 2)‖ ≤ ‖q ^ ((n : ℝ) ^ 2)‖ := by
  obtain ⟨h2, -, h3⟩ := pow_two_pow_mem h0 h1 k
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h2.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
  exact Real.rpow_le_rpow h2.le h3 (sq_nonneg _)

private theorem tendsto_thetaThree :
    Tendsto (fun k : ℕ => thetaThree (q ^ 2 ^ k)) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (summable_three h0 h1)
    (tendsto_rpow_sq h0 h1) (Eventually.of_forall fun k n => norm_rpow_sq_le h0 h1 k n)
  rwa [tsum_ite_eq] at h

private theorem tendsto_thetaFour :
    Tendsto (fun k : ℕ => thetaFour (q ^ 2 ^ k)) atTop (𝓝 1) := by
  have h2 : ∀ n : ℤ, Tendsto (fun k : ℕ => (-1) ^ n * (q ^ 2 ^ k) ^ ((n : ℝ) ^ 2)) atTop
      (𝓝 (if n = 0 then 1 else 0)) := by
    intro n
    have h3 := (tendsto_rpow_sq h0 h1 n).const_mul ((-1) ^ n)
    by_cases hn : n = 0
    · rw [ite_eq_left hn] at h3 ⊢
      rw [hn] at h3 ⊢
      simpa only [zpow_zero, one_mul] using h3
    · rw [ite_eq_right hn] at h3 ⊢
      rwa [mul_zero] at h3
  have h := tendsto_tsum_of_dominated_convergence (summable_three h0 h1) h2
    (Eventually.of_forall fun k n => by
      rw [abs_neg_one_zpow_mul]
      exact norm_rpow_sq_le h0 h1 k n)
  rwa [tsum_ite_eq] at h

omit h0 h1 in
private theorem pow_two_pow_succ (k : ℕ) : q ^ 2 ^ (k + 1) = (q ^ 2 ^ k) ^ 2 := by
  rw [← pow_mul, pow_succ]

private theorem thetaFour_pos : 0 < thetaFour q := by
  have h2 : 0 ≤ thetaFour q := by
    refine nonneg_of_mul_nonneg_right ?_ (thetaThree_pos h0 h1)
    rw [← thetaFour_sq_sq h0 h1]
    exact sq_nonneg _
  refine h2.lt_of_ne fun h3 => ?_
  have h4 : ∀ k : ℕ, thetaFour (q ^ 2 ^ k) = 0 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one, ← h3]
    | succ k ih =>
      obtain ⟨h5, h6, -⟩ := pow_two_pow_mem h0 h1 k
      have h7 := thetaFour_sq_sq h5 h6
      rw [ih, mul_zero] at h7
      rw [pow_two_pow_succ]
      exact pow_eq_zero_iff two_ne_zero |>.1 h7
  have h5 := tendsto_thetaFour h0 h1
  simp only [h4] at h5
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h5)

/-! ## The arithmetic-geometric mean -/

private theorem agm_theta_step :
    NNReal.agm (thetaThree q ^ 2).toNNReal (thetaFour q ^ 2).toNNReal =
      NNReal.agm (thetaThree (q ^ 2) ^ 2).toNNReal (thetaFour (q ^ 2) ^ 2).toNNReal := by
  have h3 := thetaThree_pos h0 h1
  have h4 := thetaFour_pos h0 h1
  have e1 : NNReal.sqrt ((thetaThree q ^ 2).toNNReal * (thetaFour q ^ 2).toNNReal) =
      (thetaFour (q ^ 2) ^ 2).toNNReal := by
    rw [← Real.toNNReal_mul (sq_nonneg _), NNReal.sqrt_eq_iff_eq_sq,
      ← Real.toNNReal_pow (sq_nonneg _), thetaFour_sq_sq h0 h1, mul_pow]
  have e2 : ((thetaThree q ^ 2).toNNReal + (thetaFour q ^ 2).toNNReal) / 2 =
      (thetaThree (q ^ 2) ^ 2).toNNReal := by
    rw [← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _), thetaThree_sq h0 h1, thetaFour_sq h0 h1]
    rw [show thetaThree (q ^ 2) ^ 2 + thetaTwo (q ^ 2) ^ 2 + (thetaThree (q ^ 2) ^ 2 -
      thetaTwo (q ^ 2) ^ 2) = 2 * thetaThree (q ^ 2) ^ 2 by ring,
      Real.toNNReal_mul zero_le_two, Real.toNNReal_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  rw [NNReal.agm_eq_agm_gm_am, e1, e2, NNReal.agm_comm]

private theorem agm_theta_eq_one :
    NNReal.agm (thetaThree q ^ 2).toNNReal (thetaFour q ^ 2).toNNReal = 1 := by
  have h2 : ∀ k : ℕ, NNReal.agm (thetaThree (q ^ 2 ^ k) ^ 2).toNNReal
      (thetaFour (q ^ 2 ^ k) ^ 2).toNNReal =
      NNReal.agm (thetaThree q ^ 2).toNNReal (thetaFour q ^ 2).toNNReal := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one]
    | succ k ih =>
      obtain ⟨h5, h6, -⟩ := pow_two_pow_mem h0 h1 k
      rw [← ih, agm_theta_step h5 h6, pow_two_pow_succ]
  have h3 : Tendsto (fun k : ℕ => (thetaThree (q ^ 2 ^ k) ^ 2).toNNReal) atTop (𝓝 1) := by
    have h := (continuous_real_toNNReal.tendsto _).comp ((tendsto_thetaThree h0 h1).pow 2)
    rwa [one_pow, Real.toNNReal_one] at h
  have h4 : Tendsto (fun k : ℕ => (thetaFour (q ^ 2 ^ k) ^ 2).toNNReal) atTop (𝓝 1) := by
    have h := (continuous_real_toNNReal.tendsto _).comp ((tendsto_thetaFour h0 h1).pow 2)
    rwa [one_pow, Real.toNNReal_one] at h
  have h5 := h3.min h4
  have h6 := h3.max h4
  rw [min_self] at h5
  rw [max_self] at h6
  have h7 : Tendsto (fun k : ℕ => NNReal.agm (thetaThree (q ^ 2 ^ k) ^ 2).toNNReal
      (thetaFour (q ^ 2 ^ k) ^ 2).toNNReal) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h5 h6 (fun k => NNReal.min_le_agm)
      fun k => NNReal.agm_le_max
  simp only [h2] at h7
  exact tendsto_nhds_unique tendsto_const_nhds h7

end

/-- Let `0 < q < 1`.

1. `ϑ₃(q²)² = (ϑ₃(q)² + ϑ₄(q)²) / 2`, `ϑ₄(q²)² = ϑ₃(q) ϑ₄(q)` and `ϑ₃(q)⁴ = ϑ₂(q)⁴ + ϑ₄(q)⁴`.
2. The arithmetic-geometric mean of `ϑ₃(q)²` and `ϑ₄(q)²` is 1.
3. For `k = ϑ₂(q)² / ϑ₃(q)²` we have `0 < k < 1`, `√(1 - k²) = ϑ₄(q)² / ϑ₃(q)²` and
   `K(k) = (π / 2) ϑ₃(q)²`. -/
@[book "prop:hygf-theta"]
theorem hygf_theta {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    (thetaThree (q ^ 2) ^ 2 = 1 / 2 * (thetaThree q ^ 2 + thetaFour q ^ 2) ∧
      thetaFour (q ^ 2) ^ 2 = thetaThree q * thetaFour q ∧
      thetaThree q ^ 4 = thetaTwo q ^ 4 + thetaFour q ^ 4) ∧
    NNReal.agm (thetaThree q ^ 2).toNNReal (thetaFour q ^ 2).toNNReal = 1 ∧
    0 < thetaTwo q ^ 2 / thetaThree q ^ 2 ∧ thetaTwo q ^ 2 / thetaThree q ^ 2 < 1 ∧
    √(1 - (thetaTwo q ^ 2 / thetaThree q ^ 2) ^ 2) = thetaFour q ^ 2 / thetaThree q ^ 2 ∧
    ellipticK (thetaTwo q ^ 2 / thetaThree q ^ 2) = Real.pi / 2 * thetaThree q ^ 2 := by
  have p2 := thetaTwo_pos h0 h1
  have p3 := thetaThree_pos h0 h1
  have p4 := thetaFour_pos h0 h1
  have h4 := theta_pow_four h0 h1
  have hagm := agm_theta_eq_one h0 h1
  have k0 : 0 < thetaTwo q ^ 2 / thetaThree q ^ 2 := by positivity
  have hk : 1 - (thetaTwo q ^ 2 / thetaThree q ^ 2) ^ 2 =
      (thetaFour q ^ 2 / thetaThree q ^ 2) ^ 2 := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    linear_combination h4
  have k1 : thetaTwo q ^ 2 / thetaThree q ^ 2 < 1 := by
    have h5 : 0 < (thetaFour q ^ 2 / thetaThree q ^ 2) ^ 2 := by positivity
    rw [← hk] at h5
    nlinarith
  have hk' : √(1 - (thetaTwo q ^ 2 / thetaThree q ^ 2) ^ 2) =
      thetaFour q ^ 2 / thetaThree q ^ 2 := by
    rw [hk, Real.sqrt_sq (by positivity)]
  refine ⟨⟨?_, thetaFour_sq_sq h0 h1, h4⟩, hagm, k0, k1, hk', ?_⟩
  · rw [thetaThree_sq h0 h1, thetaFour_sq h0 h1]
    ring
  · have h5 := (hygf_landen k0.le k1).2
    rw [hk'] at h5
    set A : NNReal := (thetaThree q ^ 2).toNNReal with hA
    have hA0 : A ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
    have h6 : (thetaFour q ^ 2 / thetaThree q ^ 2).toNNReal = (thetaFour q ^ 2).toNNReal / A :=
      Real.toNNReal_div (sq_nonneg _)
    have h7 : A * NNReal.agm 1 ((thetaFour q ^ 2).toNNReal / A) = 1 := by
      rw [← NNReal.agm_mul_distrib, mul_one, mul_div_cancel₀ _ hA0, hagm]
    have h8 : (A : ℝ) = thetaThree q ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    have h9 : thetaThree q ^ 2 * (NNReal.agm 1 ((thetaFour q ^ 2).toNNReal / A) : ℝ) = 1 := by
      rw [← h8]
      exact_mod_cast h7
    rw [h5, h6]
    have h10 : (NNReal.agm 1 ((thetaFour q ^ 2).toNNReal / A) : ℝ) ≠ 0 := right_ne_zero_of_mul
      (h9.trans_ne one_ne_zero)
    rw [div_eq_iff (mul_ne_zero two_ne_zero h10)]
    linear_combination (-Real.pi) * h9

end Math3.N23
