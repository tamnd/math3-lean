/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Hypergeometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# N23 Chapter 7: Sums of hypergeometric series

The theorem of Gauss on `F(a, b; c; 1)`, the sums of Vandermonde and of Pfaff and Saalschütz, the
confluent hypergeometric functions and Kummer's transformation.
-/

namespace Math3.N23

open Finset Filter Topology Asymptotics
open scoped Nat

/-- The rising factorial `(x)_n` as a complex number. -/
local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-! ## Rising factorials -/

theorem poch_succ (n : ℕ) (x : ℂ) : ⟪x⟫_(n + 1) = ⟪x⟫_n * (x + n) :=
  ascPochhammer_succ_eval n x

theorem poch_succ_left (n : ℕ) (x : ℂ) : ⟪x⟫_(n + 1) = x * ⟪x + 1⟫_n := by
  rw [ascPochhammer_succ_left]
  simp [Polynomial.eval_comp]

theorem poch_add (n m : ℕ) (x : ℂ) : ⟪x⟫_(n + m) = ⟪x⟫_n * ⟪x + n⟫_m := by
  rw [← ascPochhammer_mul]
  simp [Polynomial.eval_comp]

theorem poch_ne_zero {n : ℕ} {c : ℂ} (hc : ∀ k : ℕ, k < n → c ≠ -k) : ⟪c⟫_n ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, h⟩
  exact hc k hk (by rw [h, neg_neg])

theorem poch_neg_nat (n k : ℕ) : ⟪-(n : ℂ)⟫_k = (-1) ^ k * (k ! * (n.choose k : ℂ)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- The reversed product `(1 - e - n)_k = (-1)^k (e + n - k)_k`. -/
theorem poch_reflect (e : ℂ) {n k : ℕ} (hk : k ≤ n) :
    ⟪1 - e - n⟫_k = (-1) ^ k * ⟪e + (n - k : ℕ)⟫_k := by
  rw [show 1 - e - (n : ℂ) = -(e + n - 1) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer, Nat.cast_sub hk]
  congr 2
  ring

theorem norm_poch_le (a : ℂ) (n : ℕ) : ‖⟪a⟫_n‖ ≤ ‖⟪(‖a‖ : ℂ)⟫_n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poch_succ, poch_succ, norm_mul, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
    have h : ‖(‖a‖ : ℂ) + n‖ = ‖a‖ + n := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]

theorem le_norm_poch {g : ℝ} (hg : 0 ≤ g) {z : ℂ} (hz : g ≤ z.re) (n : ℕ) :
    ‖⟪(g : ℂ)⟫_n‖ ≤ ‖⟪z⟫_n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poch_succ, poch_succ, norm_mul, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
    have h : ‖(g : ℂ) + n‖ = g + n := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [h]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.natCast_re]
    gcongr

/-! ## Vandermonde's sum -/

theorem vandermonde_antidiagonal (n : ℕ) : ∀ b c : ℂ,
    ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℂ) * ((-1) ^ ij.1 * ⟪b⟫_ij.1 * ⟪c + ij.1⟫_ij.2) =
      ⟪c - b⟫_n := by
  induction n with
  | zero => intro b c; simp
  | succ n ih =>
    intro b c
    have h := Finset.sum_antidiagonal_choose_succ_mul
      (fun i j : ℕ => (-1 : ℂ) ^ i * ⟪b⟫_i * ⟪c + i⟫_j) n
    beta_reduce at h
    rw [h]
    have h1 : ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℂ) *
        ((-1) ^ ij.1 * ⟪b⟫_ij.1 * ⟪c + ij.1⟫_(ij.2 + 1)) = (c + n) * ⟪c - b⟫_n := by
      rw [← ih b c, mul_sum]
      refine sum_congr rfl fun ij hij => ?_
      have h2 : (n : ℂ) = ij.1 + ij.2 := by
        rw [← mem_antidiagonal.1 hij, Nat.cast_add]
      rw [poch_succ, h2]
      ring
    have h3 : ∑ ij ∈ antidiagonal n, (n.choose ij.2 : ℂ) *
        ((-1) ^ (ij.1 + 1) * ⟪b⟫_(ij.1 + 1) * ⟪c + (ij.1 + 1 : ℕ)⟫_ij.2) = -b * ⟪c - b⟫_n := by
      have h4 := ih (b + 1) (c + 1)
      rw [add_sub_add_right_eq_sub] at h4
      rw [← h4, mul_sum]
      refine sum_congr rfl fun ij hij => ?_
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, poch_succ_left,
        show c + ((ij.1 + 1 : ℕ) : ℂ) = c + 1 + ij.1 by push_cast; ring]
      ring
    rw [h1, h3, poch_succ]
    ring

theorem vandermonde_range (n : ℕ) (b c : ℂ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((-1) ^ k * ⟪b⟫_k * ⟪c + k⟫_(n - k)) =
      ⟪c - b⟫_n := by
  rw [← vandermonde_antidiagonal n b c]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j : ℕ => (n.choose i : ℂ) * ((-1) ^ i * ⟪b⟫_i * ⟪c + i⟫_j)) n).symm

/-- *Vandermonde's sum.* Let `n ≥ 0` be an integer, `b ∈ ℂ`, and let `c ∈ ℂ` be none of the numbers
`0, -1, …, -(n - 1)`. Then
`F(-n, b; c; 1) = ∑_{k=0}^n (-n)_k (b)_k / ((c)_k k!) = (c - b)_n / (c)_n`. -/
@[book "cor:hygf-vandermonde"]
theorem hygf_vandermonde (n : ℕ) (b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, k < n → c ≠ -k) :
    hypergeometric (-n) b c 1 = ∑ k ∈ range (n + 1), ⟪-(n : ℂ)⟫_k * ⟪b⟫_k / (⟪c⟫_k * k !) ∧
    ∑ k ∈ range (n + 1), ⟪-(n : ℂ)⟫_k * ⟪b⟫_k / (⟪c⟫_k * k !) = ⟪c - b⟫_n / ⟪c⟫_n := by
  constructor
  · rw [hypergeometric_eq_tsum, tsum_eq_sum (s := range (n + 1)) fun k hk => ?_]
    · exact sum_congr rfl fun k _ => by rw [one_pow, mul_one]
    · rw [ascPochhammer_eval_neg_natCast_of_lt (by simpa using hk)]
      simp
  · rw [eq_div_iff (poch_ne_zero hc), sum_mul, ← vandermonde_range]
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have h1 : ⟪c⟫_n = ⟪c⟫_k * ⟪c + k⟫_(n - k) := by rw [← poch_add, Nat.add_sub_cancel' hk]
    have h2 : ⟪c⟫_k ≠ 0 := poch_ne_zero fun j hj => hc j (by lia)
    have h3 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [h1, poch_neg_nat]
    field_simp

/-! ## The sum of Pfaff and Saalschütz -/

theorem saalschutz_range (n : ℕ) (a b c : ℂ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
      (⟪a⟫_k * ⟪b⟫_k * ⟪c + k⟫_(n - k) * ⟪c - a - b⟫_(n - k)) = ⟪c - a⟫_n * ⟪c - b⟫_n := by
  let F : ℕ → ℕ → ℂ := fun k j => (n.choose k : ℂ) * ((n - k).choose j : ℂ) * (-1) ^ j * ⟪a⟫_k *
    ⟪b⟫_(k + j) * ⟪c + k⟫_(n - k) * ⟪c - a + (k + j : ℕ)⟫_(n - (k + j))
  have h1 : ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
      (⟪a⟫_k * ⟪b⟫_k * ⟪c + k⟫_(n - k) * ⟪c - a - b⟫_(n - k)) =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k), F k j := by
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have h2 := vandermonde_range (n - k) (b + k) (c - a + k)
    rw [add_sub_add_right_eq_sub] at h2
    rw [← h2, mul_sum, mul_sum, show n + 1 - k = n - k + 1 by lia]
    refine sum_congr rfl fun j _ => ?_
    simp only [F]
    rw [poch_add k j b, show n - (k + j) = n - k - j by lia,
      show c - a + ((k + j : ℕ) : ℂ) = c - a + k + j by push_cast; ring]
    ring
  rw [h1, ← sum_range_diag_flip]
  have h3 (s : ℕ) (hs : s ∈ range (n + 1)) : ∑ k ∈ range (s + 1), F k (s - k) =
      ⟪c - a⟫_n * ((n.choose s : ℂ) * ((-1) ^ s * ⟪b⟫_s * ⟪c + s⟫_(n - s))) := by
    have hs : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
    have h4 : ⟪c - a⟫_n = ⟪c - a⟫_s * ⟪c - a + s⟫_(n - s) := by
      rw [← poch_add, Nat.add_sub_cancel' hs]
    rw [h4, ← vandermonde_range s a c, sum_mul, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ s := by simpa [Nat.lt_succ_iff] using hk
    simp only [F]
    have h5 : (n.choose k : ℂ) * ((n - k).choose (s - k) : ℂ) = n.choose s * s.choose k := by
      exact_mod_cast (Nat.choose_mul hk (n := n) (k := s)).symm
    have h6 : (-1 : ℂ) ^ (s - k) = (-1) ^ s * (-1) ^ k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow]
      simp
    have h7 : ⟪c + k⟫_(n - k) = ⟪c + k⟫_(s - k) * ⟪c + s⟫_(n - s) := by
      rw [show n - k = (s - k) + (n - s) by lia, poch_add, Nat.cast_sub hk,
        show c + (k : ℂ) + ((s : ℂ) - k) = c + s by ring]
    rw [h5, h6, h7, Nat.add_sub_cancel' hk]
    ring
  rw [sum_congr rfl h3, ← mul_sum, vandermonde_range]

/-- *Theorem of Pfaff and Saalschütz.* Let `n ≥ 0` be an integer and `a, b, c ∈ ℂ`. Suppose that
neither `c` nor `c - a - b` is in `{0, -1, …, -(n - 1)}`. Then
`₃F₂(-n, a, b; c, 1 + a + b - c - n; 1) = (c - a)_n (c - b)_n / ((c)_n (c - a - b)_n)`. -/
@[book "thm:hygf-saalschutz"]
theorem hygf_saalschutz (n : ℕ) {a b c : ℂ} (hc : ∀ k : ℕ, k < n → c ≠ -k)
    (he : ∀ k : ℕ, k < n → c - a - b ≠ -k) :
    genHypergeometric ![-n, a, b] ![c, 1 + a + b - c - n] 1 =
      ⟪c - a⟫_n * ⟪c - b⟫_n / (⟪c⟫_n * ⟪c - a - b⟫_n) := by
  have h1 (k : ℕ) : genHypergeometricTerm ![-(n : ℂ), a, b] ![c, 1 + a + b - c - n] 1 k =
      ⟪-(n : ℂ)⟫_k * ⟪a⟫_k * ⟪b⟫_k / (⟪c⟫_k * ⟪1 + a + b - c - n⟫_k * k !) := by
    simp [genHypergeometricTerm, Fin.prod_univ_succ, mul_assoc]
  rw [genHypergeometric, tsum_eq_sum (s := range (n + 1)) fun k hk => ?_]
  · rw [eq_div_iff (mul_ne_zero (poch_ne_zero hc) (poch_ne_zero he)), sum_mul,
      ← saalschutz_range]
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have h2 : ⟪c⟫_n = ⟪c⟫_k * ⟪c + k⟫_(n - k) := by rw [← poch_add, Nat.add_sub_cancel' hk]
    have h3 : ⟪c⟫_k ≠ 0 := poch_ne_zero fun j hj => hc j (by lia)
    have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h5 : ⟪c - a - b⟫_n = ⟪c - a - b⟫_(n - k) * ⟪c - a - b + (n - k : ℕ)⟫_k := by
      rw [← poch_add, Nat.sub_add_cancel hk]
    have h6 : ⟪c - a - b + (n - k : ℕ)⟫_k ≠ 0 := by
      intro h
      exact poch_ne_zero he (by rw [h5, h, mul_zero])
    have h7 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h1, h2, h5, poch_neg_nat, show 1 + a + b - c - (n : ℂ) = 1 - (c - a - b) - n by ring,
      poch_reflect _ hk]
    field_simp
  · rw [h1, ascPochhammer_eval_neg_natCast_of_lt (by simpa using hk)]
    simp

/-! ## The size of the coefficients -/

theorem prod_range_add_eq_poch (s : ℂ) (n : ℕ) : ∏ j ∈ range n, (s + j) = ⟪s⟫_n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, poch_succ]

/-- `(s)_{n+1} / (n^s n!) → 1 / Γ(s)`. At a pole of `Γ` the limit is `0`. -/
theorem tendsto_poch_div (s : ℂ) :
    Tendsto (fun n : ℕ => ⟪s⟫_(n + 1) / ((n : ℂ) ^ s * n !)) atTop (𝓝 (Complex.Gamma s)⁻¹) := by
  by_cases h : Complex.Gamma s = 0
  · obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff s).1 h
    rw [h, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [ascPochhammer_eval_neg_natCast_of_lt (by lia), zero_div]
  · refine ((Complex.GammaSeq_tendsto_Gamma s).inv₀ h).congr fun n => ?_
    rw [Complex.GammaSeq, prod_range_add_eq_poch, inv_div]

/-- The coefficient of `z^n` in `F(a, b; c; z)`. -/
noncomputable def hygfCoeff (a b c : ℂ) (n : ℕ) : ℂ := ⟪a⟫_n * ⟪b⟫_n / (⟪c⟫_n * n !)

theorem hypergeometric_eq_tsum_coeff (a b c z : ℂ) :
    hypergeometric a b c z = ∑' n : ℕ, hygfCoeff a b c n * z ^ n :=
  hypergeometric_eq_tsum a b c z

theorem hygfCoeff_zero (a b c : ℂ) : hygfCoeff a b c 0 = 1 := by simp [hygfCoeff]

theorem poch_ne_zero' {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) : ⟪c⟫_n ≠ 0 :=
  poch_ne_zero fun k _ => hc k

theorem add_natCast_ne_zero_of_forall {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) : c + n ≠ 0 := fun h =>
  hc n (eq_neg_of_add_eq_zero_left h)

theorem succ_mul_hygfCoeff_succ (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    ((n : ℂ) + 1) * hygfCoeff a b c (n + 1) = (a + n) * (b + n) / (c + n) * hygfCoeff a b c n := by
  have h1 := poch_ne_zero' hc n
  have h2 := add_natCast_ne_zero_of_forall hc n
  have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [hygfCoeff, hygfCoeff, poch_succ, poch_succ, poch_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(n + 1) u_{n+1} n^(c-a-b) → Γ(c) / (Γ(a) Γ(b))` for the coefficients `u_n`. -/
theorem tendsto_hygfCoeff (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) * hygfCoeff a b c (n + 1) * (n : ℂ) ^ (c - a - b)) atTop
      (𝓝 ((Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ / (Complex.Gamma c)⁻¹)) := by
  refine (((tendsto_poch_div a).mul (tendsto_poch_div b)).div (tendsto_poch_div c)
    (inv_ne_zero (Complex.Gamma_ne_zero hc))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h1 := poch_ne_zero' hc (n + 1)
  have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h5 : (n : ℂ) ^ a ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
  have h6 : (n : ℂ) ^ b ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
  have h7 : (n : ℂ) ^ c ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
  simp only [Pi.div_apply]
  rw [hygfCoeff, Complex.cpow_sub _ _ hn', Complex.cpow_sub _ _ hn', Nat.factorial_succ]
  push_cast
  field_simp

theorem summable_hygfCoeff (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) :
    Summable (hygfCoeff a b c) := by
  rw [← summable_nat_add_iff 1]
  set d := (c - a - b).re with hd
  have h0 := (tendsto_hygfCoeff a b hc).norm
  set L := ‖(Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ / (Complex.Gamma c)⁻¹‖
  have h1 := h0.eventually_le_const (lt_add_one L)
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by linarith : -(1 + d) < -1)) ?_
  refine IsBigO.of_bound (L + 1) ?_
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp : 0 < (n : ℝ) ^ d := Real.rpow_pos_of_pos hn1 d
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn0, ← hd] at hn
  have h2 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [h2] at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn1.le _), Real.rpow_neg hn1.le,
    Real.rpow_add hn1, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ hn
  rw [mul_comm ((n : ℝ) + 1), mul_assoc]
  gcongr
  linarith

theorem tendsto_natCast_mul_hygfCoeff (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : 0 < (c - a - b).re) : Tendsto (fun n : ℕ => (n : ℂ) * hygfCoeff a b c n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) ^ (-(c - a - b))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have h2 := (tendsto_hygfCoeff a b hc).mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [mul_assoc, ← Complex.cpow_add _ _ hn', add_neg_cancel, Complex.cpow_zero, mul_one]
  push_cast
  rfl

/-! ## Gauss's theorem -/

/-- One step of Gauss: `c (c - a - b) S(c) = (c - a) (c - b) S(c + 1)`. -/
theorem gauss_step (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) :
    c * (c - a - b) * ∑' n, hygfCoeff a b c n =
      (c - a) * (c - b) * ∑' n, hygfCoeff a b (c + 1) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ k : ℕ, c + 1 ≠ -k := fun k hk => hc (k + 1) (by
    push_cast
    linear_combination hk)
  have h1 : 0 < (c + 1 - a - b).re := by
    rw [show c + 1 - a - b = c - a - b + 1 by ring, Complex.add_re, Complex.one_re]
    linarith
  have h2 := ((summable_hygfCoeff a b hc h).hasSum.mul_left (c - a - b)).sub
    ((summable_hygfCoeff a b hc1 h1).hasSum.mul_left ((c - a) * (c - b) / c))
  have h3 (n : ℕ) : (c - a - b) * hygfCoeff a b c n -
      (c - a) * (c - b) / c * hygfCoeff a b (c + 1) n =
      (n : ℂ) * hygfCoeff a b c n - ((n + 1 : ℕ) : ℂ) * hygfCoeff a b c (n + 1) := by
    have h4 := add_natCast_ne_zero_of_forall hc n
    have h5 : ⟪c + 1⟫_n = ⟪c⟫_n * (c + n) / c := by
      rw [eq_div_iff hc0, ← poch_succ, poch_succ_left, mul_comm]
    have h6 := poch_ne_zero' hc n
    have h7 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.cast_add_one, succ_mul_hygfCoeff_succ a b hc, hygfCoeff, hygfCoeff, h5]
    field_simp
    ring
  have h8 := h2.tendsto_sum_nat
  have h9 : Tendsto (fun n : ℕ => ∑ k ∈ range n, ((c - a - b) * hygfCoeff a b c k -
      (c - a) * (c - b) / c * hygfCoeff a b (c + 1) k)) atTop (𝓝 0) := by
    have h10 := (tendsto_natCast_mul_hygfCoeff a b hc h).neg
    rw [neg_zero] at h10
    refine h10.congr fun n => ?_
    rw [sum_congr rfl fun k _ => h3 k,
      Finset.sum_range_sub' (fun k : ℕ => (k : ℂ) * hygfCoeff a b c k)]
    simp
  have h11 := tendsto_nhds_unique h8 h9
  field_simp at h11
  linear_combination h11

theorem gauss_steps (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) (N : ℕ) :
    ⟪c⟫_N * ⟪c - a - b⟫_N * ∑' n, hygfCoeff a b c n =
      ⟪c - a⟫_N * ⟪c - b⟫_N * ∑' n, hygfCoeff a b (c + N) n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ k : ℕ, c + N ≠ -k := fun k hk => hc (k + N) (by
      push_cast
      linear_combination hk)
    have h2 : 0 < (c + N - a - b).re := by
      rw [show c + N - a - b = c - a - b + N by ring, Complex.add_re, Complex.natCast_re]
      positivity
    have h3 := gauss_step a b h1 h2
    rw [add_assoc] at h3
    rw [poch_succ, poch_succ, poch_succ, poch_succ, Nat.cast_add_one]
    linear_combination (c + N) * (c - a - b + N) * ih + ⟪c - a⟫_N * ⟪c - b⟫_N * h3

theorem tendsto_norm_poch_atTop {k : ℕ} (hk : k ≠ 0) (c : ℂ) :
    Tendsto (fun N : ℕ => ‖⟪c + N⟫_k‖) atTop atTop := by
  refine Polynomial.tendsto_norm_atTop _ ?_ ?_
  · rw [← Polynomial.natDegree_pos_iff_degree_pos, ascPochhammer_natDegree]
    exact Nat.pos_of_ne_zero hk
  · refine tendsto_atTop_mono (fun N : ℕ => ?_)
      (tendsto_atTop_add_const_right atTop (-‖c‖) tendsto_natCast_atTop_atTop)
    have h1 := norm_sub_le (c + N) c
    rw [add_sub_cancel_left, Complex.norm_natCast] at h1
    linarith

theorem tendsto_tsum_hygfCoeff_add (a b c : ℂ) :
    Tendsto (fun N : ℕ => ∑' n, hygfCoeff a b (c + N) n) atTop (𝓝 1) := by
  have h1 : (1 : ℂ) = ∑' n : ℕ, if n = 0 then 1 else 0 := by
    rw [tsum_ite_eq 0]
  rw [h1]
  set g : ℝ := ‖a‖ + ‖b‖ + 1 with hg
  have hg0 : 0 < g := by positivity
  have hg1 : ∀ k : ℕ, (g : ℂ) ≠ -k := fun k hk => by
    have h2 := congrArg Complex.re hk
    rw [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hg2 : 0 < ((g : ℂ) - (‖a‖ : ℂ) - (‖b‖ : ℂ)).re := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_re, hg]
    linarith
  refine tendsto_tsum_of_dominated_convergence (summable_hygfCoeff _ _ hg1 hg2).norm
    (fun k => ?_) ?_
  · by_cases hk : k = 0
    · subst hk
      simp only [hygfCoeff_zero, reduceIte]
      exact tendsto_const_nhds
    · rw [ite_eq_right hk, tendsto_zero_iff_norm_tendsto_zero]
      have h2 := (tendsto_inv_atTop_zero.comp (tendsto_norm_poch_atTop hk c)).const_mul
        ‖⟪a⟫_k * ⟪b⟫_k / (k ! : ℂ)‖
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      rw [Function.comp_apply, ← norm_inv, ← norm_mul, hygfCoeff]
      congr 1
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (g - c.re)] with N hN k
    have h2 : g ≤ (c + N).re := by
      rw [Complex.add_re, Complex.natCast_re]
      linarith
    have h3 : 0 < ‖⟪(g : ℂ)⟫_k‖ := norm_pos_iff.2 (poch_ne_zero' hg1 k)
    have h4 : (0 : ℝ) < ‖(k ! : ℂ)‖ := norm_pos_iff.2 (by exact_mod_cast k.factorial_ne_zero)
    rw [hygfCoeff, hygfCoeff, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul (norm_poch_le a k) (norm_poch_le b k) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_norm_poch hg0.le h2 k) h4.le

/-- *Gauss's theorem.* Let `c ∉ {0, -1, -2, …}` and `Re (c - a - b) > 0`. Then the series of
`F(a, b; c; z)` converges absolutely for `|z| ≤ 1`, its sum is continuous on this closed disc, and
`F(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. If `c - a` or `c - b` is a pole of `Γ`,
the right side is `0`; this agrees with the value `Γ = 0` that Mathlib uses at a pole. -/
@[book "thm:hygf-gauss"]
theorem hygf_gauss (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → Summable fun n : ℕ => ‖⟪a⟫_n * ⟪b⟫_n / (⟪c⟫_n * n !) * z ^ n‖) ∧
    ContinuousOn (hypergeometric a b c) (Metric.closedBall 0 1) ∧
    hypergeometric a b c 1 = Complex.Gamma c * Complex.Gamma (c - a - b) /
      (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  have hs := (summable_hygfCoeff a b hc h).norm
  have hle (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖hygfCoeff a b c n * z ^ n‖ ≤ ‖hygfCoeff a b c n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hle z hz) hs
  · rw [show hypergeometric a b c = fun z => ∑' n : ℕ, hygfCoeff a b c n * z ^ n from
      funext fun z => hypergeometric_eq_tsum_coeff a b c z]
    refine continuousOn_tsum (fun n => by fun_prop) hs fun n z hz => ?_
    exact hle z (by simpa using hz) n
  · have he : ∀ k : ℕ, c - a - b ≠ -k := fun k hk => by
      have h2 := congrArg Complex.re hk
      rw [Complex.neg_re, Complex.natCast_re] at h2
      have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have h1 : hypergeometric a b c 1 = ∑' n, hygfCoeff a b c n := by
      rw [hypergeometric_eq_tsum_coeff]
      exact tsum_congr fun n => by rw [one_pow, mul_one]
    have h2 := ((tendsto_poch_div (c - a)).mul (tendsto_poch_div (c - b))).div
      ((tendsto_poch_div c).mul (tendsto_poch_div (c - a - b)))
      (mul_ne_zero (inv_ne_zero (Complex.Gamma_ne_zero hc))
        (inv_ne_zero (Complex.Gamma_ne_zero he)))
    have h3 := h2.mul ((tendsto_tsum_hygfCoeff_add a b c).comp (tendsto_add_atTop_nat 1))
    have h4 : hypergeometric a b c 1 = (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹ /
        ((Complex.Gamma c)⁻¹ * (Complex.Gamma (c - a - b))⁻¹) * 1 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have g1 := poch_ne_zero' hc (n + 1)
      have g2 := poch_ne_zero' he (n + 1)
      have g3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have g5 : (n : ℂ) ^ (c - a) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
      have g6 : (n : ℂ) ^ (c - b) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
      have g7 : (n : ℂ) ^ c * (n : ℂ) ^ (c - a - b) = (n : ℂ) ^ (c - a) * (n : ℂ) ^ (c - b) := by
        rw [← Complex.cpow_add _ _ hn', ← Complex.cpow_add _ _ hn']
        congr 1
        ring
      have g8 := gauss_steps a b hc h (n + 1)
      simp only [Pi.div_apply, Function.comp_apply]
      rw [h1, div_mul_div_comm, div_mul_div_comm,
        show (n : ℂ) ^ (c - a) * n ! * ((n : ℂ) ^ (c - b) * n !) =
          (n : ℂ) ^ c * n ! * ((n : ℂ) ^ (c - a - b) * n !) by
            linear_combination -(n ! : ℂ) ^ 2 * g7,
        div_div_div_cancel_right₀, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero g1 g2), ← g8]
      · ring
      · refine mul_ne_zero (mul_ne_zero ?_ g3) (mul_ne_zero ?_ g3)
        · simp [Complex.cpow_eq_zero_iff, hn']
        · simp [Complex.cpow_eq_zero_iff, hn']
    rw [h4, mul_one, ← mul_inv, ← mul_inv, div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]

/-! ## Confluent functions -/

/-- For `a ∈ ℂ`, `c ∈ ℂ ∖ {0, -1, -2, …}` and `z ∈ ℂ` the *confluent hypergeometric function* `M`
is `M(a, c, z) = ∑_{n ≥ 0} (a)_n / ((c)_n n!) z^n`. It is the generalized hypergeometric series with
one parameter above and one below. The formula is `confluentM_eq_tsum`, and the series converges for
all `z` by `hasSum_confluentM`.

Partial: This is the function `M`. The function `U` is left out here, it is `confluentU`. -/
@[book "def:hygf-confluent"]
noncomputable def confluentM (a c z : ℂ) : ℂ := genHypergeometric ![a] ![c] z

/-- For `Re a > 0`, `c ∈ ℂ` and `Re z > 0` let
`U(a, c, z) = 1 / Γ(a) ∫_0^∞ e^(-z t) t^(a-1) (1 + t)^(c-a-1) dt`. The integral converges by
`integrableOn_confluentU`.

Partial: This is the function `U`. The function `M` is left out here, it is `confluentM`. -/
@[book "def:hygf-confluent"]
noncomputable def confluentU (a c z : ℂ) : ℂ :=
  1 / Complex.Gamma a * ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + t : ℂ) ^ (c - a - 1)

/-- The integral of `U(a, c, z)` converges for `Re a > 0` and `Re z > 0`. -/
theorem integrableOn_confluentU {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      Complex.exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + t : ℂ) ^ (c - a - 1)) (Set.Ioi 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (c - a - 1).re
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a.re - 1) (b := z.re)
    (by linarith) one_pos hz).add
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a.re - 1 + m) (b := z.re)
      (by have : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith) one_pos hz)
  refine (h1.const_mul ((2 : ℝ) ^ (m - 1))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    refine ContinuousAt.continuousWithinAt (((by fun_prop : ContinuousAt (fun t : ℝ =>
      Complex.exp (-z * t)) t).mul ?_).mul ?_)
    · exact (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.2 ht0)
    · refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h2 : ‖(1 + t : ℂ) ^ (c - a - 1)‖ ≤ 2 ^ (m - 1) * (1 + t ^ m) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < 1 + t)]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hm).trans ?_
      rw [Real.rpow_natCast]
      simpa using add_pow_le zero_le_one ht0.le m
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.sub_re, Complex.one_re, Complex.re_mul_ofReal, Complex.neg_re]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [Real.rpow_one, Real.rpow_add ht0, Real.rpow_natCast]
    ring

theorem confluentM_eq_tsum (a c z : ℂ) :
    confluentM a c z = ∑' n : ℕ, ⟪a⟫_n / (⟪c⟫_n * n !) * z ^ n := by
  rw [confluentM, genHypergeometric]
  exact tsum_congr fun n => by simp [genHypergeometricTerm]

theorem hasSum_confluentM (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (z : ℂ) :
    HasSum (fun n : ℕ => ⟪a⟫_n / (⟪c⟫_n * n !) * z ^ n) (confluentM a c z) := by
  have h1 := hasSum_genHypergeometric ![a] (c := ![c]) (by simpa using hc) (z := z)
    (Or.inl le_rfl)
  refine h1.congr_fun fun n => ?_
  simp [genHypergeometricTerm]

/-- *Kummer's transformation.* For `c ∉ {0, -1, -2, …}`, `M(a, c, z) = e^z M(c - a, c, -z)`. -/
@[book "prop:hygf-kummer"]
theorem hygf_kummer (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (z : ℂ) :
    confluentM a c z = Complex.exp z * confluentM (c - a) c (-z) := by
  have h1 := (hasSum_confluentM (c - a) hc (-z)).summable.norm
  have h2 := NormedSpace.norm_expSeries_div_summable z
  rw [mul_comm, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, confluentM_eq_tsum (c - a),
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, confluentM_eq_tsum]
  refine tsum_congr fun n => ?_
  have h3 := vandermonde_antidiagonal n (c - a) c
  rw [sub_sub_cancel] at h3
  rw [← h3, sum_div, sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  have hij : i + j = n := mem_antidiagonal.1 hij
  subst hij
  have h4 : ((i + j)! : ℂ) = (i + j).choose i * i ! * j ! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial i j).symm
  have h5 := poch_ne_zero' hc i
  have h6 : ⟪c + i⟫_j ≠ 0 := by
    intro h
    exact poch_ne_zero' hc (i + j) (by rw [poch_add, h, mul_zero])
  have h7 : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h8 : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h9 : ((i + j).choose i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  simp only
  rw [h4, poch_add, neg_pow z i, pow_add]
  field_simp

end Math3.N23
