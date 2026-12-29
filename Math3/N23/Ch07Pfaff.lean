/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Continuation

/-!
# N23, chapter 7: the transformations of Pfaff and Euler

The handbook proves the transformation of Pfaff with the integral of Euler. Here the two sides are
expanded in powers of `z` near `0`, where the sum of Vandermonde compares the coefficients, and the
identity theorem on `ℂ ∖ [1, ∞)` does the rest. The transformation of Euler is that of Pfaff twice.
-/

namespace Math3.N23

open Finset Filter Topology
open scoped Nat

/-- The rising factorial `(x)_n` as a complex number. -/
local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-- The inverse of a number of the slit plane is in the slit plane. -/
theorem inv_mem_slitPlane_of_mem {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    w⁻¹ ∈ Complex.slitPlane := by
  have h0 : 0 < Complex.normSq w := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero hw)
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hw with h | h
  · exact Or.inl (div_pos h h0)
  · exact Or.inr (div_ne_zero (neg_ne_zero.2 h) h0.ne')

theorem sub_one_ne_zero_of_mem {z : ℂ} (hz : z ∈ cutPlane) : z - 1 ≠ 0 := by
  have h := Complex.slitPlane_ne_zero (mem_cutPlane_iff.1 hz)
  intro h1
  exact h (by linear_combination -h1)

theorem one_sub_div_sub_one {z : ℂ} (hz : z ∈ cutPlane) : 1 - z / (z - 1) = (1 - z)⁻¹ := by
  have h1 := sub_one_ne_zero_of_mem hz
  have h3 : 1 - z / (z - 1) = -1 / (z - 1) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  have h4 : z - 1 = -(1 - z) := by ring
  rw [h3, h4, neg_div_neg_eq, one_div]

/-- The map `z ↦ z / (z - 1)` maps `ℂ ∖ [1, ∞)` to itself. -/
theorem div_sub_one_mem_cutPlane {z : ℂ} (hz : z ∈ cutPlane) : z / (z - 1) ∈ cutPlane := by
  rw [mem_cutPlane_iff, one_sub_div_sub_one hz]
  exact inv_mem_slitPlane_of_mem (mem_cutPlane_iff.1 hz)

/-- The size of a rising factorial. -/
theorem norm_poch_le_prod {x : ℂ} {A : ℝ} (h : ‖x‖ ≤ A) (k : ℕ) :
    ‖⟪x⟫_k‖ ≤ ∏ j ∈ range k, (A + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [poch_succ, norm_mul, prod_range_succ]
    refine mul_le_mul ih ((norm_add_le _ _).trans ?_) (norm_nonneg _) ?_
    · rw [Complex.norm_natCast]
      exact add_le_add h le_rfl
    · exact (norm_nonneg _).trans ih

/-- The binomial series with real numbers. -/
theorem hasSum_prod_div_factorial {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => (∏ j ∈ range k, (A + j)) / k ! * r ^ k) ((1 - r) ^ (-A)) := by
  have h := hasSum_one_sub_cpow_neg (A : ℂ) (x := (r : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])
  have h1 : (1 - (r : ℂ)) ^ (-(A : ℂ)) = (((1 - r) ^ (-A) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (sub_pos.2 hr1).le]
    push_cast
    rfl
  rw [h1] at h
  refine Complex.hasSum_ofReal.1 (h.congr_fun fun k => ?_)
  rw [← prod_range_add_eq_poch]
  push_cast
  rfl

/-- The coefficient of `z^m` in the expansion of the right side of the transformation of Pfaff. -/
theorem pfaff_coeff (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ) :
    ∑ p ∈ antidiagonal m, hygfCoeff a (c - b) c p.1 * (-1) ^ p.1 * (⟪a + p.1⟫_p.2 / p.2 !) =
      hygfCoeff a b c m := by
  have h := vandermonde_antidiagonal m (c - b) c
  rw [sub_sub_cancel] at h
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hcm := poch_ne_zero' hc m
  have h1 : ∑ p ∈ antidiagonal m, hygfCoeff a (c - b) c p.1 * (-1) ^ p.1 *
      (⟪a + p.1⟫_p.2 / p.2 !) = ⟪a⟫_m / (⟪c⟫_m * m !) * ∑ p ∈ antidiagonal m,
        (m.choose p.1 : ℂ) * ((-1) ^ p.1 * ⟪c - b⟫_p.1 * ⟪c + p.1⟫_p.2) := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨n, k⟩ := p
    have hnk : n + k = m := mem_antidiagonal.1 hp
    subst hnk
    change hygfCoeff a (c - b) c n * (-1) ^ n * (⟪a + n⟫_k / k !) = _ *
      (((n + k).choose n : ℂ) * ((-1) ^ n * ⟪c - b⟫_n * ⟪c + n⟫_k))
    have e1 : ((n + k).choose n : ℂ) * (n ! : ℂ) * (k ! : ℂ) = ((n + k)! : ℂ) := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hcn := poch_ne_zero' hc n
    have hck : ⟪c + n⟫_k ≠ 0 := by
      intro h0
      rw [poch_add, h0, mul_zero] at hcm
      exact hcm rfl
    have hch : ((n + k).choose n : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at e1
      exact hm e1.symm
    rw [hygfCoeff, poch_add n k a, poch_add n k c, ← e1]
    field_simp
  rw [h1, h, hygfCoeff]
  field_simp

/-- The transformation of Pfaff near `0`. -/
theorem pfaff_near_zero (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1 / 4) :
    hypergeometric a b c z = (1 - z) ^ (-a) * hypergeometric a (c - b) c (z / (z - 1)) := by
  set r : ℝ := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := by linarith
  have hr2 : 0 < 1 - r := by linarith
  have hq0 : 0 ≤ r / (1 - r) := by positivity
  have hq1 : r / (1 - r) < 1 := by
    rw [div_lt_one hr2]
    linarith
  have hz1 : (1 - z) ≠ 0 := by
    intro h
    have h1 : z = 1 := by linear_combination -h
    rw [hr, h1, norm_one] at hr1
    exact lt_irrefl _ hr1
  have hz2 : (z - 1) ≠ 0 := fun h => hz1 (by linear_combination -h)
  have hw : ‖z / (z - 1)‖ ≤ r / (1 - r) := by
    rw [norm_div, ← hr]
    refine div_le_div_of_nonneg_left hr0 hr2 ?_
    have := norm_sub_norm_le (1 : ℂ) z
    rwa [norm_one, norm_sub_rev] at this
  set C : ℕ → ℂ := hygfCoeff a (c - b) c with hC
  set G : ℕ × ℕ → ℂ := fun p =>
    C p.1 * (-1) ^ p.1 * z ^ p.1 * (⟪a + p.1⟫_p.2 / p.2 ! * z ^ p.2) with hG
  -- the rows
  have hrow (n : ℕ) : HasSum (fun k => G (n, k))
      ((1 - z) ^ (-a) * (C n * (z / (z - 1)) ^ n)) := by
    have h := (hasSum_one_sub_cpow_neg (a + n) hr1).mul_left (C n * (-1) ^ n * z ^ n)
    have h1 : C n * (-1) ^ n * z ^ n * (1 - z) ^ (-(a + n)) =
        (1 - z) ^ (-a) * (C n * (z / (z - 1)) ^ n) := by
      have h2 : (z - 1) = -1 * (1 - z) := by ring
      rw [neg_add, Complex.cpow_add _ _ hz1, Complex.cpow_neg _ (n : ℂ), Complex.cpow_natCast,
        div_pow, h2, mul_pow]
      have h3 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      have h4 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by simp)
      have h5 := pow_ne_zero n hz1
      field_simp
      linear_combination (C n * z ^ n * (1 - z) ^ (-a)) * h3
    rwa [h1] at h
  -- absolute convergence of the double series
  have hbd (n k : ℕ) : ‖G (n, k)‖ ≤
      ‖C n‖ * r ^ n * ((∏ j ∈ range k, (‖a‖ + n + j)) / k ! * r ^ k) := by
    have h1 : ‖a + n‖ ≤ ‖a‖ + n := (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])
    have h2 := norm_poch_le_prod h1 k
    change ‖C n * (-1) ^ n * z ^ n * (⟪a + n⟫_k / k ! * z ^ k)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_pow, norm_neg,
      norm_one, one_pow, mul_one, Complex.norm_natCast, ← hr]
    gcongr
  have hmaj (n : ℕ) := (hasSum_prod_div_factorial (A := ‖a‖ + n) hr0 hr1).mul_left
    (‖C n‖ * r ^ n)
  have hrowN (n : ℕ) : Summable fun k => ‖G (n, k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbd n) (hmaj n).summable
  have hGs : Summable G := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg (G p)).2 ⟨hrowN, ?_⟩)
    have h1 : Summable fun n : ℕ => (1 - r) ^ (-‖a‖) * ‖C n * ((r / (1 - r) : ℝ) : ℂ) ^ n‖ := by
      have h2 := hasSum_hygfCoeff a (c - b) (z := ((r / (1 - r) : ℝ) : ℂ)) hc
        (by rwa [Complex.norm_real, Real.norm_of_nonneg hq0])
      exact h2.summable.norm.mul_left _
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) h1
    refine ((hrowN n).tsum_le_tsum (hbd n) (hmaj n).summable).trans_eq ?_
    rw [(hmaj n).tsum_eq, neg_add, Real.rpow_add hr2, Real.rpow_neg hr2.le (n : ℝ),
      Real.rpow_natCast, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0, div_pow]
    field_simp
  -- sum by rows and by diagonals
  have hsumrow : HasSum (fun n => (1 - z) ^ (-a) * (C n * (z / (z - 1)) ^ n)) (∑' p, G p) :=
    hGs.hasSum.prod_fiberwise hrow
  have hw1 : ‖z / (z - 1)‖ < 1 := hw.trans_lt hq1
  have h1 := hsumrow.unique ((hasSum_hygfCoeff a (c - b) hc hw1).mul_left ((1 - z) ^ (-a)))
  have hsig : HasSum (fun x : Σ m : ℕ, antidiagonal m => G (x.2 : ℕ × ℕ)) (∑' p, G p) :=
    (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hGs.hasSum
  have hdiag := hsig.sigma fun m => hasSum_fintype _
  have h2 : HasSum (fun m => hygfCoeff a b c m * z ^ m) (∑' p, G p) := by
    refine hdiag.congr_fun fun m => ?_
    rw [← pfaff_coeff a b hc m, sum_mul, ← sum_coe_sort (antidiagonal m)]
    refine sum_congr rfl fun p _ => ?_
    have hp : (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2 = m := mem_antidiagonal.1 p.2
    change _ = C (p : ℕ × ℕ).1 * (-1) ^ (p : ℕ × ℕ).1 * z ^ (p : ℕ × ℕ).1 *
      (⟪a + (p : ℕ × ℕ).1⟫_(p : ℕ × ℕ).2 / (p : ℕ × ℕ).2 ! * z ^ (p : ℕ × ℕ).2)
    rw [← congrArg (fun j => z ^ j) hp]
    change _ * z ^ ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2) = _
    rw [pow_add]
    ring
  rw [← h1]
  exact (hasSum_hygfCoeff a b hc hr1).unique h2

/-- The transformation of Pfaff on `ℂ ∖ [1, ∞)`. -/
theorem pfaff_cutPlane (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : z ∈ cutPlane) :
    hygfCut a b c z = (1 - z) ^ (-a) * hygfCut a (c - b) c (z / (z - 1)) := by
  have hg : DifferentiableOn ℂ
      (fun z => (1 - z) ^ (-a) * hygfCut a (c - b) c (z / (z - 1))) cutPlane := by
    refine DifferentiableOn.mul (fun w hw => ?_) ?_
    · have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w := by fun_prop
      exact (h1.cpow (differentiableAt_const _) (mem_cutPlane_iff.1 hw)).differentiableWithinAt
    · refine (differentiableOn_hygfCut a (c - b) hc).comp (fun w hw => ?_)
        fun w hw => div_sub_one_mem_cutPlane hw
      have h1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) w := by fun_prop
      exact (differentiableAt_id.div h1 (sub_one_ne_zero_of_mem hw)).differentiableWithinAt
  refine ((differentiableOn_hygfCut a b hc).analyticOnNhd isOpen_cutPlane)
    |>.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen_cutPlane)
      isPreconnected_cutPlane zero_mem_cutPlane ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with w hw
  have hw' : ‖w‖ < 1 / 4 := by simpa using hw
  have hw1 : ‖w‖ < 1 := by linarith
  have hw2 : ‖w / (w - 1)‖ < 1 := by
    have h2 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at h2
    have h3 : 0 < ‖w - 1‖ := by linarith
    rw [norm_div, div_lt_one h3]
    linarith
  rw [hygfCut_eq hc hw1, hygfCut_eq hc hw2]
  exact pfaff_near_zero a b hc hw'

/-- *The transformations of Pfaff and Euler.* Let `a, b ∈ ℂ`, `c ∈ ℂ ∖ {0, -1, -2, …}` and
`z ∈ ℂ ∖ [1, ∞)`. Then `z / (z - 1)` is not in `[1, ∞)`, and
`F(a, b; c; z) = (1 - z)^{-a} F(a, c - b; c; z / (z - 1))` and
`F(a, b; c; z) = (1 - z)^{c - a - b} F(c - a, c - b; c; z)`. Here `F` is the continuation
`hygfCut` of the series to `ℂ ∖ [1, ∞)`. -/
@[book "thm:hygf-pfaff-euler"]
theorem hygf_pfaff_euler (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hz : ∀ x : ℝ, 1 ≤ x → z ≠ x) :
    (∀ x : ℝ, 1 ≤ x → z / (z - 1) ≠ x) ∧
      hygfCut a b c z = (1 - z) ^ (-a) * hygfCut a (c - b) c (z / (z - 1)) ∧
      hygfCut a b c z = (1 - z) ^ (c - a - b) * hygfCut (c - a) (c - b) c z := by
  have hz' : z ∈ cutPlane := hz
  have hw := div_sub_one_mem_cutPlane hz'
  refine ⟨hw, pfaff_cutPlane a b hc hz', ?_⟩
  have hs := mem_cutPlane_iff.1 hz'
  have hs0 := Complex.slitPlane_ne_zero hs
  have hback : z / (z - 1) / (z / (z - 1) - 1) = z := by
    have h1 := sub_one_ne_zero_of_mem hz'
    have h2 : z / (z - 1) - 1 = (z - 1)⁻¹ := by
      rw [div_sub_one h1, sub_sub_cancel, one_div]
    rw [h2, div_inv_eq_mul, div_mul_cancel₀ _ h1]
  rw [pfaff_cutPlane a b hc hz', hygfCut_symm a (c - b) hc hw, pfaff_cutPlane (c - b) a hc hw,
    hback, one_sub_div_sub_one hz', hygfCut_symm (c - b) (c - a) hc hz', ← mul_assoc,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs), Complex.cpow_neg (1 - z) (c - b),
    inv_inv, ← Complex.cpow_add _ _ hs0]
  congr 2
  ring

end Math3.N23
