/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch01Digamma
import Math3.N23.Ch02Fourier
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# N23 Chapter 1: Gauss's theorem on the digamma function at rational points

For integers `0 < p < q` the number `ψ(p / q)` is a finite expression with `π` and logarithms. The
proof writes `∑ q / (q n + p)` with the roots of unity of order `q`.
-/

namespace Math3.N23

open Set Filter Topology
open scoped Real

/-- The indicator of `j + 1 ≡ p` modulo `q`, for `j < q`, written with the roots of unity. -/
theorem sum_root_pow {q p : ℕ} (hp : 0 < p) (hpq : p < q) {w : ℂ} (hw : IsPrimitiveRoot w q)
    {j : ℕ} (hj : j < q) :
    ∑ k ∈ Finset.range q, (w ^ k) ^ (j + 1) * ((w ^ k) ^ p)⁻¹ =
      if j + 1 = p then (q : ℂ) else 0 := by
  have hw0 : w ≠ 0 := hw.ne_zero (by lia)
  have h1 : ∀ k ∈ Finset.range q, (w ^ k) ^ (j + 1) * ((w ^ k) ^ p)⁻¹ =
      (w ^ (j + 1) * (w ^ p)⁻¹) ^ k := fun k _ => by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k, mul_comm k]
  rw [Finset.sum_congr rfl h1]
  split_ifs with h
  · rw [h, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
    simp
  · have h2 : w ^ (j + 1) * (w ^ p)⁻¹ ≠ 1 := by
      intro h3
      have h4 : w ^ (j + 1) = w ^ p := (mul_inv_eq_one₀ (pow_ne_zero _ hw0)).1 h3
      rcases (show j + 1 ≤ q by lia).lt_or_eq with h5 | h5
      · exact h (hw.pow_inj h5 hpq h4)
      · rw [h5, hw.pow_eq_one] at h4
        exact hw.pow_ne_one_of_pos_of_lt (by lia) hpq h4.symm
    have h3 := mul_neg_geom_sum (w ^ (j + 1) * (w ^ p)⁻¹) q
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1), mul_comm p, pow_mul, pow_mul,
      hw.pow_eq_one, one_pow, one_pow, inv_one, mul_one, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2.symm)

/-- `∑_{n < N} q / (q n + p)` as a sum over the roots of unity of order `q`. -/
theorem sum_div_eq_sum_roots {q p : ℕ} (hp : 0 < p) (hpq : p < q) {w : ℂ}
    (hw : IsPrimitiveRoot w q) (N : ℕ) :
    ∑ n ∈ Finset.range N, (q : ℂ) / (q * n + p) =
      ∑ k ∈ Finset.range q, ((w ^ k) ^ p)⁻¹ *
        ∑ j ∈ Finset.range (q * N), (w ^ k) ^ (j + 1) / ((j + 1 : ℕ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show q * (N + 1) = q * N + q by ring]
    simp only [Finset.sum_range_add, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j ∈ Finset.range q, ∑ k ∈ Finset.range q,
        ((w ^ k) ^ p)⁻¹ * ((w ^ k) ^ (q * N + j + 1) / ((q * N + j + 1 : ℕ) : ℂ)) =
          (if j + 1 = p then (q : ℂ) else 0) / ((q * N + j + 1 : ℕ) : ℂ) := fun j hj => by
      rw [← sum_root_pow hp hpq hw (Finset.mem_range.1 hj), Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (w ^ k) ^ (q * N) = 1 := by
        rw [← pow_mul, show k * (q * N) = q * (k * N) by ring, pow_mul, hw.pow_eq_one, one_pow]
      rw [add_assoc (q * N), pow_add, h2, one_mul]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_single (p - 1)]
    · rw [ite_eq_left (by lia), show q * N + (p - 1) + 1 = q * N + p by lia]
      push_cast
      rfl
    · intro j _ hj
      rw [ite_eq_right (by lia), zero_div]
    · intro h
      exact absurd (Finset.mem_range.2 (by lia)) h

theorem sum_one_div_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) = ((harmonic N : ℝ) : ℂ) := by
  rw [harmonic]
  push_cast
  exact Finset.sum_congr rfl fun n _ => one_div _

/-- `H_N - H_{q N} → -ln q`. -/
theorem tendsto_harmonic_sub_harmonic_mul {q : ℕ} (hq : 0 < q) :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) - harmonic (q * N)) atTop (𝓝 (-Real.log q)) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 := h1.comp (tendsto_id.const_mul_atTop' hq)
  have h3 := (h1.sub h2).sub_const (Real.log q)
  rw [sub_self, zero_sub] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h4 : (0 : ℝ) < N := by exact_mod_cast hN
  have h5 : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [Function.comp_apply, id_eq]
  push_cast
  rw [Real.log_mul h5.ne' h4.ne']
  ring

/-- `ψ(p / q) + γ = -ln q + ∑_{0 < k < q} w ^ (-k p) log (1 - w ^ k)` for a primitive root of unity
`w` of order `q` with `|w| = 1`. -/
theorem digamma_div_eq {q p : ℕ} (hp : 0 < p) (hpq : p < q) {w : ℂ} (hw : IsPrimitiveRoot w q) :
    digamma ((p : ℂ) / q) + Real.eulerMascheroniConstant = -(Real.log q : ℂ) +
      ∑ k ∈ Finset.Ico 1 q, ((w ^ k) ^ p)⁻¹ * Complex.log (1 - w ^ k) := by
  have hq : 0 < q := by lia
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hw1 : ‖w‖ = 1 := hw.norm'_eq_one hq.ne'
  have hz : (p : ℂ) / q ∈ digammaDomain := by
    refine mem_digammaDomain_of_re_pos ?_
    have h1 : (0 : ℝ) < p := by exact_mod_cast hp
    have h2 : (0 : ℝ) < q := by exact_mod_cast hq
    rw [show (p : ℂ) / q = ((p / q : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    positivity
  have h1 := (hasSum_digammaTerm hz).tendsto_sum_nat
  have hM : Tendsto (fun N : ℕ => q * N) atTop atTop := tendsto_id.const_mul_atTop' hq
  have h2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Ico 1 q, ((w ^ k) ^ p)⁻¹ *
      ∑ j ∈ Finset.range (q * N), (w ^ k) ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) atTop
      (𝓝 (∑ k ∈ Finset.Ico 1 q, ((w ^ k) ^ p)⁻¹ * -Complex.log (1 - w ^ k))) := by
    refine tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ ?_
    have h3 := Finset.mem_Ico.1 hk
    exact (tendsto_sum_pow_div (by rw [norm_pow, hw1, one_pow])
      (hw.pow_ne_one_of_pos_of_lt (by lia) h3.2)).comp hM
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_harmonic_sub_harmonic_mul hq)).sub h2
  refine (tendsto_nhds_unique h1 (h3.congr fun N => ?_)).trans ?_
  · have h4 := sum_div_eq_sum_roots hp hpq hw N
    simp only [Finset.range_eq_Ico] at h4
    rw [Finset.sum_eq_sum_Ico_succ_bot hq] at h4
    simp only [pow_zero, one_pow, inv_one, one_mul, ← Finset.range_eq_Ico, zero_add] at h4
    rw [sum_one_div_eq_harmonic] at h4
    have h5 : ∑ n ∈ Finset.range N, digammaTerm n ((p : ℂ) / q) =
        ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) -
          ∑ n ∈ Finset.range N, (q : ℂ) / (q * n + p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [digammaTerm]
      push_cast
      congr 1
      rw [show (p : ℂ) / q + n = (q * n + p) / q by field_simp; ring, one_div_div]
    rw [h5, sum_one_div_eq_harmonic, h4]
    simp only [Function.comp_apply]
    push_cast
    ring
  · simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    push_cast
    ring

/-! ## The real part -/

/-- `(z - 1) ∑_{k < n} k z ^ k = n z ^ n - z ∑_{k < n} z ^ k`. -/
theorem sub_one_mul_sum_mul_pow (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, (k : ℂ) * z ^ k =
      n * z ^ n - z * ∑ k ∈ Finset.range n, z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `∑_{0 < k < q} sin (2 π k p / q) (k / q - 1 / 2) = -cot (π p / q) / 2`. -/
theorem sum_sin_mul {q p : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∑ k ∈ Finset.Ico 1 q, Real.sin (2 * π * k * p / q) * ((k : ℝ) / q - 1 / 2) =
      -(Real.cot (π * p / q) / 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by lia)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  set t := π * p / q with ht
  have hs : 0 < Real.sin t := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [ht, div_lt_iff₀ hq]
    exact mul_lt_mul_of_pos_left hpq' Real.pi_pos
  have hsC : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z : ℂ := (Real.cos t + Real.sin t * Complex.I) ^ 2 with hz
  have hzk (k : ℕ) : z ^ k = (Real.cos (2 * π * k * p / q) : ℂ) +
      (Real.sin (2 * π * k * p / q) : ℂ) * Complex.I := by
    rw [hz, ← pow_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
      ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ht]
    congr 1
    push_cast
    ring
  have hzq : z ^ q = 1 := by
    rw [hzk, show 2 * π * (q : ℝ) * p / q = p * (2 * π) by field_simp,
      Real.cos_nat_mul_two_pi, show (p : ℝ) * (2 * π) = ((2 * p : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  have hcs : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  -- `1 / (z - 1) = -1 / 2 - (i / 2) cot t`.
  have hinv : (z - 1) * (-1 / 2 - Complex.I / 2 * (Real.cos t / Real.sin t)) = 1 := by
    have hI := Complex.I_sq
    have h1 : (z - 1) * (-1 / 2 - Complex.I / 2 * (Real.cos t / Real.sin t)) =
        (z - 1) * (-(Real.sin t + Complex.I * Real.cos t)) / (2 * Real.sin t) := by
      field_simp
      ring
    have h2 : z - 1 = 2 * Complex.I * Real.sin t * (Real.cos t + Real.sin t * Complex.I) := by
      rw [hz]
      linear_combination hcs - (Real.sin t : ℂ) ^ 2 * hI
    rw [h1, h2, div_eq_one_iff_eq (by simpa using hsC)]
    linear_combination (2 * (Real.sin t : ℂ)) * hcs -
      (2 * (Real.sin t : ℂ) * ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 +
        Complex.I * Real.sin t * Real.cos t)) * hI
  have hz1 : z - 1 ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hgeom : ∑ k ∈ Finset.range q, z ^ k = 0 := by
    have h1 := mul_neg_geom_sum z q
    rw [hzq, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun h => hz1 (by linear_combination -h)
  have hT := sub_one_mul_sum_mul_pow z q
  rw [hgeom, hzq, mul_zero, sub_zero, mul_one] at hT
  have hT' : ∑ k ∈ Finset.range q, (k : ℂ) * z ^ k =
      q * (-1 / 2 - Complex.I / 2 * (Real.cos t / Real.sin t)) := by
    refine mul_left_cancel₀ hz1 ?_
    rw [hT]
    linear_combination (-(q : ℂ)) * hinv
  have h1 : ∑ k ∈ Finset.range q, Real.sin (2 * π * k * p / q) = 0 := by
    have h2 := congrArg Complex.im hgeom
    rw [Complex.im_sum] at h2
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (h2.trans Complex.zero_im)
    rw [hzk, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  have h2 : ∑ k ∈ Finset.range q, (k : ℝ) * Real.sin (2 * π * k * p / q) =
      -(q * (Real.cot t / 2)) := by
    have h3 := congrArg Complex.im hT'
    rw [Complex.im_sum] at h3
    have h4 : ∀ k ∈ Finset.range q, ((k : ℂ) * z ^ k).im =
        (k : ℝ) * Real.sin (2 * π * k * p / q) := fun k _ => by
      rw [hzk, show ((k : ℕ) : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
        Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]
    rw [Finset.sum_congr rfl h4] at h3
    have h5 : (q : ℂ) * (-1 / 2 - Complex.I / 2 * (Real.cos t / Real.sin t)) =
        ((-(q / 2) : ℝ) : ℂ) + ((-(q * (Real.cot t / 2)) : ℝ) : ℂ) * Complex.I := by
      rw [Real.cot_eq_cos_div_sin]
      push_cast
      ring
    rw [h3, h5, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add,
      mul_one]
  have h3 : ∑ k ∈ Finset.Ico 1 q, Real.sin (2 * π * k * p / q) * ((k : ℝ) / q - 1 / 2) =
      ∑ k ∈ Finset.range q, Real.sin (2 * π * k * p / q) * ((k : ℝ) / q - 1 / 2) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by lia : 0 < q)]
    simp
  have h4 : ∀ k ∈ Finset.range q, Real.sin (2 * π * k * p / q) * ((k : ℝ) / q - 1 / 2) =
      1 / q * (k * Real.sin (2 * π * k * p / q)) - 1 / 2 * Real.sin (2 * π * k * p / q) :=
    fun k _ => by ring
  rw [h3, Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1,
    h2]
  field_simp
  ring

/-- *Gauss's theorem on the digamma function.* For integers `0 < p < q`,
`ψ(p / q) = -γ - ln q - (π / 2) cot (π p / q)
  + 1 / 2 ∑_{k = 1}^{q - 1} cos (2 π k p / q) ln (2 - 2 cos (2 π k / q))`. -/
@[book "thm:gmfn-gauss-digamma"]
theorem gmfn_gauss_digamma {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    digamma ((p : ℂ) / q) = ((-Real.eulerMascheroniConstant - Real.log q -
      π / 2 * Real.cot (π * p / q) + 1 / 2 * ∑ k ∈ Finset.Ico 1 q,
        Real.cos (2 * π * k * p / q) * Real.log (2 - 2 * Real.cos (2 * π * k / q)) : ℝ) : ℂ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by lia)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hw := Complex.isPrimitiveRoot_exp q (by lia)
  have h1 := digamma_div_eq hp hpq hw
  have h2 := digamma_ofReal (show (0 : ℝ) < p / q by positivity)
  rw [show ((p / q : ℝ) : ℂ) = (p : ℂ) / q by push_cast; ring] at h2
  rw [h2] at h1 ⊢
  set d := deriv (Real.log ∘ Real.Gamma) ((p : ℝ) / q) with hd
  have h3 : ∀ k ∈ Finset.Ico 1 q, (((Complex.exp (2 * π * Complex.I / q) ^ k) ^ p)⁻¹ *
      Complex.log (1 - Complex.exp (2 * π * Complex.I / q) ^ k)).re =
      1 / 2 * (Real.cos (2 * π * k * p / q) * Real.log (2 - 2 * Real.cos (2 * π * k / q))) +
        π * (Real.sin (2 * π * k * p / q) * ((k : ℝ) / q - 1 / 2)) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk'.1
    have hkq : (k : ℝ) < q := by exact_mod_cast hk'.2
    have hx0 : 0 < (k : ℝ) / q := by positivity
    have hx1 : (k : ℝ) / q < 1 := (div_lt_one hq).2 hkq
    have hsin : 0 < Real.sin (π * (k / q)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos])
    have e1 : Complex.exp (2 * π * Complex.I / q) ^ k =
        Complex.exp (2 * π * Complex.I * ((k / q : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : ((Complex.exp (2 * π * Complex.I / q) ^ k) ^ p)⁻¹ =
        (Real.cos (2 * π * k * p / q) : ℂ) - (Real.sin (2 * π * k * p / q) : ℂ) * Complex.I := by
      have h4 : -((p : ℂ) * (2 * π * Complex.I * ((k / q : ℝ) : ℂ))) =
          ((-(2 * π * k * p / q) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e1, ← Complex.exp_nat_mul, ← Complex.exp_neg, h4, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have e3 : Real.log (2 * Real.sin (π * (k / q))) =
        1 / 2 * Real.log (2 - 2 * Real.cos (2 * π * k / q)) := by
      have h4 : 2 - 2 * Real.cos (2 * π * k / q) = (2 * Real.sin (π * (k / q))) ^ 2 := by
        rw [show 2 * π * (k : ℝ) / q = 2 * (π * (k / q)) by ring, Real.cos_two_mul]
        linear_combination (-4 : ℝ) * Real.sin_sq_add_cos_sq (π * (k / q))
      rw [h4, Real.log_pow]
      push_cast
      ring
    rw [e2, e1, log_one_sub_exp_two_pi hx0 hx1, e3]
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h4 := congrArg Complex.re h1
  rw [Complex.add_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.re_sum, Finset.sum_congr rfl h3, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_sin_mul hp hpq] at h4
  congr 1
  linarith

end Math3.N23
