/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Math3.N23.Ch13JacksonInterval

/-!
# N23 Chapter 13: The error for the absolute value

The errors `E_n(|x|)` have the size `1 / n`. The upper bound is Favard's inequality. For the lower
bound we take a kernel that is orthogonal to all trigonometric polynomials of degree at most `n`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial ComplexConjugate

/-! ## Integrals of waves -/

theorem continuous_wave (k : ℤ) : Continuous (wave k) := by
  unfold wave
  fun_prop

theorem conj_wave (k : ℤ) (t : ℝ) : conj (wave k t) = wave (-k) t := by
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  simp

theorem integral_wave {k : ℤ} (hk : k ≠ 0) : ∫ t in (0 : ℝ)..2 * Real.pi, wave k t = 0 := by
  have hc : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have e (t : ℝ) : wave k t = Complex.exp (k * Complex.I * t) := by
    rw [wave]
    congr 1
    ring
  have h1 : wave k (2 * Real.pi) = wave k 0 := by
    have := wave_periodic k 0
    rwa [zero_add] at this
  simp_rw [e]
  rw [integral_exp_mul_complex hc, ← e, ← e, h1, sub_self, zero_div]

/-- A trigonometric polynomial is orthogonal to the waves of a larger degree. -/
theorem integral_mul_wave_eq_zero {n : ℕ} {m : ℤ} (hm : (n : ℤ) < m) {S : ℝ → ℂ}
    (hS : S ∈ trigPoly n) : ∫ t in (0 : ℝ)..2 * Real.pi, S t * wave m t = 0 := by
  refine (trigPoly_induction (P := fun S => Continuous S ∧
    ∫ t in (0 : ℝ)..2 * Real.pi, S t * wave m t = 0) (fun k hk => ?_) ?_ ?_ ?_ hS).2
  · refine ⟨continuous_wave k, ?_⟩
    have h1 : k + m ≠ 0 := by
      have := neg_abs_le k
      lia
    rw [← integral_wave h1, wave_add_int]
    rfl
  · exact ⟨continuous_zero, by simp⟩
  · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨hA.add hB, ?_⟩
    simp only [Pi.add_apply, add_mul]
    have h1 := intervalIntegral.integral_add (μ := volume) (a := 0) (b := 2 * Real.pi)
      (f := fun t => A t * wave m t) (g := fun t => B t * wave m t)
      ((hA.mul (continuous_wave m)).intervalIntegrable _ _)
      ((hB.mul (continuous_wave m)).intervalIntegrable _ _)
    rw [h1, hA', hB', add_zero]
  · rintro c A ⟨hA, hA'⟩
    refine ⟨hA.const_smul c, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, hA', mul_zero]

/-- The integral of `|sin θ| cos (l + 1) θ` over a period. -/
theorem integral_abs_sin_mul_cos {l : ℕ} (hl : 1 ≤ l) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| * Real.cos (((l : ℝ) + 1) * θ) =
      -(2 * (1 + (-1) ^ (l + 1)) / (((l : ℝ) + 1) ^ 2 - 1)) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set F : ℝ → ℝ := fun θ => (Real.cos (l * θ) / l - Real.cos ((l + 2) * θ) / (l + 2)) / 2 with hF
  have hd (θ : ℝ) : HasDerivAt F (Real.sin θ * Real.cos (((l : ℝ) + 1) * θ)) θ := by
    have h1 (a : ℝ) : HasDerivAt (fun θ => Real.cos (a * θ)) (-Real.sin (a * θ) * (a * 1)) θ :=
      ((hasDerivAt_id θ).const_mul a).cos
    refine ((((h1 l).div_const l).sub ((h1 (l + 2)).div_const (l + 2))).div_const 2).congr_deriv ?_
    have h2 : Real.sin ((l + 2) * θ) = Real.sin ((l + 1) * θ + θ) := by ring_nf
    have h3 : Real.sin (l * θ) = Real.sin ((l + 1) * θ - θ) := by ring_nf
    rw [h2, h3, Real.sin_add, Real.sin_sub]
    field_simp
    ring
  have hc : Continuous fun θ : ℝ => |Real.sin θ| * Real.cos (((l : ℝ) + 1) * θ) := by fun_prop
  have hc' : Continuous fun θ : ℝ => Real.sin θ * Real.cos (((l : ℝ) + 1) * θ) := by fun_prop
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| * Real.cos (((l : ℝ) + 1) * θ) =
      F Real.pi - F 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc'.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| * Real.cos (((l : ℝ) + 1) * θ) =
      -(F (2 * Real.pi) - F Real.pi) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc'.intervalIntegrable _ _), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have h3 : 0 ≤ Real.sin (θ - Real.pi) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [Real.sin_sub_pi] at h3
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
    (hc.intervalIntegrable Real.pi (2 * Real.pi)), h1, h2]
  have h4 : F 0 = (1 / l - 1 / (l + 2)) / 2 := by simp [hF]
  have h5 : F (2 * Real.pi) = (1 / l - 1 / (l + 2)) / 2 := by
    have h6 : Real.cos (l * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi l
    have h7 : Real.cos ((l + 2) * (2 * Real.pi)) = 1 := by
      have := Real.cos_nat_mul_two_pi (l + 2)
      push_cast at this
      exact this
    simp only [hF]
    rw [h6, h7]
  have h6 : F Real.pi = (-1) ^ l * ((1 / l - 1 / (l + 2)) / 2) := by
    have h7 : Real.cos ((l + 2) * Real.pi) = (-1) ^ l := by
      have := Real.cos_nat_mul_pi (l + 2)
      push_cast at this
      rw [this, pow_add]
      norm_num
    simp only [hF]
    rw [Real.cos_nat_mul_pi, h7]
    ring
  rw [h4, h5, h6, pow_succ]
  have h7 : ((l : ℝ) + 1) ^ 2 - 1 = l * (l + 2) := by ring
  rw [h7]
  field_simp
  ring

/-! ## The kernel -/

/-- The sum of the waves `e ^ (ijθ)` for `0 ≤ j ≤ n`. -/
noncomputable def waveSum (n : ℕ) (θ : ℝ) : ℂ := ∑ j ∈ Finset.range (n + 1), wave j θ

theorem continuous_waveSum (n : ℕ) : Continuous (waveSum n) :=
  continuous_finsetSum _ fun j _ => continuous_wave j

theorem wave_mul_normSq (a : ℤ) (n : ℕ) (θ : ℝ) :
    wave a θ * (Complex.normSq (waveSum n θ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), wave (a + j - k) θ := by
  rw [← Complex.mul_conj, waveSum, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_wave, sub_eq_add_neg, wave_add_int, wave_add_int, Pi.mul_apply, Pi.mul_apply, mul_assoc]

theorem integral_normSq_waveSum (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.normSq (waveSum n θ) = 2 * Real.pi * (n + 1) := by
  have h1 (j k : ℕ) : ∫ θ in (0 : ℝ)..2 * Real.pi, wave ((0 : ℤ) + j - k) θ =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
    split_ifs with h
    · rw [h, zero_add, sub_self, wave_zero]
      simp
    · exact integral_wave (by lia)
  have h2 : ((∫ θ in (0 : ℝ)..2 * Real.pi, Complex.normSq (waveSum n θ) : ℝ) : ℂ) =
      (2 * Real.pi * (n + 1) : ℝ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h3 (θ : ℝ) : (Complex.normSq (waveSum n θ) : ℂ) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), wave ((0 : ℤ) + j - k) θ := by
      rw [← wave_mul_normSq, wave_zero, Pi.one_apply, one_mul]
    simp_rw [h3]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (continuous_finsetSum _ fun k _ => continuous_wave _).intervalIntegrable _ _]
    have h4 (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ k ∈ Finset.range (n + 1), wave ((0 : ℤ) + j - k) θ =
          (2 * Real.pi : ℂ) := by
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        (continuous_wave _).intervalIntegrable _ _]
      simp_rw [h1]
      rw [Finset.sum_ite_eq, ite_eq_left hj]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  exact_mod_cast h2

theorem one_div_sq_sub_one_ge {a x : ℝ} (ha : 1 < a) (hx : 1 < x) :
    1 / (a ^ 2 - 1) - 2 * a * (x - a) / (a ^ 2 - 1) ^ 2 ≤ 1 / (x ^ 2 - 1) := by
  have h1 : 0 < a ^ 2 - 1 := by nlinarith
  have h2 : 0 < x ^ 2 - 1 := by nlinarith
  have h3 : 1 / (x ^ 2 - 1) - (1 / (a ^ 2 - 1) - 2 * a * (x - a) / (a ^ 2 - 1) ^ 2) =
      (x - a) ^ 2 * (2 * a * x + a ^ 2 + 1) / ((x ^ 2 - 1) * (a ^ 2 - 1) ^ 2) := by
    field_simp
    ring
  have h4 : 0 ≤ (x - a) ^ 2 * (2 * a * x + a ^ 2 + 1) / ((x ^ 2 - 1) * (a ^ 2 - 1) ^ 2) := by
    have : 0 < a * x := by positivity
    positivity
  linarith

/-- The sum of the integrals against the terms of the kernel. -/
theorem sum_kernel_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / 2 ≤ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      2 * (1 - (-1 : ℝ) ^ (j + k)) / ((2 * n + 1 + j - k) ^ 2 - 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a : ℝ := 2 * n + 1 with ha
  have ha1 : 1 < a := by linarith
  have hs (i : ℕ) : 0 ≤ 1 - (-1 : ℝ) ^ i ∧ 1 - (-1 : ℝ) ^ i ≤ 2 := by
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> norm_num
  have h1 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (1 - (-1 : ℝ) ^ (j + k)) * ((j : ℝ) - k) = 0 := by
    have h2 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (1 - (-1 : ℝ) ^ (j + k)) * ((j : ℝ) - k) = -∑ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1), (1 - (-1 : ℝ) ^ (j + k)) * ((j : ℝ) - k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_comm k j]
      ring
    linarith
  have h2 : ((n : ℝ) + 1) ^ 2 - 1 ≤
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (1 - (-1 : ℝ) ^ (j + k)) := by
    have h3 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (1 - (-1 : ℝ) ^ (j + k)) =
        ((n : ℝ) + 1) ^ 2 - (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have h4 : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j) ^ 2 ≤ 1 := by
      rw [neg_one_geom_sum]
      split_ifs <;> norm_num
    rw [h3]
    linarith
  have ha2 : a ^ 2 - 1 = 4 * n * (n + 1) := by
    rw [ha]
    ring
  calc (1 / 2 : ℝ) ≤ 2 / (a ^ 2 - 1) * (((n : ℝ) + 1) ^ 2 - 1) := by
        rw [ha2, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
    _ ≤ 2 / (a ^ 2 - 1) * ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (1 - (-1 : ℝ) ^ (j + k)) := by
        refine mul_le_mul_of_nonneg_left h2 ?_
        rw [ha2]
        positivity
    _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          2 * (1 - (-1 : ℝ) ^ (j + k)) *
            (1 / (a ^ 2 - 1) - 2 * a * (a + j - k - a) / (a ^ 2 - 1) ^ 2) := by
        have h5 (j k : ℕ) : 2 * (1 - (-1 : ℝ) ^ (j + k)) *
            (1 / (a ^ 2 - 1) - 2 * a * (a + j - k - a) / (a ^ 2 - 1) ^ 2) =
              2 / (a ^ 2 - 1) * (1 - (-1 : ℝ) ^ (j + k)) -
                4 * a / (a ^ 2 - 1) ^ 2 * ((1 - (-1 : ℝ) ^ (j + k)) * ((j : ℝ) - k)) := by
          ring
        simp_rw [h5, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp_rw [← Finset.sum_sub_distrib]
        rw [h1, mul_zero, sub_zero]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => ?_
        have hk1 : (k : ℝ) ≤ n := by
          exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hj1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [← mul_one_div (2 * (1 - (-1 : ℝ) ^ (j + k)))]
        exact mul_le_mul_of_nonneg_left (one_div_sq_sub_one_ge ha1 (by linarith))
          (mul_nonneg zero_le_two (hs _).1)

/-! ## Both bounds -/

/-- The lower bound for a polynomial of degree at most `n` with `n ≥ 1`. -/
theorem abs_error_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |(|x|) - p.eval x| ≤ M) :
    1 / 2 ≤ M * (2 * Real.pi * (n + 1)) := by
  set S : ℝ → ℂ := fun θ => ((p.eval (Real.sin θ) : ℝ) : ℂ) with hS
  have hSm : S ∈ trigPoly n := by
    have h1 := comp_add_mem_trigPoly (mem_realTrigPoly.1 (eval_cos_mem_realTrigPoly hp))
      (-(Real.pi / 2))
    convert h1 using 1
    funext θ
    simp only [hS]
    rw [show -(Real.pi / 2) + θ = θ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have hSc := continuous_of_mem_trigPoly hSm
  set G : ℝ → ℂ := fun θ => ((|Real.sin θ| : ℝ) : ℂ) - S θ with hG
  have hGc : Continuous G := by fun_prop
  have hGn (θ : ℝ) : ‖G θ‖ ≤ M := by
    simp only [hG, hS]
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hM _ (Real.sin_mem_Icc θ)
  set I : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi,
    G θ * (wave (2 * n + 1 : ℤ) θ * (Complex.normSq (waveSum n θ) : ℂ)) with hI
  have hub : ‖I‖ ≤ M * (2 * Real.pi * (n + 1)) := by
    rw [← integral_normSq_waveSum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ _ => ?_) ?_
    · rw [norm_mul, norm_mul, norm_wave, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Complex.normSq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hGn θ) (Complex.normSq_nonneg _)
    · exact ((Complex.continuous_normSq.comp (continuous_waveSum n)).const_mul M).intervalIntegrable
        _ _
  have hterm (j k : ℕ) (hk : k ≤ n) :
      (∫ θ in (0 : ℝ)..2 * Real.pi, G θ * wave ((2 * n + 1 : ℤ) + j - k) θ).re =
        -(2 * (1 - (-1 : ℝ) ^ (j + k)) / ((2 * n + 1 + j - k) ^ 2 - 1)) := by
    obtain ⟨l, hl⟩ : ∃ l : ℕ, l + k = 2 * n + j := ⟨2 * n + j - k, by lia⟩
    have hl1 : 1 ≤ l := by lia
    have hlz : (2 * n + 1 : ℤ) + j - k = (l + 1 : ℕ) := by lia
    have hlr : (2 * (n : ℝ) + 1 + j - k) = l + 1 := by
      have : (l : ℝ) + k = 2 * n + j := by exact_mod_cast hl
      linarith
    have hpow : (-1 : ℝ) ^ (l + 1) = -(-1) ^ (j + k) := by
      have h1 : (-1 : ℝ) ^ (l + 1 + 2 * k) = (-1) ^ (2 * n + 1 + (j + k)) := by
        congr 1
        lia
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h1
      rw [h1, pow_add, pow_add, pow_mul, neg_one_sq, one_pow]
      ring
    have hwc := continuous_wave (l + 1 : ℕ)
    have hac : Continuous fun θ : ℝ => ((|Real.sin θ| : ℝ) : ℂ) := by fun_prop
    rw [hlz, hlr]
    simp only [hG, sub_mul]
    have h1 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 2 * Real.pi)
      (f := fun θ : ℝ => ((|Real.sin θ| : ℝ) : ℂ) * wave (l + 1 : ℕ) θ)
      (g := fun θ => S θ * wave (l + 1 : ℕ) θ)
      ((hac.mul hwc).intervalIntegrable _ _) ((hSc.mul hwc).intervalIntegrable _ _)
    rw [h1, integral_mul_wave_eq_zero (by push_cast; lia) hSm, sub_zero]
    have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, (((|Real.sin θ| : ℝ) : ℂ) * wave (l + 1 : ℕ) θ).re =
        (∫ θ in (0 : ℝ)..2 * Real.pi, ((|Real.sin θ| : ℝ) : ℂ) * wave (l + 1 : ℕ) θ).re :=
      Complex.reCLM.intervalIntegral_comp_comm ((hac.mul hwc).intervalIntegrable _ _)
    rw [← h2]
    have h3 := integral_abs_sin_mul_cos hl1
    rw [hpow, ← sub_eq_add_neg] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Complex.re_ofReal_mul, wave]
    have h4 : ((l + 1 : ℕ) : ℤ) * (θ : ℂ) * Complex.I = ((((l : ℝ) + 1) * θ : ℝ) : ℂ) *
        Complex.I := by
      push_cast
      ring
    rw [h4, Complex.exp_ofReal_mul_I_re]
  have hre : -I.re = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      2 * (1 - (-1 : ℝ) ^ (j + k)) / ((2 * n + 1 + j - k) ^ 2 - 1) := by
    have h1 (j k : ℕ) : Continuous fun θ => G θ * wave ((2 * n + 1 : ℤ) + j - k) θ :=
      hGc.mul (continuous_wave _)
    have h2 : I = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ∫ θ in (0 : ℝ)..2 * Real.pi, G θ * wave ((2 * n + 1 : ℤ) + j - k) θ := by
      rw [hI]
      simp_rw [wave_mul_normSq, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun j _ =>
        (continuous_finsetSum _ fun k _ => h1 j k).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun k _ => (h1 j k).intervalIntegrable _ _]
    rw [h2, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hterm j k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), neg_neg]
  have h1 := sum_kernel_ge hn
  rw [← hre] at h1
  exact h1.trans (((neg_le_abs _).trans (Complex.abs_re_le_norm I)).trans hub)

/-- **The size of `E_n(|x|)`.** For all `n ≥ 0`
`1 / (4π (n + 1)) ≤ E_n(|x|) ≤ π / (2 (n + 1))`. -/
@[book "prop:jkbn-absolute"]
theorem polyError_abs (n : ℕ) :
    1 / (4 * Real.pi * ((n : ℝ) + 1)) ≤ polyError n (fun x => |x|) ∧
      polyError n (fun x => |x|) ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by
  have hlip : LipschitzWith 1 fun x : ℝ => |x| := lipschitzWith_one_norm
  constructor
  · refine le_polyError (isBoundedFun_Icc continuous_abs.continuousOn) fun p hp M hM => ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [eq_C_of_natDegree_le_zero hp] at hM
      have h0 := hM 0 ⟨by norm_num, by norm_num⟩
      have h1 := hM 1 ⟨by norm_num, le_rfl⟩
      rw [eval_C, abs_zero] at h0
      rw [eval_C, abs_one] at h1
      have h2 : 1 / 2 ≤ M := by
        have h3 := (abs_le.1 h0).1
        have h4 := (abs_le.1 h1).2
        linarith
      refine le_trans ?_ h2
      rw [Nat.cast_zero, zero_add, mul_one]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.pi_gt_three])
    · have h1 := abs_error_ge hn hp hM
      rw [div_le_iff₀ (by positivity)]
      linarith
  · have h1 := favard_interval n (f := fun x => |x|)
      (hlip.lipschitzOnWith (s := uIcc (-1) 1)).absolutelyContinuousOnInterval (M := 1)
      (Eventually.of_forall fun u _ => by simpa using norm_deriv_le_of_lipschitz hlip (x₀ := u))
    rwa [mul_one] at h1

end Math3.N23
