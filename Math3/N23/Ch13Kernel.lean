/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Math3.N23.Ch13Inequalities

/-!
# N23 Chapter 13: The kernel of Favard

Real trigonometric polynomials, the number of their zeros, interpolation, and the best approximation
in the mean of the kernel `B(t) = (π - t) / 2` on `(0, 2π)`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial

/-! ## Real trigonometric polynomials -/

/-- The space of the real trigonometric polynomials of degree at most `n`: the real functions in
`trigPoly n`. -/
def realTrigPoly (n : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {T | (fun t => (T t : ℂ)) ∈ trigPoly n}
  add_mem' {S T} hS hT := by
    have h := add_mem (mem_ofPred_eq ▸ hS) (mem_ofPred_eq ▸ hT)
    have e : (fun t => ((S + T) t : ℂ)) = (fun t => (S t : ℂ)) + fun t => (T t : ℂ) := by
      funext t
      simp
    rw [mem_ofPred_eq, e]
    exact h
  zero_mem' := by
    have e : (fun t => ((0 : ℝ → ℝ) t : ℂ)) = 0 := by
      funext t
      simp
    rw [mem_ofPred_eq, e]
    exact zero_mem _
  smul_mem' c T hT := by
    have e : (fun t => ((c • T) t : ℂ)) = (c : ℂ) • fun t => (T t : ℂ) := by
      funext t
      simp
    rw [mem_ofPred_eq, e]
    exact Submodule.smul_mem _ _ hT

theorem mem_realTrigPoly {n : ℕ} {T : ℝ → ℝ} :
    T ∈ realTrigPoly n ↔ (fun t => (T t : ℂ)) ∈ trigPoly n := Iff.rfl

theorem const_mem_realTrigPoly (n : ℕ) (c : ℝ) : (fun _ => c) ∈ realTrigPoly n :=
  const_mem_trigPoly n (c : ℂ)

/-- The real part of a trigonometric polynomial is a real trigonometric polynomial. -/
theorem re_mem_realTrigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    (fun t => (T t).re) ∈ realTrigPoly n := by
  have e : (fun t => ((T t).re : ℂ)) =
      (1 / 2 : ℂ) • (T + fun t => starRingEnd ℂ (T t)) := by
    funext t
    rw [Complex.re_eq_add_conj, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [mem_realTrigPoly, e]
  exact Submodule.smul_mem _ _ (add_mem hT (conj_mem_trigPoly hT))

section Basic

variable {n : ℕ} {T : ℝ → ℝ}

theorem differentiable_of_mem_realTrigPoly (hT : T ∈ realTrigPoly n) : Differentiable ℝ T := by
  have h1 := (deriv_mem_trigPoly (mem_realTrigPoly.1 hT)).1
  have h2 : T = fun t => Complex.reCLM (T t : ℂ) := by
    funext t
    simp
  rw [h2]
  exact Complex.reCLM.differentiable.comp h1

theorem continuous_of_mem_realTrigPoly (hT : T ∈ realTrigPoly n) : Continuous T :=
  (differentiable_of_mem_realTrigPoly hT).continuous

theorem deriv_mem_realTrigPoly (hT : T ∈ realTrigPoly n) : deriv T ∈ realTrigPoly n := by
  have h1 := (deriv_mem_trigPoly (mem_realTrigPoly.1 hT)).2
  have h2 : (fun t => ((deriv T t : ℝ) : ℂ)) = deriv fun t => (T t : ℂ) := by
    funext t
    exact ((differentiable_of_mem_realTrigPoly hT t).hasDerivAt.ofReal_comp).deriv.symm
  rw [mem_realTrigPoly, h2]
  exact h1

theorem periodic_of_mem_realTrigPoly (hT : T ∈ realTrigPoly n) :
    Function.Periodic T (2 * Real.pi) := fun t =>
  Complex.ofReal_injective (periodic_of_mem_trigPoly (mem_realTrigPoly.1 hT) t)

theorem comp_neg_mem_realTrigPoly (hT : T ∈ realTrigPoly n) :
    (fun t => T (-t)) ∈ realTrigPoly n :=
  comp_neg_mem_trigPoly (mem_realTrigPoly.1 hT)

end Basic

/-! ## Zeros and interpolation -/

theorem wave_natCast (m : ℕ) (t : ℝ) : wave m t = wave 1 t ^ m := by
  rw [wave, wave, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A trigonometric polynomial of degree at most `n` times `e ^ (int)` is a polynomial of degree at
most `2n` in `e ^ (it)`. -/
theorem exists_polynomial_of_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * n ∧ ∀ t, P.eval (wave 1 t) = wave n t * T t := by
  refine trigPoly_induction (P := fun T => ∃ P : ℂ[X], P.natDegree ≤ 2 * n ∧
    ∀ t, P.eval (wave 1 t) = wave n t * T t) (fun k hk => ?_) ⟨0, by simp, by simp⟩ ?_ ?_ hT
  · have hk' := abs_le.1 hk
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) + k by linarith [hk'.1])
    refine ⟨X ^ m, ?_, fun t => ?_⟩
    · rw [natDegree_X_pow]
      lia
    · rw [eval_pow, eval_X, ← wave_natCast, ← hm, wave_add_int, Pi.mul_apply]
  · rintro A B ⟨P, hP, hP'⟩ ⟨Q, hQ, hQ'⟩
    refine ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun t => ?_⟩
    rw [eval_add, hP', hQ', Pi.add_apply, mul_add]
  · rintro c A ⟨P, hP, hP'⟩
    refine ⟨C c * P, (natDegree_C_mul_le _ _).trans hP, fun t => ?_⟩
    rw [eval_mul, eval_C, hP', Pi.smul_apply, smul_eq_mul]
    ring

theorem polynomial_mem_trigPoly {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ 2 * n) :
    (fun t => wave (-n) t * P.eval (wave 1 t)) ∈ trigPoly n := by
  have e : (fun t => wave (-n) t * P.eval (wave 1 t)) =
      ∑ k ∈ Finset.range (2 * n + 1), P.coeff k • wave (-n + k) := by
    funext t
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, wave_add_int, Pi.mul_apply, wave_natCast]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (wave_mem ?_)
  have := Finset.mem_range.1 hk
  rw [abs_le]
  constructor <;> lia

/-- The map `t ↦ e ^ (it)` is injective on `[0, 2π)`. -/
theorem injOn_wave_one : InjOn (wave 1) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (s : ℂ) = (t + m * (2 * Real.pi) : ℝ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    push_cast at hm ⊢
    linear_combination hm
  have h2 : s = t + m * (2 * Real.pi) := Complex.ofReal_injective h1
  have h3 := Real.two_pi_pos
  have h4 : (m : ℝ) < 1 := by
    by_contra h5
    nlinarith [hs.2, ht.1]
  have h5 : (-1 : ℝ) < m := by
    by_contra h5
    nlinarith [hs.1, ht.2]
  have h6 : m = 0 := by
    have h7 : m < 1 := by exact_mod_cast h4
    have h8 : -1 < m := by exact_mod_cast h5
    lia
  rw [h2, h6]
  simp

/-- A trigonometric polynomial of degree at most `n` with more than `2n` zeros in `[0, 2π)` is
0. -/
theorem eq_zero_of_card_zeros {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) {s : Finset ℝ}
    (hs : (s : Set ℝ) ⊆ Ico 0 (2 * Real.pi)) (hcard : 2 * n < s.card) (h0 : ∀ t ∈ s, T t = 0)
    (t : ℝ) : T t = 0 := by
  classical
  obtain ⟨P, hP, hPT⟩ := exists_polynomial_of_mem_trigPoly hT
  have h1 : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (s.image (wave 1)) ?_ ?_
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      rw [hPT, h0 t ht, mul_zero]
    · rw [Finset.card_image_of_injOn (injOn_wave_one.mono hs)]
      lia
  have h2 := hPT t
  rw [h1, eval_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Complex.exp_ne_zero _)

/-- Interpolation at not more than `2n + 1` points of `[0, 2π)`. -/
theorem exists_interpolation {n : ℕ} {s : Finset ℝ} (hs : (s : Set ℝ) ⊆ Ico 0 (2 * Real.pi))
    (hcard : s.card ≤ 2 * n + 1) (r : ℝ → ℝ) : ∃ T ∈ realTrigPoly n, ∀ t ∈ s, T t = r t := by
  classical
  have hinj : InjOn (wave 1) (s : Set ℝ) := injOn_wave_one.mono hs
  set P : ℂ[X] := Lagrange.interpolate s (wave 1) fun t => wave n t * r t with hP
  have hdeg : P.natDegree ≤ 2 * n := by
    have h1 : P.degree < s.card := Lagrange.degree_interpolate_lt _ hinj
    by_cases h0 : P = 0
    · simp [h0]
    · have h2 := (natDegree_lt_iff_degree_lt h0).2 h1
      lia
  refine ⟨_, re_mem_realTrigPoly (polynomial_mem_trigPoly hdeg), fun t ht => ?_⟩
  have h1 : P.eval (wave 1 t) = wave n t * r t := Lagrange.eval_interpolate_at_node _ hinj ht
  have h2 : wave (-n) t * wave n t = 1 := by
    rw [← Pi.mul_apply, ← wave_add_int, neg_add_cancel, wave_zero, Pi.one_apply]
  rw [h1, ← mul_assoc, h2, one_mul, Complex.ofReal_re]

/-! ## The sign of `sin (n + 1) t` -/

/-- The length `π / (n + 1)` of half a period of `sin (n + 1) t`. -/
noncomputable def halfStep (n : ℕ) : ℝ := Real.pi / (n + 1)

theorem halfStep_pos (n : ℕ) : 0 < halfStep n := by
  have := Real.pi_pos
  unfold halfStep
  positivity

theorem mul_halfStep (n : ℕ) : ((n : ℝ) + 1) * halfStep n = Real.pi := by
  unfold halfStep
  field_simp

theorem two_pi_eq_mul_halfStep (n : ℕ) : 2 * Real.pi = (2 * n + 2) * halfStep n := by
  rw [← mul_halfStep n]
  ring

/-- The function `s(t) = sgn (sin (n + 1) t)`. -/
noncomputable def signWave (n : ℕ) (t : ℝ) : ℝ := Real.sign (Real.sin ((n + 1) * t))

section SignWave

variable (n : ℕ)

theorem measurable_signWave : Measurable (signWave n) := by
  have h1 : Measurable Real.sign := by
    have h2 : Real.sign = fun r => if r < 0 then -1 else if 0 < r then 1 else 0 := rfl
    rw [h2]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  exact h1.comp (by fun_prop)

theorem abs_signWave_le (t : ℝ) : |signWave n t| ≤ 1 := by
  unfold signWave
  rcases Real.sign_apply_eq (Real.sin ((n + 1) * t)) with h | h | h <;> rw [h] <;> norm_num

theorem intervalIntegrable_signWave (a b : ℝ) : IntervalIntegrable (signWave n) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_signWave n).aestronglyMeasurable
    (Eventually.of_forall fun t => abs_signWave_le n t)

theorem signWave_add_halfStep (t : ℝ) : signWave n (t + halfStep n) = -signWave n t := by
  rw [signWave, mul_add, mul_halfStep, Real.sin_add_pi, Real.sign_neg, signWave]

theorem signWave_periodic : Function.Periodic (signWave n) (2 * halfStep n) := fun t => by
  rw [two_mul, ← add_assoc, signWave_add_halfStep, signWave_add_halfStep, neg_neg]

theorem signWave_periodic_two_pi : Function.Periodic (signWave n) (2 * Real.pi) := by
  have h1 := (signWave_periodic n).nat_mul (n + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * (2 * halfStep n) = 2 * Real.pi := by
    rw [two_pi_eq_mul_halfStep n]
    push_cast
    ring
  rwa [h2] at h1

theorem sin_mul_block {n j : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (j * halfStep n) ((j + 1) * halfStep n)) :
    0 < (-1) ^ j * Real.sin ((n + 1) * t) := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.sin ((n + 1) * t) = (-1) ^ j * Real.sin ((n + 1) * t - j * Real.pi) := by
    rw [← Real.sin_add_nat_mul_pi, sub_add_cancel]
  have h2 : 0 < Real.sin ((n + 1) * t - j * Real.pi) := by
    have h3 := mul_halfStep n
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have := mul_lt_mul_of_pos_left ht.1 h0
      nlinarith
    · have := mul_lt_mul_of_pos_left ht.2 h0
      nlinarith
  rw [h1, ← mul_assoc, ← mul_pow]
  simpa using h2

/-- On the interval number `j` between two zeros the sign is `(-1) ^ j`. -/
theorem signWave_eq {n j : ℕ} {t : ℝ} (ht : t ∈ Ioo (j * halfStep n) ((j + 1) * halfStep n)) :
    signWave n t = (-1) ^ j := by
  have h1 := sin_mul_block ht
  unfold signWave
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [h, one_mul] at h1
    rw [h, Real.sign_of_pos h1]
  · rw [h, neg_one_mul, neg_pos] at h1
    rw [h, Real.sign_of_neg h1]

theorem signWave_node (j : ℕ) : signWave n (j * halfStep n) = 0 := by
  have h1 : ((n : ℝ) + 1) * (j * halfStep n) = j * Real.pi := by
    rw [← mul_halfStep n]
    ring
  rw [signWave, h1, Real.sin_nat_mul_pi, Real.sign_zero]

theorem integral_signWave_halfStep : ∫ t in (0 : ℝ)..halfStep n, signWave n t = halfStep n := by
  have h1 : ∫ t in (0 : ℝ)..halfStep n, signWave n t = ∫ _ in (0 : ℝ)..halfStep n, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (halfStep_pos n).le fun t ht => ?_
    have h2 := signWave_eq (n := n) (j := 0) (t := t) (by simpa using ht)
    simpa using h2
  rw [h1]
  simp

/-- The number `e ^ (ikπ / (n + 1))` is not `-1` for `|k| ≤ n`. -/
theorem wave_halfStep_ne {n : ℕ} {k : ℤ} (hk : |k| ≤ n) : wave k (halfStep n) ≠ -1 := by
  intro h
  rw [wave, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h1 : (k : ℂ) = (n + 1) * (1 + 2 * m) := by
    refine mul_right_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) ?_
    unfold halfStep at hm
    push_cast at hm
    field_simp at hm
    linear_combination (Real.pi * Complex.I) * hm
  have h2 : k = (n + 1) * (1 + 2 * m) := by exact_mod_cast h1
  have h3 := abs_le.1 hk
  rcases le_or_gt 0 m with h4 | h4
  · nlinarith
  · have h5 : 1 + 2 * m ≤ -1 := by lia
    nlinarith

theorem intervalIntegrable_signWave_mul {T : ℝ → ℂ} (hT : Continuous T) (a b : ℝ) :
    IntervalIntegrable (fun t => (signWave n t : ℂ) * T t) volume a b := by
  have h1 := intervalIntegrable_signWave n a b
  have h2 : IntervalIntegrable (fun t => (signWave n t : ℂ)) volume a b :=
    ⟨h1.1.ofReal, h1.2.ofReal⟩
  exact h2.mul_continuousOn hT.continuousOn

/-- The sign is orthogonal to the trigonometric polynomials of degree at most `n`. -/
theorem integral_signWave_mul {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    ∫ t in (0 : ℝ)..2 * Real.pi, (signWave n t : ℂ) * T t = 0 := by
  have key : Continuous T ∧ ∫ t in (0 : ℝ)..2 * Real.pi, (signWave n t : ℂ) * T t = 0 := by
    refine trigPoly_induction (P := fun T => Continuous T ∧
      ∫ t in (0 : ℝ)..2 * Real.pi, (signWave n t : ℂ) * T t = 0) (fun k hk => ?_)
      ⟨continuous_zero, by simp⟩ ?_ ?_ hT
    · refine ⟨continuous_of_mem_trigPoly (wave_mem hk), ?_⟩
      set F : ℝ → ℂ := fun t => (signWave n t : ℂ) * wave k t with hF
      have hper : Function.Periodic F (2 * Real.pi) := fun t => by
        simp only [hF]
        rw [signWave_periodic_two_pi, wave_periodic]
      have h1 : ∫ t in (0 : ℝ)..2 * Real.pi, F (t + halfStep n) =
          ∫ t in (0 : ℝ)..2 * Real.pi, F t := by
        have h2 := hper.intervalIntegral_add_eq (halfStep n) 0
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi), h2,
          zero_add]
      have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, F (t + halfStep n) =
          -wave k (halfStep n) * ∫ t in (0 : ℝ)..2 * Real.pi, F t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hF]
        rw [signWave_add_halfStep, wave_add]
        push_cast
        ring
      have h3 : (wave k (halfStep n) + 1) * ∫ t in (0 : ℝ)..2 * Real.pi, F t = 0 := by
        linear_combination h2 - h1
      exact (mul_eq_zero.1 h3).resolve_left fun h =>
        wave_halfStep_ne hk (eq_neg_of_add_eq_zero_left h)
    · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
      refine ⟨hA.add hB, ?_⟩
      have h1 := intervalIntegral.integral_add
        (intervalIntegrable_signWave_mul n hA 0 (2 * Real.pi))
        (intervalIntegrable_signWave_mul n hB 0 (2 * Real.pi))
      rw [hA', hB', add_zero] at h1
      simpa only [Pi.add_apply, mul_add] using h1
    · rintro c A ⟨hA, hA'⟩
      refine ⟨hA.const_smul c, ?_⟩
      have h1 : (fun t => (signWave n t : ℂ) * (c • A) t) =
          fun t => c * ((signWave n t : ℂ) * A t) := by
        funext t
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, intervalIntegral.integral_const_mul, hA', mul_zero]
  exact key.2

theorem integral_mul_signWave {T : ℝ → ℝ} (hT : T ∈ realTrigPoly n) :
    ∫ t in (0 : ℝ)..2 * Real.pi, T t * signWave n t = 0 := by
  have h1 := integral_signWave_mul n (mem_realTrigPoly.1 hT)
  have h2 : (fun t => (signWave n t : ℂ) * (T t : ℂ)) =
      fun t => ((T t * signWave n t : ℝ) : ℂ) := by
    funext t
    push_cast
    ring
  rw [h2, intervalIntegral.integral_ofReal] at h1
  exact_mod_cast h1

/-- The integral of `t s(t)` over a period is `-π² / (n + 1)`. -/
theorem integral_id_mul_signWave :
    ∫ t in (0 : ℝ)..2 * Real.pi, t * signWave n t = -(Real.pi * halfStep n) := by
  set G : ℝ → ℝ := fun t => t * signWave n t with hG
  have hGi (a b : ℝ) : IntervalIntegrable G volume a b :=
    (intervalIntegrable_signWave n a b).continuousOn_mul continuousOn_id
  have hs0 : ∫ t in (0 : ℝ)..2 * Real.pi, signWave n t = 0 := by
    have := integral_mul_signWave n (const_mem_realTrigPoly n 1)
    simpa using this
  have h1 : ∫ t in (0 : ℝ)..2 * Real.pi, G (t + halfStep n) =
      -∫ t in (0 : ℝ)..2 * Real.pi, G t := by
    have e : (fun t => G (t + halfStep n)) = fun t => -G t - halfStep n * signWave n t := by
      funext t
      simp only [hG]
      rw [signWave_add_halfStep]
      ring
    rw [e, intervalIntegral.integral_sub (f := fun t => -G t)
      (g := fun t => halfStep n * signWave n t) (hGi _ _).neg
      ((intervalIntegrable_signWave n _ _).const_mul _), intervalIntegral.integral_const_mul, hs0,
      mul_zero, sub_zero, intervalIntegral.integral_neg]
  have h2 : ∫ t in (0 : ℝ)..halfStep n, G (t + 2 * Real.pi) =
      (∫ t in (0 : ℝ)..halfStep n, G t) + 2 * Real.pi * halfStep n := by
    have e : (fun t => G (t + 2 * Real.pi)) = fun t => G t + 2 * Real.pi * signWave n t := by
      funext t
      simp only [hG]
      rw [signWave_periodic_two_pi]
      ring
    rw [e, intervalIntegral.integral_add (hGi _ _)
      ((intervalIntegrable_signWave n _ _).const_mul _), intervalIntegral.integral_const_mul,
      integral_signWave_halfStep]
  rw [intervalIntegral.integral_comp_add_right, zero_add] at h1 h2
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hGi 0 (halfStep n))
    (hGi (halfStep n) (2 * Real.pi + halfStep n))
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hGi 0 (2 * Real.pi))
    (hGi (2 * Real.pi) (2 * Real.pi + halfStep n))
  rw [add_comm (halfStep n) (2 * Real.pi)] at h2
  linarith

end SignWave

/-! ## A function with alternate signs -/

/-- Let `g` be injective on the intervals `[d j, d (j + 1)]`, with a zero `(j + 1) a` inside each of
them. Then the signs of `g` between the zeros alternate. -/
theorem exists_alternation {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (m : ℕ) (d : ℕ → ℝ)
    (hd : ∀ j ≤ m, d j < ((j : ℝ) + 1) * a ∧ ((j : ℝ) + 1) * a < d (j + 1))
    (h0 : ∀ j ≤ m, g (((j : ℝ) + 1) * a) = 0)
    (hinj : ∀ j ≤ m, InjOn g (Icc (d j) (d (j + 1)))) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ j ≤ m,
      (∀ x ∈ Ico (d j) (((j : ℝ) + 1) * a), 0 < ε * (-1) ^ j * g x) ∧
        ∀ x ∈ Ioc (((j : ℝ) + 1) * a) (d (j + 1)), ε * (-1) ^ j * g x < 0 := by
  have block (j : ℕ) (hj : j ≤ m) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (∀ x ∈ Ico (d j) (((j : ℝ) + 1) * a), 0 < e * g x) ∧
        ∀ x ∈ Ioc (((j : ℝ) + 1) * a) (d (j + 1)), e * g x < 0 := by
    obtain ⟨h1, h2⟩ := hd j hj
    have hz : ((j : ℝ) + 1) * a ∈ Icc (d j) (d (j + 1)) := ⟨h1.le, h2.le⟩
    have hgz := h0 j hj
    rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' (h1.trans h2).le (hinj j hj) with h | h
    · refine ⟨-1, Or.inr rfl, fun x hx => ?_, fun x hx => ?_⟩
      · have := h ⟨hx.1, hx.2.le.trans h2.le⟩ hz hx.2
        linarith
      · have := h hz ⟨h1.le.trans hx.1.le, hx.2⟩ hx.1
        linarith
    · refine ⟨1, Or.inl rfl, fun x hx => ?_, fun x hx => ?_⟩
      · have := h ⟨hx.1, hx.2.le.trans h2.le⟩ hz hx.2
        linarith
      · have := h hz ⟨h1.le.trans hx.1.le, hx.2⟩ hx.1
        linarith
  obtain ⟨ε, hε, hε1, hε2⟩ := block 0 (Nat.zero_le m)
  refine ⟨ε, hε, fun j => ?_⟩
  induction j with
  | zero => exact fun _ => ⟨by simpa using hε1, by simpa using hε2⟩
  | succ j ih =>
    intro hj
    obtain ⟨-, h2⟩ := ih (by lia)
    obtain ⟨e, he, he1, he2⟩ := block (j + 1) hj
    have h3 := h2 (d (j + 1)) ⟨(hd j (by lia)).2, le_rfl⟩
    have h4 := he1 (d (j + 1)) ⟨le_rfl, (hd (j + 1) hj).1⟩
    have h5 : e = ε * (-1) ^ (j + 1) := by
      have h6 : ε * (-1) ^ j = 1 ∨ ε * (-1) ^ j = -1 := by
        rcases hε with h | h <;> rcases neg_one_pow_eq_or ℝ j with h' | h' <;> rw [h, h'] <;>
          norm_num
      rw [pow_succ, ← mul_assoc]
      rcases he with h | h <;> rcases h6 with h' | h' <;> rw [h] at h4 <;> rw [h'] at h3 <;>
        rw [h, h'] <;> first | (norm_num; done) | (exfalso; linarith)
    rw [← h5]
    exact ⟨he1, he2⟩

theorem exists_mem_block (d : ℕ → ℝ) {x : ℝ} (m : ℕ) (hx : x ∈ Icc (d 0) (d (m + 1))) :
    ∃ j ≤ m, x ∈ Icc (d j) (d (j + 1)) := by
  induction m with
  | zero => exact ⟨0, le_rfl, hx⟩
  | succ m ih =>
    rcases le_total x (d (m + 1)) with h | h
    · obtain ⟨j, hj, h1⟩ := ih ⟨hx.1, h⟩
      exact ⟨j, by lia, h1⟩
    · exact ⟨m + 1, le_rfl, h, hx.2⟩

/-! ## The kernel -/

/-- The kernel minus its interpolation polynomial has the signs of `± sin (n + 1) t`. -/
theorem exists_kernel_signs (n : ℕ) : ∃ τ ∈ realTrigPoly n, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ t ∈ Ioo 0 (2 * Real.pi),
      |(Real.pi - t) / 2 - τ t| = ε * (((Real.pi - t) / 2 - τ t) * signWave n t) := by
  classical
  set a := halfStep n with ha
  have ha0 : 0 < a := halfStep_pos n
  have h2pi : 2 * Real.pi = (2 * n + 2) * a := two_pi_eq_mul_halfStep n
  -- the nodes
  let s : Finset ℝ := (Finset.range (2 * n + 1)).image fun j : ℕ => ((j : ℝ) + 1) * a
  have hnode (j : ℕ) (hj : j ≤ 2 * n) : ((j : ℝ) + 1) * a ∈ s :=
    Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by lia), rfl⟩
  have hs : (s : Set ℝ) ⊆ Ico 0 (2 * Real.pi) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    refine ⟨by positivity, ?_⟩
    rw [h2pi]
    refine mul_lt_mul_of_pos_right ?_ ha0
    have h1 : ((j + 1 : ℕ) : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Finset.mem_range.1 hj; lia : j + 1 < 2 * n + 2)
    push_cast at h1
    exact h1
  have hcard : s.card ≤ 2 * n + 1 := Finset.card_image_le.trans (Finset.card_range _).le
  obtain ⟨τ, hτ, hτs⟩ := exists_interpolation hs hcard fun t => (Real.pi - t) / 2
  refine ⟨τ, hτ, ?_⟩
  set g : ℝ → ℝ := fun t => (Real.pi - t) / 2 - τ t with hg
  have hτd := differentiable_of_mem_realTrigPoly hτ
  have hgd (t : ℝ) : HasDerivAt g (-1 / 2 - deriv τ t) t :=
    (((hasDerivAt_id t).const_sub Real.pi).div_const 2).sub (hτd t).hasDerivAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  have hg0 (j : ℕ) (hj : j ≤ 2 * n) : g (((j : ℝ) + 1) * a) = 0 := by
    simp only [hg]
    rw [hτs _ (hnode j hj), sub_self]
  -- the derivative is a trigonometric polynomial that is not 0
  have hg' : (fun t => deriv g t) ∈ realTrigPoly n := by
    have e : (fun t => deriv g t) = (fun _ => (-1 / 2 : ℝ)) - deriv τ := by
      funext t
      rw [(hgd t).deriv, Pi.sub_apply]
    rw [e]
    exact sub_mem (const_mem_realTrigPoly n _) (deriv_mem_realTrigPoly hτ)
  have hne : ¬ ∀ t, deriv g t = 0 := by
    intro h
    have h1 := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) h (2 * Real.pi) 0
    have h2 := periodic_of_mem_realTrigPoly hτ 0
    rw [zero_add] at h2
    simp only [hg] at h1
    rw [h2] at h1
    linarith [Real.pi_pos]
  -- one zero of the derivative between two nodes
  have hrolle (j : ℕ) : ∃ c : ℝ, (j = 0 → c = 0) ∧ (j = 2 * n + 1 → c = 2 * Real.pi) ∧
      (1 ≤ j → j ≤ 2 * n → c ∈ Ioo (j * a) (((j : ℝ) + 1) * a) ∧ deriv g c = 0) := by
    by_cases h0 : j = 0
    · exact ⟨0, fun _ => rfl, by lia, by lia⟩
    by_cases h1 : j = 2 * n + 1
    · exact ⟨2 * Real.pi, by lia, fun _ => rfl, by lia⟩
    by_cases h2 : j ≤ 2 * n
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h3 : g (((i + 1 : ℕ) : ℝ) * a) = g ((((i + 1 : ℕ) : ℝ) + 1) * a) := by
        rw [hg0 _ h2, Nat.cast_add_one, hg0 i (by lia)]
      obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (by linarith) hgc.continuousOn h3
      exact ⟨c, by lia, by lia, fun _ _ => ⟨hc, hc'⟩⟩
    · exact ⟨0, by lia, by lia, by lia⟩
  choose d hd0 hd1 hd2 using hrolle
  have hdlow (j : ℕ) (hj : j ≤ 2 * n + 1) : j * a ≤ d j := by
    by_cases h0 : j = 0
    · rw [hd0 j h0, h0]
      simp
    by_cases h1 : j = 2 * n + 1
    · rw [hd1 j h1, h2pi, h1]
      push_cast
      nlinarith
    · exact (hd2 j (by lia) (by lia)).1.1.le
  have hdlow' (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ 2 * n + 1) : j * a < d j := by
    by_cases h1 : j = 2 * n + 1
    · rw [hd1 j h1, h2pi, h1]
      push_cast
      nlinarith
    · exact (hd2 j (by lia) (by lia)).1.1
  have hdup (j : ℕ) (hj : j ≤ 2 * n) : d j < ((j : ℝ) + 1) * a := by
    by_cases h0 : j = 0
    · rw [hd0 j h0]
      positivity
    · exact (hd2 j (by lia) hj).1.2
  have hdd (j : ℕ) (hj : j ≤ 2 * n) :
      d j < ((j : ℝ) + 1) * a ∧ ((j : ℝ) + 1) * a < d (j + 1) := by
    refine ⟨hdup j hj, ?_⟩
    have := hdlow' (j + 1) (by lia) (by lia)
    rwa [Nat.cast_add_one] at this
  have hmono {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * n + 1) : d i < d j := by
    have h1 : ((i : ℝ) + 1) * a ≤ j * a := by
      refine mul_le_mul_of_nonneg_right ?_ ha0.le
      exact_mod_cast hij
    exact ((hdup i (by lia)).trans_le h1).trans_le (hdlow j hj)
  have hd2pi (j : ℕ) (hj : j ≤ 2 * n) : d j < 2 * Real.pi := by
    rw [← hd1 _ rfl]
    exact hmono (by lia) le_rfl
  have hdnn (j : ℕ) (hj : j ≤ 2 * n + 1) : 0 ≤ d j := le_trans (by positivity) (hdlow j hj)
  -- the derivative has no other zeros
  let Z : Finset ℝ := (Finset.Icc 1 (2 * n)).image d
  have hZcard : Z.card = 2 * n := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hmono h (by lia)).ne
    · exact h
    · exact absurd hij (hmono h (by lia)).ne'
  have hcomplete (w : ℝ) (hw : w ∈ Ico 0 (2 * Real.pi)) (hw0 : deriv g w = 0) : w ∈ Z := by
    by_contra hwZ
    refine hne fun t => ?_
    have h1 := eq_zero_of_card_zeros (mem_realTrigPoly.1 hg') (s := insert w Z) ?_ ?_ ?_ t
    · exact_mod_cast h1
    · intro x hx
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
      · exact hw
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        have hj' := Finset.mem_Icc.1 hj
        exact ⟨hdnn j (by lia), hd2pi j hj'.2⟩
    · rw [Finset.card_insert_of_notMem hwZ, hZcard]
      lia
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact_mod_cast hw0
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        have hj' := Finset.mem_Icc.1 hj
        exact_mod_cast (hd2 j hj'.1 hj'.2).2
  have hinj (j : ℕ) (hj : j ≤ 2 * n) : InjOn g (Icc (d j) (d (j + 1))) := by
    have key (u : ℝ) (hu : u ∈ Icc (d j) (d (j + 1))) (v : ℝ) (hv : v ∈ Icc (d j) (d (j + 1)))
        (huv : u < v) : g u ≠ g v := by
      intro h
      obtain ⟨w, hw, hw0⟩ := exists_deriv_eq_zero huv hgc.continuousOn h
      have h1 : d j < w := hu.1.trans_lt hw.1
      have h2 : w < d (j + 1) := hw.2.trans_le hv.2
      have h3 : d (j + 1) ≤ 2 * Real.pi := by
        rcases (show j + 1 ≤ 2 * n ∨ j + 1 = 2 * n + 1 by lia) with h | h
        · exact (hd2pi _ h).le
        · exact (hd1 _ h).le
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1
        (hcomplete w ⟨(hdnn j (by lia)).trans h1.le, h2.trans_le h3⟩ hw0)
      have hi' := Finset.mem_Icc.1 hi
      rcases (show i < j ∨ i = j ∨ i = j + 1 ∨ j + 1 < i by lia) with h4 | h4 | h4 | h4
      · exact absurd h1 (hmono h4 (by lia)).not_gt
      · exact absurd h1 (by rw [h4]; exact lt_irrefl _)
      · exact absurd h2 (by rw [h4]; exact lt_irrefl _)
      · exact absurd h2 (hmono h4 (by lia)).not_gt
    intro u hu v hv huv
    rcases lt_trichotomy u v with h | h | h
    · exact absurd huv (key u hu v hv h)
    · exact h
    · exact absurd huv.symm (key v hv u hu h)
  obtain ⟨ε, hε, hsign⟩ := exists_alternation hgc (2 * n) d hdd hg0 hinj
  refine ⟨ε, hε, fun t ht => ?_⟩
  change |g t| = ε * (g t * signWave n t)
  have habs (b : ℝ) (hb : b = 1 ∨ b = -1) (h : 0 < b * g t) : |g t| = b * g t := by
    rcases hb with rfl | rfl
    · rw [one_mul] at h ⊢
      exact abs_of_pos h
    · rw [neg_one_mul, neg_pos] at h
      rw [neg_one_mul]
      exact abs_of_neg h
  have hunit (j : ℕ) : ε * (-1) ^ j = 1 ∨ ε * (-1) ^ j = -1 := by
    rcases hε with h | h <;> rcases neg_one_pow_eq_or ℝ j with h' | h' <;> rw [h, h'] <;>
      norm_num
  obtain ⟨j, hj, htj⟩ := exists_mem_block d (2 * n) (x := t)
    ⟨by rw [hd0 0 rfl]; exact ht.1.le, by rw [hd1 _ rfl]; exact ht.2.le⟩
  rcases lt_trichotomy t (((j : ℝ) + 1) * a) with h | h | h
  · have h1 : j * a < t := by
      by_cases h0 : j = 0
      · rw [h0]
        simpa using ht.1
      · exact (hdlow' j (by lia) (by lia)).trans_le htj.1
    rw [signWave_eq (j := j) ⟨h1, h⟩, habs _ (hunit j) ((hsign j hj).1 t ⟨htj.1, h⟩)]
    ring
  · rw [h, hg0 j hj]
    simp
  · have h1 : t < (((j + 1 : ℕ) : ℝ) + 1) * a := by
      rcases (show j + 1 ≤ 2 * n ∨ j = 2 * n by lia) with h2 | h2
      · exact htj.2.trans_lt (hdup _ h2)
      · refine ht.2.trans_eq ?_
        rw [h2pi, h2]
        push_cast
        ring
    have h2 := (hsign j hj).2 t ⟨h, htj.2⟩
    rw [signWave_eq (j := j + 1) ⟨by rwa [Nat.cast_add_one], h1⟩, habs _ (hunit (j + 1))
      (by rw [pow_succ]; linarith)]
    ring

/-- The lemma of the kernel for the function `(π - t) / 2` on the interval `[0, 2π]`. -/
theorem exists_kernel_approximation (n : ℕ) : ∃ τ ∈ realTrigPoly n,
    ∫ t in (0 : ℝ)..2 * Real.pi, |(Real.pi - t) / 2 - τ t| =
      Real.pi ^ 2 / (2 * ((n : ℝ) + 1)) := by
  obtain ⟨τ, hτ, ε, hε, h⟩ := exists_kernel_signs n
  refine ⟨τ, hτ, ?_⟩
  have h2pi := Real.two_pi_pos
  set J := ∫ t in (0 : ℝ)..2 * Real.pi, |(Real.pi - t) / 2 - τ t| with hJ
  have hc := continuous_of_mem_realTrigPoly hτ
  have hi {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun t => f t * signWave n t) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_signWave n _ _).continuousOn_mul hf.continuousOn
  have h1 : J = ε * (Real.pi ^ 2 / (2 * ((n : ℝ) + 1))) := by
    have e1 : J = ∫ t in (0 : ℝ)..2 * Real.pi, ε * (((Real.pi - t) / 2 - τ t) * signWave n t) :=
      intervalIntegral.integral_congr_Ioo_of_le h2pi.le h
    have e2 : (fun t => ((Real.pi - t) / 2 - τ t) * signWave n t) = fun t =>
        (Real.pi / 2 * signWave n t - 1 / 2 * (t * signWave n t)) - τ t * signWave n t := by
      funext t
      ring
    have e3 : ∫ t in (0 : ℝ)..2 * Real.pi, signWave n t = 0 := by
      have := integral_mul_signWave n (const_mem_realTrigPoly n 1)
      simpa using this
    have i1 : IntervalIntegrable (fun t => Real.pi / 2 * signWave n t) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_signWave n _ _).const_mul _
    have i2 : IntervalIntegrable (fun t => 1 / 2 * (t * signWave n t)) volume 0 (2 * Real.pi) :=
      (hi continuous_id).const_mul _
    rw [e1, intervalIntegral.integral_const_mul, e2, intervalIntegral.integral_sub
      (f := fun t => Real.pi / 2 * signWave n t - 1 / 2 * (t * signWave n t))
      (g := fun t => τ t * signWave n t) (i1.sub i2) (hi hc),
      integral_mul_signWave n hτ, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e3]
    have e4 := integral_id_mul_signWave n
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [e4, halfStep]
    first | (field_simp; done) | (field_simp; ring)
  have h2 : 0 ≤ J := intervalIntegral.integral_nonneg h2pi.le fun t _ => abs_nonneg _
  have h3 : 0 < Real.pi ^ 2 / (2 * ((n : ℝ) + 1)) := by
    have := Real.pi_pos
    positivity
  rcases hε with rfl | rfl
  · rw [h1, one_mul]
  · linarith

/-- The kernel `B` with the period `2π`, with `B(t) = (π - t) / 2` for `0 < t < 2π` and
`B(0) = 0`. -/
noncomputable def favardKernel (t : ℝ) : ℝ :=
  if Int.fract (t / (2 * Real.pi)) = 0 then 0
  else (Real.pi - 2 * Real.pi * Int.fract (t / (2 * Real.pi))) / 2

theorem favardKernel_periodic : Function.Periodic favardKernel (2 * Real.pi) := fun t => by
  have h1 : Int.fract ((t + 2 * Real.pi) / (2 * Real.pi)) = Int.fract (t / (2 * Real.pi)) := by
    rw [add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]
  simp only [favardKernel, h1]

theorem favardKernel_zero : favardKernel 0 = 0 := by simp [favardKernel]

theorem favardKernel_eq {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    favardKernel t = (Real.pi - t) / 2 := by
  have h0 := Real.two_pi_pos
  have h1 : Int.fract (t / (2 * Real.pi)) = t / (2 * Real.pi) :=
    Int.fract_eq_self.2 ⟨(div_pos ht.1 h0).le, (div_lt_one h0).2 ht.2⟩
  have h2 : t / (2 * Real.pi) ≠ 0 := (div_pos ht.1 h0).ne'
  rw [favardKernel, h1, ite_eq_right h2, mul_div_cancel₀ _ h0.ne']

/-- **The kernel in the mean.** Let `B` have the period `2π`, with `B(t) = (π - t) / 2` for
`0 < t < 2π` and `B(0) = 0`. Let `n ≥ 0` and `N = n + 1`. There is a trigonometric polynomial `τ` of
degree at most `n` with `∫_0^{2π} |B(t) - τ(t)| dt = π² / (2N)`. -/
@[book "lem:jkbn-kernel"]
theorem favardKernel_mean (n : ℕ) : ∃ τ ∈ realTrigPoly n,
    ∫ t in (0 : ℝ)..2 * Real.pi, |favardKernel t - τ t| =
      Real.pi ^ 2 / (2 * ((n : ℝ) + 1)) := by
  obtain ⟨τ, hτ, h⟩ := exists_kernel_approximation n
  refine ⟨τ, hτ, ?_⟩
  rw [← h]
  refine intervalIntegral.integral_congr_Ioo_of_le Real.two_pi_pos.le fun t ht => ?_
  rw [favardKernel_eq ht]

end Math3.N23
