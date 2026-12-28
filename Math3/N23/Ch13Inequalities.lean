/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Math3.Core

/-!
# N23 Chapter 13: The inequalities of Bernstein and Markov

Trigonometric polynomials, the interpolation formula of M. Riesz, Bernstein's inequality for
trigonometric polynomials and on an interval, the lemma of Schur, and Markov's inequality.
-/

namespace Math3.N23

open Set Filter Topology Polynomial

/-! ## Trigonometric polynomials -/

/-- The wave `t ↦ e ^ (ikt)`. -/
noncomputable def wave (k : ℤ) : ℝ → ℂ := fun t => Complex.exp (k * t * Complex.I)

/-- The complex trigonometric polynomials of degree at most `n`: the combinations of the waves
`e ^ (ikt)` with `|k| ≤ n`. A real trigonometric polynomial of degree at most `n` is a real-valued
function in this space. -/
noncomputable def trigPoly (n : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (wave '' {k | |k| ≤ n})

theorem wave_mem {n : ℕ} {k : ℤ} (hk : |k| ≤ n) : wave k ∈ trigPoly n :=
  Submodule.subset_span ⟨k, hk, rfl⟩

theorem trigPoly_mono {n m : ℕ} (h : n ≤ m) : trigPoly n ≤ trigPoly m :=
  Submodule.span_mono (image_mono fun k (hk : |k| ≤ (n : ℤ)) =>
    show |k| ≤ (m : ℤ) from hk.trans (by exact_mod_cast h))

/-- Induction for statements that are linear in the trigonometric polynomial. -/
theorem trigPoly_induction {n : ℕ} {P : (ℝ → ℂ) → Prop} (hw : ∀ k : ℤ, |k| ≤ n → P (wave k))
    (h0 : P 0) (ha : ∀ S T, P S → P T → P (S + T)) (hs : ∀ (c : ℂ) T, P T → P (c • T))
    {T : ℝ → ℂ} (hT : T ∈ trigPoly n) : P T := by
  refine Submodule.span_induction (p := fun T _ => P T) ?_ h0 (fun S T _ _ => ha S T)
    (fun c T _ => hs c T) hT
  rintro _ ⟨k, hk, rfl⟩
  exact hw k hk

theorem wave_add_int (j k : ℤ) : wave (j + k) = wave j * wave k := by
  funext t
  simp only [wave, Pi.mul_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_zero : wave 0 = 1 := by
  funext t
  simp [wave]

theorem norm_wave (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  have : (k : ℂ) * t * Complex.I = ((k * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [wave, this, Complex.norm_exp_ofReal_mul_I]

theorem wave_add (k : ℤ) (s t : ℝ) : wave k (s + t) = wave k s * wave k t := by
  simp only [wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasDerivAt_wave (k : ℤ) (t : ℝ) :
    HasDerivAt (wave k) (k * Complex.I * wave k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * t * Complex.I) (k * 1 * Complex.I) t :=
    (((hasDerivAt_id t).ofReal_comp).const_mul (k : ℂ)).mul_const _
  refine h1.cexp.congr_deriv ?_
  rw [wave]
  ring

theorem const_mem_trigPoly (n : ℕ) (c : ℂ) : (fun _ => c) ∈ trigPoly n := by
  have h1 := (trigPoly n).smul_mem c (wave_mem (n := n) (k := 0) (by simp))
  rw [wave_zero] at h1
  convert h1 using 1
  funext t
  simp

theorem mul_mem_trigPoly {n m : ℕ} {S T : ℝ → ℂ} (hS : S ∈ trigPoly n) (hT : T ∈ trigPoly m) :
    S * T ∈ trigPoly (n + m) := by
  refine trigPoly_induction (P := fun S => S * T ∈ trigPoly (n + m)) (fun j hj => ?_)
    (by simp) (fun A B hA hB => by rw [add_mul]; exact add_mem hA hB)
    (fun c A hA => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hA) hS
  refine trigPoly_induction (P := fun T => wave j * T ∈ trigPoly (n + m)) (fun k hk => ?_)
    (by simp) (fun A B hA hB => by rw [mul_add]; exact add_mem hA hB)
    (fun c A hA => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hA) hT
  rw [← wave_add_int]
  refine wave_mem ((abs_add_le _ _).trans ?_)
  push_cast
  exact add_le_add hj hk

theorem deriv_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    Differentiable ℝ T ∧ deriv T ∈ trigPoly n := by
  refine trigPoly_induction (P := fun T => Differentiable ℝ T ∧ deriv T ∈ trigPoly n)
    (fun k hk => ⟨fun t => (hasDerivAt_wave k t).differentiableAt, ?_⟩)
    ⟨differentiable_const _, ?_⟩ (fun A B hA hB => ⟨hA.1.add hB.1, ?_⟩)
    (fun c A hA => ⟨hA.1.const_smul c, ?_⟩) hT
  · have : deriv (wave k) = (k * Complex.I) • wave k :=
      funext fun t => (hasDerivAt_wave k t).deriv
    rw [this]
    exact Submodule.smul_mem _ _ (wave_mem hk)
  · rw [show deriv (0 : ℝ → ℂ) = 0 from funext fun t => deriv_const t (0 : ℂ)]
    exact zero_mem _
  · rw [show deriv (A + B) = deriv A + deriv B from funext fun t => deriv_add (hA.1 t) (hB.1 t)]
    exact add_mem hA.2 hB.2
  · rw [show deriv (c • A) = c • deriv A from funext fun t => deriv_const_smul c (hA.1 t)]
    exact Submodule.smul_mem _ _ hA.2

theorem continuous_of_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) : Continuous T :=
  (deriv_mem_trigPoly hT).1.continuous

theorem comp_add_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) (t : ℝ) :
    (fun s => T (t + s)) ∈ trigPoly n := by
  refine trigPoly_induction (P := fun T => (fun s => T (t + s)) ∈ trigPoly n)
    (fun k hk => ?_) (zero_mem _) (fun A B hA hB => add_mem hA hB)
    (fun c A hA => Submodule.smul_mem _ c hA) hT
  have : (fun s => wave k (t + s)) = wave k t • wave k := funext fun s => wave_add k t s
  rw [this]
  exact Submodule.smul_mem _ _ (wave_mem hk)

theorem comp_neg_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    (fun s => T (-s)) ∈ trigPoly n := by
  refine trigPoly_induction (P := fun T => (fun s => T (-s)) ∈ trigPoly n)
    (fun k hk => ?_) (zero_mem _) (fun A B hA hB => add_mem hA hB)
    (fun c A hA => Submodule.smul_mem _ c hA) hT
  have : (fun s => wave k (-s)) = wave (-k) := by
    funext s
    simp [wave]
  rw [this]
  exact wave_mem (by rwa [abs_neg])

theorem conj_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    (fun s => starRingEnd ℂ (T s)) ∈ trigPoly n := by
  refine trigPoly_induction (P := fun T => (fun s => starRingEnd ℂ (T s)) ∈ trigPoly n)
    (fun k hk => ?_) (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _)
    (fun A B hA hB => ?_)
    (fun c A hA => ?_) hT
  · have : (fun s => starRingEnd ℂ (wave k s)) = wave (-k) := by
      funext s
      rw [wave, wave, ← Complex.exp_conj]
      simp
    rw [this]
    exact wave_mem (by rwa [abs_neg])
  · have : (fun s => starRingEnd ℂ ((A + B) s)) =
        (fun s => starRingEnd ℂ (A s)) + fun s => starRingEnd ℂ (B s) := by
      funext s
      simp
    rw [this]
    exact add_mem hA hB
  · have : (fun s => starRingEnd ℂ ((c • A) s)) =
        starRingEnd ℂ c • fun s => starRingEnd ℂ (A s) := by
      funext s
      simp
    rw [this]
    exact Submodule.smul_mem _ _ hA

theorem exists_norm_le_of_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    ∃ M, ∀ t, ‖T t‖ ≤ M := by
  refine trigPoly_induction (P := fun T => ∃ M, ∀ t, ‖T t‖ ≤ M)
    (fun k _ => ⟨1, fun t => (norm_wave k t).le⟩) ⟨0, by simp⟩ ?_ ?_ hT
  · rintro A B ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun t => (norm_add_le _ _).trans (add_le_add (hM t) (hN t))⟩
  · rintro c A ⟨M, hM⟩
    refine ⟨‖c‖ * M, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg c)

theorem wave_periodic (k : ℤ) : Function.Periodic (wave k) (2 * Real.pi) := by
  intro t
  rw [wave_add]
  have : wave k (2 * Real.pi) = 1 := by
    rw [wave, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [this, mul_one]

theorem periodic_of_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    Function.Periodic T (2 * Real.pi) := by
  refine trigPoly_induction (P := fun T => Function.Periodic T (2 * Real.pi))
    (fun k _ => wave_periodic k) (fun _ => rfl) (fun A B hA hB => hA.add hB)
    (fun c A hA t => congrArg (c • ·) (hA t)) hT

theorem cos_eq_wave (k : ℕ) :
    (fun t : ℝ => Complex.cos (k * t)) = (1 / 2 : ℂ) • (wave k + wave (-k)) := by
  funext t
  simp only [wave, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.cos]
  push_cast
  ring_nf

theorem sin_eq_wave (k : ℕ) :
    (fun t : ℝ => Complex.sin (k * t)) = (-Complex.I / 2) • (wave k - wave (-k)) := by
  funext t
  simp only [wave, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.sin]
  push_cast
  ring_nf

theorem cos_mem_trigPoly {n k : ℕ} (hk : k ≤ n) :
    (fun t : ℝ => Complex.cos (k * t)) ∈ trigPoly n := by
  have h1 : |(k : ℤ)| ≤ n := by rw [Nat.abs_cast]; exact_mod_cast hk
  rw [cos_eq_wave]
  exact Submodule.smul_mem _ _ (add_mem (wave_mem h1) (wave_mem (by rwa [abs_neg])))

theorem sin_mem_trigPoly {n k : ℕ} (hk : k ≤ n) :
    (fun t : ℝ => Complex.sin (k * t)) ∈ trigPoly n := by
  have h1 : |(k : ℤ)| ≤ n := by rw [Nat.abs_cast]; exact_mod_cast hk
  rw [sin_eq_wave]
  exact Submodule.smul_mem _ _ (sub_mem (wave_mem h1) (wave_mem (by rwa [abs_neg])))

/-- The substitution `x = cos θ` in a polynomial gives a trigonometric polynomial. -/
theorem eval_cos_mem_trigPoly {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (fun θ : ℝ => p.eval (Complex.cos θ)) ∈ trigPoly n := by
  have hcos (k : ℕ) : (fun θ : ℝ => Complex.cos θ ^ k) ∈ trigPoly k := by
    induction k with
    | zero => simpa using const_mem_trigPoly 0 1
    | succ k ih =>
      have h1 : (fun θ : ℝ => Complex.cos θ) ∈ trigPoly 1 := by
        simpa using cos_mem_trigPoly (le_refl 1)
      have := mul_mem_trigPoly ih h1
      convert this using 1
      funext θ
      simp [pow_succ]
  have : (fun θ : ℝ => p.eval (Complex.cos θ)) =
      ∑ k ∈ Finset.range (n + 1), p.coeff k • fun θ : ℝ => Complex.cos θ ^ k := by
    funext θ
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (trigPoly_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (hcos k))

/-! ## The formula of M. Riesz -/

/-- The points `t_k = (2k - 1)π / (2n)`. -/
noncomputable def rieszNode (n k : ℕ) : ℝ := (2 * k - 1) * Real.pi / (2 * n)

/-- The weights `w_k = 1 / (4n sin² (t_k / 2))`. -/
noncomputable def rieszWeight (n k : ℕ) : ℝ := 1 / (4 * n * Real.sin (rieszNode n k / 2) ^ 2)

section Riesz

variable {n : ℕ}

theorem wave_rieszNode (n k : ℕ) (m : ℤ) :
    wave m (rieszNode n k) = wave 1 (rieszNode n k) ^ m := by
  rw [wave, wave, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem wave_one_rieszNode_pow (hn : 1 ≤ n) (i : ℕ) :
    wave 1 (rieszNode n (i + 1)) ^ n = (-1) ^ i * Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have h1 : (n : ℂ) * (((1 : ℤ) : ℂ) * (rieszNode n (i + 1) : ℂ) * Complex.I) =
      i * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I := by
    simp only [rieszNode]
    push_cast
    field_simp
    ring
  rw [wave, ← Complex.exp_nat_mul, h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

theorem wave_one_rieszNode_pow_two_mul (hn : 1 ≤ n) (i : ℕ) :
    wave 1 (rieszNode n (i + 1)) ^ (2 * n) = -1 := by
  rw [mul_comm, pow_mul, wave_one_rieszNode_pow hn, mul_pow, Complex.I_sq, ← pow_mul, mul_comm i,
    pow_mul]
  simp

theorem wave_one_rieszNode_ne_one (hn : 1 ≤ n) (i : ℕ) : wave 1 (rieszNode n (i + 1)) ≠ 1 := by
  intro h
  have := wave_one_rieszNode_pow_two_mul hn i
  rw [h, one_pow] at this
  norm_num at this

theorem wave_one_ne_zero (t : ℝ) : wave 1 t ≠ 0 := Complex.exp_ne_zero _

/-- The sums of the powers of the points are 0. -/
theorem sum_wave_rieszNode_pow (hn : 1 ≤ n) {j : ℕ} (h0 : 0 < j) (h1 : j < 2 * n) :
    ∑ i ∈ Finset.range (2 * n), wave 1 (rieszNode n (i + 1)) ^ j = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  set q : ℂ := Complex.exp (j * Real.pi / n * Complex.I) with hq
  have hterm (i : ℕ) : wave 1 (rieszNode n (i + 1)) ^ j = wave 1 (rieszNode n 1) ^ j * q ^ i := by
    rw [hq, wave, wave, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    simp only [rieszNode]
    push_cast
    field_simp
    ring
  have hq1 : q ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h2 : (j : ℂ) = 2 * n * m := by
      have h3 : (j : ℂ) * (Real.pi * Complex.I) = 2 * n * m * (Real.pi * Complex.I) := by
        field_simp at hm
        linear_combination (Real.pi * Complex.I) * hm
      exact mul_right_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h3
    have h4 : (j : ℤ) = 2 * n * m := by exact_mod_cast h2
    have h5 : (0 : ℤ) < 2 * n * m := by rw [← h4]; exact_mod_cast h0
    have h6 : 0 < m := pos_of_mul_pos_right h5 (by positivity)
    have h7 : (2 * n : ℤ) * 1 ≤ 2 * n * m := by gcongr; lia
    have h8 : (j : ℤ) < 2 * n := by exact_mod_cast h1
    lia
  have hq2 : q ^ (2 * n) = 1 := by
    rw [hq, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, geom_sum_eq hq1, hq2, sub_self,
    zero_div, mul_zero]

/-- The points come in pairs of conjugates. -/
theorem sum_div_wave_sub_one (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (2 * n),
      wave 1 (rieszNode n (i + 1)) / (wave 1 (rieszNode n (i + 1)) - 1) = n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  set z : ℕ → ℂ := fun i => wave 1 (rieszNode n (i + 1)) with hz
  have hrefl (i : ℕ) (hi : i ∈ Finset.range (2 * n)) : z (2 * n - 1 - i) = (z i)⁻¹ := by
    have hi' := Finset.mem_range.1 hi
    simp only [hz, wave]
    rw [← Complex.exp_neg, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    simp only [rieszNode]
    rw [show 2 * n - 1 - i = 2 * n - (i + 1) by lia, Nat.cast_add, Nat.cast_sub (by lia)]
    push_cast
    field_simp
    ring
  have h1 := Finset.sum_range_reflect (fun i => z i / (z i - 1)) (2 * n)
  have h2 : 2 * ∑ i ∈ Finset.range (2 * n), z i / (z i - 1) =
      ∑ i ∈ Finset.range (2 * n), (1 : ℂ) := by
    rw [two_mul]
    nth_rw 1 [← h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h3 : z i ≠ 0 := wave_one_ne_zero _
    have h4 : z i - 1 ≠ 0 := sub_ne_zero.2 (wave_one_rieszNode_ne_one hn i)
    have h5 : (z i)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun h => h4 (by rw [inv_eq_one.1 h, sub_self])
    have h6 : 1 - z i ≠ 0 := fun h => h4 (by linear_combination -h)
    rw [hrefl i hi]
    field_simp
    ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  exact mul_left_cancel₀ two_ne_zero h2

theorem sum_pow_div_wave_sub_one (hn : 1 ≤ n) {j : ℕ} (hj : j < 2 * n) :
    ∑ i ∈ Finset.range (2 * n),
      wave 1 (rieszNode n (i + 1)) ^ (j + 1) / (wave 1 (rieszNode n (i + 1)) - 1) = n := by
  induction j with
  | zero => simpa using sum_div_wave_sub_one hn
  | succ j ih =>
    rw [← ih (by lia), ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← sum_wave_rieszNode_pow hn (Nat.succ_pos j) hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 := sub_ne_zero.2 (wave_one_rieszNode_ne_one hn i)
    field_simp
    ring

theorem sum_pow_div_wave_sub_one_sq (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ 2 * n) :
    ∑ i ∈ Finset.range (2 * n), wave 1 (rieszNode n (i + 1)) ^ (j + 1) /
      (wave 1 (rieszNode n (i + 1)) - 1) ^ 2 = (n : ℂ) * ((j : ℂ) - n) := by
  set A : ℕ → ℂ := fun j => ∑ i ∈ Finset.range (2 * n), wave 1 (rieszNode n (i + 1)) ^ (j + 1) /
    (wave 1 (rieszNode n (i + 1)) - 1) ^ 2 with hA
  have h1 (j : ℕ) (hj : j ≤ 2 * n) : A j = A 0 + j * n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : A (j + 1) - A j = n := by
        rw [← sum_pow_div_wave_sub_one hn (by lia : j < 2 * n), hA, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h4 := sub_ne_zero.2 (wave_one_rieszNode_ne_one hn i)
        field_simp
        ring
      push_cast
      linear_combination h2 + ih (by lia)
  have h2 : A (2 * n) = -A 0 := by
    rw [hA, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, wave_one_rieszNode_pow_two_mul hn]
    ring
  have h3 := h1 (2 * n) le_rfl
  rw [h2] at h3
  push_cast at h3
  change A j = _
  rw [h1 j hj]
  linear_combination (-1 / 2 : ℂ) * h3

theorem rieszWeight_eq (hn : 1 ≤ n) (i : ℕ) :
    (rieszWeight n (i + 1) : ℂ) = -(wave 1 (rieszNode n (i + 1)) /
      (n * (wave 1 (rieszNode n (i + 1)) - 1) ^ 2)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  set t := rieszNode n (i + 1) with ht
  have h1 : (wave 1 t - 1) ^ 2 = -4 * wave 1 t * (Real.sin (t / 2) : ℂ) ^ 2 := by
    have h2 : wave 1 t = wave 1 (t / 2) * wave 1 (t / 2) := by rw [← wave_add, add_halves]
    have h3 : wave 1 (t / 2) = Complex.cos (t / 2) + Complex.sin (t / 2) * Complex.I := by
      rw [wave, ← Complex.exp_mul_I]
      push_cast
      ring_nf
    have h4 := Complex.sin_sq_add_cos_sq (t / 2 : ℂ)
    have h5 := Complex.I_sq
    rw [h2, h3]
    push_cast
    set c := Complex.cos (t / 2 : ℂ)
    set s := Complex.sin (t / 2 : ℂ)
    have h6 : (c + s * Complex.I) * (c + s * Complex.I) - 1 =
        2 * s * Complex.I * (c + s * Complex.I) := by
      linear_combination h4 - s ^ 2 * h5
    rw [h6]
    linear_combination 4 * s ^ 2 * (c + s * Complex.I) ^ 2 * h5
  have h2 : (Real.sin (t / 2) : ℂ) ≠ 0 := by
    intro h
    rw [h] at h1
    have h3 := sub_ne_zero.2 (wave_one_rieszNode_ne_one hn i)
    exact h3 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← ht, h1]; ring))
  have h3 := wave_one_ne_zero t
  rw [h1, rieszWeight, ← ht]
  push_cast at h2 ⊢
  field_simp

/-- The formula of M. Riesz for the wave `e ^ (imt)` at `t = 0`. -/
theorem riesz_wave (hn : 1 ≤ n) {m : ℤ} (hm : |m| ≤ n) :
    ∑ i ∈ Finset.range (2 * n), (-1) ^ i * (rieszWeight n (i + 1) : ℂ) *
      wave m (rieszNode n (i + 1)) = m * Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = n + m :=
    ⟨(n + m).toNat, Int.toNat_of_nonneg (by linarith [neg_abs_le m])⟩
  have hj2 : j ≤ 2 * n := by
    have := le_abs_self m
    lia
  have h1 := sum_pow_div_wave_sub_one_sq hn hj2
  have h2 : (j : ℂ) - n = m := by
    have : (j : ℂ) = n + m := by exact_mod_cast hj
    rw [this]
    ring
  rw [h2] at h1
  have h3 : (m : ℂ) * Complex.I = Complex.I / n * (n * m) := by field_simp
  rw [h3, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := wave_one_rieszNode_pow hn i
  have h5 := wave_one_ne_zero (rieszNode n (i + 1))
  have h6 := sub_ne_zero.2 (wave_one_rieszNode_ne_one hn i)
  have h7 : ((-1 : ℂ) ^ i) = -Complex.I * wave 1 (rieszNode n (i + 1)) ^ n := by
    rw [h4]
    linear_combination ((-1 : ℂ) ^ i) * Complex.I_sq
  have h8 : wave 1 (rieszNode n (i + 1)) ^ (j + 1) = wave 1 (rieszNode n (i + 1)) ^ n *
      wave 1 (rieszNode n (i + 1)) ^ m * wave 1 (rieszNode n (i + 1)) := by
    rw [pow_succ, ← zpow_natCast _ j, hj, zpow_add₀ h5, zpow_natCast]
  rw [rieszWeight_eq hn, wave_rieszNode n (i + 1) m, h7, h8]
  field_simp

theorem sum_rieszWeight (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (2 * n), rieszWeight n (i + 1) = n := by
  have h1 := riesz_wave hn (m := n) (by simp)
  have h2 : ∑ i ∈ Finset.range (2 * n), (-1) ^ i * (rieszWeight n (i + 1) : ℂ) *
      wave n (rieszNode n (i + 1)) =
      (∑ i ∈ Finset.range (2 * n), (rieszWeight n (i + 1) : ℂ)) * Complex.I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    rw [wave_rieszNode, zpow_natCast, wave_one_rieszNode_pow hn]
    linear_combination (rieszWeight n (i + 1) * Complex.I) * h3
  rw [h2] at h1
  have h3 := mul_right_cancel₀ Complex.I_ne_zero h1
  exact_mod_cast h3

end Riesz

theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by lia), ih, Finset.sum_range_succ]

/-- **Formula of M. Riesz.** Let `n ≥ 1`, let `T` be a trigonometric polynomial of degree at most
`n` with real or complex coefficients, and let `t_k = (2k - 1)π / (2n)`. Then for all real `t`
`T'(t) = ∑_{k=1}^{2n} (-1)^(k+1) w_k T(t + t_k)` with `w_k = 1 / (4n sin² (t_k / 2))`, and
`∑_{k=1}^{2n} w_k = n`. -/
@[book "thm:jkbn-riesz"]
theorem riesz_formula {n : ℕ} (hn : 1 ≤ n) :
    (∀ T ∈ trigPoly n, ∀ t : ℝ, deriv T t = ∑ k ∈ Finset.Icc 1 (2 * n),
      (-1) ^ (k + 1) * (rieszWeight n k : ℂ) * T (t + rieszNode n k)) ∧
    ∑ k ∈ Finset.Icc 1 (2 * n), rieszWeight n k = n := by
  refine ⟨fun T hT t => ?_, by rw [sum_Icc_one_eq_sum_range, sum_rieszWeight hn]⟩
  rw [sum_Icc_one_eq_sum_range]
  simp only [pow_succ _ (_ + 1), pow_succ _ _, mul_neg_one, neg_neg]
  refine (trigPoly_induction (P := fun T => Differentiable ℝ T ∧ deriv T t =
    ∑ i ∈ Finset.range (2 * n), (-1) ^ i * (rieszWeight n (i + 1) : ℂ) *
      T (t + rieszNode n (i + 1))) (fun k hk => ?_) ?_ ?_ ?_ hT).2
  · refine ⟨fun t => (hasDerivAt_wave k t).differentiableAt, ?_⟩
    rw [(hasDerivAt_wave k t).deriv, ← riesz_wave hn hk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wave_add]
    ring
  · refine ⟨differentiable_const _, ?_⟩
    rw [show deriv (0 : ℝ → ℂ) t = 0 from deriv_const t (0 : ℂ)]
    simp
  · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨hA.add hB, ?_⟩
    rw [deriv_add (hA t) (hB t), hA', hB', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm
  · rintro c A ⟨hA, hA'⟩
    refine ⟨hA.const_smul c, ?_⟩
    rw [deriv_const_smul c (hA t), hA', Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, Pi.smul_apply]
    ring

/-! ## Bernstein's inequality -/

theorem rieszWeight_nonneg (n k : ℕ) : 0 ≤ rieszWeight n k := by
  unfold rieszWeight
  positivity

/-- Bernstein's inequality with a bound `M` for `T`. -/
theorem norm_deriv_le_of_mem_trigPoly {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) {M : ℝ}
    (hM : ∀ t, ‖T t‖ ≤ M) (t : ℝ) : ‖deriv T t‖ ≤ n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : deriv T t = 0 := by
      refine (trigPoly_induction (P := fun T => Differentiable ℝ T ∧ deriv T t = 0)
        (fun k hk => ?_) ⟨differentiable_const _, deriv_const t (0 : ℂ)⟩ ?_ ?_ hT).2
      · have : k = 0 := by simpa using hk
        refine ⟨fun t => (hasDerivAt_wave k t).differentiableAt, ?_⟩
        rw [(hasDerivAt_wave k t).deriv, this]
        simp
      · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
        exact ⟨hA.add hB, by rw [deriv_add (hA t) (hB t), hA', hB', add_zero]⟩
      · rintro c A ⟨hA, hA'⟩
        exact ⟨hA.const_smul c, by rw [deriv_const_smul c (hA t), hA', smul_zero]⟩
    simp [h1]
  · obtain ⟨h1, h2⟩ := riesz_formula hn
    rw [h1 T hT t, ← h2, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (rieszWeight_nonneg n k)]
    exact mul_le_mul_of_nonneg_left (hM _) (rieszWeight_nonneg n k)

/-- **Bernstein's inequality.** Let `T` be a trigonometric polynomial of degree at most `n` with
real or complex coefficients. Then `‖T'‖ ≤ n ‖T‖` for the maximum norm. Equality holds for
`sin nt`. -/
@[book "thm:jkbn-bernstein"]
theorem bernstein_inequality (n : ℕ) :
    (∀ T ∈ trigPoly n, ⨆ t, ‖deriv T t‖ ≤ n * ⨆ t, ‖T t‖) ∧
      (fun t : ℝ => Complex.sin (n * t)) ∈ trigPoly n ∧
      ⨆ t, ‖deriv (fun t : ℝ => Complex.sin (n * t)) t‖ =
        n * ⨆ t : ℝ, ‖Complex.sin (n * t)‖ := by
  have h1 (T : ℝ → ℂ) (hT : T ∈ trigPoly n) : ⨆ t, ‖deriv T t‖ ≤ n * ⨆ t, ‖T t‖ := by
    obtain ⟨M, hM⟩ := exists_norm_le_of_mem_trigPoly hT
    refine ciSup_le fun t => norm_deriv_le_of_mem_trigPoly hT (fun t => ?_) t
    exact le_ciSup (f := fun t => ‖T t‖) ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩ t
  have h2 := sin_mem_trigPoly (le_refl n)
  refine ⟨h1, h2, le_antisymm (h1 _ h2) ?_⟩
  have h3 : ⨆ t : ℝ, ‖Complex.sin (n * t)‖ ≤ 1 := by
    refine ciSup_le fun t => ?_
    have : Complex.sin (n * t) = (Real.sin (n * t) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real]
    exact Real.abs_sin_le_one _
  have h4 : ‖deriv (fun t : ℝ => Complex.sin (n * t)) 0‖ = n := by
    have h5 : HasDerivAt (fun t : ℝ => (n : ℂ) * t) (n * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (n : ℂ)
    have h6 : HasDerivAt (fun t : ℝ => Complex.sin (n * t))
        (Complex.cos (n * ((0 : ℝ) : ℂ)) * (n * 1)) 0 :=
      HasDerivAt.comp (h₂ := Complex.sin) (0 : ℝ) (Complex.hasDerivAt_sin _) h5
    rw [h6.deriv]
    simp
  obtain ⟨M, hM⟩ := exists_norm_le_of_mem_trigPoly (deriv_mem_trigPoly h2).2
  calc (n : ℝ) * ⨆ t : ℝ, ‖Complex.sin (n * t)‖ ≤ n * 1 := by gcongr
    _ = ‖deriv (fun t : ℝ => Complex.sin (n * t)) 0‖ := by rw [h4, mul_one]
    _ ≤ _ := le_ciSup (f := fun t => ‖deriv (fun t : ℝ => Complex.sin (n * t)) t‖)
      ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩ 0

theorem hasDerivAt_eval_cos (p : ℂ[X]) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => p.eval (Complex.cos θ))
      ((derivative p).eval (Complex.cos θ) * -Complex.sin θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => Complex.cos θ) (-Complex.sin θ) θ :=
    (Complex.hasDerivAt_cos θ).comp_ofReal
  have h2 : HasDerivAt (fun z : ℂ => p.eval z) ((derivative p).eval (Complex.cos θ))
      (Complex.cos θ) := p.hasDerivAt _
  exact HasDerivAt.comp (h₂ := fun z : ℂ => p.eval z) θ h2 h1

/-- **Bernstein's inequality on an interval.** Let `p` be a real or complex polynomial of degree at
most `n`, and let `‖p‖` be the maximum of `|p|` on `[-1, 1]`. Then
`|p'(x)| ≤ n / √(1 - x²) ‖p‖` for `|x| < 1`. Here `M` is any upper bound of `|p|` on `[-1, 1]`, for
example `‖p‖`. -/
@[book "cor:jkbn-bernstein-interval"]
theorem bernstein_inequality_interval {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M) {x : ℝ} (hx : |x| < 1) :
    ‖(derivative p).eval (x : ℂ)‖ ≤ n / √(1 - x ^ 2) * M := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h1 := norm_deriv_le_of_mem_trigPoly (eval_cos_mem_trigPoly hp) (M := M) (fun t => by
    rw [← Complex.ofReal_cos]
    exact hM _ (Real.cos_mem_Icc t)) (Real.arccos x)
  rw [(hasDerivAt_eval_cos p _).deriv, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arccos hx1.le hx2.le, Real.sin_arccos, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
  have h2 : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  rwa [div_mul_eq_mul_div, le_div_iff₀ h2]

/-! ## Markov's inequality -/

/-- **From a weight to the ends.** Let `n ≥ 1`, and let `q` be a polynomial of degree at most
`n - 1` with `|q(x)| √(1 - x²) ≤ 1` on `[-1, 1]`. Then `|q(x)| ≤ n` on `[-1, 1]`.

The proof uses Bernstein's inequality for the trigonometric polynomial `q(x cos θ) sin θ`, whose
derivative at `θ = 0` is `q(x)`. -/
@[book "lem:jkbn-schur"]
theorem schur_lemma {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n - 1)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ‖q.eval (x : ℂ)‖ * √(1 - x ^ 2) ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : ‖q.eval (x : ℂ)‖ ≤ n := by
  set r : ℂ[X] := q.comp (C (x : ℂ) * X) with hr
  have hrd : r.natDegree ≤ n - 1 := by
    refine natDegree_comp_le.trans ?_
    calc q.natDegree * (C (x : ℂ) * X).natDegree ≤ (n - 1) * 1 :=
          Nat.mul_le_mul hq ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = n - 1 := mul_one _
  have h1 : (fun θ : ℝ => r.eval (Complex.cos θ) * Complex.sin θ) ∈ trigPoly n := by
    have h2 : (fun θ : ℝ => Complex.sin θ) ∈ trigPoly 1 := by
      simpa using sin_mem_trigPoly (le_refl 1)
    have h3 := mul_mem_trigPoly (eval_cos_mem_trigPoly hrd) h2
    rwa [Nat.sub_add_cancel hn] at h3
  have hbound (θ : ℝ) : ‖r.eval (Complex.cos θ) * Complex.sin θ‖ ≤ 1 := by
    have hc := Real.cos_mem_Icc θ
    have hxc : |x * Real.cos θ| ≤ |Real.cos θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hx)
    have h2 := h (x * Real.cos θ) (abs_le.1 (hxc.trans (abs_le.2 hc)))
    have h3 : |Real.sin θ| ≤ √(1 - (x * Real.cos θ) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, Real.sin_sq]
      exact sub_le_sub_left (sq_le_sq.2 hxc) 1
    have h4 : r.eval (Complex.cos θ) = q.eval ((x * Real.cos θ : ℝ) : ℂ) := by
      simp [hr, eval_comp]
    rw [h4, norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h2
  have h2 := norm_deriv_le_of_mem_trigPoly h1 hbound 0
  have h3 : HasDerivAt (fun θ : ℝ => Complex.sin θ) (Complex.cos (0 : ℝ)) 0 :=
    (Complex.hasDerivAt_sin _).comp_ofReal
  rw [((hasDerivAt_eval_cos r 0).fun_mul h3).deriv] at h2
  simpa [hr, eval_comp] using h2

/-- **Markov's inequality.** Let `p` be a real or complex polynomial of degree at most `n`. On
`[-1, 1]` we have `‖p'‖ ≤ n² ‖p‖`. Equality holds for the Chebyshev polynomial `T_n`: it satisfies
`‖T_n‖ ≤ 1` and `T_n'(1) = n²`. Here `M` is any upper bound of `|p|` on `[-1, 1]`. -/
@[book "thm:jkbn-markov"]
theorem markov_inequality (n : ℕ) :
    (∀ p : ℂ[X], p.natDegree ≤ n → ∀ M : ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M) →
      ∀ x ∈ Icc (-1 : ℝ) 1, ‖(derivative p).eval (x : ℂ)‖ ≤ n ^ 2 * M) ∧
    (Chebyshev.T ℂ n).natDegree = n ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ‖(Chebyshev.T ℂ n).eval (x : ℂ)‖ ≤ 1) ∧
    ‖(derivative (Chebyshev.T ℂ n)).eval ((1 : ℝ) : ℂ)‖ = n ^ 2 := by
  refine ⟨fun p hp M hM x hx => ?_, by simp, fun x hx => ?_, ?_⟩
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [natDegree_eq_zero.1 (Nat.le_zero.1 hp) |>.choose_spec.symm]
      simp
    -- a bound that is larger than 0
    have key (K : ℝ) (hK : M < K) : ‖(derivative p).eval (x : ℂ)‖ ≤ n ^ 2 * K := by
      have hK0 : 0 < K := hM0.trans_lt hK
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      set c : ℂ := (((n * K)⁻¹ : ℝ) : ℂ) with hc
      have hcn : ‖c‖ = (n * K)⁻¹ := by
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : (C c * derivative p).natDegree ≤ n - 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le p).trans (by lia))
      have h2 := schur_lemma hn h1 (fun y hy => ?_) hx
      · rw [eval_mul, eval_C, norm_mul, hcn, inv_mul_le_iff₀ (by positivity)] at h2
        exact h2.trans_eq (by ring)
      · rw [eval_mul, eval_C, norm_mul, hcn]
        rcases (abs_le.2 hy).eq_or_lt with h3 | h3
        · have : y ^ 2 = 1 := by rw [← sq_abs, h3, one_pow]
          rw [this, sub_self, Real.sqrt_zero, mul_zero]
          exact zero_le_one
        · have h4 := bernstein_inequality_interval hp hM h3
          have h5 : 0 < √(1 - y ^ 2) := by
            refine Real.sqrt_pos.2 ?_
            have := abs_lt.1 h3
            nlinarith
          rw [div_mul_eq_mul_div, le_div_iff₀ h5] at h4
          rw [mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
          exact h4.trans (by gcongr)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine (key (M + ε / n ^ 2) (by linarith [div_pos hε (pow_pos hn0 2)])).trans_eq ?_
    field_simp
  · have h1 : (Chebyshev.T ℂ n).eval (x : ℂ) = (Real.cos (n * Real.arccos x) : ℂ) := by
      have h2 := Chebyshev.T_complex_cos (Real.arccos x : ℂ) n
      rw [← Complex.ofReal_cos, Real.cos_arccos hx.1 hx.2] at h2
      rw [h2]
      push_cast
      rfl
    rw [h1, Complex.norm_real]
    exact Real.abs_cos_le_one _
  · rw [Chebyshev.T_derivative_eq_U]
    simp [sq]

end Math3.N23
