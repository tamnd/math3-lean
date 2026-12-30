/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Math3.N23.Ch13Jackson

/-!
# N23 Chapter 13: Jackson's theorem on an interval, and more derivatives

The substitution `x = cos θ` gives Jackson's theorem on `[-1, 1]`. Each further derivative gives
another factor of the size `1 / n`, for periodic functions and on an interval.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Polynomial

/-- The distance `E_n(f)` of `f` from the polynomials of degree at most `n` in the maximum norm on
`[-1, 1]`: the greatest lower bound of the numbers `M` with `|f - p| ≤ M` on `[-1, 1]` for a `p` of
this kind. -/
noncomputable def polyError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf {M | ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |f x - p.eval x| ≤ M}

theorem polyError_le {n : ℕ} {f : ℝ → ℝ} {p : ℝ[X]} {M : ℝ} (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |f x - p.eval x| ≤ M) : polyError n f ≤ M := by
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, h⟩
  rintro M ⟨p, -, h⟩
  exact (abs_nonneg _).trans (h 0 ⟨by norm_num, by norm_num⟩)

theorem le_polyError {n : ℕ} {f : ℝ → ℝ} {C : ℝ} (hb : IsBoundedFun (Icc (-1) 1) f)
    (h : ∀ p : ℝ[X], p.natDegree ≤ n → ∀ M, (∀ x ∈ Icc (-1 : ℝ) 1, |f x - p.eval x| ≤ M) →
      C ≤ M) : C ≤ polyError n f := by
  obtain ⟨M, hM⟩ := hb
  refine le_csInf ⟨M, 0, by simp, fun t ht => by simpa using hM t ht⟩ ?_
  rintro M ⟨p, hp, h1⟩
  exact h p hp M h1

/-! ## Even trigonometric polynomials -/

theorem eval_cos_mem_realTrigPoly {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (fun θ => p.eval (Real.cos θ)) ∈ realTrigPoly n := by
  have h1 := eval_cos_mem_trigPoly (n := n) (p := p.map Complex.ofRealHom)
    (natDegree_map_le.trans hp)
  rw [mem_realTrigPoly]
  convert h1 using 1
  funext θ
  rw [← Complex.ofReal_cos, eval_map, ← Complex.ofRealHom_eq_coe (Real.cos θ), eval₂_at_apply]
  rfl

/-- The even part of a trigonometric polynomial is a polynomial in `cos θ`. -/
theorem exists_even_part {n : ℕ} {T : ℝ → ℂ} (hT : T ∈ trigPoly n) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ θ : ℝ, T θ + T (-θ) = 2 * p.eval (Complex.cos θ) := by
  refine trigPoly_induction (P := fun T => ∃ p : ℂ[X], p.natDegree ≤ n ∧
    ∀ θ : ℝ, T θ + T (-θ) = 2 * p.eval (Complex.cos θ)) (fun k hk => ?_)
    ⟨0, by simp, by simp⟩ ?_ ?_ hT
  · refine ⟨Chebyshev.T ℂ k, ?_, fun θ => ?_⟩
    · rw [Chebyshev.natDegree_T]
      have := abs_le.1 hk
      lia
    · rw [Chebyshev.T_complex_cos, Complex.cos, wave, wave]
      push_cast
      rw [mul_neg, neg_mul]
      ring
  · rintro A B ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    refine ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun θ => ?_⟩
    rw [eval_add, Pi.add_apply, Pi.add_apply]
    linear_combination hp' θ + hq' θ
  · rintro c A ⟨p, hp, hp'⟩
    refine ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun θ => ?_⟩
    rw [eval_mul, eval_C, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination c * hp' θ

/-- The real part of a complex polynomial on the real line is a real polynomial. -/
theorem exists_re_polynomial {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ x : ℝ, q.eval x = (p.eval (x : ℂ)).re := by
  refine ⟨∑ k ∈ Finset.range (n + 1), C (p.coeff k).re * X ^ k, ?_, fun x => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), eval_finsetSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- **Jackson's theorem on an interval, part 1.** Let `f` be a function on `[-1, 1]` and
`g(θ) = f(cos θ)`, and let `n ≥ 0`. Then `E_n(f) = E_n^*(g)`.

Partial: This is part 1 of the corollary. Part 2 is `jackson_interval`, and part 3 is
`favard_interval`. -/
@[book "cor:jkbn-jackson-interval"]
theorem polyError_eq_trigError (n : ℕ) (f : ℝ → ℝ) :
    polyError n f = trigError n fun θ => f (Real.cos θ) := by
  unfold polyError trigError
  congr 1
  ext M
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨_, eval_cos_mem_realTrigPoly hp, fun θ => h _ (Real.cos_mem_Icc θ)⟩
  · rintro ⟨T, hT, h⟩
    obtain ⟨p, hp, hp'⟩ := exists_even_part (mem_realTrigPoly.1 hT)
    obtain ⟨q, hq, hq'⟩ := exists_re_polynomial hp
    refine ⟨q, hq, fun x hx => ?_⟩
    have h1 : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
    have h2 := hp' (Real.arccos x)
    rw [← Complex.ofReal_cos, h1] at h2
    have h3 : T (Real.arccos x) + T (-Real.arccos x) = 2 * q.eval x := by
      rw [hq']
      have := congrArg Complex.re h2
      simpa using this
    have h4 := abs_le.1 (h (Real.arccos x))
    have h5 := abs_le.1 (h (-Real.arccos x))
    simp only [Real.cos_neg, h1] at h4 h5
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_cos_sub_cos_le (s t : ℝ) : |Real.cos s - Real.cos t| ≤ |s - t| := by
  have h1 : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun x => by
      rw [Real.deriv_cos, nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact Real.abs_sin_le_one x
  have h2 := h1.dist_le_mul s t
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h2

/-- **Jackson's theorem on an interval, part 2.** Let `f ∈ C[-1, 1]` and `n ≥ 0`. Then
`E_n(f) ≤ 2 ω(f, π / (2 (n + 1)))`.

Partial: This is part 2 of the corollary. Part 1 is `polyError_eq_trigError`, and part 3 is
`favard_interval`. -/
@[book "cor:jkbn-jackson-interval"]
theorem jackson_interval (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    polyError n f ≤ 2 * modulus (Icc (-1) 1) f (Real.pi / (2 * ((n : ℝ) + 1))) := by
  have hg : Continuous fun θ => f (Real.cos θ) :=
    hf.comp_continuous Real.continuous_cos Real.cos_mem_Icc
  have hp : Function.Periodic (fun θ => f (Real.cos θ)) (2 * Real.pi) := fun θ => by
    simp only [Real.cos_add_two_pi]
  rw [polyError_eq_trigError]
  refine (jackson n hg hp).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact modulus_le (modulus_nonneg _ _ _) fun s _ t _ hst =>
    abs_sub_le_modulus (isBoundedFun_Icc hf) (Real.cos_mem_Icc s) (Real.cos_mem_Icc t)
      ((abs_cos_sub_cos_le s t).trans hst)

/-- **Jackson's theorem on an interval, part 3.** Let `f` be absolutely continuous on `[-1, 1]` with
`|f'| ≤ M` almost everywhere, and let `n ≥ 0`. Then `E_n(f) ≤ π / (2 (n + 1)) M`.

Partial: This is part 3 of the corollary. Part 1 is `polyError_eq_trigError`, and part 2 is
`jackson_interval`. -/
@[book "cor:jkbn-jackson-interval"]
theorem favard_interval (n : ℕ) {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f (-1) 1) {M : ℝ}
    (hM : ∀ᵐ u, u ∈ Icc (-1 : ℝ) 1 → |deriv f u| ≤ M) :
    polyError n f ≤ Real.pi / (2 * ((n : ℝ) + 1)) * M := by
  have hI : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hlip (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |f x - f y| ≤ M * |x - y| := by
    have hsub : uIcc y x ⊆ Icc (-1 : ℝ) 1 := by
      rw [← hI] at hx hy ⊢
      exact uIcc_subset_uIcc hy hx
    rw [← (hf.mono (by rwa [hI])).integral_deriv_eq_sub]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := deriv f) (C := M) ?_
    filter_upwards [hM] with u hu hu'
    exact hu (hsub (uIoc_subset_uIcc hu'))
  have hM0 : 0 ≤ M := by
    have := hlip 1 ⟨by norm_num, le_rfl⟩ 0 ⟨by norm_num, by norm_num⟩
    have h1 := (abs_nonneg _).trans this
    simpa using h1
  have hg : LipschitzWith ⟨M, hM0⟩ fun θ => f (Real.cos θ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hlip _ (Real.cos_mem_Icc s) _ (Real.cos_mem_Icc t)).trans
      (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le s t) hM0)
  rw [polyError_eq_trigError]
  refine favard (fun θ => by simp only [Real.cos_add_two_pi])
    (fun a b => (hg.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval)
    (Eventually.of_forall fun u => ?_)
  exact norm_deriv_le_of_lipschitz hg

/-! ## More derivatives -/

/-- **Smooth periodic functions.** Let `r ≥ 1`, and let `f` have the period `2π`. Suppose that
`f^(r-1)` is absolutely continuous and that `|f^(r)| ≤ M` almost everywhere. Then for all `n ≥ 0`
`E_n^*(f) ≤ (π / (2 (n + 1))) ^ r M`. -/
@[book "thm:jkbn-smooth"]
theorem trigError_le_of_smooth {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ (r - 1 : ℕ) f)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b) {M : ℝ}
    (hM : ∀ᵐ u, |iteratedDeriv r f u| ≤ M) (n : ℕ) :
    trigError n f ≤ (Real.pi / (2 * ((n : ℝ) + 1))) ^ r * M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel] at hf hac
  clear hr
  induction k generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at hac
    rw [zero_add, iteratedDeriv_one] at hM
    rw [zero_add, pow_one]
    exact favard hp hac hM
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have h2 : ContDiff ℝ k (deriv f) := by
      have h3 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
      exact (contDiff_succ_iff_deriv.1 h3).2.2
    rw [iteratedDeriv_succ'] at hac
    rw [iteratedDeriv_succ'] at hM
    have h3 := ih (periodic_deriv hp) h2 hac hM
    have h4 := (favard_step (n := n) hp fun a b =>
      (h1.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval).2 h2.continuous
    have hK : 0 ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by
      have := Real.pi_pos
      positivity
    refine h4.trans ((mul_le_mul_of_nonneg_left h3 hK).trans_eq ?_)
    ring

/-- A real polynomial has an antiderivative of one degree more. -/
theorem exists_antiderivative {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∃ P : ℝ[X], P.natDegree ≤ n + 1 ∧ derivative P = p := by
  refine ⟨∑ k ∈ Finset.range (n + 1), C (p.coeff k / (k + 1)) * X ^ (k + 1), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hk)
  · rw [derivative_sum]
    nth_rw 2 [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
    push_cast
    rw [div_mul_cancel₀ _ hk]

/-- One step on the interval: the degree falls by 1. -/
theorem polyError_succ_le {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1) 1)) :
    polyError (n + 1) f ≤
      Real.pi / (2 * ((n : ℝ) + 2)) * polyError n (derivWithin f (Icc (-1) 1)) := by
  have hI : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hK : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by
    have := Real.pi_pos
    positivity
  rw [mul_comm, ← div_le_iff₀ hK]
  refine le_polyError (isBoundedFun_Icc (hf.continuousOn_derivWithin hu le_rfl))
    fun p hp M hM => ?_
  rw [div_le_iff₀ hK, mul_comm]
  obtain ⟨P, hP, hP'⟩ := exists_antiderivative hp
  have hPc : ContDiff ℝ 1 fun x => P.eval x := by
    simpa using contDiff_aeval (𝕜 := ℝ) P 1
  have h1 : AbsolutelyContinuousOnInterval (fun x => f x - P.eval x) (-1) 1 := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [hI]
    exact hf.sub hPc.contDiffOn
  have h2 : ∀ᵐ u, u ∈ Icc (-1 : ℝ) 1 → |deriv (fun x => f x - P.eval x) u| ≤ M := by
    have h3 : ({-1, 1} : Set ℝ).Countable := (countable_singleton _).insert _
    filter_upwards [h3.ae_notMem volume] with u hu1 hu2
    have hu3 : Icc (-1 : ℝ) 1 ∈ 𝓝 u := by
      refine Icc_mem_nhds (lt_of_le_of_ne hu2.1 ?_) (lt_of_le_of_ne hu2.2 ?_)
      · rintro rfl
        exact hu1 (Or.inl rfl)
      · rintro rfl
        exact hu1 (Or.inr rfl)
    have h4 : DifferentiableAt ℝ f u :=
      ((hf.differentiableOn one_ne_zero) u hu2).differentiableAt hu3
    have h5 := (h4.hasDerivAt.fun_sub (P.hasDerivAt u)).deriv
    rw [h5, hP', ← derivWithin_of_mem_nhds hu3]
    exact hM u hu2
  have h3 := favard_interval (n + 1) h1 h2
  have h4 : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by
    push_cast
    ring
  rw [h4] at h3
  refine le_trans ?_ h3
  refine le_polyError (isBoundedFun_Icc (hf.continuousOn.sub hPc.continuous.continuousOn))
    fun q hq L hL => ?_
  refine polyError_le (p := P + q) ((natDegree_add_le _ _).trans (max_le hP hq)) fun x hx => ?_
  have := hL x hx
  rwa [eval_add, ← sub_sub]

/-- **Smooth functions on an interval.** Let `r ≥ 1`, and let `f` be a function on `[-1, 1]` such
that `f^(r-1)` is absolutely continuous and `|f^(r)| ≤ M` almost everywhere. Then for all
`n ≥ r - 1`
`E_n(f) ≤ (π / 2) ^ r M / ((n + 1) n ⋯ (n - r + 2))`. The denominator is the number
`(n + 1).descFactorial r`. -/
@[book "thm:jkbn-smooth-interval"]
theorem polyError_le_of_smooth {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f (Icc (-1) 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (r - 1) f (Icc (-1) 1)) (-1) 1)
    {M : ℝ} (hM : ∀ᵐ u, u ∈ Icc (-1 : ℝ) 1 → |iteratedDerivWithin r f (Icc (-1) 1) u| ≤ M)
    {n : ℕ} (hn : r - 1 ≤ n) :
    polyError n f ≤ (Real.pi / 2) ^ r * M / ((n + 1).descFactorial r : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel] at hf hac hn
  clear hr
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  induction k generalizing f n with
  | zero =>
    rw [iteratedDerivWithin_zero] at hac
    rw [zero_add, iteratedDerivWithin_one] at hM
    have h1 : ∀ᵐ u, u ∈ Icc (-1 : ℝ) 1 → |deriv f u| ≤ M := by
      have h3 : ({-1, 1} : Set ℝ).Countable := (countable_singleton _).insert _
      filter_upwards [h3.ae_notMem volume, hM] with u hu1 hu4 hu2
      have hu3 : Icc (-1 : ℝ) 1 ∈ 𝓝 u := by
        refine Icc_mem_nhds (lt_of_le_of_ne hu2.1 ?_) (lt_of_le_of_ne hu2.2 ?_)
        · rintro rfl
          exact hu1 (Or.inl rfl)
        · rintro rfl
          exact hu1 (Or.inr rfl)
      rw [← derivWithin_of_mem_nhds hu3]
      exact hu4 hu2
    refine (favard_interval n hac h1).trans_eq ?_
    rw [zero_add, pow_one, Nat.descFactorial_one]
    push_cast
    field_simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
    have h1 : ContDiffOn ℝ 1 f (Icc (-1) 1) := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have h2 : ContDiffOn ℝ k (derivWithin f (Icc (-1) 1)) (Icc (-1) 1) :=
      hf.derivWithin hu (by exact_mod_cast le_rfl)
    rw [iteratedDerivWithin_succ'] at hac
    rw [iteratedDerivWithin_succ'] at hM
    have h3 := ih h2 hac hM (n := m) (by lia)
    have hK : 0 ≤ Real.pi / (2 * ((m : ℝ) + 2)) := by
      have := Real.pi_pos
      positivity
    refine (polyError_succ_le h1).trans ((mul_le_mul_of_nonneg_left h3 hK).trans_eq ?_)
    have h4 : (0 : ℝ) < ((m + 1).descFactorial (k + 1) : ℕ) := by
      exact_mod_cast Nat.descFactorial_pos.2 (by lia)
    rw [Nat.succ_descFactorial_succ (m + 1) (k + 1)]
    push_cast
    have h5 : ((m : ℝ) + 1 + 1) = m + 2 := by ring
    rw [h5]
    field_simp
    ring

end Math3.N23
