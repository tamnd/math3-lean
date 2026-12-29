/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch05Watson

/-!
# N23 Chapter 7: Watson's lemma with a complex exponent

The form of Watson's lemma that Chapter 7 of N23 Special Functions, Asymptotics and Approximation
needs for the confluent functions: the exponents are `α + n - 1` with a complex number `α`.
-/

namespace Math3.N23

open Asymptotics Bornology Filter Finset Topology MeasureTheory
open scoped Real

/-! ## The Laplace integral of a complex power -/

theorem norm_cexp_mul_cpow (p z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1)‖ =
      t ^ (p.re - 1) * Real.exp (-(z.re * t)) := by
  rw [norm_mul, norm_cexp_neg_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, mul_comm,
    Complex.sub_re, Complex.one_re]

theorem continuousOn_ofReal_cpow (p : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ p) (Set.Ioi 0) := fun t ht => by
  have ht0 : (0 : ℝ) < t := ht
  exact (Complex.continuousAt_ofReal_cpow_const t p (Or.inr ht0.ne')).continuousWithinAt

theorem aestronglyMeasurable_cexp_mul_cpow (p z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1))
      (volume.restrict (Set.Ioi 0)) :=
  (ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
    (continuousOn_ofReal_cpow (p - 1))).aestronglyMeasurable measurableSet_Ioi

theorem integrableOn_cexp_mul_cpow {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1)) (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp hp hz)
    (aestronglyMeasurable_cexp_mul_cpow p z) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
    (norm_cexp_mul_cpow p z ht).le)

/-- `∫_0^∞ e^{-zt} t^{p-1} dt = Γ(p) z^{-p}` for complex `p` and `z` with positive real parts. -/
theorem integral_cexp_mul_cpow {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1) =
      Complex.Gamma p * z ^ (-p) := by
  have hD : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine eqOn_of_eventually_ofReal (D := {z : ℂ | 0 < z.re}) (x := 1) hD
    (convex_halfSpace_re_gt 0).isPreconnected
    (f := fun z : ℂ => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1))
    (g := fun z => Complex.Gamma p * z ^ (-p))
    ?_ ?_ (by simp) ?_ hz
  · refine (gmfn_parameter hD
      (f := fun t z => Complex.exp (-(z * t)) * (t : ℂ) ^ (p - 1))
      (fun z _ => aestronglyMeasurable_cexp_mul_cpow p z) (fun t _ => ?_) ?_).1
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro K hKD hK
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, integrableOn_zero, fun t _ s hs => (Set.notMem_empty s hs).elim⟩
      obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
      have hw0 : 0 < w.re := hKD hw
      refine ⟨_, integrableOn_rpow_mul_exp hp hw0, fun t ht s hs => ?_⟩
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_cexp_mul_cpow p s ht0]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.rpow_nonneg ht0.le _)
      exact mul_le_mul_of_nonneg_right (hmin hs) ht0.le
  · refine DifferentiableOn.const_mul (fun w hw => ?_) _
    have hw0 : 0 < w.re := hw
    exact (differentiableAt_id.cpow_const (Or.inl hw0)).differentiableWithinAt
  · filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with r hr
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := p) hp hr
    have hr' : (r : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hr.le]
      exact Real.pi_pos.ne
    rw [one_div, Complex.inv_cpow _ _ hr', ← Complex.cpow_neg, mul_comm] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _

/-! ## The bound of the error -/

/-- The error after `N` terms of the expansion at `0`. -/
noncomputable def watsonError (α : ℂ) (f : ℝ → ℂ) (h : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  f t - ∑ n ∈ range N, h n * (t : ℂ) ^ (α + n - 1)

section Bound

variable {α : ℂ} {f : ℝ → ℂ} {h : ℕ → ℂ} {C κ : ℝ}

theorem norm_term_eq (α : ℂ) (h : ℕ → ℂ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖h n * (t : ℂ) ^ (α + n - 1)‖ = ‖h n‖ * t ^ (α.re + n - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

theorem aestronglyMeasurable_watsonError
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) (N : ℕ) :
    AEStronglyMeasurable (watsonError α f h N) (volume.restrict (Set.Ioi 0)) := by
  refine hfm.sub (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  exact continuousOn_finsetSum _ fun n _ =>
    continuousOn_const.mul (continuousOn_ofReal_cpow (α + n - 1))

/-- The expansion at `0`, for all `N ≥ 0`. -/
theorem watsonError_isBigO (hf : ∀ N : ℕ, 1 ≤ N →
      watsonError α f h N =O[𝓝[>] 0] fun t : ℝ => t ^ (α.re + N - 1)) (N : ℕ) :
    watsonError α f h N =O[𝓝[>] 0] fun t : ℝ => t ^ (α.re + N - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : (fun t : ℝ => t ^ (α.re + (1 : ℕ) - 1)) =O[𝓝[>] 0]
        fun t : ℝ => t ^ (α.re + (0 : ℕ) - 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ?_
      push_cast
      linarith
    have h2 : (fun t : ℝ => h 0 * (t : ℂ) ^ (α - 1)) =O[𝓝[>] 0]
        fun t : ℝ => t ^ (α.re + (0 : ℕ) - 1) := by
      refine IsBigO.of_bound ‖h 0‖ ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      simp
    refine (((hf 1 le_rfl).trans h1).add h2).congr_left fun t => ?_
    simp [watsonError]
  · exact hf N hN

/-- The bound for `t` in a compact interval `[ε, 1]`. -/
theorem watson_bound_middle (k : ℕ → ℝ) (σ B : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc ε 1,
      |B| + ∑ n ∈ range N, k n * t ^ (σ + n - 1) ≤ K * t ^ (σ + N - 1) := by
  have hcont (p : ℝ) : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc ε 1) := fun t ht =>
    (Real.continuousAt_rpow_const t p (Or.inl (hε.trans_le ht.1).ne')).continuousWithinAt
  have h0 : ContinuousOn (fun t : ℝ => ∑ n ∈ range N, k n * t ^ (σ + n - 1)) (Set.Icc ε 1) := by
    refine continuousOn_finsetSum (range N) fun n _ => ?_
    exact continuousOn_const.mul (hcont (σ + n - 1))
  have h1 : ContinuousOn (fun t : ℝ => |B| + ∑ n ∈ range N, k n * t ^ (σ + n - 1))
      (Set.Icc ε 1) :=
    continuousOn_const.add h0
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h1.mul (hcont (-(σ + N - 1))))
  refine ⟨|K|, abs_nonneg K, fun t ht => ?_⟩
  have ht0 : 0 < t := hε.trans_le ht.1
  have h2 : (|B| + ∑ n ∈ range N, k n * t ^ (σ + n - 1)) * t ^ (-(σ + N - 1)) ≤ |K| :=
    (le_abs_self _).trans ((hK t ht).trans (le_abs_self _))
  rwa [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)] at h2

/-- The bound for `t > 1`. -/
theorem watson_bound_large {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) {σ F : ℝ} (hσ : 0 < σ) (N : ℕ) {t : ℝ}
    (ht : 1 < t) (hF : F ≤ C * Real.exp (κ * t)) :
    F + ∑ n ∈ range N, k n * t ^ (σ + n - 1) ≤
      (|C| + ∑ n ∈ range N, k n) * (t ^ (σ + N - 1) * Real.exp ((|κ| + 1) * t)) := by
  have ht0 : 0 < t := one_pos.trans ht
  have hexp1 : 1 ≤ Real.exp ((|κ| + 1) * t) := Real.one_le_exp (by positivity)
  have hP0 : 0 < t ^ (σ + N - 1) := Real.rpow_pos_of_pos ht0 _
  have hPt : 1 ≤ t ^ (σ + N - 1) * Real.exp t := by
    have h1 : t ^ (-1 : ℝ) ≤ t ^ (σ + N - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith [N.cast_nonneg (α := ℝ)])
    rw [Real.rpow_neg_one] at h1
    have h2 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht0.ne').symm
      _ ≤ t ^ (σ + N - 1) * Real.exp t := mul_le_mul h1 h2 ht0.le hP0.le
  have h3 : F ≤ |C| * (t ^ (σ + N - 1) * Real.exp ((|κ| + 1) * t)) := by
    have h1 : Real.exp (κ * t) ≤ Real.exp (|κ| * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self κ) ht0.le)
    have h2 : C * Real.exp (κ * t) ≤ |C| * Real.exp (|κ| * t) :=
      mul_le_mul (le_abs_self C) h1 (Real.exp_pos _).le (abs_nonneg C)
    refine hF.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)))
    have h4 := mul_le_mul_of_nonneg_right hPt (Real.exp_pos (|κ| * t)).le
    rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp (|κ| * t)), ← mul_assoc]
    rwa [one_mul] at h4
  have h5 : ∑ n ∈ range N, k n * t ^ (σ + n - 1) ≤
      (∑ n ∈ range N, k n) * (t ^ (σ + N - 1) * Real.exp ((|κ| + 1) * t)) := by
    rw [sum_mul]
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (hk n)
    have h1 : (n : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hn).le
    have h2 : t ^ (σ + n - 1) ≤ t ^ (σ + N - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    exact h2.trans (le_mul_of_one_le_right hP0.le hexp1)
  rw [add_mul]
  exact add_le_add h3 h5

theorem norm_watsonError_le (α : ℂ) (f : ℝ → ℂ) (h : ℕ → ℂ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖watsonError α f h N t‖ ≤ ‖f t‖ + ∑ n ∈ range N, ‖h n‖ * t ^ (α.re + n - 1) := by
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans_eq ?_))
  exact sum_congr rfl fun n _ => norm_term_eq α h n ht

/-- One bound for the error on the whole half-line. -/
theorem exists_bound_watsonError (hα : 0 < α.re)
    (hfb : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t ∈ Set.Icc ε 1, ‖f t‖ ≤ B)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (κ * t))
    (hf : ∀ N : ℕ, 1 ≤ N →
      watsonError α f h N =O[𝓝[>] 0] fun t : ℝ => t ^ (α.re + N - 1)) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      ‖watsonError α f h N t‖ ≤ K * t ^ (α.re + N - 1) * Real.exp ((|κ| + 1) * t) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := (watsonError_isBigO hf N).exists_pos
  obtain ⟨ε, hε, hKε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hK₁.bound
  have hε0 : (0 : ℝ) < ε := hε
  obtain ⟨B, hB⟩ := hfb ε hε0
  obtain ⟨K₂, hK₂0, hK₂⟩ := watson_bound_middle (fun n => ‖h n‖) α.re B N hε0
  have h3 : 0 ≤ |C| + ∑ n ∈ range N, ‖h n‖ :=
    add_nonneg (abs_nonneg C) (sum_nonneg fun n _ => norm_nonneg _)
  refine ⟨K₁ + K₂ + (|C| + ∑ n ∈ range N, ‖h n‖), add_nonneg (add_nonneg hK₁0.le hK₂0) h3,
    fun t ht => ?_⟩
  have hP0 : 0 < t ^ (α.re + N - 1) := Real.rpow_pos_of_pos ht _
  have hexp1 : 1 ≤ Real.exp ((|κ| + 1) * t) := Real.one_le_exp (by positivity)
  have hE : t ^ (α.re + N - 1) ≤ t ^ (α.re + N - 1) * Real.exp ((|κ| + 1) * t) :=
    le_mul_of_one_le_right hP0.le hexp1
  have hle := norm_watsonError_le α f h N ht
  have hQ : 0 ≤ t ^ (α.re + N - 1) * Real.exp ((|κ| + 1) * t) := hP0.le.trans hE
  have key {c X : ℝ} (hc : 0 ≤ c) (hX : X ≤ c * (t ^ (α.re + N - 1) * Real.exp ((|κ| + 1) * t)))
      (hcK : c ≤ K₁ + K₂ + (|C| + ∑ n ∈ range N, ‖h n‖)) :
      X ≤ (K₁ + K₂ + (|C| + ∑ n ∈ range N, ‖h n‖)) * t ^ (α.re + N - 1) *
        Real.exp ((|κ| + 1) * t) := by
    rw [mul_assoc]
    exact hX.trans (mul_le_mul_of_nonneg_right hcK hQ)
  rcases lt_or_ge t ε with hlt | hge
  · have h1 : ‖watsonError α f h N t‖ ≤ K₁ * ‖t ^ (α.re + N - 1)‖ := hKε ⟨ht, hlt⟩
    rw [Real.norm_of_nonneg hP0.le] at h1
    exact key hK₁0.le (h1.trans (mul_le_mul_of_nonneg_left hE hK₁0.le)) (by linarith)
  rcases le_or_gt t 1 with h1t | h1t
  · have h1 := hK₂ t ⟨hge, h1t⟩
    have h2 : ‖f t‖ ≤ |B| := (hB t ⟨hge, h1t⟩).trans (le_abs_self _)
    have h4 := hle.trans ((add_le_add h2 le_rfl).trans h1)
    exact key hK₂0 (h4.trans (mul_le_mul_of_nonneg_left hE hK₂0)) (by linarith)
  · have h1 := watson_bound_large (k := fun n => ‖h n‖) (fun n => norm_nonneg _) hα N h1t
      (hC t h1t.le)
    exact key h3 (hle.trans h1) (by linarith)

end Bound

/-- The Laplace integral of a function with a bound `K t^{σ - 1} e^{ct}`. -/
theorem laplace_bound {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {K σ c : ℝ} (hσ : 0 < σ)
    (hK : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ K * t ^ (σ - 1) * Real.exp (c * t)) {z : ℂ} (hz : c < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * g t) (Set.Ioi 0) ∧
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * g t‖ ≤
      K * Real.Gamma σ * (z.re - c) ^ (-σ) := by
  have hx : 0 < z.re - c := sub_pos.2 hz
  have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖Complex.exp (-(z * t)) * g t‖ ≤
      K * (t ^ (σ - 1) * Real.exp (-((z.re - c) * t))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_cexp_neg_mul]
    refine (mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le).trans_eq ?_
    rw [show -((z.re - c) * t) = -(z.re * t) + c * t by ring, Real.exp_add]
    ring
  have h2 := (integrableOn_rpow_mul_exp hσ hx).const_mul K
  have h3 : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-(z * t)) * g t)
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(z * t))).aestronglyMeasurable.mul hg
  refine ⟨Integrable.mono' h2 h3 h1, (norm_integral_le_of_norm_le h2 h1).trans_eq ?_⟩
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hx, one_div,
    Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  ring

theorem sin_mul_norm_le_re {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : |z.arg| ≤ π / 2 - δ) :
    Real.sin δ * ‖z‖ ≤ z.re := by
  rw [← Complex.norm_mul_cos_arg z, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.cos_abs z.arg, ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz

/-- The modulus of `z^{-α}` is at least `|z|^{-Re α}` times a positive constant. -/
theorem norm_cpow_neg_ge (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ (-α.re) * Real.exp (-(π * |α.im|)) ≤ ‖z ^ (-α)‖ := by
  rw [Complex.norm_cpow_of_ne_zero hz, Complex.neg_re, Complex.neg_im, div_eq_mul_inv,
    ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : |z.arg * α.im| ≤ π * |α.im| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  linarith [(abs_le.1 h1).1]

/-- *Watson's lemma with a complex exponent.* Let `Re α > 0`. Let `f : (0, ∞) → ℂ` be piecewise
continuous, with `|f(t)| ≤ C e^{κt}` for `t ≥ 1`. Suppose that
`f(t) = ∑_{n < N} h_n t^{α + n - 1} + O(t^{Re α + N - 1})` as `t → 0`, for each `N ≥ 1`. Let
`0 < δ < π/2`. Then, uniformly for `|Arg ζ| ≤ π/2 - δ`,
`∫_0^∞ e^{-ζt} f(t) dt ∼ ζ^{-α} ∑ h_n Γ(α + n) ζ^{-n}` as `ζ → ∞`.

The theorem uses less than piecewise continuity: `f` is measurable, and it is bounded on `[ε, 1]`
for each `ε > 0`. The filter `cobounded ℂ ⊓ 𝓟 D` stands for `ζ → ∞` in `D`, uniformly in `D`. -/
@[book "lem:hygf-watson"]
theorem hygf_watson {α : ℂ} (hα : 0 < α.re) {f : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hfb : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t ∈ Set.Icc ε 1, ‖f t‖ ≤ B) {C κ : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (κ * t)) {h : ℕ → ℂ}
    (hf : ∀ N : ℕ, 1 ≤ N → (fun t : ℝ => f t - ∑ n ∈ range N, h n * (t : ℂ) ^ (α + n - 1))
      =O[𝓝[>] 0] fun t : ℝ => t ^ (α.re + N - 1))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ})
      (fun n z => z ^ (-α) * z⁻¹ ^ n)
      (fun z => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t)
      fun n => h n * Complex.Gamma (α + n) := by
  have hne : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ}, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  have hsc := isAsymptoticScale_inv_pow {z : ℂ | |z.arg| ≤ π / 2 - δ}
  refine ⟨⟨fun n => ?_, fun n => (isBigO_refl _ _).mul_isLittleO (hsc.isLittleO_succ n)⟩,
    fun N => ?_⟩
  · filter_upwards [hne, hsc.eventually_ne_zero n] with z hz hz1
    refine mul_ne_zero ?_ hz1
    rw [Complex.cpow_def_of_ne_zero hz]
    exact Complex.exp_ne_zero _
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_watsonError hα hfb hC hf 0
  obtain ⟨K, hK0, hK⟩ := exists_bound_watsonError hα hfb hC hf N
  set c : ℝ := |κ| + 1 with hc
  have hc0 : 0 < c := by positivity
  set σ : ℝ := α.re + N with hσ
  have hσ0 : 0 < σ := by positivity
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hnorm := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left
    (inf_le_left (b := 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ}))
  refine IsBigO.of_bound
    (K * Real.Gamma σ * (Real.sin δ / 2) ^ (-σ) * Real.exp (π * |α.im|)) ?_
  filter_upwards [hne, hnorm.eventually_ge_atTop (2 * c / Real.sin δ),
    mem_inf_of_right (mem_principal_self _)] with z hz hz2 hz3
  have hre := sin_mul_norm_le_re hδ hz3
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [div_le_iff₀ hs] at hz2
  have hzc : Real.sin δ / 2 * ‖z‖ ≤ z.re - c := by linarith
  have hx : c < z.re := by linarith [mul_pos hs hzpos]
  have hz0 : 0 < z.re := hc0.trans hx
  -- the integral of the error
  have i0 : IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * f t) (Set.Ioi 0) := by
    refine (laplace_bound hfm (σ := α.re) hα (K := K₀) (c := c) (fun t ht => ?_) hx).1
    have h1 := hK₀ t ht
    simpa [watsonError] using h1
  have i1 (n : ℕ) : IntegrableOn (fun t : ℝ =>
      h n * (Complex.exp (-(z * t)) * (t : ℂ) ^ (α + n - 1))) (Set.Ioi 0) :=
    (integrableOn_cexp_mul_cpow (p := α + n) (by
      simp only [Complex.add_re, Complex.natCast_re]
      positivity) hz0).const_mul _
  have h1 : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) -
      ∑ n ∈ range N, h n * Complex.Gamma (α + n) * (z ^ (-α) * z⁻¹ ^ n) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * watsonError α f h N t := by
    have h2 : (fun t : ℝ => Complex.exp (-(z * t)) * watsonError α f h N t) = fun t : ℝ =>
        Complex.exp (-(z * t)) * f t -
          ∑ n ∈ range N, h n * (Complex.exp (-(z * t)) * (t : ℂ) ^ (α + n - 1)) := by
      funext t
      rw [watsonError, mul_sub, mul_sum]
      refine congrArg (fun s => Complex.exp (-(z * t)) * f t - s) (sum_congr rfl fun n _ => ?_)
      ring
    rw [h2, integral_sub i0 (integrable_finsetSum _ fun n _ => i1 n),
      integral_finsetSum _ fun n _ => i1 n]
    refine congrArg (fun s => (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) - s)
      (sum_congr rfl fun n _ => ?_)
    rw [integral_const_mul, integral_cexp_mul_cpow (by
      simp only [Complex.add_re, Complex.natCast_re]
      positivity) hz0, neg_add,
      Complex.cpow_add _ _ hz, Complex.cpow_neg z n, Complex.cpow_natCast, inv_pow]
    ring
  rw [h1]
  have h2 := (laplace_bound (aestronglyMeasurable_watsonError hfm N) hσ0 hK hx).2
  refine h2.trans ?_
  have hG : 0 ≤ K * Real.Gamma σ := mul_nonneg hK0 (Real.Gamma_pos_of_pos hσ0).le
  have h3 : (z.re - c) ^ (-σ) ≤ (Real.sin δ / 2) ^ (-σ) * ‖z‖ ^ (-σ) := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hzc (neg_nonpos.2 hσ0.le)
  have h4 : ‖z‖ ^ (-σ) ≤ Real.exp (π * |α.im|) * ‖z ^ (-α) * z⁻¹ ^ N‖ := by
    have h5 := norm_cpow_neg_ge α hz
    have h6 : ‖z‖ ^ (-σ) = ‖z‖ ^ (-α.re) * ‖z‖⁻¹ ^ N := by
      rw [hσ, neg_add, Real.rpow_add hzpos, Real.rpow_neg hzpos.le (N : ℝ), Real.rpow_natCast,
        inv_pow]
    have h7 : ‖z‖ ^ (-α.re) ≤ Real.exp (π * |α.im|) * ‖z ^ (-α)‖ := by
      calc ‖z‖ ^ (-α.re) = Real.exp (π * |α.im|) *
            (‖z‖ ^ (-α.re) * Real.exp (-(π * |α.im|))) := by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    rw [h6, norm_mul, norm_pow, norm_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (by positivity)
  calc K * Real.Gamma σ * (z.re - c) ^ (-σ)
      ≤ K * Real.Gamma σ * ((Real.sin δ / 2) ^ (-σ) * ‖z‖ ^ (-σ)) :=
        mul_le_mul_of_nonneg_left h3 hG
    _ ≤ K * Real.Gamma σ * ((Real.sin δ / 2) ^ (-σ) *
          (Real.exp (π * |α.im|) * ‖z ^ (-α) * z⁻¹ ^ N‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hG
    _ = _ := by ring

end Math3.N23
