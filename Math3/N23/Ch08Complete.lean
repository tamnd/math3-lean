/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.ComplexMGF
import Math3.Core

/-!
# N23 Chapter 8: Completeness for weights with exponential decay

If `∫ exp (c |x|) dμ < ∞` for some `c > 0`, then the moments determine the measure `μ`, and the
polynomials are dense in `L^2(μ)`. The proof uses the moment-generating function, which is
holomorphic in a strip.
-/

namespace Math3.N23

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ## Moments and exponential moments -/

theorem Ioo_subset_interior_integrableExpSet {μ : Measure ℝ} {c : ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) :
    Ioo (-c) c ⊆ interior (integrableExpSet id μ) := by
  refine interior_maximal (fun t ht => ?_) isOpen_Ioo
  have ht' : |t| ≤ c := (abs_lt.2 ⟨ht.1, ht.2⟩).le
  have hc : Continuous fun x : ℝ => Real.exp (t * id x) := by fun_prop
  refine h.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ht' (abs_nonneg x)

theorem integrable_pow_of_exp {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) μ :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (Ioo_subset_interior_integrableExpSet h ⟨by linarith, hc⟩) n

theorem iteratedDeriv_complexMGF_zero {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) (n : ℕ) :
    iteratedDeriv n (complexMGF id μ) 0 = ((∫ x, x ^ n ∂μ : ℝ) : ℂ) := by
  have h0 : (0 : ℂ).re ∈ interior (integrableExpSet id μ) := by
    rw [Complex.zero_re]
    exact Ioo_subset_interior_integrableExpSet h ⟨by linarith, hc⟩
  rw [iteratedDeriv_complexMGF h0, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp

/-- Two finite measures with an exponential moment and with the same moments are equal. -/
theorem ext_of_integral_pow_eq {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {c : ℝ} (hc : 0 < c) (h₁ : Integrable (fun x : ℝ => Real.exp (c * |x|)) ν₁)
    (h₂ : Integrable (fun x : ℝ => Real.exp (c * |x|)) ν₂)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν₁ = ∫ x, x ^ n ∂ν₂) : ν₁ = ν₂ := by
  have hA₁ : AnalyticOnNhd ℂ (complexMGF id ν₁) {z : ℂ | z.re ∈ Ioo (-c) c} := fun z hz =>
    analyticAt_complexMGF (Ioo_subset_interior_integrableExpSet h₁ hz)
  have hA₂ : AnalyticOnNhd ℂ (complexMGF id ν₂) {z : ℂ | z.re ∈ Ioo (-c) c} := fun z hz =>
    analyticAt_complexMGF (Ioo_subset_interior_integrableExpSet h₂ hz)
  have hU : IsPreconnected {z : ℂ | z.re ∈ Ioo (-c) c} :=
    ((convex_Ioo (-c) c).linear_preimage Complex.reLm).isPreconnected
  have h0 : (0 : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (-c) c} := by
    change (0 : ℂ).re ∈ Ioo (-c) c
    rw [Complex.zero_re]
    exact ⟨by linarith, hc⟩
  have hev : complexMGF id ν₁ =ᶠ[𝓝 0] complexMGF id ν₂ := by
    have hp₁ := (hA₁ 0 h0).hasFPowerSeriesAt
    have hp₂ := (hA₂ 0 h0).hasFPowerSeriesAt
    have hs : (fun n : ℕ => iteratedDeriv n (complexMGF id ν₁) 0 / (n.factorial : ℂ)) =
        fun n : ℕ => iteratedDeriv n (complexMGF id ν₂) 0 / (n.factorial : ℂ) := by
      funext n
      rw [iteratedDeriv_complexMGF_zero hc h₁, iteratedDeriv_complexMGF_zero hc h₂, h n]
    rw [hs] at hp₁
    have hp := hp₁.sub hp₂
    rw [sub_self] at hp
    filter_upwards [hp.eventually_eq_zero] with z hz
    exact sub_eq_zero.1 hz
  have heq := hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ hU h0 hev
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  refine heq ?_
  change ((t : ℂ) * Complex.I).re ∈ Ioo (-c) c
  have h1 : ((t : ℂ) * Complex.I).re = 0 := by simp
  rw [h1]
  exact ⟨by linarith, hc⟩

/-! ## A function that is orthogonal to the polynomials -/

theorem memLp_exp_half {μ : Measure ℝ} {c : ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) :
    MemLp (fun x : ℝ => Real.exp (c / 2 * |x|)) 2 μ := by
  have hc : Continuous fun x : ℝ => Real.exp (c / 2 * |x|) := by fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  refine h.congr (ae_of_all _ fun x => ?_)
  change Real.exp (c * |x|) = Real.exp (c / 2 * |x|) ^ 2
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The measure with the density `max g 0` has an exponential moment. -/
theorem integrable_exp_withDensity {μ : Measure ℝ} {c : ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
    Integrable (fun x : ℝ => Real.exp (c / 2 * |x|))
      (μ.withDensity fun x => ((g x).toNNReal : ℝ≥0∞)) := by
  have hm : AEMeasurable (fun x => (g x).toNNReal) μ :=
    hg.aestronglyMeasurable.aemeasurable.real_toNNReal
  rw [integrable_withDensity_iff_integrable_smul₀ hm]
  have hi : Integrable (fun x => |g x| * Real.exp (c / 2 * |x|)) μ :=
    hg.abs.integrable_mul (memLp_exp_half h)
  have hc : Continuous fun x : ℝ => Real.exp (c / 2 * |x|) := by fun_prop
  have hs : AEStronglyMeasurable
      (fun x => ((g x).toNNReal : ℝ) * Real.exp (c / 2 * |x|)) μ :=
    hm.coe_nnreal_real.aestronglyMeasurable.mul hc.aestronglyMeasurable
  refine hi.mono' hs (ae_of_all _ fun x => ?_)
  change ‖((g x).toNNReal : ℝ) * Real.exp (c / 2 * |x|)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.coe_toNNReal',
    abs_of_nonneg (le_max_right _ _)]
  exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le

theorem ae_eq_zero_of_integral_pow_mul_eq_zero {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) {g : ℝ → ℝ} (hg : MemLp g 2 μ)
    (h0 : ∀ n : ℕ, ∫ x, x ^ n * g x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hfin : IsFiniteMeasure μ := by
    have := integrable_pow_of_exp hc h 0
    simp only [pow_zero] at this
    exact (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 this
  have hgi : Integrable g μ := hg.integrable (by norm_num)
  have hm : AEMeasurable g μ := hg.aestronglyMeasurable.aemeasurable
  have hmn : AEMeasurable (fun x => -g x) μ := hm.neg
  have hF₁ : IsFiniteMeasure (μ.withDensity fun x => ((g x).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  have hF₂ : IsFiniteMeasure (μ.withDensity fun x => ((-g x).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal hgi.neg.2
  have he₁ := integrable_exp_withDensity h hg
  have he₂ : Integrable (fun x : ℝ => Real.exp (c / 2 * |x|))
      (μ.withDensity fun x => ((-g x).toNNReal : ℝ≥0∞)) := integrable_exp_withDensity h hg.neg
  have hmom : ∀ n : ℕ, ∫ x, x ^ n ∂(μ.withDensity fun x => ((g x).toNNReal : ℝ≥0∞)) =
      ∫ x, x ^ n ∂(μ.withDensity fun x => ((-g x).toNNReal : ℝ≥0∞)) := by
    intro n
    have hi₁ := integrable_pow_of_exp (half_pos hc) he₁ n
    have hi₂ := integrable_pow_of_exp (half_pos hc) he₂ n
    rw [integrable_withDensity_iff_integrable_smul₀ hm.real_toNNReal] at hi₁
    rw [integrable_withDensity_iff_integrable_smul₀ hmn.real_toNNReal] at hi₂
    rw [integral_withDensity_eq_integral_smul₀ hm.real_toNNReal,
      integral_withDensity_eq_integral_smul₀ hmn.real_toNNReal, ← sub_eq_zero,
      ← integral_sub hi₁ hi₂, ← h0 n]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ((g x).toNNReal : ℝ) * x ^ n - ((-g x).toNNReal : ℝ) * x ^ n = x ^ n * g x
    rw [Real.coe_toNNReal', Real.coe_toNNReal', ← sub_mul, mul_comm]
    congr 1
    rcases le_total 0 (g x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_sub, neg_neg]
  have heq := ext_of_integral_pow_eq (half_pos hc) he₁ he₂ hmom
  have hlt : ∫⁻ x, ((g x).toNNReal : ℝ≥0∞) ∂μ ≠ ∞ := by
    have h1 := measure_ne_top (μ.withDensity fun x => ((g x).toNNReal : ℝ≥0∞)) univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hae := (withDensity_eq_iff hm.real_toNNReal.coe_nnreal_ennreal
    hmn.real_toNNReal.coe_nnreal_ennreal hlt).1 heq
  filter_upwards [hae] with x hx
  have hx' : (g x).toNNReal = (-g x).toNNReal := ENNReal.coe_injective hx
  have hx2 : max (g x) 0 = max (-g x) 0 := by
    rw [← Real.coe_toNNReal', ← Real.coe_toNNReal', hx']
  change g x = 0
  rcases le_total 0 (g x) with h1 | h1
  · rwa [max_eq_left h1, max_eq_right (neg_nonpos.2 h1)] at hx2
  · rw [max_eq_right h1, max_eq_left (neg_nonneg.2 h1)] at hx2
    linarith

/-! ## The complex polynomials in `L^2` -/

theorem memLp_ofReal_pow {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) (n : ℕ) :
    MemLp (fun x : ℝ => (x : ℂ) ^ n) 2 μ := by
  have hcont : Continuous fun x : ℝ => (x : ℂ) ^ n := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  refine (integrable_pow_of_exp hc h (2 * n)).congr (ae_of_all _ fun x => ?_)
  change x ^ (2 * n) = ‖(x : ℂ) ^ n‖ ^ 2
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm n 2, pow_mul, pow_mul,
    sq_abs]

theorem memLp_eval_ofReal {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) (p : Polynomial ℂ) :
    MemLp (fun x : ℝ => p.eval (x : ℂ)) 2 μ := by
  have h1 : (fun x : ℝ => p.eval (x : ℂ)) =
      fun x : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (x : ℂ) ^ i :=
    funext fun x => p.eval_eq_sum_range (x : ℂ)
  rw [h1]
  exact memLp_finsetSum _ fun i _ => (memLp_ofReal_pow hc h i).const_mul _

theorem ae_eq_zero_of_integral_ofReal_pow_mul_eq_zero {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) {g : ℝ → ℂ} (hg : MemLp g 2 μ)
    (h0 : ∀ n : ℕ, ∫ x : ℝ, (x : ℂ) ^ n * g x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hi : ∀ n : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ n * g x) μ := fun n =>
    (memLp_ofReal_pow hc h n).integrable_mul hg
  have hre : (fun x => (g x).re) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_pow_mul_eq_zero hc h (Complex.reCLM.comp_memLp' hg)
      fun n => ?_
    have h1 := Complex.reCLM.integral_comp_comm (hi n)
    rw [h0 n, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change x ^ n * (g x).re = ((x : ℂ) ^ n * g x).re
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have him : (fun x => (g x).im) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_pow_mul_eq_zero hc h (Complex.imCLM.comp_memLp' hg)
      fun n => ?_
    have h1 := Complex.imCLM.integral_comp_comm (hi n)
    rw [h0 n, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change x ^ n * (g x).im = ((x : ℂ) ^ n * g x).im
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

/-- The polynomials as elements of `L^2(μ)`. -/
noncomputable def polyToLp {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) : Polynomial ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun p := (memLp_eval_ofReal hc h p).toLp _
  map_add' p q := (MemLp.toLp_congr _
    ((memLp_eval_ofReal hc h p).add (memLp_eval_ofReal hc h q))
    (ae_of_all _ fun _ => Polynomial.eval_add)).trans (MemLp.toLp_add _ _)
  map_smul' a p := (MemLp.toLp_congr _ ((memLp_eval_ofReal hc h p).const_smul a)
    (ae_of_all _ fun _ => Polynomial.eval_smul _ _ _)).trans (MemLp.toLp_const_smul _ _)

theorem topologicalClosure_range_polyToLp {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) :
    (LinearMap.range (polyToLp hc h)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hzero : (g : ℝ → ℂ) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_ofReal_pow_mul_eq_zero hc h (Lp.memLp g) fun n => ?_
    have h1 := (Submodule.mem_orthogonal _ g).1 hg _
      (LinearMap.mem_range_self (polyToLp hc h) (Polynomial.X ^ n))
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_eval_ofReal hc h (Polynomial.X ^ n)).coeFn_toLp] with x hx
    have hx' : (polyToLp hc h (Polynomial.X ^ n) : ℝ → ℂ) x =
        (Polynomial.X ^ n : Polynomial ℂ).eval (x : ℂ) := hx
    rw [hx', Polynomial.eval_pow, Polynomial.eval_X, RCLike.inner_apply, map_pow,
      Complex.conj_ofReal, mul_comm]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hzero

/-- The polynomials are dense in `L^2(μ)` if `μ` has an exponential moment. -/
theorem exists_polynomial_eLpNorm_sub_le {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x : ℝ => Real.exp (c * |x|)) μ) {f : ℝ → ℂ} (hf : MemLp f 2 μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, MemLp (fun x : ℝ => p.eval (x : ℂ)) 2 μ ∧
      eLpNorm (fun x : ℝ => f x - p.eval (x : ℂ)) 2 μ ≤ ENNReal.ofReal ε := by
  have h1 : hf.toLp f ∈ closure (LinearMap.range (polyToLp hc h) : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_range_polyToLp hc h]
    exact Submodule.mem_top
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := EMetric.mem_closure_iff.1 h1 (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨p, memLp_eval_ofReal hc h p, ?_⟩
  have h2 := Lp.edist_toLp_toLp f (fun x : ℝ => p.eval (x : ℂ)) hf (memLp_eval_ofReal hc h p)
  exact h2.symm.le.trans hp.le

/-- Let `w ≥ 0` be a measurable function on `ℝ`, and let `∫ exp (c |x|) w(x) dx < ∞` for some
`c > 0`. Then the polynomials are dense in `L^2(ℝ, w dx)`: they belong to this space, and for each
`f` in the space, with complex values, and each `ε > 0` there is a polynomial `p` with
`‖f - p‖ ≤ ε`. -/
@[book "thm:opol-complete"]
theorem opol_complete {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {c : ℝ} (hc : 0 < c)
    (hi : Integrable fun x : ℝ => Real.exp (c * |x|) * w x) :
    (∀ p : Polynomial ℂ, MemLp (fun x : ℝ => p.eval (x : ℂ)) 2
      (volume.withDensity fun x => ENNReal.ofReal (w x))) ∧
    ∀ f : ℝ → ℂ, MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (w x)) →
      ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ,
        eLpNorm (fun x : ℝ => f x - p.eval (x : ℂ)) 2
          (volume.withDensity fun x => ENNReal.ofReal (w x)) ≤ ENNReal.ofReal ε := by
  have h : Integrable (fun x : ℝ => Real.exp (c * |x|))
      (volume.withDensity fun x => ENNReal.ofReal (w x)) := by
    refine (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).2 (hi.congr (ae_of_all _ fun x => ?_))
    change Real.exp (c * |x|) * w x = (ENNReal.ofReal (w x)).toReal * Real.exp (c * |x|)
    rw [ENNReal.toReal_ofReal (hw0 x), mul_comm]
  refine ⟨fun p => memLp_eval_ofReal hc h p, fun f hf ε hε => ?_⟩
  obtain ⟨p, -, hp⟩ := exists_polynomial_eLpNorm_sub_le hc h hf hε
  exact ⟨p, hp⟩

end Math3.N23
