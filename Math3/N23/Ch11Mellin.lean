/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Algebra.Order.UpperLower
import Math3.Core

/-!
# N23 Chapter 11: The Mellin transform and the Hankel transform

The statements of Chapter 11 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: the Mellin transform with its fundamental strip, its convergence and holomorphy, the
inversion theorem, and the transform of a harmonic sum. The transform is `mellin` of Mathlib, and
the inversion theorem rests on `mellinInv_mellin_eq`.

The poles that an expansion of the function gives to its transform are in `Math3.N23.Ch11Direct`,
Parseval's formula is in `Math3.N23.Ch11Parseval`, the Hankel transform with Lipschitz's integral is
in `Math3.N23.Ch11Hankel`, and the integral for the disc is in `Math3.N23.Ch11Disc`.

Not stated here: the converse, which gives an expansion from the poles, the sum over divisors,
Ramanujan's master theorem, and Plancherel's theorem for the Hankel transform.
The handbook gives the reasons.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Asymptotics

/-! ## The transform and its strip -/

/-- Let `f` be locally integrable on `(0, ∞)`. Its *Mellin transform* is
`f^*(s) = ∫_0^∞ f(x) x^{s-1} dx` at each `s` where the integral converges absolutely. This is
`mellin` of Mathlib, and the absolute convergence at `s` is `MellinConvergent f s`. The formula of
the book is `mellinTransform_eq`.

Partial: This is the transform. The fundamental strip is left out here, it is `fundamentalStrip`. -/
@[book "def:melh-transform"]
noncomputable def mellinTransform (f : ℝ → ℂ) : ℂ → ℂ := mellin f

/-- The transform as an integral. -/
theorem mellinTransform_eq (f : ℝ → ℂ) (s : ℂ) :
    mellinTransform f s = ∫ x : ℝ in Ioi 0, f x * (x : ℂ) ^ (s - 1) := by
  simp only [mellinTransform, mellin, smul_eq_mul, mul_comm]

/-- The *fundamental strip* of `f`: the largest open strip `a < Re s < b` such that the integral
converges absolutely at all its points. It is empty if there is no such strip. That it contains each
strip of this kind is `subset_fundamentalStrip`, and that it is a strip is
`ordConnected_fundamentalStrip` with `isOpen_interior`.

Partial: This is the fundamental strip. The transform is left out here, it is `mellinTransform`. -/
@[book "def:melh-transform"]
def fundamentalStrip (f : ℝ → ℂ) : Set ℂ :=
  {s | s.re ∈ interior {σ : ℝ | MellinConvergent f σ}}

/-- The convergence depends only on the real part. -/
theorem mellinConvergent_iff_norm {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {s : ℂ} :
    MellinConvergent f s ↔ IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * ‖f x‖) (Ioi 0) :=
  mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf.aestronglyMeasurable

/-- The convergence at `s` is the convergence at the real part of `s`. -/
theorem mellinConvergent_re_iff {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {s : ℂ} :
    MellinConvergent f (s.re : ℂ) ↔ MellinConvergent f s := by
  rw [mellinConvergent_iff_norm hf, mellinConvergent_iff_norm hf, Complex.ofReal_re]

/-- The powers with exponents between `a` and `b` are at most the sum of the two powers. -/
theorem rpow_le_rpow_add_rpow {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h1 : a ≤ c) (h2 : c ≤ b) :
    x ^ c ≤ x ^ a + x ^ b := by
  have ha := Real.rpow_nonneg hx.le a
  have hb := Real.rpow_nonneg hx.le b
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx h h1]
  · linarith [Real.rpow_le_rpow_of_exponent_le h h2]

/-- The common bound of the integrands on a closed strip. -/
theorem integrableOn_rpow_add_rpow_mul_norm {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0))
    {a b : ℝ} (ha : MellinConvergent f a) (hb : MellinConvergent f b) :
    IntegrableOn (fun x : ℝ => (x ^ (a - 1) + x ^ (b - 1)) * ‖f x‖) (Ioi 0) := by
  rw [mellinConvergent_iff_norm hf, Complex.ofReal_re] at ha hb
  simpa only [add_mul] using! ha.add hb

/-- The bound of the integrand on a closed strip. -/
theorem norm_cpow_smul_le {f : ℝ → ℂ} {a b x : ℝ} (hx : 0 < x) {s : ℂ} (h1 : a ≤ s.re)
    (h2 : s.re ≤ b) :
    ‖(x : ℂ) ^ (s - 1) • f x‖ ≤ (x ^ (a - 1) + x ^ (b - 1)) * ‖f x‖ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_add_rpow hx (by linarith) (by linarith)) (norm_nonneg _)

/-- If the integral converges absolutely at two points, it does so in the closed strip between
them. -/
theorem MellinConvergent.of_re_mem_Icc {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {a b : ℝ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) {s : ℂ} (hs : s.re ∈ Icc a b) :
    MellinConvergent f s := by
  refine (integrableOn_rpow_add_rpow_mul_norm hf ha hb).mono' ?_ ?_
  · have hc : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x hx =>
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))
    exact (hc.aestronglyMeasurable measurableSet_Ioi).smul hf.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_cpow_smul_le hx hs.1 hs.2

/-- The real parts of the points of the fundamental strip form an interval. -/
theorem ordConnected_fundamentalStrip {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) :
    (interior {σ : ℝ | MellinConvergent f σ}).OrdConnected := by
  refine OrdConnected.interior ⟨fun a ha b hb c hc => ?_⟩
  exact MellinConvergent.of_re_mem_Icc hf ha hb (by simpa using hc)

/-- The integral converges absolutely at each point of the fundamental strip. -/
theorem mellinConvergent_of_mem_fundamentalStrip {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) {s : ℂ} (hs : s ∈ fundamentalStrip f) :
    MellinConvergent f s :=
  (mellinConvergent_re_iff hf).1 (interior_subset hs)

/-- An open strip with absolute convergence at each point is a part of the fundamental strip. -/
theorem subset_fundamentalStrip {f : ℝ → ℂ} {a b : EReal}
    (h : ∀ s : ℂ, a < (s.re : EReal) → (s.re : EReal) < b → MellinConvergent f s) :
    {s : ℂ | a < (s.re : EReal) ∧ (s.re : EReal) < b} ⊆ fundamentalStrip f := by
  intro s hs
  have ho : IsOpen {σ : ℝ | a < (σ : EReal) ∧ (σ : EReal) < b} :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).inter
      (isOpen_lt continuous_coe_real_ereal continuous_const)
  refine mem_interior.2 ⟨_, fun σ hσ => ?_, ho, hs⟩
  exact h σ (by simpa using hσ.1) (by simpa using hσ.2)

/-! ## Convergence and holomorphy -/

/-- **Convergence and holomorphy**, part 1. Let `f` be locally integrable on `(0, ∞)`. Let `a < b`
be real numbers with `f(x) = O(x^{-a})` as `x → 0+` and `f(x) = O(x^{-b})` as `x → ∞`. Then the
integral of the Mellin transform converges absolutely for `a < Re s < b`.

Partial: This is part 1 of the proposition. Part 2 is left out here: the derivative is
`melh_strip_hasDerivAt`, and the bound is `melh_strip_bounded`. -/
@[book "prop:melh-strip"]
theorem melh_strip_convergent {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {a b : ℝ}
    (h0 : f =O[𝓝[>] 0] fun x => x ^ (-a)) (htop : f =O[atTop] fun x => x ^ (-b)) {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) : MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow hf htop hb h0 ha

/-- The logarithm is small against each power. -/
theorem abs_log_le_rpow_add_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    |Real.log x| ≤ (x ^ ε + x ^ (-ε)) / ε := by
  have h1 := Real.log_le_rpow_div hx.le hε
  have h2 := Real.neg_rpow_div_le_log hx.le hε
  have h3 : 0 ≤ x ^ ε / ε := div_nonneg (Real.rpow_nonneg hx.le _) hε.le
  have h4 : 0 ≤ x ^ (-ε) / ε := div_nonneg (Real.rpow_nonneg hx.le _) hε.le
  rw [neg_div] at h2
  rw [add_div, abs_le]
  constructor <;> linarith

/-- **Convergence and holomorphy**, part 2, the derivative. On the fundamental strip `f^*` is
holomorphic, with `(f^*)'(s) = ∫_0^∞ f(x) ln x x^{s-1} dx`. The last integral converges
absolutely.

Partial: This is the derivative in part 2 of the proposition. Two claims are left out here: part 1
is `melh_strip_convergent`, and the bound in part 2 is `melh_strip_bounded`. -/
@[book "prop:melh-strip"]
theorem melh_strip_hasDerivAt {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {s : ℂ}
    (hs : s ∈ fundamentalStrip f) :
    MellinConvergent (fun x => f x * (Real.log x : ℂ)) s ∧
      HasDerivAt (mellinTransform f) (mellinTransform (fun x => f x * (Real.log x : ℂ)) s) s := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hs)
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ a < s.re - 2 * ε ∧ s.re + 2 * ε < b := by
    refine ⟨min (s.re - a) (b - s.re) / 3, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2)
      linarith
    · have := min_le_left (s.re - a) (b - s.re)
      have := lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2)
      linarith
    · have := min_le_right (s.re - a) (b - s.re)
      have := lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2)
      linarith
  have c1 : MellinConvergent f ((s.re - 2 * ε : ℝ) : ℂ) := hsub ⟨h1, by linarith⟩
  have c2 : MellinConvergent f ((s.re + 2 * ε : ℝ) : ℂ) := hsub ⟨by linarith, h2⟩
  have c3 : MellinConvergent f ((s.re : ℝ) : ℂ) := hsub hab
  have hmeas (z : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (z - 1) • f x)
      (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (continuousOn_of_forall_continuousAt fun x hx =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))) measurableSet_Ioi).smul
      hf.aestronglyMeasurable
  have hlog : AEStronglyMeasurable (fun x : ℝ => (Real.log x : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable
  have hbound : IntegrableOn (fun x : ℝ =>
      1 / ε * ((x ^ ((s.re - 2 * ε) - 1) + x ^ ((s.re + 2 * ε) - 1)) * ‖f x‖ +
        2 * (x ^ (s.re - 1) * ‖f x‖))) (Ioi 0) := by
    have c4 := (mellinConvergent_iff_norm hf).1 c3
    rw [Complex.ofReal_re] at c4
    exact ((integrableOn_rpow_add_rpow_mul_norm hf c1 c2).add (c4.const_mul 2)).const_mul _
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (x : ℝ) => (x : ℂ) ^ (z - 1) • f x)
    (F' := fun (z : ℂ) (x : ℝ) => (x : ℂ) ^ (z - 1) • (f x * (Real.log x : ℂ)))
    (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall hmeas) ((mellinConvergent_re_iff hf).1 c3) ?_ ?_ hbound ?_
  · refine ((hmeas s).mul hlog).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, smul_eq_mul]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx' : (0 : ℝ) < x := hx
    have hz' : |z.re - s.re| < ε := by
      have h3 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h3
      exact h3.trans_lt (by simpa [dist_eq_norm] using hz)
    rw [abs_lt] at hz'
    have h4 := rpow_le_rpow_add_rpow hx' (a := s.re - ε - 1) (b := s.re + ε - 1)
      (c := z.re - 1) (by linarith) (by linarith)
    have h5 := abs_log_le_rpow_add_rpow hx' hε
    rw [norm_smul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
    have e1 : x ^ (s.re - ε - 1) * x ^ ε = x ^ (s.re - 1) := by
      rw [← Real.rpow_add hx']
      congr 1
      ring
    have e2 : x ^ (s.re - ε - 1) * x ^ (-ε) = x ^ (s.re - 2 * ε - 1) := by
      rw [← Real.rpow_add hx']
      congr 1
      ring
    have e3 : x ^ (s.re + ε - 1) * x ^ ε = x ^ (s.re + 2 * ε - 1) := by
      rw [← Real.rpow_add hx']
      congr 1
      ring
    have e4 : x ^ (s.re + ε - 1) * x ^ (-ε) = x ^ (s.re - 1) := by
      rw [← Real.rpow_add hx']
      congr 1
      ring
    calc x ^ (z.re - 1) * (‖f x‖ * |Real.log x|)
        = x ^ (z.re - 1) * |Real.log x| * ‖f x‖ := by ring
      _ ≤ (x ^ (s.re - ε - 1) + x ^ (s.re + ε - 1)) * ((x ^ ε + x ^ (-ε)) / ε) * ‖f x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul h4 h5 (abs_nonneg _) (add_nonneg (Real.rpow_nonneg hx'.le _)
            (Real.rpow_nonneg hx'.le _))
      _ = 1 / ε * ((x ^ (s.re - ε - 1) * x ^ (-ε) + x ^ (s.re + ε - 1) * x ^ ε +
            (x ^ (s.re - ε - 1) * x ^ ε + x ^ (s.re + ε - 1) * x ^ (-ε))) * ‖f x‖) := by
          ring
      _ = _ := by
          rw [e1, e2, e3, e4]
          ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hx)
    have h3 := (((hasDerivAt_id z).sub_const 1).const_cpow (Or.inl hx')).smul_const (f x)
    refine h3.congr_deriv ?_
    rw [Complex.ofReal_log (le_of_lt hx)]
    simp only [id, smul_eq_mul]
    ring

/-- **Convergence and holomorphy**, part 2, the bound. On each closed strip `σ₁ ≤ Re s ≤ σ₂` inside
the fundamental strip `f^*` is bounded.

Partial: This is the bound in part 2 of the proposition. Two claims are left out here: part 1 is
`melh_strip_convergent`, and the derivative in part 2 is `melh_strip_hasDerivAt`. -/
@[book "prop:melh-strip"]
theorem melh_strip_bounded {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {σ₁ σ₂ : ℝ}
    (h1 : (σ₁ : ℂ) ∈ fundamentalStrip f) (h2 : (σ₂ : ℂ) ∈ fundamentalStrip f) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖mellinTransform f s‖ ≤ C := by
  refine ⟨_, fun s hs1 hs2 => norm_integral_le_of_norm_le
    (integrableOn_rpow_add_rpow_mul_norm hf (mellinConvergent_of_mem_fundamentalStrip hf h1)
      (mellinConvergent_of_mem_fundamentalStrip hf h2)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_cpow_smul_le hx hs1 hs2

/-! ## The inversion theorem -/

/-- The transform is continuous on a vertical line of absolute convergence. -/
theorem continuous_mellin_vertical {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {c : ℝ}
    (hc : MellinConvergent f c) : Continuous fun t : ℝ => mellin f (c + t * Complex.I) := by
  have hre (t : ℝ) : (c + t * Complex.I : ℂ).re = c := by simp
  refine continuous_of_dominated (fun t => ?_) (fun t => ?_)
    (integrableOn_rpow_add_rpow_mul_norm hf hc hc) ?_
  · exact ((mellinConvergent_re_iff hf).1 (by rwa [hre])).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_cpow_smul_le hx (hre t).ge (hre t).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine Continuous.smul (Continuous.const_cpow (by fun_prop) (Or.inl ?_)) continuous_const
    exact Complex.ofReal_ne_zero.2 (ne_of_gt hx)

/-- **Mellin inversion theorem.** Let `c` be real. Let `f` be continuous on `(0, ∞)` with
`∫_0^∞ |f(x)| x^{c-1} dx < ∞`, and let `∫ |f^*(c + it)| dt < ∞`. Then for every `x > 0`
`f(x) = 1 / (2πi) ∫ f^*(s) x^{-s} ds` along the line `Re s = c`. With `s = c + it` and `ds = i dt`
the integral over the line is an integral over `t`. -/
@[book "thm:melh-inversion"]
theorem melh_inversion {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {c : ℝ}
    (hc : IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (c - 1)) (Ioi 0))
    (hF : Integrable fun t : ℝ => ‖mellinTransform f (c + t * Complex.I)‖) {x : ℝ}
    (hx : 0 < x) :
    f x = 1 / (2 * Real.pi * Complex.I) *
      ∫ t : ℝ, mellinTransform f (c + t * Complex.I) * (x : ℂ) ^ (-(c + t * Complex.I)) *
        Complex.I := by
  have h1 : MellinConvergent f c := by
    rw [mellinConvergent_iff_norm (hf.locallyIntegrableOn measurableSet_Ioi), Complex.ofReal_re]
    simpa only [mul_comm] using hc
  have hFm := (continuous_mellin_vertical (hf.locallyIntegrableOn measurableSet_Ioi) h1)
  have h2 := mellinInv_mellin_eq c f hx h1
    ((integrable_norm_iff hFm.aestronglyMeasurable).1 hF)
    (hf.continuousAt (Ioi_mem_nhds hx))
  rw [← h2, mellinInv, integral_mul_const, Complex.real_smul]
  simp only [mellinTransform, smul_eq_mul]
  have h3 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h4 : ∫ t : ℝ, (x : ℂ) ^ (-(c + t * Complex.I)) * mellin f (c + t * Complex.I) =
      ∫ t : ℝ, mellin f (c + t * Complex.I) * (x : ℂ) ^ (-(c + t * Complex.I)) := by
    simp only [mul_comm]
  rw [h4]
  generalize (∫ t : ℝ, mellin f (c + t * Complex.I) * (x : ℂ) ^ (-(c + t * Complex.I))) = J
  have hI := Complex.I_ne_zero
  push_cast
  field_simp

/-! ## Harmonic sums -/

/-- A series of integrable functions with a finite sum of the norms converges absolutely almost
everywhere, and its sum is integrable. -/
theorem ae_summable_norm_and_integrable_tsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] {F : ι → α → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    (∀ᵐ a ∂μ, Summable fun i => ‖F i a‖) ∧ Integrable (fun a => ∑' i, F i a) μ := by
  have h1 (i : ι) : ‖(hF i).toL1 (F i)‖ₑ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
    rw [← ofReal_norm, L1.norm_of_fun_eq_integral_norm]
  have h2 : ∑' i, ‖(hF i).toL1 (F i)‖ₑ ≠ ⊤ := by
    simp only [h1]
    exact hs.tsum_ofReal_ne_top
  have h3 : ∀ᵐ a ∂μ, ∀ i, (hF i).toL1 (F i) a = F i a :=
    ae_all_iff.2 fun i => (hF i).coeFn_toL1
  constructor
  · refine summable_norm_of_tsum_eLpNorm_ne_top le_rfl (p := 1) ?_
    have h4 (i : ι) : eLpNorm (F i) 1 μ = ‖(hF i).toL1 (F i)‖ₑ := by
      rw [h1, eLpNorm_one_eq_lintegral_eNorm (hF i).1,
        ofReal_integral_norm_eq_lintegral_eNorm (hF i)]
    simpa only [h4] using h2
  · refine (L1.integrable_coeFn (∑' i, (hF i).toL1 (F i))).congr ?_
    filter_upwards [Lp.coeFn_tsum h2, h3] with a h4 h5
    rw [h4]
    exact tsum_congr h5

/-- The *harmonic sum* `G(x) = ∑_k λ_k g(μ_k x)` with the base function `g`, the amplitudes `λ_k`
and the frequencies `μ_k`. -/
noncomputable def harmonicSum {ι : Type*} (g : ℝ → ℂ) (l : ι → ℂ) (m : ι → ℝ) (x : ℝ) : ℂ :=
  ∑' k, l k * g (m k * x)

section HarmonicSum

variable {ι : Type*} {g : ℝ → ℂ} {l : ι → ℂ} {m : ι → ℝ} {σ : ℝ}

/-- **Transform of a harmonic sum**, part 1. Let `g` be locally integrable on `(0, ∞)`, let the
index set be finite or countable, let `μ_k > 0`, and let `σ` be a real number with
`∫_0^∞ |g(x)| x^{σ-1} dx < ∞` and `∑_k |λ_k| μ_k^{-σ} < ∞`. The series `G(x) = ∑_k λ_k g(μ_k x)`
converges absolutely for almost every `x > 0`, and `G^*(s)` converges absolutely for `Re s = σ`.
There `G^*(s) = Λ(s) g^*(s)` with `Λ(s) = ∑_k λ_k μ_k^{-s}`.

Partial: This is part 1 of the theorem. Part 2 is `melh_harmonic_continuous`. -/
@[book "thm:melh-harmonic"]
theorem melh_harmonic [Countable ι] (hg : LocallyIntegrableOn g (Ioi 0)) (hm : ∀ k, 0 < m k)
    (hc : IntegrableOn (fun x : ℝ => ‖g x‖ * x ^ (σ - 1)) (Ioi 0))
    (hs : Summable fun k => ‖l k‖ * m k ^ (-σ)) :
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), Summable fun k => ‖l k * g (m k * x)‖) ∧
      ∀ s : ℂ, s.re = σ → MellinConvergent (harmonicSum g l m) s ∧
        (Summable fun k => ‖l k * (m k : ℂ) ^ (-s)‖) ∧
        mellinTransform (harmonicSum g l m) s =
          (∑' k, l k * (m k : ℂ) ^ (-s)) * mellinTransform g s := by
  have key (s : ℂ) (hsσ : s.re = σ) : MellinConvergent g s := by
    rw [mellinConvergent_iff_norm hg, hsσ]
    simpa only [mul_comm] using hc
  have hconv (s : ℂ) (hsσ : s.re = σ) (k : ι) :
      Integrable (fun x : ℝ => (x : ℂ) ^ (s - 1) • (l k * g (m k * x)))
        (volume.restrict (Ioi 0)) :=
    ((MellinConvergent.comp_mul_left (hm k)).2 (key s hsσ)).const_smul (l k)
  have hnorm (s : ℂ) (hsσ : s.re = σ) (k : ι) :
      ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • (l k * g (m k * x))‖ =
        ‖l k‖ * m k ^ (-σ) * ∫ x : ℝ in Ioi 0, x ^ (σ - 1) * ‖g x‖ := by
    have h1 : ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • (l k * g (m k * x))‖ =
        ∫ x : ℝ in Ioi 0, ‖l k‖ * m k ^ (1 - σ) *
          (fun y : ℝ => y ^ (σ - 1) * ‖g y‖) (m k * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : (0 : ℝ) < x := hx
      simp only
      rw [norm_smul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re,
        Complex.one_re, hsσ, Real.mul_rpow (hm k).le hx'.le]
      have h2 : m k ^ (1 - σ) * m k ^ (σ - 1) = 1 := by
        rw [← Real.rpow_add (hm k), show 1 - σ + (σ - 1) = 0 by ring, Real.rpow_zero]
      linear_combination -(x ^ (σ - 1) * ‖l k‖ * ‖g (m k * x)‖) * h2
    rw [h1, integral_const_mul, integral_comp_mul_left_Ioi (fun y : ℝ => y ^ (σ - 1) * ‖g y‖) 0
      (hm k), mul_zero, smul_eq_mul, ← mul_assoc, mul_assoc ‖l k‖]
    congr 2
    rw [← Real.rpow_neg_one, ← Real.rpow_add (hm k)]
    congr 1
    ring
  have hsum (s : ℂ) (hsσ : s.re = σ) :
      Summable fun k => ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • (l k * g (m k * x))‖ := by
    simp only [hnorm s hsσ]
    exact hs.mul_right _
  constructor
  · have h1 := (ae_summable_norm_and_integrable_tsum (hconv σ (Complex.ofReal_re σ))
      (hsum σ (Complex.ofReal_re σ))).1
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have h2 : ‖(x : ℂ) ^ ((σ : ℂ) - 1)‖ ≠ 0 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      exact (Real.rpow_pos_of_pos hx0 _).ne'
    simp only [norm_smul] at hx
    exact (summable_mul_left_iff h2).1 hx
  · intro s hsσ
    have e (x : ℝ) : (x : ℂ) ^ (s - 1) • harmonicSum g l m x =
        ∑' k, (x : ℂ) ^ (s - 1) • (l k * g (m k * x)) := by
      simp only [harmonicSum, smul_eq_mul]
      exact tsum_mul_left.symm
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (ae_summable_norm_and_integrable_tsum (hconv s hsσ) (hsum s hsσ)).2
      simpa only [MellinConvergent, IntegrableOn, e] using h1
    · refine hs.congr fun k => ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hm k), Complex.neg_re, hsσ]
    · have h1 := integral_tsum_of_summable_integral_norm (hconv s hsσ) (hsum s hsσ)
      rw [mellinTransform, mellin]
      simp only [e]
      rw [← h1, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      have h2 := mellin_comp_mul_left g s (hm k)
      have h3 := mellin_const_smul (fun x => g (m k * x)) s (l k)
      simp only [smul_eq_mul] at h2 h3
      rw [h2] at h3
      rw [mellinTransform, mul_assoc, ← h3, mellin]

/-- **Transform of a harmonic sum**, part 2. If `g` is also continuous with
`|g(x)| ≤ C x^{-σ}` for all `x > 0`, then the series converges absolutely for every `x > 0`, and `G`
is continuous.

Partial: This is part 2 of the theorem. Part 1 is `melh_harmonic`. -/
@[book "thm:melh-harmonic"]
theorem melh_harmonic_continuous (hm : ∀ k, 0 < m k)
    (hs : Summable fun k => ‖l k‖ * m k ^ (-σ)) (hg : ContinuousOn g (Ioi 0)) {C : ℝ}
    (hC : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ C * x ^ (-σ)) :
    (∀ x : ℝ, 0 < x → Summable fun k => ‖l k * g (m k * x)‖) ∧
      ContinuousOn (harmonicSum g l m) (Ioi 0) := by
  have hb (k : ι) {x : ℝ} (hx : 0 < x) :
      ‖l k * g (m k * x)‖ ≤ ‖l k‖ * m k ^ (-σ) * (C * x ^ (-σ)) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hC _ (mul_pos (hm k) hx)) (norm_nonneg _)).trans ?_
    rw [Real.mul_rpow (hm k).le hx.le]
    exact le_of_eq (by ring)
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 1 one_pos)
    rwa [Real.one_rpow, mul_one] at h1
  refine ⟨fun x hx => Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hb k hx)
    (hs.mul_right _), fun x hx => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have h1 : ContinuousOn (harmonicSum g l m) (Ioo (x / 2) (2 * x)) := by
    refine continuousOn_tsum (u := fun k => ‖l k‖ * m k ^ (-σ) *
      (C * ((x / 2) ^ (-σ) + (2 * x) ^ (-σ)))) (fun k => ?_) (hs.mul_right _) fun k y hy => ?_
    · refine continuousOn_const.mul (hg.comp (continuousOn_const.mul continuousOn_id) ?_)
      exact fun y hy => mul_pos (hm k) ((half_pos hx').trans hy.1)
    · have hy0 : 0 < y := (half_pos hx').trans hy.1
      refine (hb k hy0).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hm k).le _))
      have h2 := Real.rpow_nonneg (half_pos hx').le (-σ)
      have h3 := Real.rpow_nonneg (mul_pos two_pos hx').le (-σ)
      rcases le_total 0 (-σ) with h | h
      · linarith [Real.rpow_le_rpow hy0.le hy.2.le h]
      · linarith [Real.rpow_le_rpow_of_nonpos (half_pos hx') hy.1.le h]
  exact (h1.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt

end HarmonicSum

end Math3.N23
