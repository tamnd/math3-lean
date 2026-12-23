/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Math3.P1.Ch05DiscreteDistributions
import Math3.P1.Ch06ContinuousDistributions
import Math3.Core

/-!
# P1 Chapter 11: The central limit theorem

This module states and proves the results of Chapter 11 of the volume P1.

* `cltStandardizedSum` is the standardized sum `Zₙ = (Sₙ - nμ) / (σ √n)` of a sequence of random
  variables. Convergence in distribution is Mathlib's `TendstoInDistribution`, the weak
  convergence of the laws, and the standard normal law is `gaussianReal 0 1`, with the
  distribution function `clPhi` of Chapter 6.
* Pólya's theorem: pointwise convergence of distribution functions to a continuous limit is
  uniform. Affine maps with converging coefficients keep convergence in distribution.
* The theorem of de Moivre and Laplace, in the local form (from Stirling's formula) and in the
  integral form, and the normal approximation with the continuity correction.
* The Galton board as a function of the paths of the balls.
* The continuity theorem for moment generating functions, proved with Prokhorov's theorem and
  the uniqueness of the law with a given mgf near 0. The limit of `(1 + cₙ / n)ⁿ`.
* The central limit theorem, in the mgf form and in the general form, from Mathlib's
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`, with uniform convergence of
  the distribution functions.
* Confidence intervals, and the part of the Berry-Esseen bound that follows from the chapter.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The standardized sum -/

/-- **Definition (the standardized sum).** Let `X₁, X₂, …` be i.i.d. with the mean `μ` and the
variance `σ² ∈ (0, ∞)`, and let `Sₙ = X₁ + ⋯ + Xₙ`. The standardized sum is
`Zₙ = (Sₙ - nμ) / (σ √n) = √n (X̄ₙ - μ) / σ`.

In Lean: the sequence is `X 0, X 1, …`, so `Sₙ` is the sum of `X k` for `k < n`. The numbers `μ`
and `σ` are parameters; the theorems below ask that they are the mean and the standard
deviation. -/
@[book "def:standardized-sum"]
noncomputable def cltStandardizedSum (X : ℕ → Ω → ℝ) (μ σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range n, X k ω - n * μ) / (σ * √n)

omit [MeasurableSpace Ω] in
/-- The two forms of the standardized sum agree: `(Sₙ - nμ) / (σ √n) = √n (X̄ₙ - μ) / σ` for
`n ≥ 1`. -/
theorem cltStandardizedSum_eq_mean (X : ℕ → Ω → ℝ) (μ σ : ℝ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    cltStandardizedSum X μ σ n ω = √n * ((∑ k ∈ range n, X k ω) / n - μ) / σ := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  rw [cltStandardizedSum]
  by_cases hσ : σ = 0
  · simp [hσ]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

/-! ### Pólya's theorem -/

/-- **Proposition (Pólya's theorem).** Let `F₁, F₂, …` and `F` be distribution functions.
Suppose that `F` is continuous and that `Fₙ(x) → F(x)` for each real `x`. Then
`sup_x |Fₙ(x) - F(x)| → 0`.

In Lean: a distribution function is a nondecreasing function with the limits 0 at `-∞` and 1 at
`+∞` (right continuity is not used). The supremum tends to 0 when the convergence is uniform,
`TendstoUniformly`. -/
@[book "prop:clt-polya"]
theorem clt_polya {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hFm : ∀ n, Monotone (F n))
    (hF0 : ∀ n, Tendsto (F n) atBot (𝓝 0)) (hF1 : ∀ n, Tendsto (F n) atTop (𝓝 1))
    (hGm : Monotone G) (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hG : Continuous G) (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    TendstoUniformly F G atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set e := ε / 3 with he
  have he0 : 0 < e := by positivity
  have hFle : ∀ n x, F n x ≤ 1 := fun n x => (hFm n).ge_of_tendsto (hF1 n) x
  have hFge : ∀ n x, 0 ≤ F n x := fun n x => (hFm n).le_of_tendsto (hF0 n) x
  have hGle : ∀ x, G x ≤ 1 := fun x => hGm.ge_of_tendsto hG1 x
  have hGge : ∀ x, 0 ≤ G x := fun x => hGm.le_of_tendsto hG0 x
  obtain ⟨a, ha⟩ : ∃ a, G a < e := (hG0.eventually (gt_mem_nhds he0)).exists
  obtain ⟨b, hb, hab⟩ : ∃ b, 1 - e < G b ∧ a ≤ b :=
    ((hG1.eventually (lt_mem_nhds (by linarith))).and (eventually_ge_atTop a)).exists
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := a - 1) (b := b + 1)).uniformContinuousOn_of_continuous
      hG.continuousOn) e he0
  set w := min (δ / 2) 1 with hw
  have hw0 : 0 < w := by positivity
  have hwδ : w < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hw1 : w ≤ 1 := min_le_right _ _
  set m := ⌈(b - a) / w⌉₊ with hm
  set y : ℕ → ℝ := fun j => a + j * w with hy
  have hev : ∀ᶠ n in atTop, (∀ j ∈ range (m + 2), |F n (y j) - G (y j)| < e) ∧
      |F n b - G b| < e := by
    refine ((eventually_all_finset _).2 fun j _ => ?_).and ?_
    · have := (h (y j)).sub_const (G (y j))
      rw [sub_self] at this
      simpa using this.abs.eventually (gt_mem_nhds he0)
    · have := (h b).sub_const (G b)
      rw [sub_self] at this
      simpa using this.abs.eventually (gt_mem_nhds he0)
  filter_upwards [hev] with n ⟨hgrid, hbn⟩ x
  rw [Real.dist_eq, abs_sub_comm]
  have ha0 := hgrid 0 (by simp)
  simp only [hy, CharP.cast_eq_zero, zero_mul, add_zero] at ha0
  rcases lt_or_ge x a with hxa | hxa
  · have h1 := hFm n hxa.le
    have h2 := hGm hxa.le
    have h3 := hGge x
    have h4 := hFge n x
    rw [abs_lt] at ha0 ⊢
    constructor <;> linarith
  rcases lt_or_ge b x with hxb | hxb
  · have h1 := hFm n hxb.le
    have h2 := hGm hxb.le
    have h3 := hFle n x
    have h4 := hGle x
    rw [abs_lt] at hbn ⊢
    constructor <;> linarith
  -- `x` lies in `[a, b]`
  set j := ⌊(x - a) / w⌋₊ with hj
  have hxa' : 0 ≤ (x - a) / w := div_nonneg (by linarith) hw0.le
  have hj1 : (j : ℝ) ≤ (x - a) / w := Nat.floor_le hxa'
  have hj2 : (x - a) / w < j + 1 := Nat.lt_floor_add_one _
  have hjm : j ≤ m := by
    refine Nat.floor_le_of_le ?_
    calc (x - a) / w ≤ (b - a) / w := by gcongr
      _ ≤ m := Nat.le_ceil _
  have hyj : y j ≤ x := by
    simp only [hy]
    have := (le_div_iff₀ hw0).1 hj1
    linarith
  have hyj1 : x < y (j + 1) := by
    simp only [hy]
    push_cast
    have := (div_lt_iff₀ hw0).1 hj2
    linarith
  have hyj1' : y (j + 1) ≤ x + w := by
    simp only [hy]
    push_cast
    have := (le_div_iff₀ hw0).1 hj1
    linarith
  have hyja : a ≤ y j := by
    simp only [hy]
    have : (0 : ℝ) ≤ j * w := by positivity
    linarith
  have hyy : y (j + 1) = y j + w := by
    simp only [hy]
    push_cast
    ring
  have hgj := hgrid j (by simp; omega)
  have hgj1 := hgrid (j + 1) (by simp; omega)
  have hc1 : dist (G (y (j + 1))) (G x) < e :=
    hUC _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hc2 : dist (G x) (G (y j)) < e :=
    hUC _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at hc1 hc2
  have h1 := hFm n hyj
  have h2 := hFm n hyj1.le
  rw [abs_lt] at hgj hgj1 hc1 hc2 ⊢
  constructor <;> linarith

/-! ### Affine changes -/

/-- **Proposition (affine changes keep convergence in distribution).** Let `Zₙ → Z` in
distribution. Let `aₙ → a` and `bₙ → b` be real numbers with `aₙ > 0` and `a > 0`. Then
`aₙ Zₙ + bₙ → a Z + b` in distribution.

In Lean: the `Zₙ` live on one space `Ω` with the probability `P`, and `Z` on a second space.
The signs of `aₙ` and `a` play no role, so the Lean form drops them. The proof is Slutsky's
theorem of Mathlib, with the constant pairs `(aₙ, bₙ)`. -/
@[book "prop:clt-affine"]
theorem clt_affine {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P') {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoInDistribution (fun n ω => a n * Z n ω + b n) atTop (fun ω => a₀ * Z' ω + b₀)
      (fun _ => P) P' := by
  have hY : TendstoInMeasure P (fun n (_ : Ω) => (a n, b n)) atTop (fun _ => (a₀, b₀)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ha.prodMk_nhds hb)
  exact hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × (ℝ × ℝ) => p.2.1 * p.1 + p.2.2) (by fun_prop) hY
    (fun _ => aemeasurable_const)

/-! ### Powers with a moving base -/

/-- **Lemma (powers with a moving base).** Let `cₙ` be real numbers with `cₙ → c`. Then
`(1 + cₙ / n)ⁿ → e^c`. -/
@[book "lem:clt-exp-limit"]
theorem clt_exp_limit {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n : ℕ => (1 + c n / n) ^ n) atTop (𝓝 (Real.exp c₀)) := by
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  refine hc.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-! ### The continuity theorem for moment generating functions -/

/-- Two finite measures on `ℝ` whose moment generating functions are finite and equal on an
interval `(-s, s)` are equal. The complex mgfs are analytic on the strip `|Re z| < s` and agree
on the real points, so they agree on the strip, and in particular the characteristic functions
agree. -/
theorem clt_measure_ext_of_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ}
    (hs : 0 < s) (hμ : ∀ t ∈ Ioo (-s) s, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t ∈ Ioo (-s) s, Integrable (fun x => Real.exp (t * x)) ν)
    (h : ∀ t ∈ Ioo (-s) s, mgf id μ t = mgf id ν t) : μ = ν := by
  have hsub : ∀ ρ : Measure ℝ, (∀ t ∈ Ioo (-s) s, Integrable (fun x => Real.exp (t * x)) ρ) →
      Ioo (-s) s ⊆ interior (integrableExpSet id ρ) := fun ρ hρ =>
    interior_maximal (fun t ht => hρ t ht) isOpen_Ioo
  let S : Set ℂ := {z | z.re ∈ Ioo (-s) s}
  have hAμ : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    fun z hz => analyticOnNhd_complexMGF z (hsub μ hμ hz)
  have hAν : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    fun z hz => analyticOnNhd_complexMGF z (hsub ν hν hz)
  have hpre : IsPreconnected S :=
    ((convex_Ioo (-s) s).linear_preimage Complex.reLm).isPreconnected
  have h0 : (0 : ℂ) ∈ S := by simp [S, hs]
  have h_real : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
    have : ∀ᶠ x : ℝ in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hs) hs] with x hx
      rw [complexMGF_ofReal, complexMGF_ofReal, h x hx]
    exact this.frequently
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n => xs n, ?_, fun n => hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · have := (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
      simpa [Function.comp_def] using this
    · simpa using hx_tendsto.2
  have heq := hAμ.eqOn_of_preconnected_of_frequently_eq hAν hpre h0 hfreq
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simp [S, hs])

/-- The continuity theorem for laws on `ℝ`: if the mgfs of probability measures `μₙ` and `μ₀`
are finite on `(-t₀, t₀)` and `M_{μₙ}(t) → M_{μ₀}(t)` there, then `μₙ → μ₀` weakly. -/
theorem clt_tendsto_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hint : ∀ n, ∀ t ∈ Ioo (-t₀) t₀, Integrable (fun x => Real.exp (t * x)) (μ n : Measure ℝ))
    (hint₀ : ∀ t ∈ Ioo (-t₀) t₀, Integrable (fun x => Real.exp (t * x)) (μ₀ : Measure ℝ))
    (hlim : ∀ t ∈ Ioo (-t₀) t₀,
      Tendsto (fun n => mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (μ₀ : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  have hbdd : ∀ t ∈ Ioo (-t₀) t₀, ∃ C, ∀ n, mgf id (μ n : Measure ℝ) t ≤ C := fun t ht => by
    obtain ⟨C, hC⟩ := (hlim t ht).bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  -- No mass escapes.
  set s := t₀ / 2 with hs_def
  have hs : 0 < s := by positivity
  have hsI : s ∈ Ioo (-t₀) t₀ := ⟨by linarith, by linarith⟩
  have hsI' : -s ∈ Ioo (-t₀) t₀ := ⟨by linarith, by linarith⟩
  obtain ⟨C₁, hC₁⟩ := hbdd s hsI
  obtain ⟨C₂, hC₂⟩ := hbdd (-s) hsI'
  have htail : ∀ n (r : ℝ), (μ n : Measure ℝ) {x | r < ‖x‖} ≤
      ENNReal.ofReal (Real.exp (-s * r) * (C₁ + C₂)) := by
    intro n r
    set ν : Measure ℝ := ((μ n : ProbabilityMeasure ℝ) : Measure ℝ)
    have h1 := measure_ge_le_exp_mul_mgf (X := id) (μ := ν) r hs.le (hint n s hsI)
    have h2 := measure_le_le_exp_mul_mgf (X := id) (μ := ν) (-r) (neg_nonpos.2 hs.le)
      (hint n (-s) hsI')
    have hsub : {x : ℝ | r < ‖x‖} ⊆ {x | r ≤ id x} ∪ {x | id x ≤ -r} := by
      intro x hx
      simp only [mem_ofPred_eq, Real.norm_eq_abs, id, mem_union] at hx ⊢
      rcases le_or_gt 0 x with h | h
      · left
        rw [abs_of_nonneg h] at hx
        exact hx.le
      · right
        rw [abs_of_neg h] at hx
        linarith
    have e1 : Real.exp (-s * r) * mgf id ν s ≤ Real.exp (-s * r) * C₁ :=
      mul_le_mul_of_nonneg_left (hC₁ n) (Real.exp_pos _).le
    have e2 : Real.exp (- -s * -r) * mgf id ν (-s) ≤ Real.exp (-s * r) * C₂ := by
      rw [show - -s * -r = -s * r by ring]
      exact mul_le_mul_of_nonneg_left (hC₂ n) (Real.exp_pos _).le
    calc ν {x | r < ‖x‖} ≤ ν ({x | r ≤ id x} ∪ {x | id x ≤ -r}) := measure_mono hsub
      _ ≤ ν {x | r ≤ id x} + ν {x | id x ≤ -r} := measure_union_le _ _
      _ = ENNReal.ofReal (ν.real {x | r ≤ id x}) + ENNReal.ofReal (ν.real {x | id x ≤ -r}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
      _ = ENNReal.ofReal (ν.real {x | r ≤ id x} + ν.real {x | id x ≤ -r}) :=
        (ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg).symm
      _ ≤ ENNReal.ofReal (Real.exp (-s * r) * (C₁ + C₂)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith
  have h_tight : IsTightMeasureSet {(μ n : Measure ℝ) | n} := by
    rw [isTightMeasureSet_iff_tendsto_measure_norm_gt]
    have hlim0 : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-s * r) * (C₁ + C₂))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun r : ℝ => Real.exp (-s * r)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hs))
      simpa using this.mul_const (C₁ + C₂)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ => bot_le) fun r => ?_
    refine iSup₂_le fun ν hν => ?_
    obtain ⟨n, rfl⟩ := hν
    exact htail n r
  -- Each limit point is `μ₀`.
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have h_compact : IsCompact (closure {μ n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨μ', -, hμ' : Tendsto _ _ _⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices hμ'₀ : (μ' : Measure ℝ) = μ₀ by
    convert hμ'
    exact (Subtype.ext hμ'₀).symm
  have hconv : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(μ n : Measure ℝ)) U
      (𝓝 (∫ x, f x ∂(μ' : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ'
  have hkey : ∀ t ∈ Ioo (-s) s, Integrable (fun x => Real.exp (t * x)) (μ' : Measure ℝ) ∧
      mgf id (μ' : Measure ℝ) t = mgf id (μ₀ : Measure ℝ) t := by
    intro t ht
    have htI : t ∈ Ioo (-t₀) t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2tI : 2 * t ∈ Ioo (-t₀) t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨C, hC⟩ := hbdd (2 * t) h2tI
    have hC0 : 0 ≤ C := mgf_nonneg.trans (hC 0)
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ →ᵇ ℝ, ∀ m x, g m x = min (Real.exp (t * x)) (m + 1) :=
      ⟨fun m => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => min (Real.exp (t * x)) ((m : ℝ) + 1)) (by fun_prop) ((m : ℝ) + 1) (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le (by positivity))]
          exact min_le_right _ _), fun _ _ => rfl⟩
    have hgnn : ∀ m x, 0 ≤ g m x := fun m x => by
      rw [hg]
      exact le_min (Real.exp_pos _).le (by positivity)
    have hpt : ∀ (m : ℕ) (x : ℝ), 0 ≤ Real.exp (t * x) - g m x ∧
        Real.exp (t * x) - g m x ≤ Real.exp (2 * t * x) / (4 * (m + 1)) := by
      intro m x
      rw [hg]
      have hK : (0 : ℝ) < m + 1 := by positivity
      have hy := Real.exp_pos (t * x)
      have h2 : Real.exp (2 * t * x) = Real.exp (t * x) ^ 2 := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [h2]
      constructor
      · linarith [min_le_left (Real.exp (t * x)) (m + 1)]
      · rw [le_div_iff₀ (by positivity)]
        rcases le_total (Real.exp (t * x)) (m + 1) with h | h
        · rw [min_eq_left h, sub_self, zero_mul]
          positivity
        · rw [min_eq_right h]
          nlinarith [sq_nonneg (Real.exp (t * x) - 2 * (m + 1))]
    have hn_bound : ∀ (m : ℕ) n, |mgf id (μ n : Measure ℝ) t -
        ∫ x, g m x ∂(μ n : Measure ℝ)| ≤ C / (4 * (m + 1)) := by
      intro m n
      have hi1 := hint n t htI
      have hi2 : Integrable (fun x => g m x) (μ n : Measure ℝ) := (g m).integrable _
      have hi3 := hint n (2 * t) h2tI
      have hmgf : mgf id (μ n : Measure ℝ) t = ∫ x, Real.exp (t * x) ∂(μ n : Measure ℝ) := rfl
      rw [hmgf, ← integral_sub hi1 hi2,
        abs_of_nonneg (integral_nonneg fun x => (hpt m x).1)]
      calc ∫ x, (Real.exp (t * x) - g m x) ∂(μ n : Measure ℝ)
          ≤ ∫ x, Real.exp (2 * t * x) / (4 * (m + 1)) ∂(μ n : Measure ℝ) :=
            integral_mono (hi1.sub hi2) (hi3.div_const _) fun x => (hpt m x).2
        _ = mgf id (μ n : Measure ℝ) (2 * t) / (4 * (m + 1)) := by
            rw [integral_div]
            rfl
        _ ≤ C / (4 * (m + 1)) := by
            gcongr
            exact hC n
    have hM : ∀ m : ℕ, |mgf id (μ₀ : Measure ℝ) t - ∫ x, g m x ∂(μ' : Measure ℝ)| ≤
        C / (4 * (m + 1)) := fun m =>
      le_of_tendsto (((hlim t htI).mono_left hU).sub (hconv (g m))).abs
        (Eventually.of_forall fun n => hn_bound m n)
    set ν : Measure ℝ := ((μ' : ProbabilityMeasure ℝ) : Measure ℝ)
    have hgi : ∀ m, ∫ x, g m x ∂ν = (∫⁻ x, ENNReal.ofReal (g m x) ∂ν).toReal := fun m =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hgnn m))
        (g m).continuous.aestronglyMeasurable
    have hmono : Tendsto (fun m : ℕ => ∫⁻ x, ENNReal.ofReal (g m x) ∂ν) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun m => (g m).continuous.measurable.ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · intro m₁ m₂ hm
        have hm' : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast hm
        simp only [hg]
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by linarith))
      · refine tendsto_atTop_of_eventually_const (i₀ := ⌈Real.exp (t * x)⌉₊) fun m hm => ?_
        have h1 := Nat.le_ceil (Real.exp (t * x))
        have h2 : (⌈Real.exp (t * x)⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
        rw [hg, min_eq_left (by linarith)]
    have hlimg : Tendsto (fun m : ℕ => ∫ x, g m x ∂ν) atTop (𝓝 (mgf id (μ₀ : Measure ℝ) t)) := by
      have hc : Tendsto (fun m : ℕ => C / (4 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (C / 4)
        rw [mul_zero] at this
        refine this.congr fun m => ?_
        field_simp
      have h0 : Tendsto (fun m : ℕ => ∫ x, g m x ∂ν - mgf id (μ₀ : Measure ℝ) t) atTop (𝓝 0) :=
        squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hM m) hc
      simpa using h0.add_const (mgf id (μ₀ : Measure ℝ) t)
    have hbound_m : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂ν ≤
        ENNReal.ofReal (mgf id (μ₀ : Measure ℝ) t + C / 4) := by
      intro m
      rw [← ofReal_integral_eq_lintegral_ofReal ((g m).integrable ν) (ae_of_all _ (hgnn m))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (abs_le.1 (hM m)).1
      have h2 : C / (4 * (m + 1)) ≤ C / 4 :=
        div_le_div_of_nonneg_left hC0 (by norm_num)
          (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
      linarith
    have hL : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' hmono hbound_m)
    have hmeas : AEStronglyMeasurable (fun x => Real.exp (t * x)) ν :=
      (Measurable.aestronglyMeasurable (by fun_prop))
    have hInt : Integrable (fun x => Real.exp (t * x)) ν :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas
        (ae_of_all _ fun x => (Real.exp_pos _).le)).1 hL
    refine ⟨hInt, ?_⟩
    have hval : mgf id ν t = (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) hmeas
    rw [hval]
    refine tendsto_nhds_unique ((ENNReal.tendsto_toReal hL).comp hmono) ?_
    exact hlimg.congr fun m => hgi m
  exact clt_measure_ext_of_mgf hs (fun t ht => (hkey t ht).1)
    (fun t ht => hint₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => (hkey t ht).2)

/-- **Theorem (continuity theorem for moment generating functions).** Let `Z, Z₁, Z₂, …` be
random variables, and let `t₀ > 0`. Suppose that `M_Z(t)` and each `M_{Zₙ}(t)` are finite for
`|t| < t₀`, and that `M_{Zₙ}(t) → M_Z(t)` for each `t ∈ (-t₀, t₀)`. Then `Zₙ → Z` in
distribution.

In Lean: the `Zₙ` live on one space `Ω` with the probability `P`, and `Z` on a second space. An
mgf is finite at `t` when `e^{tZ}` is integrable. -/
@[book "thm:mgf-continuity"]
theorem clt_mgf_continuity {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hZ' : AEMeasurable Z' P') {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hint : ∀ n, ∀ t ∈ Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (t * Z n ω)) P)
    (hint' : ∀ t ∈ Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (t * Z' ω)) P')
    (hlim : ∀ t ∈ Ioo (-t₀) t₀, Tendsto (fun n => mgf (Z n) P t) atTop (𝓝 (mgf Z' P' t))) :
    TendstoInDistribution Z atTop Z' (fun _ => P) P' where
  forall_aemeasurable := hZ
  aemeasurable_limit := hZ'
  tendsto := by
    have hm : ∀ t : ℝ, AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (volume : Measure ℝ)
        := fun t => Measurable.aestronglyMeasurable (by fun_prop)
    refine clt_tendsto_of_tendsto_mgf ht₀ (fun n t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) (hZ n)).2
        (hint n t ht)
    · exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hZ').2
        (hint' t ht)
    · have e : ∀ n, mgf id (P.map (Z n)) t = mgf (Z n) P t := fun n => by rw [mgf_id_map (hZ n)]
      have e' : mgf id (P'.map Z') t = mgf Z' P' t := by rw [mgf_id_map hZ']
      simp only [ProbabilityMeasure.coe_mk, e, e']
      exact hlim t ht

/-! ### Distribution functions and the standard normal law -/

/-- A law on `ℝ` with no atoms has a continuous distribution function. -/
theorem clt_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hmono := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf μ).measure_singleton a
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h
  have hle := hmono.leftLim_le (le_refl a)
  linarith

/-- The standard normal distribution function `Φ` is continuous. -/
theorem clt_continuous_clPhi : Continuous clPhi := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have : clPhi = cdf (gaussianReal 0 1) := funext clPhi_eq_cdf
  rw [this]
  exact clt_continuous_cdf _

/-- `|Φ(y) - Φ(x)| ≤ |y - x| / 2`, because the density `φ` is at most `1 / √(2π) < 1/2`. -/
theorem clt_abs_clPhi_sub_le (x y : ℝ) : |clPhi y - clPhi x| ≤ |y - x| / 2 := by
  have hint : Integrable clStdNormalPdf := by
    rw [clStdNormalPdf_eq, clNormalPdf_eq 0 one_pos]
    exact integrable_gaussianPDFReal _ _
  rw [clPhi, clPhi, intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
  have h2 : (2 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  have hb : ∀ t, ‖clStdNormalPdf t‖ ≤ 1 / 2 := fun t => by
    have he : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    have hs : 0 < √(2 * π) := by positivity
    rw [Real.norm_eq_abs, clStdNormalPdf, abs_of_nonneg (by positivity)]
    calc 1 / √(2 * π) * Real.exp (-(t ^ 2 / 2)) ≤ 1 / √(2 * π) * 1 := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one]; gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (fun t _ => hb t)
  rw [Real.norm_eq_abs] at this
  linarith

/-- Convergence in distribution gives `P(Zₙ ∈ E) → P(Z ∈ E)` for each Borel set `E` whose
boundary has probability 0 under the law of `Z`. -/
theorem clt_tendsto_measureReal_of_frontier {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') {E : Set ℝ} (hE : MeasurableSet E)
    (hfr : P'.map Z' (frontier E) = 0) :
    Tendsto (fun n => P.real (Z n ⁻¹' E)) atTop (𝓝 (P'.real (Z' ⁻¹' E))) := by
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := E) hfr
  simp only [ProbabilityMeasure.coe_mk] at key
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hE] at key
  simp_rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hE] at key
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key

/-- The probability of `Iic x` under the standard normal law is `Φ(x)`. -/
theorem clt_measureReal_le_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 1) P') (x : ℝ) :
    P'.real {ω | Z' ω ≤ x} = clPhi x := by
  rw [clPhi_eq_cdf, cdf_eq_real, ← hZ'.map_eq]
  simp only [Measure.real]
  rw [Measure.map_apply_of_aemeasurable hZ'.aemeasurable measurableSet_Iic]
  rfl

/-- If `Zₙ → Z` in distribution and `Z` is standard normal, then `P(Zₙ ≤ x) → Φ(x)` for each
`x`. -/
theorem clt_tendsto_clPhi {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hZ' : HasLaw Z' (gaussianReal 0 1) P') (x : ℝ) :
    Tendsto (fun n => P.real {ω | Z n ω ≤ x}) atTop (𝓝 (clPhi x)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← clt_measureReal_le_of_hasLaw hZ' x]
  refine clt_tendsto_measureReal_of_frontier h measurableSet_Iic ?_
  rw [hZ'.map_eq, frontier_Iic]
  exact measure_singleton x

/-- If `Zₙ → Z` in distribution and `Z` is standard normal, then `P(Zₙ ≤ x) → Φ(x)` uniformly
in `x`, by Pólya's theorem. -/
theorem clt_tendstoUniformly_clPhi {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hZ' : HasLaw Z' (gaussianReal 0 1) P') :
    TendstoUniformly (fun n x => P.real {ω | Z n ω ≤ x}) clPhi atTop := by
  have hfun : (fun n x => P.real {ω | Z n ω ≤ x}) = fun n => ⇑(cdf (P.map (Z n))) := by
    funext n x
    rw [cdf_eq_real]
    simp only [Measure.real]
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic]
    rfl
  have hΦ : clPhi = cdf (gaussianReal 0 1) := funext clPhi_eq_cdf
  rw [hfun]
  refine clt_polya (fun n => monotone_cdf _) (fun n => tendsto_cdf_atBot _)
    (fun n => tendsto_cdf_atTop _) (hΦ ▸ monotone_cdf _) (hΦ ▸ tendsto_cdf_atBot _)
    (hΦ ▸ tendsto_cdf_atTop _) clt_continuous_clPhi fun x => ?_
  exact (clt_tendsto_clPhi h hZ' x).congr fun n => congrFun (congrFun hfun n) x

/-! ### The central limit theorem -/

/-- **Theorem (central limit theorem).** Let `X₁, X₂, …` be i.i.d. random variables with the
mean `μ` and the variance `σ²`, where `0 < σ² < ∞`. Let `Sₙ = X₁ + ⋯ + Xₙ`. Then
`(Sₙ - nμ) / (σ √n) → Z` in distribution, where `Z` is standard normal. The convergence of the
distribution functions is uniform on `ℝ`.

In Lean: the variables are indexed from `0`, a finite variance is `MemLp (X 0) 2 P`, and the
standard normal `Z` lives on a second probability space. -/
@[book "thm:clt"]
theorem clt_central_limit {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ σ : ℝ} (hμ : P[X 0] = μ) (hσ : 0 < σ)
    (hvar : Var[X 0; P] = σ ^ 2) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (cltStandardizedSum X μ σ) atTop Z (fun _ => P) P' ∧
      TendstoUniformly (fun n x => P.real {ω | cltStandardizedSum X μ σ n ω ≤ x}) clPhi
        atTop := by
  have hmul : HasLaw (fun x : ℝ => σ * x) (gaussianReal 0 Var[X 0; P].toNNReal)
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hvar]
    congr 1
    ext
    simp [sq_nonneg]
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub (hmul.comp hZ) hX hindep hident
  have h2 := h1.continuous_comp (g := fun x : ℝ => x / σ) (by fun_prop)
  have e1 : (fun n : ℕ => (fun x : ℝ => x / σ) ∘
      fun ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])) =
      cltStandardizedSum X μ σ := by
    funext n ω
    simp only [Function.comp_apply, cltStandardizedSum, hμ]
    rw [mul_comm σ, ← div_div, inv_mul_eq_div]
  have e2 : (fun x : ℝ => x / σ) ∘ ((fun x : ℝ => σ * x) ∘ Z) = Z := by
    funext ω
    simp only [Function.comp_apply]
    field_simp
  rw [e1, e2] at h2
  exact ⟨h2, clt_tendstoUniformly_clPhi h2 hZ⟩

/-- **Theorem (central limit theorem, mgf form).** Let `X₁, X₂, …` be i.i.d. with the mean `μ`
and the variance `σ² > 0`, and suppose that `M_{X₁}(t)` is finite for `|t| < t₀`, for some
`t₀ > 0`. Let `Zₙ = (Sₙ - nμ) / (σ √n)`. Then `Zₙ → Z` in distribution with `Z` standard normal,
and `sup_x |P(Zₙ ≤ x) - Φ(x)| → 0`.

In Lean: the uniform limit is `TendstoUniformly`. The finite mgf gives a finite variance, and the
proof then uses `thm:clt`, which goes through characteristic functions. -/
@[book "thm:clt-mgf"]
theorem clt_central_limit_mgf {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmgf : ∀ t ∈ Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (t * X 0 ω)) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ σ : ℝ} (hμ : P[X 0] = μ) (hσ : 0 < σ)
    (hvar : Var[X 0; P] = σ ^ 2) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (cltStandardizedSum X μ σ) atTop Z (fun _ => P) P' ∧
      TendstoUniformly (fun n x => P.real {ω | cltStandardizedSum X μ σ n ω ≤ x}) clPhi
        atTop := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) :=
    interior_maximal (fun t ht => hmgf t ht) isOpen_Ioo ⟨by linarith, ht₀⟩
  exact clt_central_limit (memLp_of_mem_interior_integrableExpSet h0 2) hindep hident hμ hσ
    hvar hZ

/-! ### The theorem of de Moivre and Laplace -/

/-- The error term `E(u)` in `(1 + u) log(1 + u) = u + u² / 2 + E(u)`. -/
noncomputable def cltLogErr (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u - u ^ 2 / 2

/-- `|E(u)| ≤ 4 |u|³` for `|u| ≤ 1/2`. -/
theorem clt_abs_logErr_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |cltLogErr u| ≤ 4 * |u| ^ 3 := by
  have hlt : |(-u)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  have hkey : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -u) =
      Real.log (1 + u) - (u - u ^ 2 / 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]
    push_cast
    ring
  rw [hkey, abs_neg] at h
  set r := Real.log (1 + u) - (u - u ^ 2 / 2) with hr
  have hau := abs_nonneg u
  rw [show (2 + 1 : ℕ) = 3 from rfl] at h
  have hr' : |r| ≤ 2 * |u| ^ 3 := by
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hau 3]
  have heq : cltLogErr u = (1 + u) * r - u ^ 3 / 2 := by
    rw [cltLogErr, hr]
    ring
  have h1 : |1 + u| ≤ 3 / 2 := by
    calc |1 + u| ≤ |1| + |u| := abs_add_le _ _
      _ ≤ 3 / 2 := by rw [abs_one]; linarith
  have h2 : |(1 + u) * r - u ^ 3 / 2| ≤ |(1 + u) * r| + |u ^ 3 / 2| := by
    have := abs_add_le ((1 + u) * r) (-(u ^ 3 / 2))
    rwa [abs_neg, ← sub_eq_add_neg] at this
  rw [heq]
  calc |(1 + u) * r - u ^ 3 / 2| ≤ |(1 + u) * r| + |u ^ 3 / 2| := h2
    _ = |1 + u| * |r| + |u| ^ 3 / 2 := by rw [abs_mul, abs_div, abs_pow]; norm_num
    _ ≤ 3 / 2 * (2 * |u| ^ 3) + |u| ^ 3 / 2 := by gcongr
    _ ≤ 4 * |u| ^ 3 := by nlinarith [pow_nonneg hau 3]

/-- Stirling's sequence is positive at each `m ≠ 0`. -/
theorem clt_stirlingSeq_pos {m : ℕ} (hm : m ≠ 0) : 0 < Stirling.stirlingSeq m := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  rw [Stirling.stirlingSeq]
  exact div_pos (Nat.cast_pos.2 (Nat.factorial_pos m))
    (mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (div_pos hpos (Real.exp_pos 1)) m))

/-- `m! = s(m) √(2m) e^{m log m - m}`, with Stirling's sequence `s(m) → √π`. -/
theorem clt_factorial_eq {m : ℕ} (hm : m ≠ 0) :
    (m.factorial : ℝ) = Stirling.stirlingSeq m * √(2 * m) * Real.exp (m * Real.log m - m) := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have he : Real.exp (m * Real.log m - m) = ((m : ℝ) / Real.exp 1) ^ m := by
    rw [show (m : ℝ) * Real.log m - m = m * (Real.log m - 1) by ring, Real.exp_nat_mul,
      Real.exp_sub, Real.exp_log hpos]
  rw [he, Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀]
  exact (mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (div_pos hpos (Real.exp_pos 1)) m)).ne'

/-- The ratio of the local form, written with Stirling's sequence: for `n = k + j` with
`k, j ≥ 1`, `√(npq) b(k; n, p) / φ(x)` is the product of `s(n) √π / (s(k) s(j))`, of
`√(p / (k/n)) √(q / (j/n))` and of `exp(-(k log(k/(np)) + j log(j/(nq)) - x² / 2))`. -/
theorem clt_binomial_ratio_eq {k j : ℕ} (hk : k ≠ 0) (hj : j ≠ 0) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (x : ℝ) :
    √(((k + j : ℕ) : ℝ) * p * (1 - p)) * dlBinomialPmf (k + j) p k / clStdNormalPdf x =
      Stirling.stirlingSeq (k + j) * √π /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq j) *
        (√(p / (k / ((k + j : ℕ) : ℝ))) * √((1 - p) / (j / ((k + j : ℕ) : ℝ)))) *
        Real.exp (-(k * Real.log (k / ((k + j : ℕ) * p)) +
          j * Real.log (j / ((k + j : ℕ) * (1 - p))) - x ^ 2 / 2)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)
  have hnk : k + j ≠ 0 := by omega
  have hn0 : (0 : ℝ) < ((k + j : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hnk)
  have hq0 : 0 < 1 - p := by linarith
  have hpk : p ^ k = Real.exp (k * Real.log p) := by rw [Real.exp_nat_mul, Real.exp_log hp0]
  have hqj : (1 - p) ^ j = Real.exp (j * Real.log (1 - p)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  rw [dlBinomialPmf, Nat.add_sub_cancel_left, Nat.cast_add_choose, clt_factorial_eq hnk,
    clt_factorial_eq hk, clt_factorial_eq hj, clStdNormalPdf, hpk, hqj,
    Real.log_div hk0.ne' (mul_pos hn0 hp0).ne', Real.log_mul hn0.ne' hp0.ne',
    Real.log_div hj0.ne' (mul_pos hn0 hq0).ne', Real.log_mul hn0.ne' hq0.ne']
  set N : ℝ := ((k + j : ℕ) : ℝ) with hN
  have hNkj : N = k + j := by rw [hN]; push_cast; rfl
  have hexp : Real.exp (-(k * (Real.log k - (Real.log N + Real.log p)) +
      j * (Real.log j - (Real.log N + Real.log (1 - p))) - x ^ 2 / 2)) =
      Real.exp (N * Real.log N - N) * Real.exp (k * Real.log p) *
        Real.exp (j * Real.log (1 - p)) /
        (Real.exp (k * Real.log k - k) * Real.exp (j * Real.log j - j) *
          Real.exp (-(x ^ 2 / 2))) := by
    rw [eq_div_iff (by positivity)]
    simp only [← Real.exp_add]
    congr 1
    rw [hNkj]
    ring
  rw [hexp]
  have s1 : √(N * p * (1 - p)) = √N * √p * √(1 - p) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have s2 : ∀ y : ℝ, √(2 * y) = √2 * √y := fun y => Real.sqrt_mul (by norm_num) y
  have s3 : √(p / (k / N)) = √p * √N / √k := by
    rw [show p / (k / N) = p * N / k by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_mul hp0.le]
  have s4 : √((1 - p) / (j / N)) = √(1 - p) * √N / √j := by
    rw [show (1 - p) / (j / N) = (1 - p) * N / j by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_mul hq0.le]
  rw [s1, s2 N, s2 k, s2 j, s2 π, s3, s4]
  have := clt_stirlingSeq_pos hk
  have := clt_stirlingSeq_pos hj
  have := clt_stirlingSeq_pos hnk
  have : 0 < √k := Real.sqrt_pos.2 hk0
  have : 0 < √j := Real.sqrt_pos.2 hj0
  have : 0 < √N := Real.sqrt_pos.2 hn0
  have : 0 < √p := Real.sqrt_pos.2 hp0
  have : 0 < √(1 - p) := Real.sqrt_pos.2 hq0
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : (0 : ℝ) < √2 := by positivity
  field_simp

/-- The local form of the theorem of de Moivre and Laplace, for the binomial probabilities. With
`q = 1 - p` and `x_k = (k - np) / √(npq)`, for each `A` and each `ε > 0`, eventually
`|√(npq) b(k; n, p) / φ(x_k) - 1| ≤ ε` for all `k ≤ n` with `|x_k| ≤ A`. -/
theorem clt_local_binomial {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |((k : ℝ) - n * p) / √(n * p * (1 - p))| ≤ A →
      |√(n * p * (1 - p)) * dlBinomialPmf n p k /
        clStdNormalPdf (((k : ℝ) - n * p) / √(n * p * (1 - p))) - 1| ≤ ε := by
  have hq0 : 0 < 1 - p := by linarith
  set q := 1 - p with hq
  let x : ℕ × ℕ → ℝ := fun w => ((w.2 : ℝ) - w.1 * p) / √(w.1 * p * q)
  let F : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {w | w.2 ≤ w.1 ∧ |x w| ≤ A}
  let R : ℕ × ℕ → ℝ := fun w =>
    √(w.1 * p * q) * dlBinomialPmf w.1 p w.2 / clStdNormalPdf (x w)
  suffices hR : Tendsto R F (𝓝 1) by
    have h1 := (Metric.tendsto_nhds.1 hR) ε hε
    rw [eventually_inf_principal, eventually_comap] at h1
    filter_upwards [h1] with n hn k hk hx
    have := hn (n, k) rfl ⟨hk, hx⟩
    rw [Real.dist_eq] at this
    exact this.le
  have hF1 : Tendsto (fun w : ℕ × ℕ => w.1) F atTop := tendsto_comap.mono_left inf_le_left
  have hnR : Tendsto (fun w : ℕ × ℕ => (w.1 : ℝ)) F atTop :=
    tendsto_natCast_atTop_atTop.comp hF1
  have hmem : ∀ᶠ w in F, w.2 ≤ w.1 ∧ |x w| ≤ A := mem_inf_of_right (mem_principal_self _)
  have hge1 : ∀ᶠ w in F, (1 : ℝ) ≤ w.1 := hnR.eventually_ge_atTop 1
  have hpq : p * q ≤ 1 := by nlinarith
  have hdev : ∀ᶠ w in F, |(w.2 : ℝ) - w.1 * p| ≤ A * √(w.1 : ℝ) := by
    filter_upwards [hmem, hge1] with w hw h1
    have hn0 : (0 : ℝ) < w.1 := by linarith
    have hs : 0 < √((w.1 : ℝ) * p * q) := Real.sqrt_pos.2 (mul_pos (mul_pos hn0 hp0) hq0)
    have hA : 0 ≤ A := (abs_nonneg _).trans hw.2
    have hx : (w.2 : ℝ) - w.1 * p = x w * √(w.1 * p * q) := (div_mul_cancel₀ _ hs.ne').symm
    rw [hx, abs_mul, abs_of_pos hs]
    have hle : √((w.1 : ℝ) * p * q) ≤ √(w.1 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left hpq hn0.le
      nlinarith
    calc |x w| * √((w.1 : ℝ) * p * q) ≤ A * √((w.1 : ℝ) * p * q) :=
          mul_le_mul_of_nonneg_right hw.2 hs.le
      _ ≤ A * √(w.1 : ℝ) := mul_le_mul_of_nonneg_left hle hA
  have hinv : Tendsto (fun w : ℕ × ℕ => (√(w.1 : ℝ))⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnR)
  -- `|k - np| ≤ A √n` turned into a bound `c / √n` on `|k - np| / (n d)`.
  have hratio : ∀ d : ℝ, 0 < d → ∀ᶠ w in F,
      |(w.2 : ℝ) - w.1 * p| / (w.1 * d) ≤ A / d * (√(w.1 : ℝ))⁻¹ := by
    intro d hd
    filter_upwards [hdev, hge1] with w hw h1
    have hn0 : (0 : ℝ) < w.1 := by linarith
    have hs : 0 < √(w.1 : ℝ) := Real.sqrt_pos.2 hn0
    rw [div_le_iff₀ (mul_pos hn0 hd)]
    calc |(w.2 : ℝ) - w.1 * p| ≤ A * √(w.1 : ℝ) := hw
      _ = A / d * (√(w.1 : ℝ))⁻¹ * ((√(w.1 : ℝ) * √(w.1 : ℝ)) * d) := by
          field_simp
      _ = A / d * (√(w.1 : ℝ))⁻¹ * (w.1 * d) := by rw [Real.mul_self_sqrt hn0.le]
  have hkn : Tendsto (fun w : ℕ × ℕ => (w.2 : ℝ) / w.1) F (𝓝 p) := by
    have h0 : Tendsto (fun w : ℕ × ℕ => A / 1 * (√(w.1 : ℝ))⁻¹) F (𝓝 0) := by
      simpa using hinv.const_mul (A / 1)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ h0)
    filter_upwards [hratio 1 one_pos, hge1] with w hw h1
    have hn0 : (0 : ℝ) < w.1 := by linarith
    have e : (w.2 : ℝ) / w.1 - p = ((w.2 : ℝ) - w.1 * p) / (w.1 * 1) := by field_simp
    rw [norm_norm, Real.norm_eq_abs, e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < w.1 * 1)]
    exact hw
  have hjn : Tendsto (fun w : ℕ × ℕ => ((w.1 - w.2 : ℕ) : ℝ) / w.1) F (𝓝 q) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hkn).congr' ?_
    filter_upwards [hmem, hge1] with w hw h1
    have hn0 : (0 : ℝ) < w.1 := by linarith
    rw [Nat.cast_sub hw.1]
    field_simp
  have key : ∀ (g : ℕ × ℕ → ℕ) (c : ℝ), 0 < c →
      Tendsto (fun w => (g w : ℝ) / w.1) F (𝓝 c) → Tendsto g F atTop := by
    intro g c hc hg
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    have h1 : ∀ᶠ w in F, (w.1 : ℝ) * (c / 2) ≤ g w := by
      filter_upwards [hg.eventually (lt_mem_nhds (half_lt_self hc)), hge1] with w hw h1
      have hn0 : (0 : ℝ) < w.1 := by linarith
      rw [lt_div_iff₀ hn0] at hw
      linarith
    exact tendsto_atTop_mono' F h1 (hnR.atTop_mul_const (by positivity))
  have hk : Tendsto (fun w : ℕ × ℕ => w.2) F atTop := key _ p hp0 hkn
  have hj : Tendsto (fun w : ℕ × ℕ => w.1 - w.2) F atTop := key _ q hq0 hjn
  -- The three factors.
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hA1 : Tendsto (fun w : ℕ × ℕ => Stirling.stirlingSeq w.1 * √π /
      (Stirling.stirlingSeq w.2 * Stirling.stirlingSeq (w.1 - w.2))) F (𝓝 1) := by
    have := ((hst.comp hF1).mul_const √π).div ((hst.comp hk).mul (hst.comp hj))
      (mul_ne_zero hπ hπ)
    rw [div_self (mul_ne_zero hπ hπ)] at this
    exact this
  have hA2 : Tendsto (fun w : ℕ × ℕ => √(p / ((w.2 : ℝ) / w.1)) *
      √(q / (((w.1 - w.2 : ℕ) : ℝ) / w.1))) F (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := p)).div hkn hp0.ne').sqrt
    have h2 := ((tendsto_const_nhds (x := q)).div hjn hq0.ne').sqrt
    have := h1.mul h2
    rwa [div_self hp0.ne', div_self hq0.ne', Real.sqrt_one, mul_one] at this
  let D : ℕ × ℕ → ℝ := fun w => (w.2 : ℝ) * Real.log (w.2 / (w.1 * p)) +
    ((w.1 - w.2 : ℕ) : ℝ) * Real.log (((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q)) - x w ^ 2 / 2
  have hDeq : ∀ᶠ w in F, D w = w.1 * p * cltLogErr ((w.2 : ℝ) / (w.1 * p) - 1) +
      w.1 * q * cltLogErr (((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1) := by
    filter_upwards [hmem, hge1] with w hw h1
    have hn0 : (0 : ℝ) < w.1 := by linarith
    have hnpq : (0 : ℝ) < w.1 * p * q := mul_pos (mul_pos hn0 hp0) hq0
    simp only [D, x, cltLogErr, add_sub_cancel]
    rw [div_pow, Real.sq_sqrt hnpq.le]
    generalize Real.log ((w.2 : ℝ) / (w.1 * p)) = L1
    generalize Real.log (((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q)) = L2
    rw [Nat.cast_sub hw.1]
    field_simp
    rw [hq]
    ring
  have hD : Tendsto D F (𝓝 0) := by
    set c := 4 * (A ^ 3 / p ^ 2 + A ^ 3 / q ^ 2)
    have hc : Tendsto (fun w : ℕ × ℕ => c * (√(w.1 : ℝ))⁻¹) F (𝓝 0) := by
      simpa using hinv.const_mul c
    have hsmall : ∀ d : ℝ, ∀ᶠ w in F, A / d * (√(w.1 : ℝ))⁻¹ ≤ 1 / 2 := fun d =>
      (by simpa using hinv.const_mul (A / d) :
        Tendsto (fun w : ℕ × ℕ => A / d * (√(w.1 : ℝ))⁻¹) F (𝓝 0)).eventually
        (ge_mem_nhds (by norm_num))
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [hDeq, hratio p hp0, hratio q hq0, hsmall p, hsmall q, hge1, hmem]
      with w hDw hu hv hsp hsq h1 hw
    have hn0 : (0 : ℝ) < w.1 := by linarith
    set a := (√(w.1 : ℝ))⁻¹ with ha_def
    have hsa : √(w.1 : ℝ) * a = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hn0).ne'
    have hna : (w.1 : ℝ) * a ^ 3 = a := by
      calc (w.1 : ℝ) * a ^ 3 = √(w.1 : ℝ) ^ 2 * a ^ 3 := by rw [Real.sq_sqrt hn0.le]
        _ = (√(w.1 : ℝ) * a) ^ 2 * a := by ring
        _ = a := by rw [hsa]; ring
    have eu : (w.2 : ℝ) / (w.1 * p) - 1 = ((w.2 : ℝ) - w.1 * p) / (w.1 * p) := by field_simp
    have ev : ((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1 = -(((w.2 : ℝ) - w.1 * p) / (w.1 * q)) := by
      rw [Nat.cast_sub hw.1]
      field_simp
      rw [hq]
      ring
    have hu' : |(w.2 : ℝ) / (w.1 * p) - 1| ≤ A / p * a := by
      rw [eu, abs_div, abs_of_pos (mul_pos hn0 hp0)]
      exact hu
    have hv' : |((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1| ≤ A / q * a := by
      rw [ev, abs_neg, abs_div, abs_of_pos (mul_pos hn0 hq0)]
      exact hv
    have hE1 := clt_abs_logErr_le (hu'.trans hsp)
    have hE2 := clt_abs_logErr_le (hv'.trans hsq)
    have hnp : 0 ≤ (w.1 : ℝ) * p := (mul_pos hn0 hp0).le
    have hnq : 0 ≤ (w.1 : ℝ) * q := (mul_pos hn0 hq0).le
    have hu3 : |(w.2 : ℝ) / (w.1 * p) - 1| ^ 3 ≤ (A / p * a) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hu' 3
    have hv3 : |((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1| ^ 3 ≤ (A / q * a) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hv' 3
    rw [Real.norm_eq_abs, hDw]
    calc _ ≤ |(w.1 : ℝ) * p * cltLogErr ((w.2 : ℝ) / (w.1 * p) - 1)| +
          |(w.1 : ℝ) * q * cltLogErr (((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1)| := abs_add_le _ _
      _ = (w.1 : ℝ) * p * |cltLogErr ((w.2 : ℝ) / (w.1 * p) - 1)| +
          (w.1 : ℝ) * q * |cltLogErr (((w.1 - w.2 : ℕ) : ℝ) / (w.1 * q) - 1)| := by
          rw [abs_mul ((w.1 : ℝ) * p), abs_mul ((w.1 : ℝ) * q), abs_of_nonneg hnp,
            abs_of_nonneg hnq]
      _ ≤ (w.1 : ℝ) * p * (4 * (A / p * a) ^ 3) + (w.1 : ℝ) * q * (4 * (A / q * a) ^ 3) := by
          gcongr
          · exact hE1.trans (by linarith)
          · exact hE2.trans (by linarith)
      _ = c * ((w.1 : ℝ) * a ^ 3) := by
          simp only [c]
          field_simp
      _ = c * a := by rw [hna]
  have hlim := (hA1.mul hA2).mul (hD.neg.rexp)
  rw [neg_zero, Real.exp_zero, mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hmem, hk.eventually_ne_atTop 0, hj.eventually_ne_atTop 0] with w hw hk0 hj0
  have := clt_binomial_ratio_eq hk0 hj0 hp0 hp1 (x w)
  rw [Nat.add_sub_cancel' hw.1, ← hq] at this
  exact this.symm

/-- `|e^y - (1 + y + y² / 2)| ≤ |y|³` for `|y| ≤ 1`. -/
theorem clt_abs_exp_sub_le {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  have e : ∑ i ∈ Finset.range 3, y ^ i / (i.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

/-- `1 / √(npq) → 0`. -/
theorem clt_tendsto_inv_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => (√(n * p * (1 - p)))⁻¹) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have h : Tendsto (fun n : ℕ => (n : ℝ) * p * (1 - p)) atTop atTop := by
    simpa [mul_assoc] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (mul_pos hp0 hq0)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)

/-- The mgf of a standardized binomial variable: with `s = t / c`,
`E[e^{t (S - np) / c}] = (q e^{-ps} + p e^{qs})^n`. -/
theorem clt_mgf_binomial [IsProbabilityMeasure P] {S : Ω → ℕ} (hS : Measurable S) {n : ℕ}
    {p : ℝ} (hbin : DlBinomial P S n p) (c t : ℝ) :
    mgf (fun ω => ((S ω : ℝ) - n * p) / c) P t =
      ((1 - p) * Real.exp (-p * (t / c)) + p * Real.exp ((1 - p) * (t / c))) ^ n := by
  have h1 := dl_integral_eq (P := P) hS (fun k : ℕ => Real.exp (t * (((k : ℝ) - n * p) / c)))
  have h2 := dl_tsum_eq_sum (P := P) hS (dl_sum_binomialPmf n p) hbin
    (fun k : ℕ => Real.exp (t * (((k : ℝ) - n * p) / c)))
  rw [mgf]
  refine h1.trans ?_
  rw [h2]
  have e1 : ∀ k : ℕ, Real.exp (t * (((k : ℝ) - n * p) / c)) =
      Real.exp (t / c) ^ k * Real.exp (-(p * (t / c))) ^ n := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have e2 : (1 - p) * Real.exp (-p * (t / c)) + p * Real.exp ((1 - p) * (t / c)) =
      Real.exp (-(p * (t / c))) * (p * Real.exp (t / c) + (1 - p)) := by
    rw [show (1 - p) * (t / c) = -(p * (t / c)) + t / c by ring, Real.exp_add, neg_mul]
    ring
  rw [e2, mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e1, dlBinomialPmf, mul_pow]
  ring

/-- The variable `e^{t (S - np) / c}` is integrable when `S` is binomial. -/
theorem clt_integrable_exp_binomial [IsProbabilityMeasure P] {S : Ω → ℕ} (hS : Measurable S)
    {n : ℕ} {p : ℝ} (hbin : DlBinomial P S n p) (c t : ℝ) :
    Integrable (fun ω => Real.exp (t * (((S ω : ℝ) - n * p) / c))) P := by
  refine (dl_integrable_iff (P := P) hS
    (fun k : ℕ => Real.exp (t * (((k : ℝ) - n * p) / c)))).2 ?_
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [dl_prob_eq_zero hS (dl_sum_binomialPmf n p) hbin (by omega), zero_mul]

/-- The mgf of the standardized binomial tends to `e^{t² / 2}`, the mgf of `N(0, 1)`. -/
theorem clt_tendsto_mgf_binomial {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ((1 - p) * Real.exp (-p * (t / √(n * p * (1 - p)))) +
      p * Real.exp ((1 - p) * (t / √(n * p * (1 - p))))) ^ n) atTop
      (𝓝 (Real.exp (t ^ 2 / 2))) := by
  have hr := clt_tendsto_inv_sqrt hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  set q := 1 - p with hq
  set g : ℝ → ℝ := fun s => q * Real.exp (-p * s) + p * Real.exp (q * s) with hg
  have hgb : ∀ s, |s| ≤ 1 → |g s - 1 - p * q * s ^ 2 / 2| ≤ |s| ^ 3 := by
    intro s hs
    have hps : |-p * s| ≤ |s| := by
      rw [abs_mul, abs_neg, abs_of_pos hp0]
      nlinarith [abs_nonneg s]
    have hqs : |q * s| ≤ |s| := by
      rw [abs_mul, abs_of_pos hq0]
      nlinarith [abs_nonneg s]
    have h1 := clt_abs_exp_sub_le (hps.trans hs)
    have h2 := clt_abs_exp_sub_le (hqs.trans hs)
    have h3 : |-p * s| ^ 3 ≤ |s| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hps 3
    have h4 : |q * s| ^ 3 ≤ |s| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hqs 3
    have e : g s - 1 - p * q * s ^ 2 / 2 =
        q * (Real.exp (-p * s) - (1 + -p * s + (-p * s) ^ 2 / 2)) +
          p * (Real.exp (q * s) - (1 + q * s + (q * s) ^ 2 / 2)) := by
      simp only [hg]
      rw [hq]
      ring
    rw [e]
    generalize Real.exp (-p * s) - (1 + -p * s + (-p * s) ^ 2 / 2) = a at h1 ⊢
    generalize Real.exp (q * s) - (1 + q * s + (q * s) ^ 2 / 2) = b at h2 ⊢
    calc |q * a + p * b| ≤ |q * a| + |p * b| := abs_add_le _ _
      _ = q * |a| + p * |b| := by rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos hp0]
      _ ≤ q * |s| ^ 3 + p * |s| ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_left (h1.trans h3) hq0.le)
            (mul_le_mul_of_nonneg_left (h2.trans h4) hp0.le)
      _ = |s| ^ 3 := by rw [hq]; ring
  set r : ℕ → ℝ := fun n => √(n * p * q) with hr_def
  have hc : Tendsto (fun n : ℕ => (n : ℝ) * (g (t / r n) - 1)) atTop (𝓝 (t ^ 2 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => |t| ^ 3 / (p * q) * (r n)⁻¹) atTop (𝓝 0) := by
      simpa using hr.const_mul (|t| ^ 3 / (p * q))
    have hsm : ∀ᶠ n : ℕ in atTop, |t| * (r n)⁻¹ ≤ 1 :=
      (by simpa using hr.const_mul |t| :
        Tendsto (fun n : ℕ => |t| * (r n)⁻¹) atTop (𝓝 0)).eventually (ge_mem_nhds one_pos)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ h0)
    filter_upwards [hsm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hnpq : (0 : ℝ) < n * p * q := mul_pos (mul_pos hn0 hp0) hq0
    have hrpos : 0 < r n := Real.sqrt_pos.2 hnpq
    have hr2 : r n ^ 2 = n * p * q := Real.sq_sqrt hnpq.le
    have hs : |t / r n| ≤ 1 := by
      rw [abs_div, abs_of_pos hrpos, div_eq_mul_inv]
      exact hn
    have hb := hgb _ hs
    have e : (n : ℝ) * (g (t / r n) - 1) - t ^ 2 / 2 =
        n * (g (t / r n) - 1 - p * q * (t / r n) ^ 2 / 2) := by
      rw [div_pow, hr2]
      field_simp
    rw [norm_norm, Real.norm_eq_abs, e, abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |g (t / r n) - 1 - p * q * (t / r n) ^ 2 / 2|
        ≤ n * |t / r n| ^ 3 := mul_le_mul_of_nonneg_left hb hn0.le
      _ = |t| ^ 3 / (p * q) * (r n)⁻¹ := by
        rw [abs_div, abs_of_pos hrpos, div_pow,
          show r n ^ 3 = (n * p * q) * r n by rw [← hr2]; ring]
        field_simp
  refine (clt_exp_limit hc).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  rw [mul_div_cancel_left₀ _ hn0.ne', add_sub_cancel]

/-- The standardized binomial variables `Zₙ = (Sₙ - np) / √(npq)` converge in distribution to
the standard normal law, by the continuity theorem for mgfs. -/
theorem clt_tendstoInDistribution_binomial [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ}
    (hS : ∀ n, Measurable (S n)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hbin : ∀ n, DlBinomial P (S n) n p) :
    TendstoInDistribution (fun n ω => ((S n ω : ℝ) - n * p) / √(n * p * (1 - p))) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hZ' : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine clt_mgf_continuity (fun n => ?_) aemeasurable_id one_pos (fun n t _ => ?_)
    (fun t _ => ?_) (fun t _ => ?_)
  · exact ((Measurable.of_discrete (f := fun k : ℕ =>
      ((k : ℝ) - n * p) / √(n * p * (1 - p)))).comp (hS n)).aemeasurable
  · exact clt_integrable_exp_binomial (hS n) (hbin n) _ t
  · exact integrable_exp_mul_gaussianReal t
  · have e : mgf id (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := by
      rw [mgf_gaussianReal hZ']
      simp
    rw [e]
    exact (clt_tendsto_mgf_binomial hp0 hp1 t).congr fun n =>
      (clt_mgf_binomial (hS n) (hbin n) _ t).symm

/-- **Theorem (de Moivre and Laplace).** Let `Sₙ` be binomial with the parameters `n` and
`p ∈ (0, 1)`, let `q = 1 - p`, and let `Zₙ = (Sₙ - np) / √(npq)`.
1. Local form. For each `A > 0`,
   `max over k with |x_k| ≤ A of |√(npq) P(Sₙ = k) / φ(x_k) - 1| → 0` as `n → ∞`.
2. Integral form. For all `a < b`, `P(a ≤ Zₙ ≤ b) → Φ(b) - Φ(a)`. For each real `x`,
   `P(Zₙ ≤ x) → Φ(x)`.

In Lean: `x_k = (k - np) / √(npq)`, and the local form says that for each `ε > 0`, eventually
all `k ≤ n` with `|x_k| ≤ A` have the ratio within `ε` of `1`. The variables `Sₙ` live on one
space `Ω`. The local form holds for every `A`. -/
@[book "thm:de-moivre-laplace"]
theorem clt_de_moivre_laplace [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ}
    (hS : ∀ n, Measurable (S n)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hbin : ∀ n, DlBinomial P (S n) n p) :
    (∀ A : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |((k : ℝ) - n * p) / √(n * p * (1 - p))| ≤ A →
      |√(n * p * (1 - p)) * P.real {ω | S n ω = k} /
        clStdNormalPdf (((k : ℝ) - n * p) / √(n * p * (1 - p))) - 1| ≤ ε) ∧
    (∀ a b : ℝ, a < b → Tendsto (fun n : ℕ => P.real {ω |
      a ≤ ((S n ω : ℝ) - n * p) / √(n * p * (1 - p)) ∧
        ((S n ω : ℝ) - n * p) / √(n * p * (1 - p)) ≤ b}) atTop (𝓝 (clPhi b - clPhi a))) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => P.real {ω |
      ((S n ω : ℝ) - n * p) / √(n * p * (1 - p)) ≤ x}) atTop (𝓝 (clPhi x))) := by
  have h := clt_tendstoInDistribution_binomial hS hp0 hp1 hbin
  have hZ' : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ⟨fun A ε hε => ?_, fun a b hab => ?_, fun x => clt_tendsto_clPhi h hZ' x⟩
  · filter_upwards [clt_local_binomial hp0 hp1 A hε] with n hn k hk hx
    rw [hbin n k hk]
    exact hn k hk hx
  · have key := clt_tendsto_measureReal_of_frontier h (measurableSet_Icc (a := a) (b := b)) (by
      rw [Measure.map_id, frontier_Icc hab.le]
      exact (Set.toFinite _).measure_zero _)
    have hval : (gaussianReal 0 1).real (id ⁻¹' Icc a b) = clPhi b - clPhi a := by
      rw [preimage_id, clPhi_eq_cdf, clPhi_eq_cdf, cdf_eq_real, cdf_eq_real,
        ← Iio_union_Icc_eq_Iic hab.le,
        measureReal_union (Set.disjoint_left.2 fun y (hy : y ∈ Iio a) (hy' : y ∈ Icc a b) =>
          not_le.2 hy hy'.1)
          measurableSet_Icc, measureReal_congr Iio_ae_eq_Iic]
      ring
    rw [hval] at key
    exact key

/-- **Proposition (normal approximation with the continuity correction).** Let `Sₙ` be binomial
with the parameters `n` and `p ∈ (0, 1)`, and let `q = 1 - p`. For integers `a ≤ b` put
`Nₙ(a, b) = Φ((b + 1/2 - np) / √(npq)) - Φ((a - 1/2 - np) / √(npq))`. Then
`sup over a ≤ b of |P(a ≤ Sₙ ≤ b) - Nₙ(a, b)| → 0` as `n → ∞`.

In Lean: the supremum tends to `0` in the form: for each `ε > 0`, eventually the difference is
at most `ε` for all integers `a ≤ b`. -/
@[book "prop:normal-approximation-binomial"]
theorem clt_normal_approximation_binomial [IsProbabilityMeasure P] {S : ℕ → Ω → ℕ}
    (hS : ∀ n, Measurable (S n)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hbin : ∀ n, DlBinomial P (S n) n p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℤ, a ≤ b →
      |P.real {ω | a ≤ (S n ω : ℤ) ∧ (S n ω : ℤ) ≤ b} -
        (clPhi (((b : ℝ) + 1 / 2 - n * p) / √(n * p * (1 - p))) -
          clPhi (((a : ℝ) - 1 / 2 - n * p) / √(n * p * (1 - p))))| ≤ ε := by
  have hq0 : 0 < 1 - p := by linarith
  have h := clt_tendstoInDistribution_binomial hS hp0 hp1 hbin
  have hZ' : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hu := Metric.tendstoUniformly_iff.1 (clt_tendstoUniformly_clPhi h hZ') (ε / 4)
    (by positivity)
  filter_upwards [hu, (clt_tendsto_inv_sqrt hp0 hp1).eventually (ge_mem_nhds hε),
    eventually_ge_atTop 1] with n hn hh hn1 a b hab
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  set c := √(n * p * (1 - p)) with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos (mul_pos hn0 hp0) hq0)
  have hset : ∀ m : ℤ, {ω | (S n ω : ℤ) ≤ m} =
      {ω | ((S n ω : ℝ) - n * p) / c ≤ ((m : ℝ) - n * p) / c} := by
    intro m
    ext ω
    simp only [mem_ofPred_eq]
    rw [div_le_div_iff_of_pos_right hc, sub_le_sub_iff_right]
    constructor <;> intro hω <;> exact_mod_cast hω
  have e1 : {ω | a ≤ (S n ω : ℤ) ∧ (S n ω : ℤ) ≤ b} =
      {ω | (S n ω : ℤ) ≤ b} \ {ω | (S n ω : ℤ) ≤ a - 1} := by
    ext ω
    simp only [Set.mem_sdiff, mem_ofPred_eq]
    omega
  have hsub : {ω | (S n ω : ℤ) ≤ a - 1} ⊆ {ω | (S n ω : ℤ) ≤ b} := fun ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    omega
  rw [e1, measureReal_sdiff hsub
    (hS n (MeasurableSet.of_discrete (s := {k : ℕ | (k : ℤ) ≤ a - 1}))), hset b, hset (a - 1)]
  set xb := ((b : ℝ) - n * p) / c with hxb
  set xa := (((a - 1 : ℤ) : ℝ) - n * p) / c with hxa
  have h1 := hn xb
  have h2 := hn xa
  rw [Real.dist_eq] at h1 h2
  have h3 := clt_abs_clPhi_sub_le xb (xb + c⁻¹ / 2)
  have h4 := clt_abs_clPhi_sub_le xa (xa + c⁻¹ / 2)
  have hd : ∀ y : ℝ, |y + c⁻¹ / 2 - y| = c⁻¹ / 2 := fun y => by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [hd] at h3 h4
  have eb : ((b : ℝ) + 1 / 2 - n * p) / c = xb + c⁻¹ / 2 := by
    rw [hxb]
    ring
  have ea : ((a : ℝ) - 1 / 2 - n * p) / c = xa + c⁻¹ / 2 := by
    rw [hxa]
    push_cast
    ring
  rw [eb, ea]
  rw [abs_lt] at h1 h2
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ### The Galton board -/

/-- **Algorithm (Galton board).** Input: the number `n` of rows and the number `m` of balls.
Output: the counts `c₀, …, cₙ` of the bins.
1. set `c_k = 0` for `k = 0, …, n`
2. for `b = 1, …, m`:
3. set `k = 0`
4. for `r = 1, …, n`: with the probability `1/2`, set `k = k + 1`
5. set `c_k = c_k + 1`
6. return `c₀, …, cₙ`

In Lean: the random choices are part of the input. Each ball is a list of coin flips, `true`
for a step to the right; the first `n` flips of a ball decide its bin `k`, the number of
`true`s among them, and the number `m` of balls is the length of the list. -/
@[book "alg:galton-board"]
def cltGaltonBoard (n : ℕ) (balls : List (List Bool)) : List ℕ :=
  balls.foldl (fun c path => c.modify ((path.take n).count true) (· + 1))
    (List.replicate (n + 1) 0)

/-- The Galton board returns the `n + 1` counts `c₀, …, cₙ`. -/
theorem cltGaltonBoard_length (n : ℕ) (balls : List (List Bool)) :
    (cltGaltonBoard n balls).length = n + 1 := by
  suffices h : ∀ c : List ℕ, (balls.foldl
      (fun c path => c.modify ((path.take n).count true) (· + 1)) c).length = c.length by
    rw [cltGaltonBoard, h, List.length_replicate]
  induction balls with
  | nil => intro c; rfl
  | cons b bs ih =>
    intro c
    rw [List.foldl_cons, ih]
    simp

/-! ### Uses of the central limit theorem -/

/-- **Definition (confidence interval).** Let `θ` be an unknown number, and let `L` and `U` be
random variables, computed from data, with `L ≤ U`. The interval `[L, U]` is a confidence
interval for `θ` with the level `1 - α` when `P(L ≤ θ ≤ U) ≥ 1 - α`. -/
@[book "def:confidence-interval"]
def CltConfidenceInterval (P : Measure Ω) (L U : Ω → ℝ) (θ α : ℝ) : Prop :=
  (∀ ω, L ω ≤ U ω) ∧ 1 - α ≤ P.real {ω | L ω ≤ θ ∧ θ ≤ U ω}

/-- **Definition (confidence interval).** A sequence of intervals `[Lₙ, Uₙ]` has the asymptotic
level `1 - α` when `P(Lₙ ≤ θ ≤ Uₙ) → 1 - α`. -/
@[book "def:confidence-interval"]
def CltAsymptoticLevel (P : Measure Ω) (L U : ℕ → Ω → ℝ) (θ α : ℝ) : Prop :=
  Tendsto (fun n => P.real {ω | L n ω ≤ θ ∧ θ ≤ U n ω}) atTop (𝓝 (1 - α))

/-! ### The Berry-Esseen bound -/

/-- The Berry-Esseen bound with the constant `C = 0.4748`, as a statement: for each `n ≥ 1`
and each real `x`, `|P(Zₙ ≤ x) - Φ(x)| ≤ C ρ / (σ³ √n)`, where `Zₙ` is the standardized sum. -/
def CltBerryEsseenBound (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ σ ρ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
    |P.real {ω | cltStandardizedSum X μ σ n ω ≤ x} - clPhi x| ≤ 0.4748 * ρ / (σ ^ 3 * √n)

/-- **Proposition (Berry-Esseen bound).** Let `X₁, X₂, …` be i.i.d. with the mean `μ`, the
variance `σ² > 0` and the finite third absolute central moment `ρ = E[|X₁ - μ|³]`. Let
`Zₙ = (Sₙ - nμ) / (σ √n)`. Then for each `n ≥ 1`,
`sup_x |P(Zₙ ≤ x) - Φ(x)| ≤ C ρ / (σ³ √n)` with `C = 0.4748`.

In Lean: the proof of the rate needs the smoothing inequality of Esseen, which Mathlib does not
have; the book proves it in Volume P3. The statement of the bound is `CltBerryEsseenBound`. This
theorem proves the weaker form that follows from this chapter: under the same hypotheses, with a
finite third moment `MemLp (X 0) 3 P`, the distance `sup_x |P(Zₙ ≤ x) - Φ(x)|` tends to `0`.

Partial: The bound `C ρ / (σ³ √n)` with `C = 0.4748` for each `n ≥ 1` is left out. -/
theorem clt_berry_esseen_weak [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 3 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ σ : ℝ}
    (hμ : P[X 0] = μ) (hσ : 0 < σ) (hvar : Var[X 0; P] = σ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |P.real {ω | cltStandardizedSum X μ σ n ω ≤ x} - clPhi x| ≤ ε := by
  have hX2 : MemLp (X 0) 2 P := hX.mono_exponent (by norm_num)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := (clt_central_limit hX2 hindep hident hμ hσ hvar hZ).2
  filter_upwards [Metric.tendstoUniformly_iff.1 h ε hε] with n hn x
  have := hn x
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

end Math3.P1
