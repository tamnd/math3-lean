/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Module.Cardinality
import Math3.P1.Ch05DiscreteDistributions
import Math3.P3.Ch01MeasureFoundations

/-!
# P3 Chapter 5: Weak convergence, laws and distribution functions

This module states and proves results of Chapter 5 of the volume P3.

* Weak convergence of laws on a metric space, and convergence in law of random elements.
* The standardised binomial laws do not converge set by set.
* The portmanteau theorem with its five statements, and the continuous mapping theorem.
* On the line, weak convergence is the convergence of the distribution functions.
* Skorokhod's representation on the line, by the quantile functions.
* The laws `δ_n` and `N(0, n)`, which have no weakly convergent subsequence.
* Helly's selection theorem.

The module `Math3.P3.Ch05Prokhorov` has the results of the chapter on tight families, on random
elements of a Polish space and on the distances between laws.

Not stated here: `alg:wconv-kolmogorov-distance` and `alg:wconv-levy-distance`, which are
programs. The Go tests of the handbook check them.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section Weak

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

/-- **Definition (weak convergence).** Laws `μ_n` on `S` converge weakly to a law `μ`, written
`μ_n ⇒ μ`, if `∫ f dμ_n → ∫ f dμ` for each bounded continuous function `f : S → ℝ`. -/
@[book "def:wconv-weak"]
def wconvWeak (μs : ℕ → Measure S) (μ : Measure S) : Prop :=
  ∀ f : S →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))

/-- **Definition (convergence in law).** Random elements `X_n` and `X` of `S` converge in law,
written `X_n ⇒ X`, if their laws converge weakly: `E[f(X_n)] → E[f(X)]` for each bounded
continuous function `f : S → ℝ`.

In Lean: `X_n` lives on its own probability space `(Ω_n, P_n)`, and the limit is `Z` on
`(Ω', P')`. The form with the means is `wconvInLaw_iff`. -/
@[book "def:wconv-weak"]
def wconvInLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → S) (P' : Measure Ω') (Z : Ω' → S) : Prop :=
  wconvWeak (fun n => (P n).map (X n)) (P'.map Z)

/-- Convergence in law by the means of bounded continuous functions. -/
theorem wconvInLaw_iff [OpensMeasurableSpace S] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → S}
    {P' : Measure Ω'} {Z : Ω' → S} (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    wconvInLaw P X P' Z ↔
      ∀ f : S →ᵇ ℝ, Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  refine forall_congr' fun f => ?_
  have h1 : ∀ n, ∫ x, f x ∂(P n).map (X n) = ∫ ω, f (X n ω) ∂P n := fun n =>
    integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable
  have h2 : ∫ x, f x ∂P'.map Z = ∫ ω, f (Z ω) ∂P' :=
    integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable
  simp only [h1, h2]

/-- For laws, the weak convergence of the chapter is the convergence in the topology of
Mathlib's `ProbabilityMeasure`. -/
theorem wconvWeak_iff_tendsto [OpensMeasurableSpace S] {μs : ℕ → Measure S}
    [∀ n, IsProbabilityMeasure (μs n)] {μ : Measure S} [IsProbabilityMeasure μ] :
    wconvWeak μs μ ↔
      Tendsto (fun n => (μs n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact Iff.rfl

/-- The weak limit is unique. -/
theorem wconvWeak_unique [BorelSpace S] {μs : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μs n)]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h1 : wconvWeak μs μ)
    (h2 : wconvWeak μs ν) : μ = ν :=
  (Measure.toProbabilityMeasure_inj _ _).1
    (tendsto_nhds_unique (wconvWeak_iff_tendsto.1 h1) (wconvWeak_iff_tendsto.1 h2))

/-- A subsequence of a weakly convergent sequence has the same limit. -/
theorem wconvWeak_comp {μs : ℕ → Measure S} {μ : Measure S} (h : wconvWeak μs μ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : wconvWeak (μs ∘ φ) μ :=
  fun f => (h f).comp hφ.tendsto_atTop

/-- **Definition (continuity set).** Let `μ` be a law on a metric space `S`. A Borel set `A ⊆ S`
is a continuity set of `μ` if its boundary `∂A` has `μ(∂A) = 0`.

In Lean: the boundary is `frontier A`, the closure of `A` without its interior. -/
@[book "def:wconv-continuity-set"]
def wconvContinuitySet (μ : Measure S) (A : Set S) : Prop :=
  MeasurableSet A ∧ μ (frontier A) = 0

/-- **Theorem (portmanteau theorem).** Let `μ_n` and `μ` be laws on a metric space `S`. The
following are equivalent. 1. `μ_n ⇒ μ`. 2. `∫ f dμ_n → ∫ f dμ` for each bounded Lipschitz
function `f`. 3. `limsup_n μ_n(F) ≤ μ(F)` for each closed set `F`. 4. `liminf_n μ_n(G) ≥ μ(G)`
for each open set `G`. 5. `μ_n(A) → μ(A)` for each continuity set `A` of `μ`. -/
@[book "thm:wconv-portmanteau"]
theorem wconv_portmanteau [BorelSpace S] (μs : ℕ → Measure S) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    [wconvWeak μs μ,
      ∀ f : S → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
        Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)),
      ∀ F, IsClosed F → limsup (fun n => μs n F) atTop ≤ μ F,
      ∀ G, IsOpen G → μ G ≤ liminf (fun n => μs n G) atTop,
      ∀ A, wconvContinuitySet μ A → Tendsto (fun n => μs n A) atTop (𝓝 (μ A))].TFAE := by
  tfae_have 1 → 2 := by
    rintro h f ⟨C, hC⟩ ⟨K, hK⟩
    exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hK.continuous C hC)
  tfae_have 2 → 1 := by
    intro h
    rw [wconvWeak_iff_tendsto, tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨C, hC⟩ hK
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    refine h f ⟨C + |f x₀|, fun x => ?_⟩ hK
    have h1 := hC x x₀
    rw [Real.dist_eq] at h1
    have h2 := abs_add_le (f x - f x₀) (f x₀)
    rw [sub_add_cancel] at h2
    linarith
  tfae_have 1 → 3 := fun h F hF =>
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (wconvWeak_iff_tendsto.1 h) hF
  tfae_have 3 ↔ 4 := limsup_measure_closed_le_iff_liminf_measure_open_ge
  tfae_have 3 → 1 := fun h =>
    wconvWeak_iff_tendsto.2 (tendsto_of_forall_isClosed_limsup_le' h)
  tfae_have 1 → 5 := fun h A hA =>
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (wconvWeak_iff_tendsto.1 h)
      hA.2
  tfae_have 5 → 3 := fun h F hF =>
    limsup_measure_closed_le_of_forall_tendsto_measure (fun hE h0 => h _ ⟨hE, h0⟩) F hF
  tfae_finish

/-- The mapping theorem for laws: if `μ_n ⇒ μ`, `h` is Borel and `μ(D_h) = 0`, then
`μ_n ∘ h⁻¹ ⇒ μ ∘ h⁻¹`. -/
theorem wconv_mapping_law [BorelSpace S] {S' : Type*} [MetricSpace S'] [MeasurableSpace S']
    [BorelSpace S'] {μs : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μs n)] {μ : Measure S}
    [IsProbabilityMeasure μ] {h : S → S'} (hh : Measurable h) (hw : wconvWeak μs μ)
    (hD : μ {x | ¬ ContinuousAt h x} = 0) :
    wconvWeak (fun n => (μs n).map h) (μ.map h) := by
  refine ((wconv_portmanteau _ _).out 1 3).2 fun F hF => ?_
  have h1 : wconvWeak μs μ ↔ ∀ F, IsClosed F → limsup (fun n => μs n F) atTop ≤ μ F :=
    (wconv_portmanteau μs μ).out 1 3
  have h3 := h1.1 hw (closure (h ⁻¹' F)) isClosed_closure
  have hsub : closure (h ⁻¹' F) ⊆ h ⁻¹' F ∪ {x | ¬ ContinuousAt h x} := by
    intro x hx
    by_cases hc : ContinuousAt h x
    · exact Or.inl (hF.closure_subset
        (closure_mono (image_preimage_subset h F) (mem_closure_image hc hx)))
    · exact Or.inr hc
  rw [Measure.map_apply hh hF.measurableSet]
  calc limsup (fun n => (μs n).map h F) atTop
      ≤ limsup (fun n => μs n (closure (h ⁻¹' F))) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        simp only [Measure.map_apply hh hF.measurableSet]
        exact measure_mono subset_closure
    _ ≤ μ (closure (h ⁻¹' F)) := h3
    _ ≤ μ (h ⁻¹' F) + μ {x | ¬ ContinuousAt h x} := (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (h ⁻¹' F) := by rw [hD, add_zero]

/-- **Theorem (continuous mapping theorem).** Let `S` and `S'` be metric spaces, and let
`h : S → S'` be Borel. If `μ_n ⇒ μ` on `S` and `μ(D_h) = 0`, then `μ_n ∘ h⁻¹ ⇒ μ ∘ h⁻¹` on `S'`.
In terms of random elements: if `X_n ⇒ X` and `P(X ∈ D_h) = 0`, then `h(X_n) ⇒ h(X)`.

In Lean: `D_h` is the set of the points at which `h` is not continuous. -/
@[book "thm:wconv-mapping"]
theorem wconv_mapping [BorelSpace S] {S' : Type*} [MetricSpace S'] [MeasurableSpace S']
    [BorelSpace S'] {h : S → S'} (hh : Measurable h) :
    (∀ (μs : ℕ → Measure S) (μ : Measure S), (∀ n, IsProbabilityMeasure (μs n)) →
      IsProbabilityMeasure μ → wconvWeak μs μ → μ {x | ¬ ContinuousAt h x} = 0 →
      wconvWeak (fun n => (μs n).map h) (μ.map h)) ∧
    ∀ (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (Ω' : Type*) [MeasurableSpace Ω']
      (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → S) (P' : Measure Ω') (Z : Ω' → S),
      (∀ n, IsProbabilityMeasure (P n)) → IsProbabilityMeasure P' → (∀ n, Measurable (X n)) →
      Measurable Z → wconvInLaw P X P' Z → P' {ω | ¬ ContinuousAt h (Z ω)} = 0 →
      wconvInLaw P (fun n ω => h (X n ω)) P' (fun ω => h (Z ω)) := by
  refine ⟨fun μs μ _ _ hw hD => wconv_mapping_law hh hw hD, ?_⟩
  intro Ω _ Ω' _ P X P' Z _ _ hX hZ hw hD
  have hDm : MeasurableSet {x | ¬ ContinuousAt h x} :=
    (IsGδ.setOfPred_continuousAt h).measurableSet.compl
  have h1 := wconv_mapping_law hh hw (by rw [Measure.map_apply hZ hDm]; exact hD)
  have e1 : ∀ n, ((P n).map (X n)).map h = (P n).map (fun ω => h (X n ω)) := fun n =>
    Measure.map_map hh (hX n)
  have e2 : (P'.map Z).map h = P'.map (fun ω => h (Z ω)) := Measure.map_map hh hZ
  simp only [e1, e2] at h1
  exact h1

end Weak

section Lattice

/-- **Proposition (set by set convergence fails).** Let `A` be the set of all values
`(k - np)/√(np(1-p))` for `n ≥ 1` and `0 ≤ k ≤ n`. Then `P(X_n ∈ A) = 1` for each `n`, but
`P(Z ∈ A) = 0`.

In Lean: `X_n = (S_n - np)/√(np(1-p))`, where `S_n` has the binomial distribution with the
parameters `n` and `p`, and the law of `Z` is the standard normal law. -/
@[book "prop:wconv-lattice"]
theorem wconv_lattice {p : ℝ} {A : Set ℝ}
    (hA : A = {x | ∃ n k : ℕ, 1 ≤ n ∧ k ≤ n ∧ x = (k - n * p) / √(n * p * (1 - p))}) :
    (∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℕ), 1 ≤ n →
      IsProbabilityMeasure P → Measurable N → P1.DlBinomial P N n p →
      P {ω | ((N ω : ℝ) - n * p) / √(n * p * (1 - p)) ∈ A} = 1) ∧
    ProbabilityTheory.gaussianReal 0 1 A = 0 := by
  constructor
  · intro n Ω _ P N hn _ hN hb
    have h1 : P.real (⋃ k ∈ Finset.range (n + 1), {ω | N ω = k}) = 1 := by
      rw [measureReal_biUnion_finset]
      · have h2 : ∀ k ∈ Finset.range (n + 1), P.real {ω | N ω = k} =
            p ^ k * (1 - p) ^ (n - k) * n.choose k := fun k hk => by
          rw [hb k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), P1.dlBinomialPmf]
          ring
        rw [Finset.sum_congr rfl h2, ← add_pow]
        simp
      · intro i _ j _ hij
        exact Set.disjoint_left.2 fun ω h1 h2 => hij (h1.symm.trans h2)
      · intro k _
        exact hN (measurableSet_singleton k)
    have h2 : P (⋃ k ∈ Finset.range (n + 1), {ω | N ω = k}) = 1 := by
      rw [← ofReal_measureReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one (h2.symm.trans_le (measure_mono ?_))
    intro ω hω
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, exists_prop] at hω
    obtain ⟨k, hk, hNk⟩ := hω
    rw [mem_ofPred_eq, hA]
    exact ⟨n, k, hn, Nat.lt_succ_iff.1 hk, by rw [hNk]⟩
  · have hc : A.Countable := by
      have : A ⊆ range fun q : ℕ × ℕ => ((q.2 : ℝ) - q.1 * p) / √(q.1 * p * (1 - p)) := by
        rw [hA]
        rintro x ⟨n, k, -, -, rfl⟩
        exact ⟨(n, k), rfl⟩
      exact (countable_range _).mono this
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact hc.measure_zero _

end Lattice

section Line

/-- A nondecreasing function has a point of continuity between any two points. -/
theorem wconv_exists_continuityPoint {F : ℝ → ℝ} (hF : Monotone F) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ ContinuousAt F x := by
  have hd := Set.Countable.dense_compl ℝ hF.countable_not_continuousAt
  obtain ⟨x, hx, h1⟩ := hd.exists_between hab
  exact ⟨x, h1.1, h1.2, not_not.1 hx⟩

/-- If distribution functions `F_n` converge to `G` at the points of continuity of `G`, then the
quantile functions converge at each `u ∈ (0, 1)` where the quantile function of `G` is
continuous. -/
theorem wconv_quantile_tendsto {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ n, P1.RvCdfLike (F n))
    (hG : P1.RvCdfLike G)
    (h : ∀ x, ContinuousAt G x → Tendsto (fun n => F n x) atTop (𝓝 (G x))) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (P1.rvQuantile G) u) :
    Tendsto (fun n => P1.rvQuantile (F n) u) atTop (𝓝 (P1.rvQuantile G u)) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨x, hyx, hxq, hxc⟩ := wconv_exists_continuityPoint hG.1 hy
    have h1 : G x < u := by
      by_contra hcon
      exact absurd ((P1.rvQuantile_le_iff hG hu x).2 (not_lt.1 hcon)) (not_le.2 hxq)
    filter_upwards [(h x hxc).eventually_lt_const h1] with n hn
    refine hyx.trans ?_
    by_contra hcon
    exact absurd ((P1.rvQuantile_le_iff (hF n) hu x).1 (not_lt.1 hcon)) (not_le.2 hn)
  · intro y hy
    obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v, u < v ∧ v < 1 ∧ P1.rvQuantile G v < y := by
      have e1 : ∀ᶠ v in 𝓝[>] u, P1.rvQuantile G v < y :=
        (hc.tendsto.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds
      have e2 : ∀ᶠ v in 𝓝[>] u, v ∈ Ioo u 1 := Ioo_mem_nhdsGT hu.2
      obtain ⟨v, a, b⟩ := (e1.and e2).exists
      exact ⟨v, b.1, b.2, a⟩
    obtain ⟨x, h1, h2, hxc⟩ := wconv_exists_continuityPoint hG.1 hv3
    have h3 : u < G x :=
      hv1.trans_le ((P1.rvQuantile_le_iff hG ⟨hu.1.trans hv1, hv2⟩ x).1 h1.le)
    filter_upwards [(h x hxc).eventually_const_lt h3] with n hn
    exact ((P1.rvQuantile_le_iff (hF n) hu x).2 hn.le).trans_lt h2

/-- The quantile function is continuous at almost every point of `(0, 1)`. -/
theorem wconv_quantile_ae_continuousAt {G : ℝ → ℝ} (hG : P1.RvCdfLike G) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 ∧
      ContinuousAt (P1.rvQuantile G) u := by
  have hmono : MonotoneOn (P1.rvQuantile G) (Ioo 0 1) := fun u hu v hv huv =>
    (P1.rvQuantile_le_iff hG hu _).2 (huv.trans ((P1.rvQuantile_le_iff hG hv _).1 le_rfl))
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmono.countable_not_continuousWithinAt.ae_notMem volume] with u hu hmem
  refine ⟨hmem, ?_⟩
  by_contra hcon
  exact hu ⟨hmem, fun hw => hcon (hw.continuousAt (Ioo_mem_nhds hmem.1 hmem.2))⟩

/-- The quantile function of a law carries Lebesgue measure on `(0, 1)` to the law. -/
theorem wconv_map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (P1.rvQuantile (ProbabilityTheory.cdf μ)) = μ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact pspace_map_quantile μ

/-- **Proposition (weak convergence on the line).** Let `μ_n` and `μ` be laws on `ℝ` with the
distribution functions `F_n` and `F`. Then `μ_n ⇒ μ` if and only if `F_n(x) → F(x)` at each point
`x` where `F` is continuous. -/
@[book "prop:wconv-cdf"]
theorem wconv_cdf (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    wconvWeak μs μ ↔ ∀ x, ContinuousAt (ProbabilityTheory.cdf μ) x →
      Tendsto (fun n => ProbabilityTheory.cdf (μs n) x) atTop (𝓝 (ProbabilityTheory.cdf μ x)) := by
  constructor
  · intro hw x hx
    have h0 : μ (frontier (Iic x)) = 0 := by
      rw [frontier_Iic]
      nth_rewrite 1 [← ProbabilityTheory.measure_cdf μ]
      rw [StieltjesFunction.measure_singleton,
        leftLim_eq_of_tendsto (hx.tendsto.mono_left nhdsWithin_le_nhds), sub_self,
        ENNReal.ofReal_zero]
    have h1 : wconvWeak μs μ ↔ ∀ A, wconvContinuitySet μ A →
        Tendsto (fun n => μs n A) atTop (𝓝 (μ A)) := (wconv_portmanteau μs μ).out 1 5
    have h5 := h1.1 hw (Iic x) ⟨measurableSet_Iic, h0⟩
    simp only [ProbabilityTheory.cdf_eq_real]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h5
  · intro h f
    have e : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ∫ x, f x ∂ν =
        ∫ u in Ioo (0 : ℝ) 1, f (P1.rvQuantile (ProbabilityTheory.cdf ν) u) := fun ν _ => by
      nth_rewrite 1 [← wconv_map_quantile ν]
      exact integral_map (P1.rvQuantile_measurable (pspace_cdfLike ν)).aemeasurable
        f.continuous.aestronglyMeasurable
    simp only [e _ inferInstance]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun u => f.norm_coe_le_norm _) ?_
    · exact (f.continuous.measurable.comp
        (P1.rvQuantile_measurable (pspace_cdfLike (μs n)))).aestronglyMeasurable
    · filter_upwards [wconv_quantile_ae_continuousAt (pspace_cdfLike μ)] with u hu
      exact (f.continuous.tendsto _).comp
        (wconv_quantile_tendsto (fun n => pspace_cdfLike (μs n)) (pspace_cdfLike μ) h hu.1 hu.2)

/-- **Proposition (Skorokhod's representation on the line).** Let `μ_n ⇒ μ` be laws on `ℝ` with
the distribution functions `F_n` and `F`. On the space `(0, 1)` with Lebesgue measure, let
`X_n(u) = F_n⁻¹(u)` and `X(u) = F⁻¹(u)`. Then `X_n` has the law `μ_n`, `X` has the law `μ`, and
`X_n(u) → X(u)` at each `u` where `F⁻¹` is continuous. In particular `X_n → X` almost surely.

In Lean: the quantile functions are defined on all of `ℝ`, and the measure is Lebesgue measure
restricted to `(0, 1)`. -/
@[book "prop:wconv-skorokhod-real"]
theorem wconv_skorokhod_real {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hw : wconvWeak μs μ) :
    (∀ n, (volume.restrict (Ioo (0 : ℝ) 1)).map (P1.rvQuantile (ProbabilityTheory.cdf (μs n))) =
      μs n) ∧
    (volume.restrict (Ioo (0 : ℝ) 1)).map (P1.rvQuantile (ProbabilityTheory.cdf μ)) = μ ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (P1.rvQuantile (ProbabilityTheory.cdf μ)) u →
      Tendsto (fun n => P1.rvQuantile (ProbabilityTheory.cdf (μs n)) u) atTop
        (𝓝 (P1.rvQuantile (ProbabilityTheory.cdf μ) u))) ∧
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => P1.rvQuantile (ProbabilityTheory.cdf (μs n)) u) atTop
        (𝓝 (P1.rvQuantile (ProbabilityTheory.cdf μ) u)) := by
  have h3 : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (P1.rvQuantile (ProbabilityTheory.cdf μ)) u →
      Tendsto (fun n => P1.rvQuantile (ProbabilityTheory.cdf (μs n)) u) atTop
        (𝓝 (P1.rvQuantile (ProbabilityTheory.cdf μ) u)) := fun u hu hc =>
    wconv_quantile_tendsto (fun n => pspace_cdfLike (μs n)) (pspace_cdfLike μ)
      ((wconv_cdf μs μ).1 hw) hu hc
  refine ⟨fun n => wconv_map_quantile (μs n), wconv_map_quantile μ, h3, ?_⟩
  filter_upwards [wconv_quantile_ae_continuousAt (pspace_cdfLike μ)] with u hu
  exact h3 u hu.1 hu.2

end Line

section Escape

/-- If the mass of each bounded interval tends to `0`, then there is no weak limit. -/
theorem wconv_not_weak_of_escape {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    (h : ∀ M : ℕ, Tendsto (fun n => μs n (Ioo (-M : ℝ) M)) atTop (𝓝 0)) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : ¬ wconvWeak μs μ := by
  intro hw
  have h1 : wconvWeak μs μ ↔ ∀ G, IsOpen G → μ G ≤ liminf (fun n => μs n G) atTop :=
    (wconv_portmanteau μs μ).out 1 4
  have h4 := h1.1 hw
  have h0 : ∀ M : ℕ, μ (Ioo (-M : ℝ) M) = 0 := fun M =>
    le_antisymm ((h4 _ isOpen_Ioo).trans (h M).liminf_eq.le) bot_le
  have hu : (⋃ M : ℕ, Ioo (-M : ℝ) M) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    exact ⟨M, abs_lt.1 hM⟩
  have h1 : μ univ = 0 := by
    rw [← hu]
    exact measure_iUnion_null h0
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- The normal law with the variance `v` gives an interval `(-M, M)` at most the mass
`2M / √(2πv)`. -/
theorem wconv_gaussian_Ioo_le {v : ℝ≥0} (hv : v ≠ 0) (M : ℕ) :
    ProbabilityTheory.gaussianReal 0 v (Ioo (-M : ℝ) M) ≤
      ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) * ENNReal.ofReal (2 * M) := by
  rw [ProbabilityTheory.gaussianReal_apply _ hv]
  calc ∫⁻ x in Ioo (-M : ℝ) M, ProbabilityTheory.gaussianPDF 0 v x
      ≤ ∫⁻ _ in Ioo (-M : ℝ) M, ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [ProbabilityTheory.gaussianPDFReal_def]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div, neg_nonpos]
        positivity
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        congr 2
        ring

/-- **Proposition (a sequence with no convergent subsequence).** Neither the laws `δ_n` nor the
laws `N(0, n)` have a weakly convergent subsequence. -/
@[book "prop:wconv-escape"]
theorem wconv_escape {φ : ℕ → ℕ} (hφ : StrictMono φ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ wconvWeak (fun k => Measure.dirac (φ k : ℝ)) μ ∧
    ¬ wconvWeak (fun k => ProbabilityTheory.gaussianReal 0 (φ k : ℝ≥0)) μ := by
  constructor
  · refine wconv_not_weak_of_escape (fun M => ?_) μ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with k hk
    rw [Measure.dirac_apply' _ measurableSet_Ioo, indicator_of_notMem]
    intro hmem
    have h1 : (φ k : ℝ) < M := hmem.2
    have h2 : φ k < M := by exact_mod_cast h1
    exact absurd (hk.trans (hφ.id_le k)) (not_le.2 h2)
  · refine wconv_not_weak_of_escape (fun M => ?_) μ
    have hlim : Tendsto (fun k => ENNReal.ofReal ((√(2 * Real.pi * (φ k : ℝ≥0)))⁻¹) *
        ENNReal.ofReal (2 * M)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => (√(2 * Real.pi * ((φ k : ℝ≥0) : ℝ)))⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
        refine Tendsto.const_mul_atTop (by positivity) ?_
        simp only [NNReal.coe_natCast]
        exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
        (Or.inr (ENNReal.ofReal_ne_top (r := 2 * M)))
      rwa [ENNReal.ofReal_zero, zero_mul] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine wconv_gaussian_Ioo_le ?_ M
    exact_mod_cast (Nat.lt_of_lt_of_le hk (hφ.id_le k)).ne'

end Escape

section Helly

/-- A function `G : ℝ → [0, 1]` is a defective distribution function if it is nondecreasing and
right continuous. -/
def wconvDefectiveCdf (G : ℝ → ℝ) : Prop :=
  (∀ x, G x ∈ Icc (0 : ℝ) 1) ∧ Monotone G ∧ ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G x))

/-- **Theorem (Helly's selection theorem).** Let `F_1, F_2, …` be distribution functions on `ℝ`.
There are a subsequence `F_{n_k}` and a defective distribution function `G` such that
`F_{n_k}(x) → G(x)` at each point `x` where `G` is continuous.

In Lean: a distribution function is any function with the properties 1 to 3 of
`thm:cdf-properties`, and `φ k` is the index `n_k`. -/
@[book "thm:wconv-helly"]
theorem wconv_helly {F : ℕ → ℝ → ℝ} (hF : ∀ n, P1.RvCdfLike (F n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℝ → ℝ, wconvDefectiveCdf G ∧
      ∀ x, ContinuousAt G x → Tendsto (fun k => F (φ k) x) atTop (𝓝 (G x)) := by
  let g : ℕ → ℚ → Icc (0 : ℝ) 1 := fun n q => ⟨F n q, (hF n).nonneg q, (hF n).le_one q⟩
  obtain ⟨H, φ, hφ, hH⟩ := CompactSpace.tendsto_subseq g
  have hH' : ∀ q : ℚ, Tendsto (fun k => F (φ k) q) atTop (𝓝 (H q : ℝ)) := fun q =>
    (continuous_subtype_val.tendsto _).comp (((continuous_apply q).tendsto H).comp hH)
  have hHm : ∀ p q : ℚ, p ≤ q → (H p : ℝ) ≤ H q := fun p q hpq =>
    le_of_tendsto_of_tendsto' (hH' p) (hH' q) fun k => (hF _).1 (by exact_mod_cast hpq)
  let A : ℝ → Set ℝ := fun x => {y | ∃ q : ℚ, x < q ∧ (H q : ℝ) = y}
  let G : ℝ → ℝ := fun x => sInf (A x)
  have hne : ∀ x, (A x).Nonempty := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨H q, q, hq, rfl⟩
  have hbd : ∀ x, BddBelow (A x) := fun x => ⟨0, by
    rintro y ⟨q, -, rfl⟩
    exact (H q).2.1⟩
  have hle : ∀ (x : ℝ) (q : ℚ), x < q → G x ≤ H q := fun x q hq => csInf_le (hbd x) ⟨q, hq, rfl⟩
  have hge : ∀ (x : ℝ) (q : ℚ), (q : ℝ) ≤ x → (H q : ℝ) ≤ G x := fun x q hq => by
    refine le_csInf (hne x) ?_
    rintro y ⟨r, hr, rfl⟩
    exact hHm q r (by exact_mod_cast hq.trans hr.le)
  have hGm : Monotone G := fun x y hxy => by
    refine le_csInf (hne y) ?_
    rintro z ⟨r, hr, rfl⟩
    exact hle x r (hxy.trans_lt hr)
  have hex : ∀ x y : ℝ, G x < y → ∃ q : ℚ, x < q ∧ (H q : ℝ) < y := fun x y hy => by
    obtain ⟨z, ⟨q, hq, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (hne x) hy
    exact ⟨q, hq, hz⟩
  refine ⟨φ, hφ, G, ⟨fun x => ⟨?_, ?_⟩, hGm, fun x => ?_⟩, fun x hx => ?_⟩
  · refine le_csInf (hne x) ?_
    rintro y ⟨q, -, rfl⟩
    exact (H q).2.1
  · obtain ⟨q, hq⟩ := exists_rat_gt x
    exact (hle x q hq).trans (H q).2.2
  · rw [tendsto_order]
    constructor
    · intro y hy
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hy.trans_le (hGm (le_of_lt hz))
    · intro y hy
      obtain ⟨q, hq, hqy⟩ := hex x y hy
      filter_upwards [Ioo_mem_nhdsGT hq] with z hz
      exact (hle z q hz.2).trans_lt hqy
  · rw [tendsto_order]
    constructor
    · intro y hy
      have e1 : ∀ᶠ z in 𝓝[<] x, y < G z :=
        (hx.tendsto.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds
      obtain ⟨z, hz1, hz2⟩ := (e1.and self_mem_nhdsWithin).exists
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show z < x from hz2)
      filter_upwards [(hH' r).eventually_const_lt (hz1.trans_le (hle z r hr1))] with k hk
      exact hk.trans_le ((hF _).1 hr2.le)
    · intro y hy
      obtain ⟨q, hq, hqy⟩ := hex x y hy
      filter_upwards [(hH' q).eventually_lt_const hqy] with k hk
      exact ((hF _).1 hq.le).trans_lt hk

end Helly

end Math3.P3
