/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Math3.N23.Ch04Division
import Math3.N23.Ch04Tauberian
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# N23 Chapter 4: the Tauberian theorems of Wiener and of Pitt

Wiener's theorem for one kernel and for a family of kernels, the theorem on the closed span of the
translates of one function, and Pitt's theorem for bounded and slowly decreasing functions. The
common step is `mem_of_isClosed_of_convL1_mem`: a closed subspace of `L¹(ℝ)` that contains all
functions `k * u`, for kernels `k` whose transforms have no common zero, is the whole space.
-/

namespace Math3.N23

open Set Filter MeasureTheory Topology
open scoped Real FourierTransform Convolution ENNReal

/-! ## Closed subspaces of `L¹(ℝ)` -/

/-- The mean `∫ v(y) g(· - s y) dy`. Its transform is `v̂(s ξ) ĝ(ξ)`. -/
noncomputable def dilatedMean (v g : LineL1) (s : ℝ) : LineL1 :=
  ∫ y : ℝ, (v y : ℂ) • translateL1 (s * y) g

theorem integrable_dilatedMean (v g : LineL1) (s : ℝ) :
    Integrable fun y : ℝ => (v y : ℂ) • translateL1 (s * y) g := by
  refine ((L1.integrable_coeFn v).norm.mul_const ‖g‖).mono'
    ((L1.integrable_coeFn v).aestronglyMeasurable.smul
      ((continuous_translateL1 g).comp (continuous_const_mul s)).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, LinearIsometry.norm_map]

theorem fourierL1_dilatedMean (v g : LineL1) (s ξ : ℝ) :
    fourierL1 ξ (dilatedMean v g s) = fourierL1 (s * ξ) v * fourierL1 ξ g := by
  rw [dilatedMean, ← (fourierL1 ξ).integral_comp_comm (integrable_dilatedMean v g s)]
  have h1 : fourierL1 (s * ξ) v =
      ∫ t : ℝ, Complex.exp (((-2 * π * t * (s * ξ) : ℝ) : ℂ) * Complex.I) * v t := rfl
  rw [h1, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_smul, smul_eq_mul, fourierL1_translateL1]
  have h2 : -2 * π * (s * t) * ξ = -2 * π * t * (s * ξ) := by ring
  rw [h2]
  ring

/-- The functions in `L¹(ℝ)` whose transforms have compact support are dense. -/
theorem exists_bandlimited_norm_sub_lt (g : LineL1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℝ) (g' : LineL1), (∀ ξ, A < |ξ| → fourierL1 ξ g' = 0) ∧ ‖g' - g‖ < ε := by
  obtain ⟨V, hV, hV1, hV2⟩ := exists_bandlimited_window
  set v : LineL1 := hV.toL1 V with hv
  obtain ⟨s, hs1, hs2⟩ := ((((tendsto_integral_norm_translateL1_sub v g).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const hε).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs2
  refine ⟨2 / s, dilatedMean v g s, fun ξ hξ => ?_, lt_of_le_of_lt ?_ hs1⟩
  · rw [fourierL1_dilatedMean, hv, fourierL1_toL1, hV2, zero_mul]
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact ((div_lt_iff₀ hs).1 hξ).le
  · have h1 : ∫ y : ℝ, (v : ℝ → ℂ) y = 1 := by
      have h2 : fourierL1 0 v = 1 := by
        rw [hv, fourierL1_toL1, hV1]
        simp
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp
    have h2 : g = ∫ y : ℝ, (v y : ℂ) • g := by
      rw [integral_smul_const, h1, one_smul]
    have h3 : dilatedMean v g s - g =
        ∫ y : ℝ, ((v y : ℂ) • translateL1 (s * y) g - (v y : ℂ) • g) := by
      rw [integral_sub (integrable_dilatedMean v g s) ((L1.integrable_coeFn v).smul_const g), ← h2]
      rfl
    rw [h3]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← smul_sub, norm_smul]

/-- A closed subspace of `L¹(ℝ)` that contains the functions `k * u` for all `k` in a set `K`
whose transforms have no common zero and for all `u`, contains each function in `L¹(ℝ)`. -/
theorem mem_of_isClosed_of_convL1_mem {K : Set LineL1} (hK : ∀ ξ, ∃ k ∈ K, fourierL1 ξ k ≠ 0)
    {S : Submodule ℂ LineL1} (hS : IsClosed (S : Set LineL1))
    (hKS : ∀ k ∈ K, ∀ u, convL1 k u ∈ S) (g : LineL1) : g ∈ S := by
  have h1 : g ∈ closure (S : Set LineL1) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨A, g', hg', hgε⟩ := exists_bandlimited_norm_sub_lt g hε
    refine ⟨g', ?_, by rwa [dist_comm, dist_eq_norm]⟩
    have h2 := mem_span_convL1 (K := K) (A := A) (fun ξ _ => hK ξ) hg'
    have h3 : Submodule.span ℂ {G : LineL1 | ∃ k ∈ K, ∃ u, G = convL1 k u} ≤ S := by
      refine Submodule.span_le.2 ?_
      rintro G ⟨k, hk, u, rfl⟩
      exact hKS k hk u
    exact h3 h2
  rwa [hS.closure_eq] at h1

/-- The integral of a function with values in a closed subspace is in the subspace. -/
theorem integral_mem_of_isClosed_submodule {S : Submodule ℂ LineL1}
    (hS : IsClosed (S : Set LineL1)) {F : ℝ → LineL1} (hF : Integrable F) (h : ∀ y, F y ∈ S) :
    ∫ y, F y ∈ S := by
  have := hS
  have h1 := S.mkQL.integral_comp_comm hF
  have h2 : ∀ y, S.mkQL (F y) = 0 := fun y => (Submodule.Quotient.mk_eq_zero S).2 (h y)
  simp only [h2, integral_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero S).1 h1.symm

/-! ## Wiener's theorem -/

/-- The value `(g * h)(x) = ∫ g(t) h(x - t) dt` for a bounded measurable `h`, as a functional of
`g ∈ L¹(ℝ)`. -/
noncomputable def meanL1 {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M) (x : ℝ) :
    LineL1 →L[ℂ] ℂ :=
  pairL1 (fun t => h (x - t)) M (hm.comp (measurable_const.sub measurable_id))
    fun t => hM (x - t)

theorem meanL1_toL1 {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M) (x : ℝ)
    {g : ℝ → ℂ} (hg : Integrable g) :
    meanL1 hm hM x (hg.toL1 g) = (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x := by
  rw [meanL1, pairL1_toL1, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  exact mul_comm _ _

theorem norm_meanL1_le {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M) (x : ℝ)
    (g : LineL1) : ‖meanL1 hm hM x g‖ ≤ M * ‖g‖ := norm_pairL1_le _ _ g

theorem meanL1_translateL1 {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M)
    (x y : ℝ) (g : LineL1) : meanL1 hm hM x (translateL1 y g) = meanL1 hm hM (x - y) g := by
  rw [meanL1, meanL1, pairL1_translateL1, pairL1_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  have h1 : x - (t + y) = x - y - t := by ring
  rw [h1]

/-- The functions `g ∈ L¹(ℝ)` with `(g * h)(x) → c ĝ(0)` as `x → ∞` form a subspace. -/
noncomputable def wienerSubmodule {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M)
    (c : ℂ) : Submodule ℂ LineL1 where
  carrier := {g | Tendsto (fun x => meanL1 hm hM x g) atTop (𝓝 (c * fourierL1 0 g))}
  add_mem' := fun {f g} hf hg => by
    have hf' : Tendsto (fun x => meanL1 hm hM x f) atTop (𝓝 (c * fourierL1 0 f)) := hf
    have hg' : Tendsto (fun x => meanL1 hm hM x g) atTop (𝓝 (c * fourierL1 0 g)) := hg
    have h1 := hf'.add hg'
    simp only [← map_add, ← mul_add] at h1
    exact h1
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, mul_zero]
    exact tendsto_const_nhds
  smul_mem' := fun a g hg => by
    have hg' : Tendsto (fun x => meanL1 hm hM x g) atTop (𝓝 (c * fourierL1 0 g)) := hg
    have h1 := hg'.const_mul a
    have h2 : a * (c * fourierL1 0 g) = c * fourierL1 0 (a • g) := by
      rw [map_smul, smul_eq_mul]
      ring
    rw [h2] at h1
    refine h1.congr fun x => ?_
    rw [map_smul, smul_eq_mul]

theorem mem_wienerSubmodule {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M)
    (c : ℂ) (g : LineL1) : g ∈ wienerSubmodule hm hM c ↔
      Tendsto (fun x => meanL1 hm hM x g) atTop (𝓝 (c * fourierL1 0 g)) := Iff.rfl

theorem isClosed_wienerSubmodule {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h) (hM : ∀ x, ‖h x‖ ≤ M)
    (c : ℂ) : IsClosed (wienerSubmodule hm hM c : Set LineL1) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (mem_wienerSubmodule hm hM c g).2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hC : 0 < M + ‖c‖ + 1 := by positivity
  obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 hg (ε / 2 / (M + ‖c‖ + 1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hC] at hd
  have h1 := Metric.tendsto_nhds.1 ((mem_wienerSubmodule hm hM c g').1 hg') (ε / 2) (half_pos hε)
  filter_upwards [h1] with x hx
  rw [dist_eq_norm] at hx ⊢
  have h2 : meanL1 hm hM x g - c * fourierL1 0 g =
      (meanL1 hm hM x g' - c * fourierL1 0 g') +
        (meanL1 hm hM x (g - g') - c * fourierL1 0 (g - g')) := by
    rw [map_sub, map_sub]
    ring
  have h3 : ‖meanL1 hm hM x (g - g')‖ ≤ M * ‖g - g'‖ := norm_meanL1_le hm hM x _
  have h4 : ‖c * fourierL1 0 (g - g')‖ ≤ ‖c‖ * ‖g - g'‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierL1_le 0 _) (norm_nonneg c)
  have h5 : ‖g - g'‖ * (M + ‖c‖ + 1) = M * ‖g - g'‖ + ‖c‖ * ‖g - g'‖ + ‖g - g'‖ := by ring
  rw [h2]
  have h6 := norm_add_le (meanL1 hm hM x g' - c * fourierL1 0 g')
    (meanL1 hm hM x (g - g') - c * fourierL1 0 (g - g'))
  have h7 := norm_sub_le (meanL1 hm hM x (g - g')) (c * fourierL1 0 (g - g'))
  linarith [norm_nonneg (g - g')]

/-- If `(k * h)(x)` has the limit `c k̂(0)`, then `((k * u) * h)(x)` has the limit
`c k̂(0) û(0)`. -/
theorem convL1_mem_wienerSubmodule {h : ℝ → ℂ} {M : ℝ} (hm : Measurable h)
    (hM : ∀ x, ‖h x‖ ≤ M) (c : ℂ) {k : LineL1} (hk : k ∈ wienerSubmodule hm hM c) (u : LineL1) :
    convL1 k u ∈ wienerSubmodule hm hM c := by
  rw [mem_wienerSubmodule, convL1_comm, fourierL1_convL1]
  have h0 : ∀ x, meanL1 hm hM x (convL1 u k) = ∫ y : ℝ, u y * meanL1 hm hM (x - y) k := fun x => by
    rw [clm_convL1]
    simp only [meanL1_translateL1]
  have hu : fourierL1 0 u = ∫ y : ℝ, (u : ℝ → ℂ) y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp
  have h1 : c * (fourierL1 0 u * fourierL1 0 k) =
      ∫ y : ℝ, (u : ℝ → ℂ) y * (c * fourierL1 0 k) := by
    rw [integral_mul_const, ← hu]
    ring
  simp only [h0]
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖(u : ℝ → ℂ) y‖ * (M * ‖k‖)) (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ae_of_all _ fun y => ?_)
    ((L1.integrable_coeFn u).norm.mul_const _) (ae_of_all _ fun y => ?_)
  · have h2 : Continuous fun y : ℝ => meanL1 hm hM (x - y) k := by
      simp only [← meanL1_translateL1]
      exact (meanL1 hm hM x).continuous.comp (continuous_translateL1 k)
    exact (L1.integrable_coeFn u).aestronglyMeasurable.mul h2.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_meanL1_le hm hM _ _) (norm_nonneg _)
  · have h2 : Tendsto (fun x : ℝ => x - y) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right atTop (-y) tendsto_id
    exact (((mem_wienerSubmodule hm hM c k).1 hk).comp h2).const_mul _

/-- **Wiener's theorem for a family of kernels.** Let `K` be a set of functions in `L¹(ℝ)` such
that for each real `ξ` there is `k ∈ K` with `k̂(ξ) ≠ 0`. Let `h : ℝ → ℂ` be bounded and
measurable, and let `c ∈ ℂ`. If `(k * h)(x) → c k̂(0)` as `x → ∞` for each `k ∈ K`, then
`(g * h)(x) → c ĝ(0)` as `x → ∞` for each `g ∈ L¹(ℝ)`. -/
@[book "cor:taub-wiener-family"]
theorem taub_wiener_family {K : Set (ℝ → ℂ)} (hK : ∀ k ∈ K, Integrable k)
    (hK0 : ∀ ξ, ∃ k ∈ K, 𝓕 k ξ ≠ 0) {h : ℝ → ℂ} (hm : Measurable h) (hb : ∃ M, ∀ x, ‖h x‖ ≤ M)
    {c : ℂ} (hlim : ∀ k ∈ K, Tendsto (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) atTop
      (𝓝 (c * 𝓕 k 0))) {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) atTop (𝓝 (c * 𝓕 g 0)) := by
  obtain ⟨M, hM⟩ := hb
  have h1 := mem_of_isClosed_of_convL1_mem
    (K := {k : LineL1 | ∃ (f : ℝ → ℂ) (hf : Integrable f), f ∈ K ∧ k = hf.toL1 f})
    (fun ξ => by
      obtain ⟨k, hk, hkξ⟩ := hK0 ξ
      refine ⟨(hK k hk).toL1 k, ⟨k, hK k hk, hk, rfl⟩, ?_⟩
      rw [fourierL1_toL1]
      exact hkξ) (isClosed_wienerSubmodule hm hM c)
    (fun k hk u => by
      obtain ⟨f, hf, hfK, rfl⟩ := hk
      refine convL1_mem_wienerSubmodule hm hM c ((mem_wienerSubmodule hm hM c _).2 ?_) u
      rw [fourierL1_toL1]
      exact (hlim f hfK).congr fun x => (meanL1_toL1 hm hM x hf).symm) (hg.toL1 g)
  rw [mem_wienerSubmodule, fourierL1_toL1] at h1
  exact h1.congr fun x => meanL1_toL1 hm hM x hg

/-- **Wiener's Tauberian theorem.** Let `k ∈ L¹(ℝ)` with `k̂(ξ) ≠ 0` for all real `ξ`, let
`h : ℝ → ℂ` be bounded and measurable, and let `c ∈ ℂ`. If `(k * h)(x) → c k̂(0)` as `x → ∞`, then
`(g * h)(x) → c ĝ(0)` as `x → ∞` for each `g ∈ L¹(ℝ)`. -/
@[book "thm:taub-wiener"]
theorem taub_wiener {k : ℝ → ℂ} (hk : Integrable k) (hk0 : ∀ ξ, 𝓕 k ξ ≠ 0) {h : ℝ → ℂ}
    (hm : Measurable h) (hb : ∃ M, ∀ x, ‖h x‖ ≤ M) {c : ℂ}
    (hlim : Tendsto (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) atTop (𝓝 (c * 𝓕 k 0)))
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) atTop (𝓝 (c * 𝓕 g 0)) := by
  refine taub_wiener_family (K := {k}) (fun f hf => ?_) (fun ξ => ⟨k, rfl, hk0 ξ⟩) hm hb
    (fun f hf => ?_) hg
  · rw [mem_singleton_iff.1 hf]
    exact hk
  · rw [mem_singleton_iff.1 hf]
    exact hlim

/-! ## Translates of one function -/

/-- **Wiener's theorem on translates.** Let `k ∈ L¹(ℝ)`. The finite linear combinations of the
translates `k(· - y)`, `y ∈ ℝ`, with complex coefficients are dense in `L¹(ℝ)` if and only if
`k̂(ξ) ≠ 0` for all real `ξ`. -/
@[book "thm:taub-closure"]
theorem taub_closure {k : ℝ → ℂ} (hk : Integrable k) :
    Dense (Submodule.span ℂ (range fun y : ℝ =>
        (hk.comp_sub_right y).toL1 fun x => k (x - y)) : Set (Lp ℂ 1 (volume : Measure ℝ))) ↔
      ∀ ξ, 𝓕 k ξ ≠ 0 := by
  have ht : ∀ y : ℝ, (hk.comp_sub_right y).toL1 (fun x => k (x - y)) =
      translateL1 y (hk.toL1 k) := fun y =>
    Lp.ext ((Integrable.coeFn_toL1 _).trans (coeFn_translateL1_toL1 y hk).symm)
  simp only [ht]
  constructor
  · intro hd ξ hξ
    obtain ⟨V, hV, hV1, -⟩ := exists_bandlimited_window
    have h1 : fourierL1 ξ (windowL1 hV 1 ξ) = 1 := by
      rw [fourierL1_windowL1 hV one_pos, hV1]
      simp
    have h2 : Submodule.span ℂ (range fun y : ℝ => translateL1 y (hk.toL1 k)) ≤
        LinearMap.ker (fourierL1 ξ).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro G ⟨y, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      have h3 : fourierL1 ξ (translateL1 y (hk.toL1 k)) = 0 := by
        rw [fourierL1_translateL1, fourierL1_toL1, hξ, mul_zero]
      exact h3
    have h3 : (fourierL1 ξ : LineL1 → ℂ) = fun _ => 0 :=
      Continuous.ext_on hd (fourierL1 ξ).continuous continuous_const fun G hG => h2 hG
    have h4 := congrFun h3 (windowL1 hV 1 ξ)
    rw [h1] at h4
    exact one_ne_zero h4
  · intro h0
    set S := Submodule.span ℂ (range fun y : ℝ => translateL1 y (hk.toL1 k)) with hS
    have h1 : ∀ g : LineL1, g ∈ S.topologicalClosure :=
      mem_of_isClosed_of_convL1_mem (K := {hk.toL1 k}) (fun ξ => ⟨_, rfl, by
        rw [fourierL1_toL1]
        exact h0 ξ⟩) S.isClosed_topologicalClosure fun k' hk' u => by
          rw [mem_singleton_iff.1 hk', convL1_comm]
          refine integral_mem_of_isClosed_submodule S.isClosed_topologicalClosure
            (integrable_smul_translateL1 u (hk.toL1 k)) fun y => ?_
          exact S.topologicalClosure.smul_mem _
            (S.le_topologicalClosure (Submodule.subset_span ⟨y, rfl⟩))
    exact fun g => h1 g

/-! ## Pitt's theorem -/

/-- Under the hypotheses of Pitt's theorem, the means of `h` over short intervals have a limit. -/
theorem tendsto_setIntegral_Icc_sub {K : Set (ℝ → ℂ)} (hK : ∀ k ∈ K, Integrable k)
    (hK0 : ∀ ξ, ∃ k ∈ K, 𝓕 k ξ ≠ 0) {h : ℝ → ℝ} (hm : Measurable h) (hb : ∃ M, ∀ x, |h x| ≤ M)
    {c : ℝ} (hlim : ∀ k ∈ K, Tendsto
      (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun x => (h x : ℂ)) atTop
      (𝓝 ((c : ℂ) * 𝓕 k 0))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun x : ℝ => ∫ t in Icc a b, h (x - t)) atTop (𝓝 (c * (b - a))) := by
  have hg : Integrable (indicator (Icc a b) fun _ : ℝ => (1 : ℂ)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have h1 := taub_wiener_family hK hK0 (Complex.measurable_ofReal.comp hm)
    (by
      obtain ⟨M, hM⟩ := hb
      refine ⟨M, fun x => ?_⟩
      rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
      exact hM x) hlim hg
  have h2 : 𝓕 (indicator (Icc a b) fun _ : ℝ => (1 : ℂ)) 0 = ((b - a : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hab,
      Complex.real_smul, mul_one]
  rw [h2, ← Complex.ofReal_mul] at h1
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.ofReal_re] at h3
  refine h3.congr fun x => ?_
  have h4 : (indicator (Icc a b) (fun _ : ℝ => (1 : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (Complex.ofReal ∘ h)) x = ((∫ t in Icc a b, h (x - t) : ℝ) : ℂ) := by
    rw [convolution_def, ← integral_complex_ofReal, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [ContinuousLinearMap.mul_apply', Function.comp_apply]
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht, indicator_of_mem ht, one_mul]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  rw [Function.comp_apply, h4, Complex.ofReal_re]

/-- **Pitt's theorem.** Let `h : ℝ → ℝ` be bounded, measurable and slowly decreasing at `+∞`, and
let `c ∈ ℝ`. Suppose that there is `k ∈ L¹(ℝ)` with `k̂(ξ) ≠ 0` for all real `ξ` and
`(k * h)(x) → c k̂(0)` as `x → ∞`, or that there is a set `K` of functions in `L¹(ℝ)` with
`(k * h)(x) → c k̂(0)` as `x → ∞` for each `k ∈ K`, such that for each real `ξ` some `k ∈ K` has
`k̂(ξ) ≠ 0`. Then `h(x) → c` as `x → ∞`. -/
@[book "thm:taub-pitt"]
theorem taub_pitt {h : ℝ → ℝ} (hm : Measurable h) (hb : ∃ M, ∀ x, |h x| ≤ M)
    (hs : IsSlowlyDecreasing h) {c : ℝ}
    (hK : (∃ k : ℝ → ℂ, Integrable k ∧ (∀ ξ, 𝓕 k ξ ≠ 0) ∧
        Tendsto (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun x => (h x : ℂ)) atTop
          (𝓝 ((c : ℂ) * 𝓕 k 0))) ∨
      ∃ K : Set (ℝ → ℂ), (∀ k ∈ K, Integrable k) ∧
        (∀ k ∈ K, Tendsto (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun x => (h x : ℂ)) atTop
          (𝓝 ((c : ℂ) * 𝓕 k 0))) ∧ ∀ ξ, ∃ k ∈ K, 𝓕 k ξ ≠ 0) :
    Tendsto h atTop (𝓝 c) := by
  obtain ⟨K, hKi, hKl, hK0⟩ : ∃ K : Set (ℝ → ℂ), (∀ k ∈ K, Integrable k) ∧
      (∀ k ∈ K, Tendsto (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun x => (h x : ℂ)) atTop
        (𝓝 ((c : ℂ) * 𝓕 k 0))) ∧ ∀ ξ, ∃ k ∈ K, 𝓕 k ξ ≠ 0 := by
    rcases hK with ⟨k, hk, hk0, hkl⟩ | hK
    · refine ⟨{k}, fun f hf => ?_, fun f hf => ?_, fun ξ => ⟨k, rfl, hk0 ξ⟩⟩
      · rw [mem_singleton_iff.1 hf]
        exact hk
      · rw [mem_singleton_iff.1 hf]
        exact hkl
    · exact hK
  have hi : ∀ x a b : ℝ, IntegrableOn (fun t => h (x - t)) (Icc a b) := fun x a b => by
    obtain ⟨M, hM⟩ := hb
    refine Measure.integrableOn_of_bounded (M := M)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    exact hM _
  have hconst : ∀ (r : ℝ) {a b : ℝ}, a ≤ b → ∫ _ in Icc a b, r = (b - a) * r := fun r a b hab => by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
  have hcint : ∀ r a b : ℝ, IntegrableOn (fun _ : ℝ => r) (Icc a b) := fun r a b =>
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, X, hX⟩ := hs (ε / 2) (half_pos hε)
  have hδε : 0 < δ * (ε / 2) := mul_pos hδ (half_pos hε)
  have l1 := tendsto_setIntegral_Icc_sub hKi hK0 hm hb hKl (a := -δ) (b := 0) (by linarith)
  have l2 := tendsto_setIntegral_Icc_sub hKi hK0 hm hb hKl (a := 0) (b := δ) hδ.le
  filter_upwards [l1.eventually_lt_const (u := c * (0 - -δ) + δ * (ε / 2)) (by linarith),
    l2.eventually_const_lt (u := c * (δ - 0) - δ * (ε / 2)) (by linarith),
    eventually_ge_atTop (X + δ)] with x h1 h2 hx
  have e1 : (0 - -δ) * (h x - ε / 2) ≤ ∫ t in Icc (-δ) 0, h (x - t) := by
    rw [← hconst (h x - ε / 2) (by linarith : -δ ≤ 0)]
    refine setIntegral_mono_on (hcint _ _ _) (hi _ _ _) measurableSet_Icc fun t ht => ?_
    have := hX x (x - t) (by linarith) (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  have e2 : ∫ t in Icc 0 δ, h (x - t) ≤ (δ - 0) * (h x + ε / 2) := by
    rw [← hconst (h x + ε / 2) hδ.le]
    refine setIntegral_mono_on (hi _ _ _) (hcint _ _ _) measurableSet_Icc fun t ht => ?_
    have := hX (x - t) x (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.2])
    linarith
  have e3 : δ * (h x - ε / 2) < δ * (c + ε / 2) := by linarith
  have e4 : δ * (c - ε / 2) < δ * (h x + ε / 2) := by linarith
  have e5 := lt_of_mul_lt_mul_left e3 hδ.le
  have e6 := lt_of_mul_lt_mul_left e4 hδ.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Math3.N23
