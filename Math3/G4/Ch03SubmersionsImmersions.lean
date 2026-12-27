/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Math3.G4.Ch01SmoothManifolds

/-!
# G4 Manifolds, Chapter 3: Submersions, immersions and embeddings

This file states the chapter on maps of constant rank and submanifolds. It covers:

* the rank of a smooth map at a point, and maps of constant rank;
* immersions, submersions and smooth embeddings;
* the rank can only go up near a point;
* a proper injective immersion is an embedding with a closed image;
* the figure eight `t ↦ (sin 2t, sin t)` on `(-π, π)` is an injective immersion, but not a
  smooth embedding;
* the line `t ↦ (e^{2πit}, e^{2πiαt})` on the torus, for irrational `α`, is an injective immersion
  with a dense image, and not a smooth embedding;
* slice charts, embedded submanifolds and immersed submanifolds;
* the graph of a smooth map on an open set of `ℝ^m` is an embedded submanifold;
* critical points, critical values, regular values and regular level sets.

The rank, immersions and submersions use Mathlib's derivative `mfderiv`. Mathlib's own
`Manifold.IsImmersion` and `Manifold.IsSmoothEmbedding` use charts in which the map is linear;
they are not used here.

Not stated here: the rank theorem and the local forms of immersions and submersions, the slice
chart theorem, the tangent space of a submanifold, the regular level set theorem, the orthogonal
group and `SO(3)` as level sets, the Lorentz group, local sections of submersions, submersions as
open maps, the characteristic property of submersions, the Hopf map, and the smooth structure of
an immersed submanifold. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch03SubmersionsImmersions`.
-/

namespace Math3.G4

open Set Module Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### Rank, immersions and submersions -/

/-- **Rank of a smooth map.** Let $F \colon M \to N$ be a smooth map between manifolds, and let
$p \in M$. The rank of $F$ at $p$ is the rank of the linear map
$dF_p \colon T_pM \to T_{F(p)}N$, written $\operatorname{rank}_p F$.

In Lean: the dimension of the range of Mathlib's derivative `mfderiv I I' F p`. -/
@[book "def:sie-rank"]
noncomputable def rankAt (F : M → N) (p : M) : ℕ :=
  finrank ℝ (LinearMap.range (mfderiv I I' F p).toLinearMap)

/-- **Rank of a smooth map.** The map $F$ has constant rank $r$ when $\operatorname{rank}_p F = r$
at each point $p$ of $M$. -/
@[book "def:sie-rank"]
def HasConstantRank (F : M → N) (r : ℕ) : Prop :=
  ∀ p, rankAt I I' F p = r

/-- **Immersion.** A smooth map $F \colon M \to N$ is an immersion when $dF_p$ is injective at
each point $p \in M$.

In Lean: `F` is smooth, and `mfderiv I I' F p` is injective at each point. -/
@[book "def:sie-immersion"]
def IsSmoothImmersion (F : M → N) : Prop :=
  ContMDiff I I' ∞ F ∧ ∀ p, Injective (mfderiv I I' F p)

/-- **Submersion.** A smooth map $F \colon M \to N$ is a submersion when $dF_p$ is surjective at
each point $p \in M$.

In Lean: `F` is smooth, and `mfderiv I I' F p` is onto at each point. -/
@[book "def:sie-submersion"]
def IsSmoothSubmersion (F : M → N) : Prop :=
  ContMDiff I I' ∞ F ∧ ∀ p, Surjective (mfderiv I I' F p)

open Filter in
open scoped Topology in
/-- **The rank can only go up nearby.** Let $F \colon M \to N$ be smooth and
$\operatorname{rank}_p F = r$. Then $p$ has a neighbourhood $U$ with
$\operatorname{rank}_q F \ge r$ for all $q \in U$. In particular, if $F$ is an immersion or a
submersion at $p$, then it is one on a neighbourhood of $p$.

In Lean: the neighbourhood is a statement `∀ᶠ q in 𝓝 p`, and `F` is an immersion or a submersion
at `p` when `mfderiv I I' F p` is injective or onto. The model spaces are finite dimensional. The
proof reads `dF_q` in the trivializations of the tangent bundles at `p` and at `F p`, where it is
continuous in `q`. A basis of the range at `p` lifts to vectors whose images stay linearly
independent near `p`. -/
@[book "prop:sie-rank-semicontinuous"]
theorem rankAt_eventually_ge [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
    [IsManifold I' ∞ N] {F : M → N} (hF : ContMDiff I I' ∞ F) (p : M) :
    (∀ᶠ q in 𝓝 p, rankAt I I' F p ≤ rankAt I I' F q) ∧
    (Injective (mfderiv I I' F p) → ∀ᶠ q in 𝓝 p, Injective (mfderiv I I' F q)) ∧
    (Surjective (mfderiv I I' F p) → ∀ᶠ q in 𝓝 p, Surjective (mfderiv I I' F q)) := by
  let A : M → E →L[ℝ] E' := inTangentCoordinates I I' id F (fun q => mfderiv I I' F q) p
  have hA : ContinuousAt A p :=
    ((hF p).mfderiv_const (m := 0) (by simp)).continuousAt
  have hS : ∀ v : E, (trivializationAt E (TangentSpace I) p).symmL ℝ p v = v := by
    intro v
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H p)]
    exact tangentCoordChange_self (I := I) (mem_extChartAt_source p)
  have hL : ∀ v : E', (trivializationAt E' (TangentSpace I') (F p)).continuousLinearMapAt ℝ (F p) v
      = v := by
    intro v
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H' (F p))]
    exact tangentCoordChange_self (I := I') (mem_extChartAt_source (F p))
  have hAp : ∀ v, A p v = mfderiv I I' F p v := by
    intro v
    change (trivializationAt E' (TangentSpace I') (F p)).continuousLinearMapAt ℝ (F p)
      (mfderiv I I' F p ((trivializationAt E (TangentSpace I) p).symmL ℝ p v)) = _
    rw [hS]
    exact hL _
  set K := LinearMap.range (mfderiv I I' F p).toLinearMap
  let b := Module.finBasis ℝ K
  have hu : ∀ i, ∃ u : E, mfderiv I I' F p u = b i := fun i => (b i).2
  choose u hu using hu
  have hind : LinearIndependent ℝ (fun i => A p (u i)) := by
    have : (fun i => A p (u i)) = K.subtype ∘ b := by
      funext i
      rw [hAp]
      exact hu i
    rw [this]
    exact b.linearIndependent.map' K.subtype K.ker_subtype
  have hcont : ContinuousAt (fun q => fun i => A q (u i)) p :=
    continuousAt_pi.2 fun i => hA.clm_apply continuousAt_const
  have hev : ∀ᶠ q in 𝓝 p, LinearIndependent ℝ (fun i => A q (u i)) :=
    hcont.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds hind)
  have hrank : ∀ᶠ q in 𝓝 p, rankAt I I' F p ≤ rankAt I I' F q := by
    filter_upwards [hev] with q hq
    let S := (trivializationAt E (TangentSpace I) p).symmL ℝ q
    let L := (trivializationAt E' (TangentSpace I') (F p)).continuousLinearMapAt ℝ (F q)
    have h1 : LinearIndependent ℝ (fun i => mfderiv I I' F q (S (u i))) :=
      LinearIndependent.of_comp L.toLinearMap hq
    let w : Fin (finrank ℝ K) → LinearMap.range (mfderiv I I' F q).toLinearMap :=
      fun i => ⟨mfderiv I I' F q (S (u i)), LinearMap.mem_range_self _ _⟩
    have h2 : LinearIndependent ℝ w :=
      LinearIndependent.of_comp (LinearMap.range (mfderiv I I' F q).toLinearMap).subtype h1
    have := h2.fintype_card_le_finrank
    simpa [rankAt, K] using this
  have inj_iff : ∀ L : E →ₗ[ℝ] E', Injective L ↔ finrank ℝ E ≤ finrank ℝ (LinearMap.range L) := by
    intro L
    have := L.finrank_range_add_finrank_ker
    constructor
    · intro h
      rw [LinearMap.finrank_range_of_inj h]
    · intro h
      have h0 : finrank ℝ (LinearMap.ker L) = 0 := by omega
      exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
  have surj_iff : ∀ L : E →ₗ[ℝ] E',
      Surjective L ↔ finrank ℝ E' ≤ finrank ℝ (LinearMap.range L) := by
    intro L
    constructor
    · intro h
      rw [LinearMap.range_eq_top.2 h, finrank_top]
    · intro h
      exact LinearMap.range_eq_top.1
        (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h))
  refine ⟨hrank, fun h => ?_, fun h => ?_⟩
  · filter_upwards [hrank] with q hq
    exact (inj_iff (mfderiv I I' F q).toLinearMap).2
      (((inj_iff (mfderiv I I' F p).toLinearMap).1 h).trans hq)
  · filter_upwards [hrank] with q hq
    exact (surj_iff (mfderiv I I' F q).toLinearMap).2
      (((surj_iff (mfderiv I I' F p).toLinearMap).1 h).trans hq)

/-- **Smooth embedding.** A smooth embedding is a smooth map $F \colon M \to N$ that is an
immersion and a topological embedding, that is, a homeomorphism of $M$ onto the subspace $F(M)$
of $N$.

In Lean: `IsSmoothImmersion` and Mathlib's `Topology.IsEmbedding`. -/
@[book "def:sie-smooth-embedding"]
def IsSmoothEmbedding (F : M → N) : Prop :=
  IsSmoothImmersion I I' F ∧ Topology.IsEmbedding F

/-- **Proper injective immersions are embeddings.** Let $F \colon M \to N$ be an injective
immersion. If $F$ is proper, then $F$ is a smooth embedding and $F(M)$ is closed in $N$. In
particular, each injective immersion of a compact manifold is a smooth embedding.

In Lean: the map is proper when the preimage of each compact set is compact. With `N` Hausdorff
and locally compact, Mathlib's `isProperMap_iff_isCompact_preimage` makes `F` a closed map, and
`Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap` makes it a closed embedding.
For a compact `M`, `Continuous.isClosedEmbedding` gives the same. -/
@[book "thm:sie-proper-embedding"]
theorem isSmoothEmbedding_of_proper [T2Space N] [LocallyCompactSpace N] {F : M → N}
    (hF : IsSmoothImmersion I I' F) (hinj : Injective F) :
    ((∀ K, IsCompact K → IsCompact (F ⁻¹' K)) →
        IsSmoothEmbedding I I' F ∧ IsClosed (range F)) ∧
      (CompactSpace M → IsSmoothEmbedding I I' F) := by
  have hc : Continuous F := hF.1.continuous
  refine ⟨fun hK => ?_, fun _ => ⟨hF, (hc.isClosedEmbedding hinj).isEmbedding⟩⟩
  have hp : IsProperMap F := isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K h => hK K h⟩
  have he := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc hinj hp.isClosedMap
  exact ⟨⟨hF, he.isEmbedding⟩, he.isClosed_range⟩

/-! ### The figure eight -/

/-- The figure eight $\beta(t) = (\sin 2t, \sin t)$. -/
noncomputable def figureEight (t : ℝ) : ℝ × ℝ := (Real.sin (2 * t), Real.sin t)

/-- The interval $(-\pi, \pi)$ as an open subset of $\mathbb{R}$, with its structure of a manifold
of dimension $1$. -/
noncomputable def figureEightDomain : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-Real.pi) Real.pi, isOpen_Ioo⟩

/-- The figure eight is not a topological embedding of $(-\pi, \pi)$: its image is also the image
of the compact interval $[-\pi, \pi]$, but $(-\pi, \pi)$ is not compact. -/
theorem not_isSmoothEmbedding_figureEight :
    ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun t : figureEightDomain => figureEight t) := by
  rintro ⟨-, he⟩
  have h0 : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hrange : range (fun t : figureEightDomain => figureEight t) =
      figureEight '' Icc (-Real.pi) Real.pi := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, Ioo_subset_Icc_self t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t ∈ Ioo (-Real.pi) Real.pi
      · exact ⟨⟨t, h⟩, rfl⟩
      · refine ⟨⟨0, h0⟩, ?_⟩
        have : t = -Real.pi ∨ t = Real.pi := by
          simp only [mem_Ioo, not_and_or, not_lt] at h
          rcases h with h | h
          · left
            linarith [ht.1]
          · right
            linarith [ht.2]
        rcases this with rfl | rfl <;> simp [figureEight]
  have hcont : Continuous figureEight := by
    unfold figureEight
    fun_prop
  have hc : IsCompact (range (fun t : figureEightDomain => figureEight t)) := by
    rw [hrange]
    exact isCompact_Icc.image hcont
  have hu : IsCompact (univ : Set figureEightDomain) := by
    rw [he.isCompact_iff, image_univ]
    exact hc
  have hI := hu.image continuous_subtype_val
  rw [image_univ, Subtype.range_coe] at hI
  have := isCompact_Ioo_iff.mp hI
  linarith [Real.pi_pos]

/-- The figure eight is injective on $(-\pi, \pi)$. If $\sin t = \sin s \ne 0$, then
$\sin 2t = \sin 2s$ gives $\cos t = \cos s$, so $\cos(t - s) = 1$ and $t = s$. -/
theorem figureEight_injOn : InjOn figureEight (Ioo (-Real.pi) Real.pi) := by
  intro t ht s hs h
  simp only [figureEight, Prod.mk.injEq] at h
  obtain ⟨h2, h1⟩ := h
  rw [Real.sin_two_mul, Real.sin_two_mul, h1] at h2
  by_cases hz : Real.sin s = 0
  · have ht0 : t = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt ht.1 ht.2).1 (h1.trans hz)
    have hs0 : s = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hs.1 hs.2).1 hz
    rw [ht0, hs0]
  · have hc : Real.cos t = Real.cos s := by
      have e : 2 * Real.sin s * (Real.cos t - Real.cos s) = 0 := by linarith
      have := (mul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero hz)
      linarith
    have h3 : Real.cos (t - s) = 1 := by
      rw [Real.cos_sub, hc, h1, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1, hs.2])
      (by linarith [ht.2, hs.1])).1 h3
    linarith

open scoped Topology in
/-- The figure eight is an immersion of $(-\pi, \pi)$: its velocity
$\beta'(t) = (2 \cos 2t, \cos t)$ is never $0$, because $\cos t = 0$ gives $\cos 2t = -1$. The
derivative `mfderiv` on the open subset is the derivative `fderiv` of `β`, through Mathlib's
`chartAt_subtype_val_symm_eventuallyEq`. -/
theorem figureEight_isSmoothImmersion :
    IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : figureEightDomain => figureEight t) := by
  have hβ : ContDiff ℝ ∞ figureEight := by
    unfold figureEight
    fun_prop
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : figureEightDomain => figureEight t) :=
    hβ.contMDiff.comp contMDiff_subtype_val
  refine ⟨hs, fun x => ?_⟩
  have hd : ∀ t, HasDerivAt figureEight (2 * Real.cos (2 * t), Real.cos t) t := fun t => by
    have h1 := HasDerivAt.sin (HasDerivAt.const_mul 2 (hasDerivAt_id' t))
    have h2 := Real.hasDerivAt_sin t
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h1 h2) ?_
    exact Prod.ext (by dsimp only; ring) rfl
  have hne : ∀ t, ((2 * Real.cos (2 * t), Real.cos t) : ℝ × ℝ) ≠ 0 := by
    intro t h
    have h1 : 2 * Real.cos (2 * t) = 0 := congrArg Prod.fst h
    have h2 : Real.cos t = 0 := congrArg Prod.snd h
    rw [Real.cos_two_mul, h2] at h1
    norm_num at h1
  have he : (fun t : figureEightDomain => figureEight t) ∘ (chartAt ℝ x).symm =ᶠ[𝓝 (x : ℝ)]
      figureEight := by
    have h := figureEightDomain.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) (x := x)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm] at h
    filter_upwards [h] with y hy
    simp only [Function.comp_apply] at hy ⊢
    rw [← hy]
    rfl
  rw [((hs x).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialEquiv.refl_coe, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, CompTriple.comp_eq,
    modelWithCornersSelf_coe, range_id, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, fderivWithin_univ]
  rw [show (chartAt ℝ x) x = (x : ℝ) from rfl, he.fderiv_eq, (hd x).hasFDerivAt.fderiv,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  refine (ContinuousLinearEquiv.injective _).comp (Injective.comp (fun a b hab => ?_)
    (ContinuousLinearEquiv.injective _))
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply] at hab
  exact smul_left_injective ℝ (hne x) hab

/-- **Proposition (the figure eight is not an embedding).** The injective immersion
$\beta \colon (-\pi, \pi) \to \mathbb{R}^2$, $\beta(t) = (\sin 2t, \sin t)$, is not a smooth
embedding.

In Lean: the interval is the open subset `figureEightDomain` of `ℝ`. The statement gives the three
facts: `β` is injective on the interval, `β` is a smooth immersion, and `β` is not a smooth
embedding. -/
@[book "prop:sie-figure-eight"]
theorem figureEight_not_smoothEmbedding :
    Injective (fun t : figureEightDomain => figureEight t) ∧
      IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : figureEightDomain => figureEight t) ∧
      ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun t : figureEightDomain => figureEight t) :=
  ⟨fun a b h => Subtype.ext (figureEight_injOn a.2 b.2 h), figureEight_isSmoothImmersion,
    not_isSmoothEmbedding_figureEight⟩

/-! ### The dense line on the torus -/

section DenseLine

open Filter Real
open scoped Topology

/-- The line `t ↦ (e^{2πit}, e^{2πiαt})` on the torus `S¹ × S¹`. -/
noncomputable def denseLine (α t : ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * t), Circle.exp (2 * π * (α * t)))

theorem denseLine_injective {α : ℝ} (hα : Irrational α) : Injective (denseLine α) := by
  intro s t h
  simp only [denseLine, Prod.mk.injEq, Circle.exp_eq_exp] at h
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  have hπ : (2 * π) ≠ 0 := by positivity
  have hs : s = t + m := by
    apply mul_left_cancel₀ hπ; linear_combination hm
  have hn' : α * m = n := by
    apply mul_left_cancel₀ hπ; rw [hs] at hn; linear_combination hn
  by_cases hm0 : (m : ℝ) = 0
  · rw [hs, hm0, add_zero]
  · exact absurd (by field_simp; linarith [hn'] : α = (n : ℝ) / m)
      ((irrational_iff_ne_rational α).1 hα n m (by exact_mod_cast hm0))

theorem contMDiff_denseLine (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (denseLine α) := by
  refine ContMDiff.prodMk ?_ ?_
  · exact contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  · exact contMDiff_circleExp.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff

theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  exact contMDiff_coe_sphere

theorem injective_mfderiv_denseLine (α t : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (denseLine α) t) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (denseLine α) t :=
    (contMDiff_denseLine α).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (denseLine α t).1 :=
    contMDiff_circle_coe.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.fst : Circle × Circle → Circle)
      (denseLine α t) := mdifferentiableAt_fst
  have key :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle ↦ (z : ℂ)) ∘ Prod.fst ∘ denseLine α) t v = 0 := by
    rw [mfderiv_comp t hc (hf.comp t hγ), mfderiv_comp t hf hγ]
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero]
  have hg : ((fun z : Circle ↦ (z : ℂ)) ∘ Prod.fst ∘ denseLine α) =
      fun s : ℝ ↦ Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
    ext s; simp [denseLine, Circle.coe_exp]
  have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * π * s : ℝ) : ℂ) * Complex.I)
      ((2 * π : ℝ) * Complex.I) t := by
    have := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp
    simpa using this.mul_const Complex.I
  rw [hg, mfderiv_eq_fderiv, h1.cexp.hasFDerivAt.fderiv] at key
  have hne : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * ((2 * π : ℝ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (by exact_mod_cast (by positivity : (2 * π) ≠ 0)) Complex.I_ne_zero)
  simpa [hne] using key

theorem denseRange_denseLine {α : ℝ} (hα : Irrational α) : DenseRange (denseLine α) := by
  set G : AddSubgroup ℝ := AddSubgroup.closure {α, 1}
  have hG : Dense (G : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 (by simpa using hα)
  set Q : ℝ × ℝ → Circle × Circle := fun x ↦
    (Circle.exp (2 * π * x.1), Circle.exp (2 * π * (α * x.1 + x.2)))
  have hQc : Continuous Q := by fun_prop
  have hQs : Surjective Q := by
    rintro ⟨z, w⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    refine ⟨(u / (2 * π), v / (2 * π) - α * (u / (2 * π))), ?_⟩
    simp only [Q, Prod.mk.injEq]
    constructor
    · congr 1; field_simp
    · congr 1; field_simp; ring
  have hD : Dense (Q '' (univ ×ˢ (G : Set ℝ))) :=
    hQs.denseRange.dense_image hQc (dense_univ.prod hG)
  refine hD.mono ?_
  rintro _ ⟨⟨s, d⟩, ⟨-, hd⟩, rfl⟩
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hd
  refine ⟨s + m, ?_⟩
  simp only [denseLine, Q, Prod.mk.injEq, zsmul_eq_mul, mul_one]
  constructor
  · rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  · rw [show 2 * π * (α * s + (m * α + n)) = 2 * π * (α * (s + m)) + 2 * π * n by ring,
      Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

theorem not_isEmbedding_denseLine (α : ℝ) : ¬ Topology.IsEmbedding (denseLine α) := by
  intro he
  have h0 : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  rw [he.isInducing.nhds_eq_comap, mem_comap] at h0
  obtain ⟨U, hU, hUsub⟩ := h0
  set g : ℝ → Circle × Circle := fun x ↦ (1, Circle.exp (2 * π * x))
  have hg0 : g 0 = denseLine α 0 := by simp [g, denseLine]
  have hgc : Continuous g := by fun_prop
  have hgU : g ⁻¹' U ∈ 𝓝 (0 : ℝ) := hgc.continuousAt.preimage_mem_nhds (by rwa [hg0])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hgU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨j, k, hk0, -, hk⟩ := Real.exists_int_int_abs_mul_sub_le α (n := n + 1) (by omega)
  have hx : (k * α - j : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    push_cast at hk
    have : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hgk : g (k * α - j) = denseLine α k := by
    simp only [g, denseLine, Prod.mk.injEq]
    constructor
    · rw [Circle.exp_two_pi_mul_int]
    · rw [show 2 * π * (k * α - j) = 2 * π * (α * k) + 2 * π * (-j : ℤ) by push_cast; ring,
        Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  have hk' := hUsub (show denseLine α k ∈ U by rw [← hgk]; exact hball hx)
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  simp only [mem_Ioo] at hk'
  linarith [hk'.2]

/-- **Proposition (the dense line).** Let $\alpha$ be an irrational number and let
$\gamma \colon \mathbb{R} \to T^2$, $\gamma(t) = \big( e^{2\pi i t}, e^{2\pi i \alpha t} \big)$.
Then $\gamma$ is an injective immersion, its image is dense in $T^2$, and $\gamma$ is not a smooth
embedding.

In Lean: the torus is `Circle × Circle`, with Mathlib's smooth structure on the unit circle of
`ℂ`, and the curve is `denseLine α`. The statement gives the four facts: `γ` is a smooth
immersion, `γ` is injective, its range is dense, and `γ` is not a smooth embedding. -/
@[book "prop:sie-dense-line"]
theorem dense_line {α : ℝ} (hα : Irrational α) :
    IsSmoothImmersion 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (denseLine α) ∧ Injective (denseLine α) ∧
      DenseRange (denseLine α) ∧
      ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (denseLine α) :=
  ⟨⟨contMDiff_denseLine α, injective_mfderiv_denseLine α⟩, denseLine_injective hα,
    denseRange_denseLine hα, fun h ↦ not_isEmbedding_denseLine α h.2⟩

end DenseLine

/-! ### Submanifolds -/

/-- **Slice chart.** Let $S \subseteq M$. A slice chart for $S$, of dimension $k$, is a chart
$(U, \varphi)$ of $M$ with $\varphi(U \cap S) = \varphi(U) \cap (\mathbb{R}^k \times 0)$.

In Lean: a chart `e` of `M` into `ℝ^m` such that the image of `U ∩ S` is the set of the points
of the image of `e` whose coordinates with an index of at least `k` are `0`. -/
@[book "def:sie-slice-chart"]
def IsSliceChart {m : ℕ} {M : Type*} [TopologicalSpace M] (S : Set M) (k : ℕ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))) : Prop :=
  e '' (e.source ∩ S) = e.target ∩ {x | ∀ i : Fin m, k ≤ i.val → x i = 0}

/-- **Embedded submanifold.** An embedded submanifold of $M$ of dimension $k$ is a subset
$S \subseteq M$, with the subspace topology and a smooth structure of dimension $k$, such that the
inclusion $\iota \colon S \to M$ is a smooth embedding. Its codimension is $m - k$.

In Lean: the type `S` has the subspace topology, an atlas into `ℝ^k` with smooth transition
maps, and the inclusion `Subtype.val` is a smooth embedding. The codimension is the number
`m - k`, where `m` is the dimension of the model of `M`. -/
@[book "def:sie-embedded-submanifold"]
def IsEmbeddedSubmanifold (S : Set M) (k : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] :
    Prop :=
  IsManifold (𝓡 k) ∞ S ∧ IsSmoothEmbedding (𝓡 k) I (Subtype.val : S → M)

/-- **Immersed submanifold.** An immersed submanifold of $M$ is a subset $S \subseteq M$ with a
topology and a smooth structure, not necessarily the subspace topology, for which the inclusion
$\iota \colon S \to M$ is a smooth immersion.

In Lean: the topology on the type `S` is an argument of the definition. As a local instance, it
comes before the subspace topology. The type has an atlas for this topology with smooth
transition maps, and the inclusion
`Subtype.val` is a smooth immersion. -/
@[book "def:sie-immersed-submanifold"]
def IsImmersedSubmanifold (S : Set M) [TopologicalSpace S] [ChartedSpace H' S] : Prop :=
  IsManifold I' ∞ S ∧ IsSmoothImmersion I' I (Subtype.val : S → M)

open scoped Topology in
/-- **Proposition (graphs are embedded submanifolds).** Let $U \subseteq \mathbb{R}^m$ be open
and $f \colon U \to \mathbb{R}^n$ smooth. The graph
$\Gamma(f) = \{ (\mathbf{x}, f(\mathbf{x})) : \mathbf{x} \in U \}$ is an embedded submanifold of
$\mathbb{R}^{m+n}$ of dimension $m$.

In Lean: `ℝ^(m+n)` is the product `ℝ^m × ℝ^n`, and the graph is Mathlib's `U.graphOn f`, with
the one chart `graphChart` of `graph_charts`. The proof does not use the slice chart theorem: the
inclusion is smooth since it is `x ↦ (x, f x)` after the chart, and its derivative
`v ↦ (v, df v)` is injective. The set `U` is not empty, as in `graph_charts`. -/
@[book "prop:sie-graph"]
theorem graph_isEmbeddedSubmanifold {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hU₀ : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) (U.graphOn f),
      IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
        (U.graphOn f) m := by
  set e := graphChart hU hf.continuousOn hU₀.some_mem
  let c : ChartedSpace (EuclideanSpace ℝ (Fin m)) (U.graphOn f) := e.singletonChartedSpace rfl
  refine ⟨c, ?_⟩
  have hman : IsManifold (𝓡 m) ∞ (U.graphOn f) := e.isManifold_singleton rfl
  have hchart : ∀ p : U.graphOn f, chartAt (EuclideanSpace ℝ (Fin m)) p = e := fun _ => rfl
  have hcont : ContMDiff (𝓡 m) (𝓡 m) ∞ e := by
    have h := contMDiffOn_chart (I := 𝓡 m) (n := ∞) (x := e.symm hU₀.some)
    rw [hchart, show e.source = univ from rfl, contMDiffOn_univ] at h
    exact h
  have hg : ContMDiffOn (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ∞
      (fun x => (x, f x)) U :=
    (contDiffOn_id.prodMk hf).contMDiffOn
  have hval : (Subtype.val : U.graphOn f → _) = (fun x => (x, f x)) ∘ e := by
    funext p
    obtain ⟨⟨x, y⟩, hp⟩ := p
    exact Prod.ext rfl (mem_graphOn.1 hp).2.symm
  have hs : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ∞
      (Subtype.val : U.graphOn f → _) := by
    rw [hval]
    exact hg.comp_contMDiff hcont fun p => e.map_source (mem_univ p)
  refine ⟨hman, ⟨hs, fun p => ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  have hpU : e p ∈ U := e.map_source (mem_univ p)
  have heq : (Subtype.val : U.graphOn f → _) ∘ e.symm =ᶠ[𝓝 (e p)] fun x => (x, f x) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    exact graphChart_symm_apply hU _ _ hx
  have hd : HasFDerivAt (fun x => (x, f x))
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ f (e p))) (e p) :=
    (hasFDerivAt_id _).prodMk
      (((hf.differentiableOn (by simp)) _ hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
  rw [((hs p).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, hchart, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialEquiv.refl_coe, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, CompTriple.comp_eq,
    modelWithCornersSelf_coe, range_id, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, fderivWithin_univ]
  rw [heq.fderiv_eq, hd.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  refine (ContinuousLinearEquiv.injective _).comp (Injective.comp (fun a b hab => ?_)
    (ContinuousLinearEquiv.injective _))
  exact congrArg Prod.fst hab

/-! ### Critical points and regular values -/

/-- **Critical points and critical values.** Let $F \colon M \to N$ be a smooth map. A point
$p \in M$ is a critical point of $F$ when $dF_p$ is not onto.

In Lean: `mfderiv I I' F p` is not onto. -/
@[book "def:sie-critical-point"]
def IsCriticalPoint (F : M → N) (p : M) : Prop :=
  ¬ Surjective (mfderiv I I' F p)

/-- **Critical points and critical values.** A point $p$ is a regular point of $F$ when $dF_p$ is
onto. -/
@[book "def:sie-critical-point"]
def IsRegularPoint (F : M → N) (p : M) : Prop :=
  Surjective (mfderiv I I' F p)

/-- **Critical points and critical values.** A point $c \in N$ is a critical value of $F$ when the
level set $F^{-1}(c)$ contains a critical point. -/
@[book "def:sie-critical-point"]
def IsCriticalValue (F : M → N) (c : N) : Prop :=
  ∃ p, F p = c ∧ IsCriticalPoint I I' F p

/-- **Regular value.** A point $c \in N$ is a regular value of a smooth map $F \colon M \to N$
when each point of $F^{-1}(c)$ is a regular point of $F$. -/
@[book "def:sie-regular-value"]
def IsRegularValue (F : M → N) (c : N) : Prop :=
  ∀ p, F p = c → IsRegularPoint I I' F p

/-- **Regular value.** A level set $F^{-1}(c)$ of a regular value is a regular level set. -/
@[book "def:sie-regular-value"]
def IsRegularLevelSet (F : M → N) (S : Set M) : Prop :=
  ∃ c, IsRegularValue I I' F c ∧ S = F ⁻¹' {c}

end Math3.G4
