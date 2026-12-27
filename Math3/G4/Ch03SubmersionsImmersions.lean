/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Math3.Core

/-!
# G4 Manifolds, Chapter 3: Submersions, immersions and embeddings

This file states the chapter on maps of constant rank and submanifolds. It covers:

* the rank of a smooth map at a point, and maps of constant rank;
* immersions, submersions and smooth embeddings;
* a proper injective immersion is an embedding with a closed image;
* the figure eight `t ↦ (sin 2t, sin t)` on `(-π, π)` is not a smooth embedding;
* slice charts, embedded submanifolds and immersed submanifolds;
* critical points, critical values, regular values and regular level sets.

The rank, immersions and submersions use Mathlib's derivative `mfderiv`. Mathlib's own
`Manifold.IsImmersion` and `Manifold.IsSmoothEmbedding` use charts in which the map is linear;
they are not used here.

Not stated here: the lower semicontinuity of the rank, the rank theorem and the local forms of
immersions and submersions, the dense line on the torus, the slice chart theorem, graphs as
submanifolds, the tangent space of a submanifold, the regular level set theorem, the orthogonal
group and `SO(3)` as level sets, the Lorentz group, local sections of submersions, submersions as
open maps, the characteristic property of submersions, the Hopf map, and the smooth structure of an
immersed submanifold. The handbook gives the reasons.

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

/-- **Proposition (the figure eight is not an embedding).** The injective immersion
$\beta \colon (-\pi, \pi) \to \mathbb{R}^2$, $\beta(t) = (\sin 2t, \sin t)$, is not a smooth
embedding.

In Lean: the interval is the open subset `figureEightDomain` of `ℝ`. The proof shows that `β` is
not a topological embedding: its image is also the image of the compact interval $[-\pi, \pi]$,
but $(-\pi, \pi)$ is not compact. The facts that `β` is injective and an immersion are not part
of the Lean statement. -/
@[book "prop:sie-figure-eight"]
theorem figureEight_not_smoothEmbedding :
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
