/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.ZMod.Basic
import Math3.N5.Ch07ArgumentPrinciple

/-!
# G6 Chapter 1: Riemann surfaces

This module states and proves results of Chapter 1 of the volume G6.

* Complex charts, holomorphic atlases and complex structures.
* Riemann surfaces, as a class over a charted space on `ℂ` with an analytic atlas.
* Holomorphic and meromorphic functions, the identity theorem, and the constancy of holomorphic
  functions on a compact surface.
* Holomorphic maps, biholomorphic maps and the automorphism group.
* The local normal form (in the charts), the open mapping theorem, and maps from a compact
  surface.
* Smooth affine and projective plane curves, the smoothness of the Fermat curves and of the
  Klein quartic, and the count of points and singular points over a finite field.

Holomorphic maps are the maps that are `MDifferentiable` for the model `𝓘(ℂ)`. The expression
of a map `F` in the charts at `x` and at `F x` is `chartExprBook F x`.

Not stated here: orientability, the meromorphic functions on the sphere, meromorphic functions
as maps to the sphere, the automorphisms of the sphere, the plane and the disc, the theorems that
smooth affine and projective plane curves are Riemann surfaces, the charts of a hyperelliptic
curve, analytic continuation, and the genus. Mathlib has no complex charts on the Riemann sphere
`OnePoint ℂ` and no complex manifold structure on a torus `ℂ / Λ`, so these examples are not
given.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **Definition (complex chart).** Let `X` be a topological space. A complex chart on `X` is a
homeomorphism `φ : U → V` of an open set `U ⊆ X` onto an open set `V ⊆ ℂ`. Two complex charts
`φ₁ : U₁ → V₁` and `φ₂ : U₂ → V₂` are compatible if `U₁ ∩ U₂` is empty or the transition map
`φ₂ ∘ φ₁⁻¹ : φ₁(U₁ ∩ U₂) → φ₂(U₁ ∩ U₂)` is holomorphic.

In Lean: a chart is Mathlib's `OpenPartialHomeomorph X ℂ`. Compatibility is `CompatibleBook`
below. -/
@[book "def:rsurf-complex-chart"]
abbrev ComplexChartBook (X : Type*) [TopologicalSpace X] := OpenPartialHomeomorph X ℂ

/-- Two complex charts are compatible: the transition map `ψ ∘ φ⁻¹` lies in the groupoid of
analytic maps.

In Lean: the groupoid asks that both `ψ ∘ φ⁻¹` and its inverse `φ ∘ ψ⁻¹` are analytic on their
domains. For maps of open sets of `ℂ` this is the same as holomorphic, and the inverse of a
holomorphic bijection is holomorphic. When the domains do not meet, the condition holds. -/
def CompatibleBook (φ ψ : ComplexChartBook X) : Prop :=
  φ.symm.trans ψ ∈ contDiffGroupoid ω 𝓘(ℂ)

/-- **Definition (holomorphic atlas and complex structure).** A holomorphic atlas on `X` is a
family of complex charts on `X` whose domains cover `X` and which are compatible in pairs. A
holomorphic atlas is maximal when it is not contained in a larger holomorphic atlas. A complex
structure on `X` is a maximal holomorphic atlas.

In Lean: the complex structure is `IsComplexStructureBook` below. In Mathlib, an atlas is a
`ChartedSpace ℂ X` with `HasGroupoid X (contDiffGroupoid ω 𝓘(ℂ))`, and the complex structure
it gives is its maximal atlas `IsManifold.maximalAtlas 𝓘(ℂ) ω X`. -/
@[book "def:rsurf-holomorphic-atlas"]
def IsHolomorphicAtlasBook (A : Set (ComplexChartBook X)) : Prop :=
  (∀ x : X, ∃ φ ∈ A, x ∈ φ.source) ∧ ∀ φ ∈ A, ∀ ψ ∈ A, CompatibleBook φ ψ

/-- A complex structure on `X`: a maximal holomorphic atlas. -/
def IsComplexStructureBook (A : Set (ComplexChartBook X)) : Prop :=
  IsHolomorphicAtlasBook A ∧ ∀ B, IsHolomorphicAtlasBook B → A ⊆ B → B = A

/-- The atlas of a charted space with an analytic atlas is a holomorphic atlas. -/
theorem isHolomorphicAtlasBook_atlas [IsManifold 𝓘(ℂ) ω X] :
    IsHolomorphicAtlasBook (atlas ℂ X) :=
  ⟨fun x => ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩,
    fun _ hφ _ hψ => HasGroupoid.compatible hφ hψ⟩

/-- **Definition (Riemann surface).** A Riemann surface is a connected Hausdorff space `X` with
a countable base, together with a complex structure on `X`.

In Lean: a class over a charted space on `ℂ` whose atlas is analytic (`IsManifold 𝓘(ℂ) ω X`).
The complex structure is the maximal atlas of this atlas. -/
@[book "def:rsurf-riemann-surface"]
class RiemannSurfaceBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop extends
    IsManifold 𝓘(ℂ) ω X, ConnectedSpace X, T2Space X, SecondCountableTopology X

/-- The complex plane is a Riemann surface. -/
instance riemannSurfaceBook_complex : RiemannSurfaceBook ℂ := {}

/-- A function on an open set `W` of `X` is holomorphic: it is holomorphic in each chart. -/
def HolomorphicOnBook (W : Set X) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W

/-- **Definition (holomorphic and meromorphic functions).** Let `X` be a Riemann surface and
`W ⊆ X` an open set. A function `f : W → ℂ` is holomorphic if `f ∘ φ⁻¹` is holomorphic on
`φ(U ∩ W)` for each chart `φ : U → V` of `X`. Let `P ⊆ X` be a set without limit points in `X`.
A meromorphic function on a Riemann surface `X` is a holomorphic function `f` on `X \ P` such
that `f ∘ φ⁻¹` has a pole at `φ(p)` for each `p ∈ P` and each chart `φ` at `p`. The points of
`P` are the poles of `f`.

In Lean: holomorphic functions on `W` are `HolomorphicOnBook`. A meromorphic function is a total
function `f : X → ℂ` such that, in the chart at each point `p`, `f ∘ φ⁻¹` is meromorphic in normal
form at `φ(p)`. So `f` is holomorphic at each point that is not a pole, and `f` takes the value
`0` at each pole. The poles are the points where `f ∘ φ⁻¹` is not analytic; the fact that they
have no limit points is not proved here. -/
@[book "def:rsurf-meromorphic"]
def IsMeromorphicBook (f : X → ℂ) : Prop :=
  ∀ p : X, MeromorphicNFAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

/-- **Definition (holomorphic map).** Let `X` and `Y` be Riemann surfaces. A continuous map
`F : X → Y` is a holomorphic map if `ψ ∘ F ∘ φ⁻¹` is holomorphic on `φ(U ∩ F⁻¹(U'))` for each
chart `φ : U → V` of `X` and each chart `ψ : U' → V'` of `Y`. A biholomorphic map is a bijective
holomorphic map whose inverse is holomorphic. An automorphism of `X` is a biholomorphic map of
`X` onto itself, and the automorphisms form a group `Aut(X)` under composition.

In Lean: a holomorphic map is a map that is `MDifferentiable` for the model `𝓘(ℂ)`; this asks
the condition in the charts of the atlas, and it gives continuity. Biholomorphic maps are
`BiholomorphicBook`, and `Aut(X)` is `AutBook X`. -/
@[book "def:rsurf-holomorphic-map"]
def HolomorphicBook (F : X → Y) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F

/-- A biholomorphic map: a bijection that is holomorphic, with a holomorphic inverse. -/
structure BiholomorphicBook (X Y : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] extends X ≃ Y where
  holo_toFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  holo_invFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) invFun

/-- The automorphism group of `X`: the bijections of `X` that are holomorphic with a holomorphic
inverse, under composition. -/
def AutBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Subgroup (Equiv.Perm X) where
  carrier := {σ | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) σ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) σ.symm}
  mul_mem' ha hb := ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  one_mem' := ⟨mdifferentiable_id, mdifferentiable_id⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

/-- The expression `ψ ∘ F ∘ φ⁻¹` of a map `F : X → Y` in the chart `φ` at `x` and the chart `ψ`
at `F x`. -/
noncomputable def chartExprBook (F : X → Y) (x : X) : ℂ → ℂ :=
  extChartAt 𝓘(ℂ) (F x) ∘ F ∘ (extChartAt 𝓘(ℂ) x).symm

/-- The chart expression of a holomorphic map is analytic at the centre of the chart. -/
theorem analyticAt_chartExprBook [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {F : X → Y}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (x : X) :
    AnalyticAt ℂ (chartExprBook F x) (extChartAt 𝓘(ℂ) x x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hc : ContinuousAt (F ∘ (extChartAt 𝓘(ℂ) x).symm) (extChartAt 𝓘(ℂ) x x) :=
    hF.continuous.continuousAt.comp (continuousAt_extChartAt_symm x)
  have hm : (chartAt ℂ (F x)).source ∈
      𝓝 ((F ∘ (extChartAt 𝓘(ℂ) x).symm) (extChartAt 𝓘(ℂ) x x)) := by
    rw [Function.comp_apply, extChartAt_to_inv]
    exact chart_source_mem_nhds ℂ (F x)
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) x, hc.preimage_mem_nhds hm]
    with z hz hz2
  have hz3 : F ((extChartAt 𝓘(ℂ) x).symm z) ∈ (chartAt ℂ (F x)).source := hz2
  have hs : (extChartAt 𝓘(ℂ) x).symm z ∈ (chartAt ℂ x).source := by
    rw [← extChartAt_source (I := 𝓘(ℂ))]
    exact (extChartAt 𝓘(ℂ) x).map_target hz
  have hd := (mdifferentiableAt_iff_of_mem_source hs hz3).1 (hF _)
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ,
    (extChartAt 𝓘(ℂ) x).right_inv hz] at hd
  exact hd.2

/-- A holomorphic function, read in the chart at `x`, is analytic at the centre of the chart. -/
theorem analyticAt_comp_chart_book [IsManifold 𝓘(ℂ) 1 X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) x).symm) (extChartAt 𝓘(ℂ) x x) := by
  have h := analyticAt_chartExprBook hf x
  rwa [chartExprBook, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at h

/-- Two holomorphic functions agree near `x`, or they differ at each point near `x` other than
`x`. -/
theorem eventually_eq_or_ne_book [IsManifold 𝓘(ℂ) 1 X] {f g : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (x : X) :
    (∀ᶠ y in 𝓝 x, f y = g y) ∨ ∀ᶠ y in 𝓝[≠] x, f y ≠ g y := by
  have ha := analyticAt_comp_chart_book (hf.sub hg) x
  have hs := extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ)) x).tendsto.eventually h, hs]
      with y hy hy'
    rw [Function.comp_apply, (extChartAt 𝓘(ℂ) x).left_inv hy', Pi.sub_apply] at hy
    exact sub_eq_zero.1 hy
  · right
    have hs' : ∀ᶠ y in 𝓝[≠] x, y ∈ (extChartAt 𝓘(ℂ) x).source := nhdsWithin_le_nhds hs
    have ht : Tendsto (extChartAt 𝓘(ℂ) x) (𝓝[≠] x) (𝓝[≠] (extChartAt 𝓘(ℂ) x x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_extChartAt x).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hs', self_mem_nhdsWithin] with y hy hne
      rw [mem_compl_singleton_iff] at hne ⊢
      exact fun heq => hne ((extChartAt 𝓘(ℂ) x).injOn hy (mem_extChartAt_source x) heq)
    filter_upwards [ht.eventually h, hs'] with y hy hy'
    rw [Function.comp_apply, (extChartAt 𝓘(ℂ) x).left_inv hy', Pi.sub_apply] at hy
    exact sub_ne_zero.1 hy

/-- The set of points near which two holomorphic functions agree is open and closed. -/
theorem isClopen_eventually_eq_book [IsManifold 𝓘(ℂ) 1 X] {f g : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    IsClopen {x | ∀ᶠ y in 𝓝 x, f y = g y} := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
    isOpen_iff_mem_nhds.2 fun x hx => Filter.Eventually.eventually_nhds hx⟩
  rcases eventually_eq_or_ne_book hf hg x with h | h
  · exact absurd h hx
  · filter_upwards [eventually_nhdsWithin_iff.1 h] with y hy hyS
    by_cases hyx : y = x
    · exact hx (hyx ▸ hyS)
    · exact hy hyx (show ∀ᶠ z in 𝓝 y, f z = g z from hyS).self_of_nhds

/-- **Proposition (identity theorem).** Let `X` be a Riemann surface, and let `f` and `g` be
holomorphic on `X`. If `f = g` on a set `E ⊆ X` that has a limit point in `X`, then `f = g` on
`X`.

In Lean: `p` is a limit point of `E` when each punctured neighbourhood of `p` meets `E`. -/
@[book "prop:rsurf-identity"]
theorem rsurf_identity_book [RiemannSurfaceBook X] {f g : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {E : Set X}
    (hE : ∀ y ∈ E, f y = g y) {p : X} (hp : ∃ᶠ y in 𝓝[≠] p, y ∈ E) : f = g := by
  have hp' : p ∈ {x | ∀ᶠ y in 𝓝 x, f y = g y} := by
    rcases eventually_eq_or_ne_book hf hg p with h | h
    · exact h
    · obtain ⟨y, hyE, hy⟩ := (hp.and_eventually h).exists
      exact absurd (hE y hyE) hy
  rcases isClopen_iff.1 (isClopen_eventually_eq_book hf hg) with h | h
  · rw [h] at hp'
    simp at hp'
  · funext x
    have hx : x ∈ {x | ∀ᶠ y in 𝓝 x, f y = g y} := by
      rw [h]
      exact mem_univ x
    exact (show ∀ᶠ z in 𝓝 x, f z = g z from hx).self_of_nhds

/-- **Theorem (holomorphic functions on a compact surface).** Let `X` be a compact Riemann
surface. Each holomorphic function on `X` is constant. -/
@[book "thm:rsurf-compact-constant"]
theorem rsurf_compact_constant_book [RiemannSurfaceBook X] [CompactSpace X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : ∃ c : ℂ, f = Function.const X c :=
  hf.exists_eq_const_of_compactSpace

/-- The map `φ⁻¹` of the chart at `x` sends the neighbourhoods of `φ(x)` onto the
neighbourhoods of `x`. -/
theorem map_extChartAt_symm_nhds_book (x : X) :
    map (extChartAt 𝓘(ℂ) x).symm (𝓝 (extChartAt 𝓘(ℂ) x x)) = 𝓝 x := by
  have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ)) x
  rwa [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at h

/-- If the chart expression of `F` is constant near the centre of the chart, then `F` is constant
near `x`. -/
theorem eventually_eq_of_chartExprBook {F : X → Y} {x : X} (hF : Continuous F)
    (h : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) x x),
      chartExprBook F x z = chartExprBook F x (extChartAt 𝓘(ℂ) x x)) :
    ∀ᶠ y in 𝓝 x, F y = F x := by
  have h1 : ∀ᶠ y in 𝓝 x, F y ∈ (extChartAt 𝓘(ℂ) (F x)).source :=
    hF.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (F x))
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ)) x).tendsto.eventually h,
    extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x, h1] with y hy h2 h3
  simp only [chartExprBook, Function.comp_apply, (extChartAt 𝓘(ℂ) x).left_inv h2,
    extChartAt_to_inv] at hy
  exact (extChartAt 𝓘(ℂ) (F x)).injOn h3 (mem_extChartAt_source (F x)) hy

/-- If the chart expression of `F` is open at the centre of the chart, then `F` is open at
`x`. -/
theorem nhds_le_map_of_chartExprBook {F : X → Y} {x : X} (hF : Continuous F)
    (h : 𝓝 (chartExprBook F x (extChartAt 𝓘(ℂ) x x)) ≤
      map (chartExprBook F x) (𝓝 (extChartAt 𝓘(ℂ) x x))) :
    𝓝 (F x) ≤ map F (𝓝 x) := by
  have h0 : chartExprBook F x (extChartAt 𝓘(ℂ) x x) = extChartAt 𝓘(ℂ) (F x) (F x) := by
    simp only [chartExprBook, Function.comp_apply, extChartAt_to_inv]
  rw [h0] at h
  have he : (fun z => (extChartAt 𝓘(ℂ) (F x)).symm (chartExprBook F x z))
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ) x x)] F ∘ (extChartAt 𝓘(ℂ) x).symm := by
    have hc : ContinuousAt (F ∘ (extChartAt 𝓘(ℂ) x).symm) (extChartAt 𝓘(ℂ) x x) :=
      hF.continuousAt.comp (continuousAt_extChartAt_symm x)
    have hm : (extChartAt 𝓘(ℂ) (F x)).source ∈
        𝓝 ((F ∘ (extChartAt 𝓘(ℂ) x).symm) (extChartAt 𝓘(ℂ) x x)) := by
      rw [Function.comp_apply, extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (F x)
    filter_upwards [hc.preimage_mem_nhds hm] with z hz
    simp only [mem_preimage, Function.comp_apply] at hz
    simp only [chartExprBook, Function.comp_apply]
    exact (extChartAt 𝓘(ℂ) (F x)).left_inv hz
  calc 𝓝 (F x) = map (extChartAt 𝓘(ℂ) (F x)).symm (𝓝 (extChartAt 𝓘(ℂ) (F x) (F x))) :=
        (map_extChartAt_symm_nhds_book (F x)).symm
    _ ≤ map (extChartAt 𝓘(ℂ) (F x)).symm
          (map (chartExprBook F x) (𝓝 (extChartAt 𝓘(ℂ) x x))) := map_mono h
    _ = map (F ∘ (extChartAt 𝓘(ℂ) x).symm) (𝓝 (extChartAt 𝓘(ℂ) x x)) := by
        rw [Filter.map_map]
        exact map_congr he
    _ = map F (𝓝 x) := by rw [← Filter.map_map, map_extChartAt_symm_nhds_book]

/-- The set of points near which a holomorphic map is constant is closed. -/
theorem isClosed_eventually_const_book [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {F : X → Y} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    IsClosed {x | ∀ᶠ y in 𝓝 x, F y = F x} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨r, hr, ha⟩ := (analyticAt_chartExprBook hF x).exists_ball_analyticOnNhd
  have hN : (extChartAt 𝓘(ℂ) x).source ∩
      extChartAt 𝓘(ℂ) x ⁻¹' Metric.ball (extChartAt 𝓘(ℂ) x x) r ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨y, ⟨hys, hyb⟩, hyL⟩ := mem_closure_iff_nhds.1 hx _ hN
  have hyL' : ∀ᶠ w in 𝓝 y, F w = F y := hyL
  have hyb' : extChartAt 𝓘(ℂ) x y ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) r := hyb
  have hc : Tendsto (extChartAt 𝓘(ℂ) x).symm (𝓝 (extChartAt 𝓘(ℂ) x y)) (𝓝 y) := by
    have h := (continuousAt_extChartAt_symm' hys).tendsto
    rwa [(extChartAt 𝓘(ℂ) x).left_inv hys] at h
  have hg : chartExprBook F x =ᶠ[𝓝 (extChartAt 𝓘(ℂ) x y)]
      fun _ => chartExprBook F x (extChartAt 𝓘(ℂ) x y) := by
    filter_upwards [hc.eventually hyL'] with z hz
    simp only [chartExprBook, Function.comp_apply, hz, (extChartAt 𝓘(ℂ) x).left_inv hys]
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    Metric.isPreconnected_ball hyb' hg
  change ∀ᶠ y in 𝓝 x, F y = F x
  apply eventually_eq_of_chartExprBook hF.continuous
  filter_upwards [Metric.ball_mem_nhds (extChartAt 𝓘(ℂ) x x) hr] with z hz
  rw [heq hz, heq (Metric.mem_ball_self hr)]

/-- A holomorphic map on a connected surface that is constant near one point is constant. -/
theorem apply_eq_of_eventually_book [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ) 1 Y] {F : X → Y} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {x : X}
    (hx : ∀ᶠ y in 𝓝 x, F y = F x) (a b : X) : F a = F b := by
  have ho : IsOpen {x | ∀ᶠ y in 𝓝 x, F y = F x} := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hz' : ∀ᶠ y in 𝓝 z, F y = F z := hz
    filter_upwards [Filter.Eventually.eventually_nhds hz', hz'] with y hy hy'
    exact hy.mono fun w hw => hw.trans hy'.symm
  rcases isClopen_iff.1 ⟨isClosed_eventually_const_book hF, ho⟩ with h | h
  · have hx' : x ∈ {x | ∀ᶠ y in 𝓝 x, F y = F x} := hx
    rw [h] at hx'
    simp at hx'
  · have hl : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).2 fun y => by
      have hy : y ∈ {x | ∀ᶠ y in 𝓝 x, F y = F x} := by
        rw [h]
        exact mem_univ y
      exact hy
    exact hl.apply_eq_of_preconnectedSpace a b

/-- **Theorem (local normal form).** Let `F : X → Y` be a holomorphic map that is not constant,
and let `p ∈ X`. There are a unique integer `k ≥ 1`, a chart `z` centred at `p` and a chart `w`
centred at `F(p)` such that `F` reads `w = z^k` in these charts. Each point near `F(p)`, other
than `F(p)`, has exactly `k` preimages near `p`.

In Lean: partial. Let `φ` be the chart at `p` and `ψ` the chart at `F p`, and let `g` be the
expression `ψ ∘ F ∘ φ⁻¹`. The statement gives `k ≥ 1` and a holomorphic `h` on a disc around
`φ(p)` with `h(φ(p)) = 0` and `h'(φ(p)) ≠ 0` such that `g = g(φ(p)) + h^k` on the disc. So with
`z = h ∘ φ` and `w = ψ - ψ(F p)` the map reads `w = z^k`. The fact that `z` is a chart (by the
inverse function theorem), the uniqueness of `k` and the count of the preimages are not stated
here. -/
@[book "thm:rsurf-local-normal-form"]
theorem rsurf_local_normal_form_book [RiemannSurfaceBook X] [RiemannSurfaceBook Y] {F : X → Y}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hnc : ∃ a b, F a ≠ F b) (p : X) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ ρ > 0, ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (Metric.ball (extChartAt 𝓘(ℂ) p p) ρ) ∧
      h (extChartAt 𝓘(ℂ) p p) = 0 ∧ deriv h (extChartAt 𝓘(ℂ) p p) ≠ 0 ∧
      ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) ρ,
        chartExprBook F p z = chartExprBook F p (extChartAt 𝓘(ℂ) p p) + h z ^ k := by
  have ha := analyticAt_chartExprBook hF p
  have hsub : AnalyticAt ℂ
      (fun z => chartExprBook F p z - chartExprBook F p (extChartAt 𝓘(ℂ) p p))
      (extChartAt 𝓘(ℂ) p p) := ha.sub analyticAt_const
  have htop : analyticOrderAt
      (fun z => chartExprBook F p z - chartExprBook F p (extChartAt 𝓘(ℂ) p p))
      (extChartAt 𝓘(ℂ) p p) ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨a, b, hab⟩ := hnc
    refine hab (apply_eq_of_eventually_book hF
      (eventually_eq_of_chartExprBook (x := p) hF.continuous ?_) a b)
    filter_upwards [h] with z hz
    exact sub_eq_zero.1 hz
  have h0 : analyticOrderAt
      (fun z => chartExprBook F p z - chartExprBook F p (extChartAt 𝓘(ℂ) p p))
      (extChartAt 𝓘(ℂ) p p) ≠ 0 := analyticOrderAt_ne_zero.2 ⟨hsub, sub_self _⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.cast_zero] at hk
      exact absurd hk.symm h0
    · exact h
  obtain ⟨ρ, hρ, h, h1, h2, h3, h4⟩ := Math3.N5.local_form ha hk1 hk.symm
  exact ⟨k, hk1, ρ, hρ, h, h1, h2, h3, h4⟩

/-- **Theorem (open mapping theorem).** A holomorphic map `F : X → Y` that is not constant is
open. -/
@[book "thm:rsurf-open-mapping"]
theorem rsurf_open_mapping_book [RiemannSurfaceBook X] [RiemannSurfaceBook Y] {F : X → Y}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hnc : ∃ a b, F a ≠ F b) : IsOpenMap F := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  rcases (analyticAt_chartExprBook hF x).eventually_constant_or_nhds_le_map_nhds with h | h
  · obtain ⟨a, b, hab⟩ := hnc
    exact absurd (apply_eq_of_eventually_book hF
      (eventually_eq_of_chartExprBook hF.continuous h) a b) hab
  · exact nhds_le_map_of_chartExprBook hF.continuous h

/-- **Proposition (maps from a compact surface).** Let `X` be compact, and let `F : X → Y` be
holomorphic and not constant. Then `F` is onto, and `Y` is compact. -/
@[book "prop:rsurf-onto"]
theorem rsurf_onto_book [RiemannSurfaceBook X] [RiemannSurfaceBook Y] [CompactSpace X]
    {F : X → Y} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hnc : ∃ a b, F a ≠ F b) :
    Function.Surjective F ∧ CompactSpace Y := by
  have hc : IsClopen (range F) :=
    ⟨(isCompact_range hF.continuous).isClosed, (rsurf_open_mapping_book hF hnc).isOpen_range⟩
  have hu : range F = univ := (isClopen_iff.1 hc).resolve_left (range_nonempty F).ne_empty
  exact ⟨range_eq_univ.1 hu, ⟨hu ▸ isCompact_range hF.continuous⟩⟩

end Surface

section Curves

open MvPolynomial

/-- The zero set in `ℂ²` of a polynomial in two variables. -/
def affineCurveBook (F : MvPolynomial (Fin 2) ℂ) : Set (Fin 2 → ℂ) :=
  {v | eval v F = 0}

/-- **Definition (smooth affine plane curve).** Let `F ∈ ℂ[x, y]` be a polynomial that is not
constant, and let `C = {(x, y) ∈ ℂ² : F(x, y) = 0}`. A point of `C` is singular if `F_x` and
`F_y` both vanish there. The set `C` is a smooth affine plane curve if it has no singular point,
that is, if `F`, `F_x` and `F_y` have no common zero in `ℂ²`.

In Lean: the variables `x` and `y` are `X 0` and `X 1`, and "not constant" is a positive total
degree. The curve `C` is `affineCurveBook F`. -/
@[book "def:rsurf-affine-curve"]
def IsSmoothAffineBook (F : MvPolynomial (Fin 2) ℂ) : Prop :=
  0 < F.totalDegree ∧ ∀ v : Fin 2 → ℂ,
    ¬ (eval v F = 0 ∧ eval v (pderiv 0 F) = 0 ∧ eval v (pderiv 1 F) = 0)

/-- The zero set in the projective plane of a polynomial in three variables. For a homogeneous
polynomial, the condition does not depend on the representative. -/
noncomputable def projCurveBook (F : MvPolynomial (Fin 3) ℂ) :
    Set (Projectivization ℂ (Fin 3 → ℂ)) :=
  {q | eval q.rep F = 0}

/-- **Definition (smooth projective plane curve).** Let `F(x, y, z)` be a homogeneous polynomial
of degree `d ≥ 1`, and let `C` be its zero set in `ℙ²`. The set `C` is a smooth projective plane
curve if `F_x`, `F_y` and `F_z` have no common zero in `ℂ³ \ {0}`.

In Lean: the variables are `X 0`, `X 1` and `X 2`, and the curve `C` is `projCurveBook F`. -/
@[book "def:rsurf-projective-curve"]
def IsSmoothProjectiveBook (F : MvPolynomial (Fin 3) ℂ) (d : ℕ) : Prop :=
  1 ≤ d ∧ F.IsHomogeneous d ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ ∀ i, eval v (pderiv i F) = 0

/-- The Fermat polynomial `x^n + y^n - z^n`, whose zero set is the Fermat curve
`x^n + y^n = z^n`. -/
noncomputable def fermatBook (n : ℕ) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ n + X 1 ^ n - X 2 ^ n

/-- The Klein quartic `x³y + y³z + z³x`. -/
noncomputable def kleinBook : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 3 * X 1 + X 1 ^ 3 * X 2 + X 2 ^ 3 * X 0

theorem fermat_smooth_book {n : ℕ} (hn : 1 ≤ n) : IsSmoothProjectiveBook (fermatBook n) n := by
  refine ⟨hn, ?_, fun v hv h => hv ?_⟩
  · exact ((isHomogeneous_X_pow (R := ℂ) 0 n).add (isHomogeneous_X_pow (R := ℂ) 1 n)).sub
      (isHomogeneous_X_pow (R := ℂ) 2 n)
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e0 : eval v (pderiv 0 (fermatBook n)) = n * v 0 ^ (n - 1) := by
      simp [fermatBook, pderiv_X]
    have e1 : eval v (pderiv 1 (fermatBook n)) = n * v 1 ^ (n - 1) := by
      simp [fermatBook, pderiv_X]
    have e2 : eval v (pderiv 2 (fermatBook n)) = -(n * v 2 ^ (n - 1)) := by
      simp [fermatBook, pderiv_X]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [e0] at h0
    rw [e1] at h1
    rw [e2, neg_eq_zero] at h2
    have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h0).resolve_left hn')
    have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h1).resolve_left hn')
    have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h2).resolve_left hn')
    funext i
    fin_cases i <;> simp [hv0, hv1, hv2]

theorem klein_smooth_book : IsSmoothProjectiveBook kleinBook 4 := by
  refine ⟨by norm_num, ?_, fun v hv h => hv ?_⟩
  · exact (((isHomogeneous_X_pow (R := ℂ) 0 3).mul (isHomogeneous_X (R := ℂ) 1)).add
      ((isHomogeneous_X_pow (R := ℂ) 1 3).mul (isHomogeneous_X (R := ℂ) 2))).add
      ((isHomogeneous_X_pow (R := ℂ) 2 3).mul (isHomogeneous_X (R := ℂ) 0))
  · have e0 : eval v (pderiv 0 kleinBook) = 3 * v 0 ^ 2 * v 1 + v 2 ^ 3 := by
      simp [kleinBook, pderiv_X]
      ring
    have e1 : eval v (pderiv 1 kleinBook) = v 0 ^ 3 + 3 * v 1 ^ 2 * v 2 := by
      simp [kleinBook, pderiv_X]
      ring
    have e2 : eval v (pderiv 2 kleinBook) = v 1 ^ 3 + 3 * v 2 ^ 2 * v 0 := by
      simp [kleinBook, pderiv_X]
      ring
    have ha := h 0
    have hb := h 1
    have hc := h 2
    rw [e0] at ha
    rw [e1] at hb
    rw [e2] at hc
    have h3 : (v 0 * v 1 * v 2) ^ 3 = 0 := by
      linear_combination
        ((v 0 ^ 3 + 3 * v 1 ^ 2 * v 2) * (v 1 ^ 3 + 3 * v 2 ^ 2 * v 0)
          - (v 0 ^ 3 + 3 * v 1 ^ 2 * v 2) * (3 * v 2 ^ 2 * v 0)
          - (v 1 ^ 3 + 3 * v 2 ^ 2 * v 0) * (3 * v 1 ^ 2 * v 2)
          + (3 * v 1 ^ 2 * v 2) * (3 * v 2 ^ 2 * v 0)) / 28 * ha
        + ((3 * v 2 ^ 2 * v 0) * (3 * v 0 ^ 2 * v 1)
          - (v 1 ^ 3 + 3 * v 2 ^ 2 * v 0) * (3 * v 0 ^ 2 * v 1)) / 28 * hb
        + ((3 * v 0 ^ 2 * v 1) * (3 * v 1 ^ 2 * v 2)) / 28 * hc
    have hp : v 0 * v 1 * v 2 = 0 := eq_zero_of_pow_eq_zero h3
    have key : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
      rcases mul_eq_zero.1 hp with h01 | h2'
      · rcases mul_eq_zero.1 h01 with h0' | h1'
        · have hz : v 2 = 0 := eq_zero_of_pow_eq_zero (n := 3)
            (by linear_combination ha - 3 * v 0 * v 1 * h0')
          exact ⟨h0', eq_zero_of_pow_eq_zero (n := 3)
            (by linear_combination hc - 3 * v 2 * v 0 * hz), hz⟩
        · have hx : v 0 = 0 := eq_zero_of_pow_eq_zero (n := 3)
            (by linear_combination hb - 3 * v 1 * v 2 * h1')
          exact ⟨hx, h1', eq_zero_of_pow_eq_zero (n := 3)
            (by linear_combination ha - 3 * v 0 ^ 2 * h1')⟩
      · have hy : v 1 = 0 := eq_zero_of_pow_eq_zero (n := 3)
          (by linear_combination hc - 3 * v 2 * v 0 * h2')
        exact ⟨eq_zero_of_pow_eq_zero (n := 3)
          (by linear_combination hb - 3 * v 1 ^ 2 * h2'), hy, h2'⟩
    funext i
    fin_cases i <;> simp [key.1, key.2.1, key.2.2]

/-- **Proposition (the Fermat curves and the Klein quartic are smooth).** The Fermat curves and
the Klein quartic are smooth projective plane curves.

In Lean: the Fermat curve of degree `n ≥ 1` is the zero set of `x^n + y^n - z^n`, and the Klein
quartic is the zero set of `x³y + y³z + z³x`. -/
@[book "prop:rsurf-fermat-klein-smooth"]
theorem rsurf_fermat_klein_smooth_book :
    (∀ n : ℕ, 1 ≤ n → IsSmoothProjectiveBook (fermatBook n) n) ∧
      IsSmoothProjectiveBook kleinBook 4 :=
  ⟨fun _ hn => fermat_smooth_book hn, klein_smooth_book⟩

/-- The points of the projective plane over `ZMod p`, each once: `(a : b : 1)`, `(a : 1 : 0)`
and `(1 : 0 : 0)` with `a, b ∈ ZMod p`. -/
def projPointsBook (p : ℕ) : List (Fin 3 → ZMod p) :=
  ((List.range p).flatMap fun a => (List.range p).map fun b => ![(a : ZMod p), (b : ZMod p), 1])
    ++ ((List.range p).map fun a => ![(a : ZMod p), 1, 0]) ++ [![1, 0, 0]]

/-- The value at `v` of an integer polynomial, read modulo `p`. -/
noncomputable def evalModBook (p : ℕ) (F : MvPolynomial (Fin 3) ℤ) (v : Fin 3 → ZMod p) :
    ZMod p :=
  eval₂ (Int.castRingHom (ZMod p)) v F

/-- **Algorithm (points and singular points over a finite field).**
1. input: a homogeneous polynomial `F(x, y, z)` with integer coefficients and a prime `p`.
2. List the points of `ℙ²(𝔽_p)` once each, as `(a : b : 1)`, `(a : 1 : 0)` and `(1 : 0 : 0)`
   with `a, b ∈ 𝔽_p`.
3. For each point compute `F`, `F_x`, `F_y` and `F_z` modulo `p`.
4. Keep the points with `F = 0`, and among them those where the three partial derivatives
   vanish.
5. return the number of points of `C` over `𝔽_p` and the list of singular points.

In Lean: a noncomputable function of `F` and `p`; the hypotheses that `F` is homogeneous and that
`p` is prime are not needed to define it. The points are `projPointsBook p`. -/
@[book "alg:rsurf-singular"]
noncomputable def singularDataBook (F : MvPolynomial (Fin 3) ℤ) (p : ℕ) :
    ℕ × List (Fin 3 → ZMod p) :=
  let C := (projPointsBook p).filter fun v => evalModBook p F v = 0
  (C.length, C.filter fun v => ∀ i, evalModBook p (pderiv i F) v = 0)

/-- The singular points returned are the listed points where `F` and its three partial
derivatives vanish modulo `p`. -/
theorem mem_singularDataBook {F : MvPolynomial (Fin 3) ℤ} {p : ℕ} {v : Fin 3 → ZMod p} :
    v ∈ (singularDataBook F p).2 ↔ v ∈ projPointsBook p ∧ evalModBook p F v = 0 ∧
      ∀ i, evalModBook p (pderiv i F) v = 0 := by
  simp [singularDataBook, List.mem_filter]
  tauto

end Curves

end Math3.G6
