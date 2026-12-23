/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Orientation
import Math3.G4.Ch08FormsOnManifolds

/-!
# G4 Manifolds, Chapter 9: Orientation, integration and Stokes's theorem

This file states the definitions of the chapter on orientations. It covers:

* orientations of a manifold, positive and negative charts, and orientable manifolds;
* oriented atlases;
* volume forms and the volume forms that are positive for an orientation;
* local diffeomorphisms that preserve or reverse the orientation;
* the orientation double cover as a set with its projection.

The model of the manifolds here is `EuclideanSpace ℝ (Fin n)`, so that a tangent space has the
dimension `n` and the standard basis of the model gives the coordinate bases of the charts. An
orientation of a tangent space is a Mathlib `Orientation ℝ (TangentSpace I p) (Fin n)`, and a
basis `v` of the tangent space is positive when `v.orientation` is this orientation.

Not stated here: the Möbius band, the orientability of `ℝP^n`, volume forms and orientations, the
orientation double cover as a manifold, the boundary orientation, the sphere as a boundary, normal
fields and level sets, the count across a hypersurface, compact hypersurfaces, the theorem of
Jordan and Brouwer, the integral of a form and its independence of the charts, charts that miss a
null set, the areas of the sphere and of the torus, Stokes's theorem, exact forms, the absence of a
retraction onto the boundary, line integrals and fluxes, the theorems of Green, Gauss and Stokes
in space, the Riemannian volume form, the divergence and the Laplace-Beltrami operator, the
divergence theorem and Green's identities. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch09IntegrationStokes`.
-/

namespace Math3.G4

open Set Bundle Module
open scoped Manifold ContDiff

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The standard basis of `ℝ^n`, as a basis of the model space. -/
noncomputable abbrev stdBasis (n : ℕ) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- A pointwise orientation of `M`: an orientation of each tangent space. -/
abbrev PointwiseOrientation (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Type _ :=
  Π p : M, Orientation ℝ (TangentSpace I p) (Fin n)

/-- The chart `e` is positive at `q` for the pointwise orientation `o`: the differential of the
chart maps each positive basis of `T_qM` to a family with a positive determinant in the standard
basis. So the coordinate basis of `e` at `q` is positive. -/
def IsPositiveChartAt (o : PointwiseOrientation I M) (e : OpenPartialHomeomorph M H) (q : M) :
    Prop :=
  ∀ v : Basis (Fin n) ℝ (TangentSpace I q), v.orientation = o q →
    0 < (stdBasis n).det (fun i ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e.extend I) q (v i))

/-- The chart `e` is negative at `q` for the pointwise orientation `o`. -/
def IsNegativeChartAt (o : PointwiseOrientation I M) (e : OpenPartialHomeomorph M H) (q : M) :
    Prop :=
  ∀ v : Basis (Fin n) ℝ (TangentSpace I q), v.orientation = o q →
    (stdBasis n).det (fun i ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e.extend I) q (v i)) < 0

/-- **Orientation of a manifold.** Let $M$ be a smooth manifold of dimension $n \ge 1$. A
pointwise orientation of $M$ chooses an orientation of $T_pM$ for each $p \in M$. A chart
$(U, x)$ is positive if its coordinate basis is positive at each point of $U$, and negative if it
is negative at each point. The pointwise orientation is continuous if each point of $M$ lies in
the domain of a chart that is positive or negative. An orientation of a manifold is a continuous
pointwise orientation.

In Lean: the charts are those of the atlas of `M`, and the tests at a point are
`IsPositiveChartAt` and `IsNegativeChartAt`. -/
@[book "def:stk-orientation"]
def IsOrientation (o : PointwiseOrientation I M) : Prop :=
  ∀ p : M, ∃ e ∈ atlas H M, p ∈ e.source ∧
    ((∀ q ∈ e.source, IsPositiveChartAt o e q) ∨ (∀ q ∈ e.source, IsNegativeChartAt o e q))

/-- **Orientation of a manifold.** A manifold is orientable if it has an orientation. -/
@[book "def:stk-orientation"]
def IsOrientable (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  ∃ o : PointwiseOrientation I M, IsOrientation o

/-- **Oriented atlas.** An oriented atlas of $M$ is an atlas whose transition maps all have a
positive Jacobian determinant at each point.

In Lean: a set `A` of charts of the maximal smooth atlas whose domains cover `M`. For two charts
`e` and `e'` of `A`, the transition map `e' ∘ e⁻¹` in the coordinates of the model has a
derivative with a positive determinant at each point of its domain. -/
@[book "def:stk-oriented-atlas"]
def IsOrientedAtlas [IsManifold I ∞ M] (A : Set (OpenPartialHomeomorph M H)) : Prop :=
  A ⊆ IsManifold.maximalAtlas I ∞ M ∧ (⋃ e ∈ A, e.source) = univ ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ ((e.extend I).symm.trans (e'.extend I)).source,
      0 < LinearMap.det (fderivWithin ℝ (e'.extend I ∘ (e.extend I).symm) (range I) y :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- **Volume form.** A volume form on a manifold $M$ of dimension $n \ge 1$ is an $n$-form
$\mu \in \Omega^n(M)$ with $\mu_p \ne 0$ at each point $p$.

In Lean: a differential form of degree `n` in the sense of `IsDifferentialForm`. -/
@[book "def:stk-volume-form"]
def IsVolumeForm [IsManifold I 1 M] (μ : Π p : M, TangentSpace I p [⋀^Fin n]→L[ℝ] ℝ) : Prop :=
  IsDifferentialForm I μ ∧ ∀ p, μ p ≠ 0

/-- **Volume form.** A volume form is positive for an orientation of $M$ if
$\mu_p(v_1, \dots, v_n) > 0$ for each positive basis of each $T_pM$. -/
@[book "def:stk-volume-form"]
def IsPositiveVolumeForm [IsManifold I 1 M] (μ : Π p : M, TangentSpace I p [⋀^Fin n]→L[ℝ] ℝ)
    (o : PointwiseOrientation I M) : Prop :=
  IsVolumeForm μ ∧ ∀ (p : M) (v : Basis (Fin n) ℝ (TangentSpace I p)),
    v.orientation = o p → 0 < μ p ⇑v

/-- **Maps that preserve the orientation.** Let $M$ and $N$ be oriented manifolds of the same
dimension, and let $F \colon M \to N$ be a local diffeomorphism. Then $F$ is orientation
preserving if each $dF_p$ maps positive bases of $T_pM$ to positive bases of $T_{F(p)}N$.

In Lean: for a positive basis `v` of `T_pM` and a positive basis `w` of `T_{F(p)}N`, the family
`dF_p(v)` has a positive determinant in the basis `w`. -/
@[book "def:stk-orientation-preserving"]
def IsOrientationPreserving (oM : PointwiseOrientation I M) (oN : PointwiseOrientation I' M')
    (F : M → M') : Prop :=
  IsLocalDiffeomorph I I' ∞ F ∧ ∀ (p : M) (v : Basis (Fin n) ℝ (TangentSpace I p))
    (w : Basis (Fin n) ℝ (TangentSpace I' (F p))), v.orientation = oM p → w.orientation = oN (F p) →
      0 < w.det (fun i ↦ mfderiv I I' F p (v i))

/-- **Maps that preserve the orientation.** The map $F$ is orientation reversing if it maps
positive bases to negative bases. -/
@[book "def:stk-orientation-preserving"]
def IsOrientationReversing (oM : PointwiseOrientation I M) (oN : PointwiseOrientation I' M')
    (F : M → M') : Prop :=
  IsLocalDiffeomorph I I' ∞ F ∧ ∀ (p : M) (v : Basis (Fin n) ℝ (TangentSpace I p))
    (w : Basis (Fin n) ℝ (TangentSpace I' (F p))), v.orientation = oM p → w.orientation = oN (F p) →
      w.det (fun i ↦ mfderiv I I' F p (v i)) < 0

/-- **Orientation double cover.** Let $M$ be a manifold of dimension $n \ge 1$. Its orientation
double cover is the set $\widetilde{M}$ of the pairs $(p, o)$, where $p \in M$ and $o$ is an
orientation of $T_pM$, with the map $\pi(p, o) = p$.

In Lean: the type of the pairs `⟨p, o⟩`; the map `π` is `orientationCoverProj`.

Partial: The charts `x ∘ π` on the sets `U^±`, and so the topology and the smooth structure of the
cover, are left out. -/
@[book "def:stk-orientation-cover"]
abbrev OrientationCover (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Type _ :=
  Σ p : M, Orientation ℝ (TangentSpace I p) (Fin n)

/-- The projection `π(p, o) = p` of the orientation double cover. -/
def orientationCoverProj : OrientationCover I M → M :=
  Sigma.fst

end Math3.G4
