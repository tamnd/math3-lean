/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Instances.Matrix
import Math3.Core

/-!
# G4 Manifolds, Chapter 1: Smooth manifolds

This file states the chapter on smooth manifolds. It covers:

* the transition map of two charts, smoothly compatible charts and smooth atlases;
* the stereographic charts of `S²` and their transition map, the inversion in the unit circle;
* two charts that are compatible with a smooth atlas are compatible with each other;
* maximal atlases, the maximal atlas that contains a given atlas, smooth structures, smooth
  manifolds and smooth charts;
* the chart `t³` of the line, which gives a second smooth structure on `ℝ`;
* charts that come from the ambient space;
* the graph of a smooth map, with its one chart `π(x, y) = x`;
* the line with two origins: a smooth atlas of two charts on a space that is second countable
  and not Hausdorff;
* open subsets and products of smooth manifolds;
* the real projective space and the Grassmannian;
* the closed upper half-space, manifolds with boundary, and the boundary and interior of a
  manifold;
* the rotation `R(n, θ)` about an axis, the axis and the angle of a rotation, and the Cayley
  chart of the rotations `A` with `det (I + A) ≠ 0`.

Not stated here: the chart lemma, the spheres and the projective spaces as manifolds, the dimension
of the Grassmannian, the rotations near the identity, the group `SO(3)` as a manifold, the boundary
as a manifold and the regular surfaces. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch01SmoothManifolds`.
-/

namespace Math3.G4

open Set Module
open scoped Manifold ContDiff

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]

/-! ### Charts and atlases -/

/-- **Transition map.** Let $(U, \varphi)$ and $(V, \psi)$ be charts of a topological
$n$-manifold $M$. The transition map from $\varphi$ to $\psi$ is
$\psi \circ \varphi^{-1} \colon \varphi(U \cap V) \to \psi(U \cap V)$.

In Lean: a chart is an `OpenPartialHomeomorph M H`, and the transition map is the composite
`e.symm ≫ₕ e'`. Its source is `e.target ∩ e.symm ⁻¹' e'.source`, the set `φ(U ∩ V)`. -/
@[book "def:smf-transition"]
def transitionMap (e e' : OpenPartialHomeomorph M H) : OpenPartialHomeomorph H H :=
  e.symm ≫ₕ e'

/-- **Smoothly compatible charts.** Two charts $(U, \varphi)$ and $(V, \psi)$ of a topological
manifold are smoothly compatible when $U \cap V = \emptyset$, or both transition maps
$\psi \circ \varphi^{-1}$ and $\varphi \circ \psi^{-1}$ are smooth.

In Lean: both transition maps lie in Mathlib's groupoid `contDiffGroupoid ∞ I` of the smooth
maps between open sets of the model, read through the model `I`. A member of this groupoid is
smooth with a smooth inverse, so each transition map is a diffeomorphism. When `U ∩ V` is empty,
the transition maps have empty source and lie in the groupoid. -/
@[book "def:smf-compatible"]
def SmoothlyCompatible (e e' : OpenPartialHomeomorph M H) : Prop :=
  transitionMap e e' ∈ contDiffGroupoid ∞ I ∧ transitionMap e' e ∈ contDiffGroupoid ∞ I

theorem SmoothlyCompatible.symm {e e' : OpenPartialHomeomorph M H}
    (h : SmoothlyCompatible I e e') : SmoothlyCompatible I e' e :=
  ⟨h.2, h.1⟩

/-- **Smooth atlas.** A smooth atlas of a topological $n$-manifold $M$ is a family
$\mathcal{A} = \{ (U_\alpha, \varphi_\alpha) \}$ of charts whose domains cover $M$ and which are
smoothly compatible in pairs.

In Lean: a set of charts whose sources cover `M`, with `SmoothlyCompatible I` for each pair. -/
@[book "def:smf-atlas"]
def IsSmoothAtlas (A : Set (OpenPartialHomeomorph M H)) : Prop :=
  (⋃ e ∈ A, e.source) = univ ∧ ∀ e ∈ A, ∀ e' ∈ A, SmoothlyCompatible I e e'

/-- **Two charts compatible with an atlas.** Let $\mathcal{A}$ be a smooth atlas of $M$, and let
$(U, \varphi)$ and $(V, \psi)$ be charts of $M$ that are smoothly compatible with each chart of
$\mathcal{A}$. Then $(U, \varphi)$ and $(V, \psi)$ are smoothly compatible with each other.

In Lean: the proof makes `A` the atlas of a charted space on `M`. Then the two charts lie in the
maximal atlas `StructureGroupoid.maximalAtlas`, and Mathlib's
`StructureGroupoid.compatible_of_mem_maximalAtlas` gives the result. -/
@[book "lem:smf-compatible-pair"]
theorem SmoothlyCompatible.of_atlas {A : Set (OpenPartialHomeomorph M H)}
    (hA : IsSmoothAtlas I A) {e e' : OpenPartialHomeomorph M H}
    (he : ∀ c ∈ A, SmoothlyCompatible I e c) (he' : ∀ c ∈ A, SmoothlyCompatible I e' c) :
    SmoothlyCompatible I e e' := by
  have hcov : ∀ x : M, ∃ c ∈ A, x ∈ c.source := by
    intro x
    have hx : x ∈ ⋃ c ∈ A, c.source := hA.1 ▸ mem_univ x
    rw [mem_iUnion₂] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨c, hc, hxc⟩
  let _ : ChartedSpace H M :=
    { atlas := A
      chartAt := fun x => (hcov x).choose
      mem_chart_source := fun x => (hcov x).choose_spec.2
      chart_mem_atlas := fun x => (hcov x).choose_spec.1 }
  have : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨fun hc hc' => (hA.2 _ hc _ hc').1⟩
  exact ⟨StructureGroupoid.compatible_of_mem_maximalAtlas he he',
    StructureGroupoid.compatible_of_mem_maximalAtlas he' he⟩

/-- **Maximal atlas.** A smooth atlas $\mathcal{A}$ of $M$ is a maximal atlas when it is not
contained in a larger smooth atlas.

In Lean: a smooth atlas `A` such that each smooth atlas that contains `A` is equal to `A`. The
second sentence of the book, that a chart compatible with all the charts of `A` lies in `A`, is
`IsMaximalAtlas.mem_of_compatible`. -/
@[book "def:smf-maximal-atlas"]
def IsMaximalAtlas (A : Set (OpenPartialHomeomorph M H)) : Prop :=
  IsSmoothAtlas I A ∧ ∀ B, IsSmoothAtlas I B → A ⊆ B → B = A

/-- **Maximal atlas.** Each chart that is smoothly compatible with all the charts of a maximal
atlas $\mathcal{A}$ already lies in $\mathcal{A}$.

In Lean: the atlas `insert e A` is smooth, so it is equal to `A`. The chart `e` is compatible
with itself by `SmoothlyCompatible.of_atlas`. -/
theorem IsMaximalAtlas.mem_of_compatible {A : Set (OpenPartialHomeomorph M H)}
    (hA : IsMaximalAtlas I A) {e : OpenPartialHomeomorph M H}
    (he : ∀ c ∈ A, SmoothlyCompatible I e c) : e ∈ A := by
  have hee : SmoothlyCompatible I e e := SmoothlyCompatible.of_atlas I hA.1 he he
  have hB : IsSmoothAtlas I (insert e A) := by
    refine ⟨eq_univ_of_subset ?_ hA.1.1, ?_⟩
    · exact biUnion_mono (subset_insert e A) fun _ _ => subset_rfl
    · intro c hc c' hc'
      rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
      · exact hee
      · exact he c' hc'
      · exact (he c hc).symm
      · exact hA.1.2 c hc c' hc'
  rw [← hA.2 _ hB (subset_insert e A)]
  exact mem_insert e A

/-- The family of all charts of `M` that are smoothly compatible with each chart of `A`. When `A`
is a smooth atlas, this is the maximal atlas that contains `A`, by `maximal_atlas`. -/
def compatibleCharts (A : Set (OpenPartialHomeomorph M H)) : Set (OpenPartialHomeomorph M H) :=
  {e | ∀ c ∈ A, SmoothlyCompatible I e c}

theorem subset_compatibleCharts {A : Set (OpenPartialHomeomorph M H)} (hA : IsSmoothAtlas I A) :
    A ⊆ compatibleCharts I A :=
  fun e he c hc => hA.2 e he c hc

theorem isSmoothAtlas_compatibleCharts {A : Set (OpenPartialHomeomorph M H)}
    (hA : IsSmoothAtlas I A) : IsSmoothAtlas I (compatibleCharts I A) :=
  ⟨eq_univ_of_subset (biUnion_mono (subset_compatibleCharts I hA) fun _ _ => subset_rfl) hA.1,
    fun _ he _ he' => SmoothlyCompatible.of_atlas I hA he he'⟩

theorem isMaximalAtlas_compatibleCharts {A : Set (OpenPartialHomeomorph M H)}
    (hA : IsSmoothAtlas I A) : IsMaximalAtlas I (compatibleCharts I A) :=
  ⟨isSmoothAtlas_compatibleCharts I hA, fun _ hB hsub =>
    Subset.antisymm (fun e he c hc => hB.2 e he c (hsub (subset_compatibleCharts I hA hc))) hsub⟩

theorem IsMaximalAtlas.eq_compatibleCharts {A B : Set (OpenPartialHomeomorph M H)}
    (hA : IsSmoothAtlas I A) (hB : IsMaximalAtlas I B) (hAB : A ⊆ B) :
    B = compatibleCharts I A :=
  (hB.2 _ (isSmoothAtlas_compatibleCharts I hA) fun e he c hc => hB.1.2 e he c (hAB hc)).symm

theorem compatibleCharts_eq_iff {A B : Set (OpenPartialHomeomorph M H)}
    (hA : IsSmoothAtlas I A) (hB : IsSmoothAtlas I B) :
    compatibleCharts I A = compatibleCharts I B ↔ IsSmoothAtlas I (A ∪ B) := by
  constructor
  · intro h
    have hsub : A ∪ B ⊆ compatibleCharts I A :=
      union_subset (subset_compatibleCharts I hA) (h ▸ subset_compatibleCharts I hB)
    refine ⟨eq_univ_of_subset ?_ hA.1, fun e he e' he' => ?_⟩
    · exact biUnion_mono subset_union_left fun _ _ => subset_rfl
    · exact (isSmoothAtlas_compatibleCharts I hA).2 e (hsub he) e' (hsub he')
  · intro hAB
    have hC := isMaximalAtlas_compatibleCharts I hAB
    have hsub := subset_compatibleCharts I hAB
    rw [← hC.eq_compatibleCharts I hA (subset_union_left.trans hsub),
      ← hC.eq_compatibleCharts I hB (subset_union_right.trans hsub)]

/-- **The maximal atlas of an atlas.** Let $\mathcal{A}$ be a smooth atlas of a topological
manifold $M$.

1. The family $\bar{\mathcal{A}}$ of all charts of $M$ that are smoothly compatible with each
   chart of $\mathcal{A}$ is a maximal smooth atlas. It is the only maximal smooth atlas that
   contains $\mathcal{A}$.
2. Two smooth atlases $\mathcal{A}$ and $\mathcal{B}$ give the same maximal atlas exactly when
   $\mathcal{A} \cup \mathcal{B}$ is a smooth atlas.

In Lean: the family $\bar{\mathcal{A}}$ is `compatibleCharts I A`. The four parts of the
conjunction are `isMaximalAtlas_compatibleCharts`, `subset_compatibleCharts`,
`IsMaximalAtlas.eq_compatibleCharts` and `compatibleCharts_eq_iff`. The proof that
$\bar{\mathcal{A}}$ is smooth uses `SmoothlyCompatible.of_atlas`. -/
@[book "thm:smf-maximal-atlas"]
theorem maximal_atlas {A : Set (OpenPartialHomeomorph M H)} (hA : IsSmoothAtlas I A) :
    IsMaximalAtlas I (compatibleCharts I A) ∧ A ⊆ compatibleCharts I A ∧
      (∀ B, IsMaximalAtlas I B → A ⊆ B → B = compatibleCharts I A) ∧
      ∀ B, IsSmoothAtlas I B →
        (compatibleCharts I A = compatibleCharts I B ↔ IsSmoothAtlas I (A ∪ B)) :=
  ⟨isMaximalAtlas_compatibleCharts I hA, subset_compatibleCharts I hA,
    fun _ hB hAB => hB.eq_compatibleCharts I hA hAB, fun _ hB => compatibleCharts_eq_iff I hA hB⟩

/-- A chart whose domain is all of `M` is a smooth atlas by itself: its only transition map is
`e.symm ≫ₕ e`, which is the identity of `e.target`. -/
theorem isSmoothAtlas_singleton {e : OpenPartialHomeomorph M H} (he : e.source = univ) :
    IsSmoothAtlas I {e} := by
  refine ⟨by rw [biUnion_singleton, he], fun a ha b hb => ?_⟩
  rw [mem_singleton_iff] at ha hb
  rw [ha, hb]
  exact ⟨symm_trans_mem_contDiffGroupoid e, symm_trans_mem_contDiffGroupoid e⟩

/-- **Smooth structure.** A smooth structure on a topological manifold $M$ is a maximal smooth
atlas of $M$.

In Lean: the type of the sets of charts with `IsMaximalAtlas I`. -/
@[book "def:smf-smooth-structure"]
def SmoothStructure (M : Type*) [TopologicalSpace M] : Type _ :=
  {A : Set (OpenPartialHomeomorph M H) // IsMaximalAtlas I A}

end Atlas

/-! ### The stereographic charts of the sphere -/

/-- The stereographic chart $\varphi_N(x, y, z) = (x, y)/(1 - z)$ of $S^2$ from the north pole
$N = (0, 0, 1)$, as a formula on $\mathbb{R}^3$. -/
noncomputable def stereoNorth (p : Fin 3 → ℝ) : Fin 2 → ℝ := ![p 0 / (1 - p 2), p 1 / (1 - p 2)]

/-- The stereographic chart $\varphi_S(x, y, z) = (x, y)/(1 + z)$ of $S^2$ from the south pole
$S = (0, 0, -1)$, as a formula on $\mathbb{R}^3$. -/
noncomputable def stereoSouth (p : Fin 3 → ℝ) : Fin 2 → ℝ := ![p 0 / (1 + p 2), p 1 / (1 + p 2)]

/-- The inverse of the north chart,
$$ \varphi_N^{-1}(\mathbf{u}) = \frac{(2\mathbf{u}, \lVert \mathbf{u} \rVert^2 - 1)}
{\lVert \mathbf{u} \rVert^2 + 1} . $$ -/
noncomputable def stereoNorthInv (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![2 * u 0 / (u 0 ^ 2 + u 1 ^ 2 + 1), 2 * u 1 / (u 0 ^ 2 + u 1 ^ 2 + 1),
    (u 0 ^ 2 + u 1 ^ 2 - 1) / (u 0 ^ 2 + u 1 ^ 2 + 1)]

/-- The inversion $\iota(\mathbf{u}) = \mathbf{u}/\lVert \mathbf{u} \rVert^2$ in the unit circle of
$\mathbb{R}^2$. -/
noncomputable def circleInversion (u : Fin 2 → ℝ) : Fin 2 → ℝ := (u 0 ^ 2 + u 1 ^ 2)⁻¹ • u

/-- A nonzero vector of $\mathbb{R}^2$ has $(u^1)^2 + (u^2)^2 \ne 0$. -/
theorem sq_add_sq_ne_zero_of_ne {u : Fin 2 → ℝ} (hu : u ≠ 0) : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
  intro h
  apply hu
  have h0 : u 0 ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h0' : u 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  have h1' : u 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
  funext i
  fin_cases i <;> simp [h0', h1']

/-- The point $\varphi_N^{-1}(\mathbf{u})$ is on $S^2$. -/
theorem stereoNorthInv_mem (u : Fin 2 → ℝ) :
    stereoNorthInv u 0 ^ 2 + stereoNorthInv u 1 ^ 2 + stereoNorthInv u 2 ^ 2 = 1 := by
  have hr : u 0 ^ 2 + u 1 ^ 2 + 1 ≠ 0 := by positivity
  simp only [stereoNorthInv, Matrix.cons_val]
  field_simp
  ring

/-- The map $\varphi_N^{-1}$ is a right inverse of $\varphi_N$. -/
theorem stereoNorth_stereoNorthInv (u : Fin 2 → ℝ) : stereoNorth (stereoNorthInv u) = u := by
  have hr : u 0 ^ 2 + u 1 ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 1 - (u 0 ^ 2 + u 1 ^ 2 - 1) / (u 0 ^ 2 + u 1 ^ 2 + 1) ≠ 0 := by
    rw [one_sub_div hr]
    exact div_ne_zero (by ring_nf; norm_num) hr
  have e0 : stereoNorthInv u 0 = 2 * u 0 / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  have e1 : stereoNorthInv u 1 = 2 * u 1 / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  have e2 : stereoNorthInv u 2 = (u 0 ^ 2 + u 1 ^ 2 - 1) / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, stereoNorth, Matrix.cons_val_zero]
    rw [e0, e2]
    field_simp
    ring
  · simp only [Fin.mk_one, stereoNorth, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e1, e2]
    field_simp
    ring

/-- The transition map $\varphi_S \circ \varphi_N^{-1}$ is the inversion on
$\mathbb{R}^2 \setminus \{ \mathbf{0} \}$. -/
theorem stereoSouth_stereoNorthInv {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    stereoSouth (stereoNorthInv u) = circleInversion u := by
  have hr0 := sq_add_sq_ne_zero_of_ne hu
  have hr : u 0 ^ 2 + u 1 ^ 2 + 1 ≠ 0 := by positivity
  have h3 : 1 + (u 0 ^ 2 + u 1 ^ 2 - 1) / (u 0 ^ 2 + u 1 ^ 2 + 1) =
      2 * (u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 2 + u 1 ^ 2 + 1) := by
    field_simp
    ring
  have e0 : stereoNorthInv u 0 = 2 * u 0 / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  have e1 : stereoNorthInv u 1 = 2 * u 1 / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  have e2 : stereoNorthInv u 2 = (u 0 ^ 2 + u 1 ^ 2 - 1) / (u 0 ^ 2 + u 1 ^ 2 + 1) := rfl
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, stereoSouth, circleInversion, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    rw [e0, e2, h3]
    field_simp
  · simp only [Fin.mk_one, stereoSouth, circleInversion, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul]
    rw [e1, e2, h3]
    field_simp

/-- The inversion is its own inverse. -/
theorem circleInversion_circleInversion {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    circleInversion (circleInversion u) = u := by
  have hr := sq_add_sq_ne_zero_of_ne hu
  have key : circleInversion u 0 ^ 2 + circleInversion u 1 ^ 2 = (u 0 ^ 2 + u 1 ^ 2)⁻¹ := by
    simp only [circleInversion, Pi.smul_apply, smul_eq_mul]
    field_simp
  funext i
  change (circleInversion u 0 ^ 2 + circleInversion u 1 ^ 2)⁻¹ * circleInversion u i = u i
  rw [key, inv_inv]
  simp only [circleInversion, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The inversion is smooth on $\mathbb{R}^2 \setminus \{ \mathbf{0} \}$. -/
theorem contDiffAt_circleInversion {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ circleInversion u := by
  have hr := sq_add_sq_ne_zero_of_ne hu
  have hg : ContDiff ℝ ∞ fun v : Fin 2 → ℝ => v 0 ^ 2 + v 1 ^ 2 := by fun_prop
  exact (hg.contDiffAt.inv hr).smul contDiffAt_id

/-- The Jacobian determinant of the inversion is $-1/\lVert \mathbf{u} \rVert^4$. -/
theorem det_fderiv_circleInversion {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    LinearMap.det (fderiv ℝ circleInversion u : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) =
      -1 / (u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
  have hr := sq_add_sq_ne_zero_of_ne hu
  have hg := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 u).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 u).pow 2)
  have hc := (hasFDerivAt_inv (𝕜 := ℝ) hr).comp u hg
  have hD : HasFDerivAt circleInversion _ u := hc.smul (hasFDerivAt_id u)
  rw [hD.fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]
  field_simp
  ring

/-- **Proposition (the stereographic transition map).** The stereographic charts $\varphi_N$ and
$\varphi_S$ of $S^2$ overlap in $S^2 \setminus \{ N, S \}$, whose images are
$\mathbb{R}^2 \setminus \{ \mathbf{0} \}$. The transition map is
$$ \varphi_S \circ \varphi_N^{-1}(\mathbf{u}) = \frac{\mathbf{u}}{\lVert \mathbf{u} \rVert^2} ,
\qquad \mathbf{u} \ne \mathbf{0} , $$
and it is its own inverse. Its Jacobian determinant is $-1/\lVert \mathbf{u} \rVert^4$. So the
two charts are smoothly compatible.

In Lean: a point of $\mathbb{R}^3$ or $\mathbb{R}^2$ is a function on `Fin 3` or `Fin 2`, and
$\lVert \mathbf{u} \rVert^2$ is `u 0 ^ 2 + u 1 ^ 2`. The first part says that $\varphi_N^{-1}$
takes values in $S^2$ and is a right inverse of $\varphi_N$. The second part says, for
$\mathbf{u} \ne \mathbf{0}$, that $\varphi_S \circ \varphi_N^{-1}$ is the inversion
`circleInversion`, that the inversion is its own inverse and smooth at $\mathbf{u}$, and that
the determinant of its derivative is $-1/\lVert \mathbf{u} \rVert^4$.

Partial: the charts are formulas on $\mathbb{R}^3$, not charts of a manifold structure on the
sphere. The Lean statement does not show that the images of the overlap are
$\mathbb{R}^2 \setminus \{ \mathbf{0} \}$. -/
@[book "prop:smf-stereographic-transition"]
theorem stereographic_transition :
    (∀ u : Fin 2 → ℝ,
      stereoNorthInv u 0 ^ 2 + stereoNorthInv u 1 ^ 2 + stereoNorthInv u 2 ^ 2 = 1 ∧
        stereoNorth (stereoNorthInv u) = u) ∧
    ∀ u : Fin 2 → ℝ, u ≠ 0 →
      stereoSouth (stereoNorthInv u) = circleInversion u ∧
        circleInversion (circleInversion u) = u ∧ ContDiffAt ℝ ∞ circleInversion u ∧
        LinearMap.det (fderiv ℝ circleInversion u : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) =
          -1 / (u 0 ^ 2 + u 1 ^ 2) ^ 2 :=
  ⟨fun u => ⟨stereoNorthInv_mem u, stereoNorth_stereoNorthInv u⟩, fun _ hu =>
    ⟨stereoSouth_stereoNorthInv hu, circleInversion_circleInversion hu,
      contDiffAt_circleInversion hu, det_fderiv_circleInversion hu⟩⟩

/-! ### Two smooth structures on the line -/

section CubeChart

theorem surjective_cube : Function.Surjective fun t : ℝ => t ^ 3 := by
  intro y
  rcases le_total 0 y with hy | hy
  · exact ⟨y ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow hy (by norm_num)⟩
  · refine ⟨-(-y) ^ ((3 : ℕ) : ℝ)⁻¹, ?_⟩
    change (-(-y) ^ ((3 : ℕ) : ℝ)⁻¹) ^ 3 = y
    rw [Odd.neg_pow ⟨1, by norm_num⟩, Real.rpow_inv_natCast_pow (neg_nonneg.2 hy) (by norm_num),
      neg_neg]

/-- The chart $\psi(t) = t^3$ of the line, with the domain `ℝ`. -/
noncomputable def cubeChart : OpenPartialHomeomorph ℝ ℝ :=
  ((Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).orderIsoOfSurjective _
    surjective_cube).toHomeomorph.toOpenPartialHomeomorph

@[simp]
theorem cubeChart_apply (t : ℝ) : cubeChart t = t ^ 3 :=
  rfl

@[simp]
theorem cubeChart_source : cubeChart.source = univ :=
  rfl

@[simp]
theorem cubeChart_target : cubeChart.target = univ :=
  rfl

/-- A cube root of the line is not differentiable at `0`. -/
theorem not_differentiableAt_cubeRoot {c : ℝ → ℝ} (hc : ∀ t, c t ^ 3 = t) :
    ¬ DifferentiableAt ℝ c 0 := by
  intro h
  have h0 : c 0 = 0 := by simpa using hc 0
  have h1 : HasDerivAt (fun t => c t ^ 3) ((3 : ℕ) * c 0 ^ (3 - 1) * deriv c 0) 0 :=
    HasDerivAt.fun_pow h.hasDerivAt 3
  rw [show (fun t => c t ^ 3) = id from funext hc, h0] at h1
  have := h1.unique (hasDerivAt_id 0)
  norm_num at this

theorem not_smoothlyCompatible_cubeChart :
    ¬ SmoothlyCompatible 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl ℝ) cubeChart := by
  rintro ⟨-, h⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have hd : ContDiffOn ℝ ∞ cubeChart.symm univ := by
    simpa [contDiffPregroupoid, transitionMap] using h.1
  refine not_differentiableAt_cubeRoot (c := cubeChart.symm) (fun t => ?_)
    ((hd.contDiffAt Filter.univ_mem).differentiableAt (by simp))
  have := cubeChart.right_inv (x := t) (by simp)
  rwa [cubeChart_apply] at this

/-- **The chart $t^3$.** The maps $\varphi(t) = t$ and $\psi(t) = t^3$ are charts of
$\mathbb{R}$ with the domain $\mathbb{R}$. Each one is a smooth atlas by itself, and the two are
not smoothly compatible. So they give two different smooth structures on $\mathbb{R}$.

In Lean: `φ` is the identity chart `OpenPartialHomeomorph.refl ℝ` and `ψ` is `cubeChart`. The
transition map from `ψ` to `φ` is the cube root, which is not differentiable at `0`. The two
smooth structures are the maximal atlases `compatibleCharts` of the two atlases, as in
`maximal_atlas`. -/
@[book "prop:smf-cube-root"]
theorem cube_chart :
    IsSmoothAtlas 𝓘(ℝ, ℝ) {OpenPartialHomeomorph.refl ℝ} ∧ IsSmoothAtlas 𝓘(ℝ, ℝ) {cubeChart} ∧
      ¬ SmoothlyCompatible 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl ℝ) cubeChart ∧
      compatibleCharts 𝓘(ℝ, ℝ) {OpenPartialHomeomorph.refl ℝ} ≠
        compatibleCharts 𝓘(ℝ, ℝ) {cubeChart} := by
  have h1 := isSmoothAtlas_singleton 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl_source ℝ)
  have h2 := isSmoothAtlas_singleton 𝓘(ℝ, ℝ) cubeChart_source
  refine ⟨h1, h2, not_smoothlyCompatible_cubeChart, fun h => not_smoothlyCompatible_cubeChart ?_⟩
  exact ((compatibleCharts_eq_iff 𝓘(ℝ, ℝ) h1 h2).1 h).2 _ (Or.inl rfl) _ (Or.inr rfl)

/-- The line with the smooth structure of the chart $\psi(t) = t^3$, the manifold
$\mathbb{R}_\psi$ of the book. -/
def RealCube : Type :=
  ℝ

instance : TopologicalSpace RealCube :=
  inferInstanceAs (TopologicalSpace ℝ)

/-- The chart $\psi(t) = t^3$ of `RealCube`. -/
noncomputable def RealCube.chart : OpenPartialHomeomorph RealCube ℝ :=
  cubeChart

noncomputable instance : ChartedSpace ℝ RealCube where
  atlas := {RealCube.chart}
  chartAt _ := RealCube.chart
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := rfl

instance : IsManifold 𝓘(ℝ, ℝ) ∞ RealCube where
  compatible := by
    rintro e e' (rfl : e = RealCube.chart) (rfl : e' = RealCube.chart)
    exact symm_trans_mem_contDiffGroupoid _

end CubeChart

/-! ### Smooth manifolds and smooth charts -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth manifold.** A smooth manifold of dimension $n$ is a topological $n$-manifold $M$
together with a smooth structure on $M$.

In Lean: `M` is Hausdorff and second countable, it has an atlas into the model space `H` (the
class `ChartedSpace H M`), and the transition maps of this atlas are smooth (Mathlib's class
`IsManifold I ∞ M`). The smooth structure is the maximal atlas `IsManifold.maximalAtlas I ∞ M`,
and the dimension is that of the vector space `E` of the model. -/
@[book "def:smf-smooth-manifold"]
def IsSmoothManifold : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ IsManifold I ∞ M

variable {M}

/-- **Smooth chart.** Let $M$ be a smooth manifold. A smooth chart of $M$ is a chart that lies in
its smooth structure.

In Lean: a chart in Mathlib's maximal atlas `IsManifold.maximalAtlas I ∞ M`. -/
@[book "def:smf-chart"]
def IsSmoothChart (e : OpenPartialHomeomorph M H) : Prop :=
  e ∈ IsManifold.maximalAtlas I ∞ M

/-- **Smooth chart.** A smooth coordinate ball is the domain $U$ of a smooth chart $(U, \varphi)$
with $\varphi(U)$ an open ball of $\mathbb{R}^n$.

In Lean: the model is the vector space `E` itself, with the model `𝓘(ℝ, E)`, and the image of
the chart is a ball `Metric.ball c r` of `E`. -/
@[book "def:smf-chart"]
def IsSmoothCoordinateBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) : Prop :=
  ∃ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ e.source = U ∧
    ∃ c r, e.target = Metric.ball c r

/-- **Open subsets.** Let $M$ be a smooth $n$-manifold and $W \subseteq M$ an open set. The
charts $(U \cap W, \varphi|_{U \cap W})$, for the smooth charts $(U, \varphi)$ of $M$, form a
smooth atlas of $W$. With this structure, $W$ is a smooth $n$-manifold, an open submanifold of
$M$.

In Lean: Mathlib's instance on the type of an open set `W : Opens M`. Its charts are the
restrictions of the charts of `M`, and its model is the model `I` of `M`, so it has the same
dimension. -/
@[book "prop:smf-open-subset"]
theorem isManifold_opens [IsManifold I ∞ M] (W : TopologicalSpace.Opens M) :
    IsManifold I ∞ W :=
  inferInstance

/-- **Products.** Let $M_1, \dots, M_k$ be smooth manifolds of the dimensions
$n_1, \dots, n_k$. The product charts, for smooth charts $(U_i, \varphi_i)$ of $M_i$, form a
smooth atlas of $M_1 \times \dots \times M_k$ with the product topology. With this structure the
product is a smooth manifold of dimension $n_1 + \dots + n_k$.

In Lean: Mathlib's instance `IsManifold.prod` on `M × M'`, with the product charts of
`prodChartedSpace` and the model `I.prod I'` on `E × E'`, together with
`Module.finrank_prod` for the dimension.

Partial: The statement has two factors only. The product of `k` factors comes from it by an
induction on `k`, and this induction is left out. -/
@[book "prop:smf-product"]
theorem isManifold_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') (M' : Type*) [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] :
    IsManifold (I.prod I') ∞ (M × M') ∧
      finrank ℝ (E × E') = finrank ℝ E + finrank ℝ E' :=
  ⟨inferInstance, finrank_prod⟩

end Manifold

/-! ### Charts from the ambient space -/

section Ambient

/-- A transition map of the model `𝓘(ℝ, F)` is in the smooth groupoid when it is smooth on its
domain and its inverse is smooth on its image. -/
theorem mem_contDiffGroupoid_self_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : OpenPartialHomeomorph F F} :
    f ∈ contDiffGroupoid ∞ 𝓘(ℝ, F) ↔
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target := by
  simp [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]

/-- One transition map in `smoothlyCompatible_of_ambient`. -/
theorem contDiffOn_transition_of_ambient {N n : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ContDiffOn ℝ ∞ (fun x => (e.symm x : EuclideanSpace ℝ (Fin N))) e.target)
    {Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {O : Set (EuclideanSpace ℝ (Fin N))}
    (hΨ : ContDiffOn ℝ ∞ Ψ O)
    (hΨe : ∀ p ∈ e'.source, (p : EuclideanSpace ℝ (Fin N)) ∈ O ∧ Ψ p = e' p) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h1 : (e.symm ≫ₕ e').source ⊆ e.target := fun _ hx => hx.1
  have h2 : MapsTo (fun x => (e.symm x : EuclideanSpace ℝ (Fin N))) (e.symm ≫ₕ e').source O :=
    fun _ hx => (hΨe _ hx.2).1
  exact (hΨ.comp (he.mono h1) h2).congr fun _ hx => (hΨe _ hx.2).2.symm

/-- **Charts that come from the ambient space.** Let $M \subseteq \mathbb{R}^N$ be a topological
$n$-manifold with the subspace topology. Let $(U, \varphi)$ and $(V, \psi)$ be charts of $M$ such
that $\varphi^{-1}$ and $\psi^{-1}$ are smooth as maps into $\mathbb{R}^N$. Suppose also that
$\varphi$ and $\psi$ are restrictions of smooth maps $\Phi$ and $\Psi$ defined on open sets
$O_\varphi \supseteq U$ and $O_\psi \supseteq V$ of $\mathbb{R}^N$. Then the two charts are
smoothly compatible.

In Lean: `M` is a subset of `EuclideanSpace ℝ (Fin N)` and the charts take values in
`EuclideanSpace ℝ (Fin n)`. The transition map `ψ ∘ φ⁻¹` agrees with `Ψ ∘ φ⁻¹`, a composite of
smooth maps. The proof does not use that `O_φ` and `O_ψ` are open. -/
@[book "lem:smf-ambient-charts"]
theorem smoothlyCompatible_of_ambient {N n : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ContDiffOn ℝ ∞ (fun x => (e.symm x : EuclideanSpace ℝ (Fin N))) e.target)
    (he' : ContDiffOn ℝ ∞ (fun x => (e'.symm x : EuclideanSpace ℝ (Fin N))) e'.target)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {O O' : Set (EuclideanSpace ℝ (Fin N))} (hΦ : ContDiffOn ℝ ∞ Φ O) (hΨ : ContDiffOn ℝ ∞ Ψ O')
    (hΦe : ∀ p ∈ e.source, (p : EuclideanSpace ℝ (Fin N)) ∈ O ∧ Φ p = e p)
    (hΨe : ∀ p ∈ e'.source, (p : EuclideanSpace ℝ (Fin N)) ∈ O' ∧ Ψ p = e' p) :
    SmoothlyCompatible 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e e' := by
  have hs : ∀ f g : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      ContDiffOn ℝ ∞ (g.symm ≫ₕ f) (g.symm ≫ₕ f).source →
      ContDiffOn ℝ ∞ (f.symm ≫ₕ g).symm (f.symm ≫ₕ g).target := by
    intro f g h
    rwa [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have h1 := contDiffOn_transition_of_ambient he hΨ hΨe
  have h2 := contDiffOn_transition_of_ambient he' hΦ hΦe
  exact ⟨mem_contDiffGroupoid_self_iff.2 ⟨h1, hs _ _ h2⟩,
    mem_contDiffGroupoid_self_iff.2 ⟨h2, hs _ _ h1⟩⟩

end Ambient

/-! ### Graphs of smooth maps -/

section Graph

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

open Classical in
/-- The chart $\pi(\mathbf{x}, \mathbf{y}) = \mathbf{x}$ of the graph `U.graphOn f` of a map
`f` that is continuous on an open set `U`. Its inverse is $\mathbf{x} \mapsto (\mathbf{x},
f(\mathbf{x}))$ on `U`; off `U` it takes the point `(x₀, f x₀)` of the graph. -/
noncomputable def graphChart {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    {x₀ : E} (hx₀ : x₀ ∈ U) : OpenPartialHomeomorph (U.graphOn f) E where
  toFun p := (p : E × F).1
  invFun x := if h : x ∈ U then ⟨(x, f x), mem_image_of_mem _ h⟩ else
    ⟨(x₀, f x₀), mem_image_of_mem _ hx₀⟩
  source := univ
  target := U
  map_source' p _ := (mem_graphOn.1 p.2).1
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    have hx : x ∈ U := (mem_graphOn.1 hp).1
    have hy : f x = y := (mem_graphOn.1 hp).2
    subst hy
    simp [hx]
  right_inv' x hx := by
    simp only [hx, dite_true]
  open_source := isOpen_univ
  open_target := hU
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    convert (continuous_subtype_val.prodMk hf.domRestrict).subtype_mk
      (p := fun q => q ∈ U.graphOn f) (fun x => mem_image_of_mem _ x.2) using 1
    funext x
    exact dite_eq_left x.2

@[simp]
theorem graphChart_apply {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    {x₀ : E} (hx₀ : x₀ ∈ U) (p : U.graphOn f) : graphChart hU hf hx₀ p = (p : E × F).1 :=
  rfl

open Classical in
theorem graphChart_symm_apply {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    {x₀ : E} (hx₀ : x₀ ∈ U) {x : E} (hx : x ∈ U) :
    ((graphChart hU hf hx₀).symm x : E × F) = (x, f x) := by
  change ((if h : x ∈ U then _ else _ : U.graphOn f) : E × F) = _
  rw [dite_eq_left hx]

/-- **Proposition (graphs of smooth maps).** Let $U \subseteq \mathbb{R}^n$ be open and
$f \colon U \to \mathbb{R}^k$ smooth. Its graph
$\Gamma(f) = \{ (\mathbf{x}, f(\mathbf{x})) : \mathbf{x} \in U \} \subseteq \mathbb{R}^{n+k}$
with the subspace topology is a topological $n$-manifold, and the one chart
$\pi(\mathbf{x}, \mathbf{y}) = \mathbf{x}$ is a smooth atlas of it.

In Lean: `ℝ^(n+k)` is the product `ℝ^n × ℝ^k`, and the graph is Mathlib's `U.graphOn f`. The
statement gives that the graph is Hausdorff and second countable, and a chart with the domain all
of the graph, the image `U` and the formula `π`. So the graph is a topological `n`-manifold, and
the chart alone is a smooth atlas. The set `U` is not empty, because the inverse of a chart is a
map on all of `ℝ^n` into the graph; for an empty `U` the graph is empty. -/
@[book "prop:smf-graph-charts"]
theorem graph_charts {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hU₀ : U.Nonempty) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiffOn ℝ ∞ f U) :
    T2Space (U.graphOn f) ∧ SecondCountableTopology (U.graphOn f) ∧
      ∃ e : OpenPartialHomeomorph (U.graphOn f) (EuclideanSpace ℝ (Fin n)),
        e.source = univ ∧ e.target = U ∧
          (∀ p, e p = (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)).1) ∧
          IsSmoothAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) {e} :=
  ⟨inferInstance, inferInstance, graphChart hU hf.continuousOn hU₀.some_mem, rfl, rfl,
    fun _ => rfl, isSmoothAtlas_singleton _ rfl⟩

end Graph

/-! ### The line with two origins -/

section TwoOrigins

/-- The relation on `ℝ × Bool` that glues the two copies of `ℝ` along `ℝ \ {0}`: the points
`(x, a)` and `(y, b)` are related when `x = y` and, for `x = 0`, also `a = b`. -/
@[instance_reducible]
def twoOriginsSetoid : Setoid (ℝ × Bool) where
  r p q := p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2)
  iseqv :=
    { refl := fun _ => ⟨rfl, Or.inr rfl⟩
      symm := fun {p q} h => ⟨h.1.symm, h.2.imp (fun h0 => h.1 ▸ h0) Eq.symm⟩
      trans := fun {p q r} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h0 | h2
        · exact Or.inl h0
        · rcases h'.2 with h0 | h2'
          · exact Or.inl (h.1 ▸ h0)
          · exact Or.inr (h2.trans h2')⟩ }

/-- The line with two origins: two copies of `ℝ`, glued along `ℝ \ {0}`, with the quotient
topology. The points `0_true` and `0_false` are its two origins. -/
abbrev LineTwoOrigins : Type := Quotient twoOriginsSetoid

attribute [local instance] twoOriginsSetoid

theorem twoOrigins_rel_iff {p q : ℝ × Bool} :
    Quotient.mk twoOriginsSetoid p = Quotient.mk twoOriginsSetoid q ↔
      p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2) :=
  Quotient.eq

/-- The chart $\varphi_b$ of the line with two origins: its domain is the copy `b` of `ℝ`, and it
takes each point `(x, b)` to `x`. -/
def twoOriginsChart (b : Bool) : OpenPartialHomeomorph LineTwoOrigins ℝ where
  toFun := Quotient.lift Prod.fst fun _ _ h => h.1
  invFun x := Quotient.mk _ (x, b)
  source := range fun x => Quotient.mk twoOriginsSetoid (x, b)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := ⟨x, rfl⟩
  left_inv' := by
    rintro _ ⟨x, rfl⟩
    rfl
  right_inv' _ _ := rfl
  open_source := by
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
    have : (Quotient.mk' : ℝ × Bool → LineTwoOrigins) ⁻¹'
        (range fun x => Quotient.mk twoOriginsSetoid (x, b)) =
        {p | p.1 ≠ 0} ∪ {p | p.2 = b} := by
      ext ⟨x, c⟩
      simp only [mem_preimage, mem_range, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨h1, h2⟩ := twoOrigins_rel_iff.1 hy
        subst h1
        exact h2.imp id Eq.symm
      · intro h
        exact ⟨x, twoOrigins_rel_iff.2 ⟨rfl, h.imp id Eq.symm⟩⟩
    rw [this]
    exact (isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_discrete {b} |>.preimage continuous_snd)
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_fst.quotient_lift _).continuousOn
  continuousOn_invFun :=
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem isOpenMap_twoOrigins :
    IsOpenMap (Quotient.mk' : ℝ × Bool → LineTwoOrigins) := by
  intro W hW
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  have : (Quotient.mk' : ℝ × Bool → LineTwoOrigins) ⁻¹' (Quotient.mk' '' W) =
      W ∪ ((fun p : ℝ × Bool => (p.1, !p.2)) ⁻¹' W ∩ {p | p.1 ≠ 0}) := by
    ext ⟨x, c⟩
    simp only [mem_preimage, mem_image, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, d⟩, hy, he⟩
      obtain ⟨h1 : y = x, h2 : y ≠ 0 ∨ d = c⟩ := twoOrigins_rel_iff.1 he
      subst h1
      by_cases hdc : d = c
      · subst hdc
        exact Or.inl hy
      · rcases h2 with h0 | h2
        · refine Or.inr ⟨?_, h0⟩
          have : d = !c := by cases c <;> cases d <;> simp_all
          rwa [← this]
        · exact absurd h2 hdc
    · rintro (h | ⟨h, h0⟩)
      · exact ⟨_, h, rfl⟩
      · exact ⟨(x, !c), h, twoOrigins_rel_iff.2 ⟨rfl, Or.inl h0⟩⟩
  rw [this]
  exact hW.union ((hW.preimage (continuous_fst.prodMk
    ((continuous_of_discreteTopology (f := not)).comp continuous_snd))).inter
    (isOpen_ne_fun continuous_fst continuous_const))

/-- **Proposition (the line with two origins has a smooth atlas).** Let $L$ be the line with two
origins, with the charts $\varphi_i \colon U_i \to \mathbb{R}$ that take $0_i$ to $0$ and each
other point $x$ to $x$. The two charts form a smooth atlas, and $L$ is second countable and not
Hausdorff.

In Lean: `L` is the quotient `LineTwoOrigins` of `ℝ × Bool`, and the charts are
`twoOriginsChart true` and `twoOriginsChart false`. Each transition map is the identity on its
domain. The quotient map is open, so `L` is second countable. Each pair of neighbourhoods of the
two origins meets in a point `x ≠ 0`. -/
@[book "prop:smf-two-origins"]
theorem lineTwoOrigins_smoothAtlas :
    IsSmoothAtlas 𝓘(ℝ, ℝ) {twoOriginsChart true, twoOriginsChart false} ∧
      SecondCountableTopology LineTwoOrigins ∧ ¬ T2Space LineTwoOrigins := by
  refine ⟨⟨?_, ?_⟩, TopologicalSpace.Quotient.secondCountableTopology isOpenMap_twoOrigins, ?_⟩
  · refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h p =>
      simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
        mem_union]
      cases h : p.2
      · exact Or.inr ⟨p.1, by rw [← h]⟩
      · exact Or.inl ⟨p.1, by rw [← h]⟩
  · intro e he e' he'
    have hc : ∀ a b : Bool,
        SmoothlyCompatible 𝓘(ℝ, ℝ) (twoOriginsChart a) (twoOriginsChart b) := by
      intro a b
      refine ⟨mem_contDiffGroupoid_self_iff.2 ⟨contDiffOn_id.congr fun _ _ => rfl,
        contDiffOn_id.congr fun _ _ => rfl⟩, mem_contDiffGroupoid_self_iff.2
          ⟨contDiffOn_id.congr fun _ _ => rfl, contDiffOn_id.congr fun _ _ => rfl⟩⟩
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> exact hc _ _
  · intro hT
    have hne : Quotient.mk twoOriginsSetoid (0, true) ≠ Quotient.mk twoOriginsSetoid (0, false) :=
      fun h => by simpa using twoOrigins_rel_iff.1 h
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    have hc : ∀ b : Bool, Continuous fun x : ℝ => Quotient.mk twoOriginsSetoid (x, b) :=
      fun b => continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
    have hS : (fun x : ℝ => Quotient.mk twoOriginsSetoid (x, true)) ⁻¹' A ∩
        (fun x : ℝ => Quotient.mk twoOriginsSetoid (x, false)) ⁻¹' B ∈ nhds (0 : ℝ) :=
      Filter.inter_mem ((hA.preimage (hc true)).mem_nhds hxA)
        ((hB.preimage (hc false)).mem_nhds hyB)
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
    have hx : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨h1, h2⟩ := hεS hx
    have heq : Quotient.mk twoOriginsSetoid (ε / 2, true) =
        Quotient.mk twoOriginsSetoid (ε / 2, false) :=
      twoOrigins_rel_iff.2 ⟨rfl, Or.inl (half_pos hε).ne'⟩
    rw [mem_preimage, heq] at h1
    exact hAB.ne_of_mem h1 h2 rfl

end TwoOrigins

/-! ### Projective spaces and Grassmannians -/

/-- **Real projective space.** The real projective space $\mathbb{R}P^n$ is the set of the lines
through $0$ in $\mathbb{R}^{n+1}$. We write $[\mathbf{x}]$ for the line through
$\mathbf{x} \ne \mathbf{0}$. Its topology is that of the orbit space $S^n/\{ \pm 1 \}$, through
the bijection $\{ \pm \mathbf{x} \} \mapsto [\mathbf{x}]$ for $\mathbf{x} \in S^n$.

In Lean: Mathlib's `Projectivization` of `ℝ^(n+1)`, the type of the lines through `0`, where
`Projectivization.mk ℝ x hx` is the line `[x]`. The topology is `instTopologicalSpaceRP` below,
the finest topology that makes the map `x ↦ [x]` from the sphere continuous. This map is onto,
and two points of the sphere have the same image exactly when they are `x` and `-x`, so this is
the topology of the orbit space. -/
@[book "def:smf-real-projective-space"]
def RealProjectiveSpace (n : ℕ) : Type :=
  Projectivization ℝ (EuclideanSpace ℝ (Fin (n + 1)))

/-- The map `x ↦ [x]` from the unit sphere of `ℝ^(n+1)` to `ℝP^n`. -/
noncomputable def RealProjectiveSpace.ofSphere (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → RealProjectiveSpace n :=
  fun x => Projectivization.mk ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
    (ne_zero_of_mem_unit_sphere x)

/-- **Real projective space.** The topology of `ℝP^n`, the quotient topology of the map from the
sphere. -/
@[book "def:smf-real-projective-space"]
noncomputable instance instTopologicalSpaceRP (n : ℕ) : TopologicalSpace (RealProjectiveSpace n) :=
  TopologicalSpace.coinduced (RealProjectiveSpace.ofSphere n) inferInstance

/-- **Grassmannian.** Let $0 < k < n$. The Grassmannian $\mathrm{Gr}(k, \mathbb{R}^n)$ is the set
of the $k$-dimensional linear subspaces of $\mathbb{R}^n$.

In Lean: the subtype of the subspaces of `ℝ^n` of dimension `k`. The type makes sense for each
`k` and `n`. Mathlib's `Module.Grassmannian` is different: it takes the subspaces with a quotient
of dimension `k`. -/
@[book "def:smf-grassmannian"]
def Grassmannian (k n : ℕ) : Type :=
  {V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) // finrank ℝ V = k}

/-! ### Manifolds with boundary -/

/-- The index `n - 1` of the last coordinate of `ℝ^n`, for `n ≥ 1`. -/
def lastIndex (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- **Closed upper half-space.** The closed upper half-space of dimension $n \ge 1$ is
$\mathbb{H}^n = \{ (x^1, \dots, x^n) \in \mathbb{R}^n : x^n \ge 0 \}$, with the subspace
topology.

In Lean: the set of the points of `ℝ^n` whose last coordinate is at least `0`. Mathlib's
`EuclideanHalfSpace` puts the condition on the first coordinate instead. -/
@[book "def:smf-half-space"]
def upperHalfSpace (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ x (lastIndex n)}

/-- **Closed upper half-space.** The interior of $\mathbb{H}^n$ in $\mathbb{R}^n$ is the set
$x^n > 0$, and its boundary is the hyperplane $x^n = 0$.

In Lean: Mathlib's `interior_halfSpace` and `frontier_halfSpace`, for the last coordinate. -/
theorem interior_frontier_upperHalfSpace (n : ℕ) [NeZero n] :
    interior (upperHalfSpace n) = {x | 0 < x (lastIndex n)} ∧
      frontier (upperHalfSpace n) = {x | 0 = x (lastIndex n)} :=
  ⟨interior_halfSpace 2 0 (lastIndex n), frontier_halfSpace 2 0 (lastIndex n)⟩

/-- **Manifold with boundary.** A topological manifold with boundary of dimension $n$ is a
Hausdorff, second countable space $M$ that looks locally like $\mathbb{H}^n$. That is, each point
of $M$ has an open neighbourhood $U$ with a homeomorphism $\varphi$ of $U$ onto an open set of
$\mathbb{H}^n$. A smooth atlas of $M$ is a family of charts that cover $M$, with smooth transition
maps. A smooth manifold with boundary is such a space with a maximal smooth atlas.

In Lean: `M` is Hausdorff and second countable, with an atlas into Mathlib's
`EuclideanHalfSpace n` (the class `ChartedSpace`); this is the topological manifold with
boundary. The atlas is smooth for the model `𝓡∂ n` (the class `IsManifold`), and its maximal atlas
is the smooth structure. Mathlib's half-space puts the condition on the first coordinate, not the
last; a swap of the two coordinates moves one half-space to the other. -/
@[book "def:smf-manifold-with-boundary"]
def IsSmoothManifoldWithBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ IsManifold (𝓡∂ n) ∞ M

/-- **Boundary and interior.** Let $M$ be a manifold with boundary. A point $p \in M$ is a
boundary point if some chart maps it into $\partial \mathbb{H}^n$. The boundary of a manifold $M$
is the set $\partial M$ of its boundary points.

In Lean: the points that some chart `e` into Mathlib's `EuclideanHalfSpace n` maps to a point
whose first coordinate is `0`; Mathlib's half-space puts the condition on the first coordinate. A
chart is any `OpenPartialHomeomorph`, as in the book. Mathlib's `ModelWithCorners.boundary` uses
the chosen chart at each point instead. -/
@[book "def:smf-boundary"]
def manifoldBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] : Set M :=
  {p | ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace n), p ∈ e.source ∧ (e p).1 0 = 0}

/-- **Boundary and interior.** A point $p \in M$ is an interior point if some chart at $p$ maps
it into the interior $x^n > 0$ of $\mathbb{H}^n$. The interior of a manifold $M$ is the set
$\operatorname{Int} M$ of its interior points.

In Lean: the points that some chart into `EuclideanHalfSpace n` maps to a point whose first
coordinate is positive. -/
@[book "def:smf-boundary"]
def manifoldInterior (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] : Set M :=
  {p | ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace n), p ∈ e.source ∧ 0 < (e p).1 0}

/-! ### Rotations and the Cayley chart -/

section Rotations

open Matrix

/-- The skew matrix `ŵ` of `w ∈ ℝ³`, with `ŵ v = w × v`. -/
def skewHat (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]

/-- The vector `w` of a skew matrix `S = ŵ`. -/
def skewVee (S : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![S 2 1, S 0 2, S 1 0]

/-- The rotation `R(n, θ) = I + sin θ K + (1 - cos θ) K²` with `K = n̂`. -/
noncomputable def rotAxisAngle (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • skewHat n + (1 - Real.cos θ) • (skewHat n * skewHat n)

/-- The set `V` of the rotations `A ∈ SO(3)` with `det (I + A) ≠ 0`. -/
def cayleyDomain : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A | Aᵀ * A = 1 ∧ A.det = 1 ∧ (1 + A).det ≠ 0}

/-- The Cayley chart `c(A) = w` with `ŵ = (I - A)(I + A)⁻¹`. -/
noncomputable def cayleyChart (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  skewVee ((1 - A) * (1 + A)⁻¹)

/-- The inverse `w ↦ (I - ŵ)(I + ŵ)⁻¹` of the Cayley chart. -/
noncomputable def cayleyInv (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - skewHat w) * (1 + skewHat w)⁻¹

private theorem det_one_add_skewHat (w : Fin 3 → ℝ) :
    (1 + skewHat w).det = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [det_fin_three]
  simp [skewHat]
  ring

private theorem det_one_sub_skewHat (w : Fin 3 → ℝ) :
    (1 - skewHat w).det = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [det_fin_three]
  simp [skewHat]
  ring

private theorem det_skew_ne (w : Fin 3 → ℝ) : (1 + skewHat w).det ≠ 0 := by
  rw [det_one_add_skewHat]
  positivity

private theorem transpose_skewHat (w : Fin 3 → ℝ) : (skewHat w)ᵀ = -skewHat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewHat]

private theorem skewHat_skewVee {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S + Sᵀ = 0) :
    skewHat (skewVee S) = S := by
  have h : ∀ i j : Fin 3, S i j = -S j i := fun i j => by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hS
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewHat, skewVee] <;> linarith [h 0 0, h 1 1, h 2 2,
    h 0 1, h 0 2, h 1 2]

private theorem skewVee_skewHat (w : Fin 3 → ℝ) : skewVee (skewHat w) = w := by
  ext i
  fin_cases i <;> simp [skewHat, skewVee]

/-- `X = Y Z⁻¹` follows from `X Z = Y` for an invertible `Z`. -/
private theorem mul_inv_of_mul_eq3 {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} (hZ : Z.det ≠ 0)
    (h : X * Z = Y) : X = Y * Z⁻¹ := by
  rw [← h, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hZ)]

/-- For `A ∈ V`, the matrix `S = (I - A)(I + A)⁻¹` satisfies `(I + A) S = I - A` and is skew. -/
private theorem cayley_skew {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ cayleyDomain) :
    (1 + A) * ((1 - A) * (1 + A)⁻¹) = 1 - A ∧
      (1 - A) * (1 + A)⁻¹ + ((1 - A) * (1 + A)⁻¹)ᵀ = 0 := by
  obtain ⟨hO, -, hd⟩ := hA
  have hu : IsUnit (1 + A).det := isUnit_iff_ne_zero.2 hd
  have hO' : A * Aᵀ = 1 := mul_eq_one_comm.1 hO
  have h1 : (1 + A) * ((1 - A) * (1 + A)⁻¹) = 1 - A := by
    have hc : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  refine ⟨h1, ?_⟩
  set S := (1 - A) * (1 + A)⁻¹
  have h2 : S * (1 + A) = 1 - A := by
    simp only [S]
    rw [nonsing_inv_mul_cancel_right _ _ hu]
  have h3 : (1 + A) * Sᵀ = -(1 - A) := by
    have ht : (1 + Aᵀ) * Sᵀ = 1 - Aᵀ := by
      have := congrArg Matrix.transpose h2
      simpa [transpose_mul, transpose_add, transpose_sub, transpose_one] using this
    have := congrArg (fun X => A * X) ht
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hO', Matrix.one_mul] at this
    calc (1 + A) * Sᵀ = (A + 1) * Sᵀ := by rw [add_comm]
      _ = A * Sᵀ + Sᵀ := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = A - 1 := this
      _ = -(1 - A) := by abel
  have h4 : (1 + A) * (S + Sᵀ) = 0 := by
    rw [Matrix.mul_add, h1, h3]
    abel
  calc S + Sᵀ = (1 + A)⁻¹ * ((1 + A) * (S + Sᵀ)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = 0 := by rw [h4, Matrix.mul_zero]

/-- The Cayley chart and its inverse: `ŵ = (I - A)(I + A)⁻¹` is skew for `A ∈ V`, the inverse
map takes its values in `V`, and the two maps are inverse to each other. -/
theorem cayley_chart_facts :
    (∀ A ∈ cayleyDomain, skewHat (cayleyChart A) = (1 - A) * (1 + A)⁻¹) ∧
    (∀ w, cayleyInv w ∈ cayleyDomain) ∧
    (∀ A ∈ cayleyDomain, cayleyInv (cayleyChart A) = A) ∧
    (∀ w, cayleyChart (cayleyInv w) = w) := by
  have hS : ∀ A ∈ cayleyDomain, skewHat (cayleyChart A) = (1 - A) * (1 + A)⁻¹ := fun A hA =>
    skewHat_skewVee (cayley_skew hA).2
  -- the relation `(I + K) A = I - K` for `A = cayleyInv w`
  have hK : ∀ w, (1 + skewHat w) * cayleyInv w = 1 - skewHat w := fun w => by
    have hc : (1 + skewHat w) * (1 - skewHat w) = (1 - skewHat w) * (1 + skewHat w) := by
      noncomm_ring
    rw [cayleyInv, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_skew_ne w)), Matrix.mul_one]
  have hKA : ∀ w, skewHat w * (1 + cayleyInv w) = 1 - cayleyInv w := fun w => by
    have := hK w
    rw [Matrix.add_mul, Matrix.one_mul] at this
    rw [Matrix.mul_add, Matrix.mul_one]
    calc skewHat w + skewHat w * cayleyInv w
        = skewHat w + (1 - skewHat w - cayleyInv w) := by rw [← this]; abel
      _ = 1 - cayleyInv w := by abel
  have hdet : ∀ w, (1 + cayleyInv w).det ≠ 0 := fun w => by
    have h2 : (1 + cayleyInv w) * (1 + skewHat w) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [cayleyInv, Matrix.add_mul, Matrix.one_mul,
        nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 (det_skew_ne w)), two_smul]
      abel
    intro h0
    have := congrArg Matrix.det h2
    rw [det_mul, h0, zero_mul, det_smul, det_one] at this
    norm_num at this
  have hsub : ∀ w, (1 - skewHat w).det ≠ 0 := fun w => by
    rw [det_one_sub_skewHat]
    positivity
  refine ⟨hS, fun w => ⟨?_, ?_, hdet w⟩, fun A hA => ?_, fun w => ?_⟩
  · -- `Aᵀ A = I`
    have hu := isUnit_iff_ne_zero.2 (det_skew_ne w)
    have hu' := isUnit_iff_ne_zero.2 (hsub w)
    have ht : (cayleyInv w)ᵀ = (1 - skewHat w)⁻¹ * (1 + skewHat w) := by
      rw [cayleyInv, transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub,
        transpose_one, transpose_skewHat, ← sub_eq_add_neg, sub_neg_eq_add]
    have hc : (1 + skewHat w) * (1 - skewHat w) = (1 - skewHat w) * (1 + skewHat w) := by
      noncomm_ring
    rw [ht, cayleyInv]
    calc (1 - skewHat w)⁻¹ * (1 + skewHat w) * ((1 - skewHat w) * (1 + skewHat w)⁻¹)
        = (1 - skewHat w)⁻¹ * ((1 + skewHat w) * (1 - skewHat w)) * (1 + skewHat w)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (1 - skewHat w)⁻¹ * (1 - skewHat w) * ((1 + skewHat w) * (1 + skewHat w)⁻¹) := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hu', mul_nonsing_inv _ hu, Matrix.one_mul]
  · -- `det A = 1`
    rw [cayleyInv, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', det_one_sub_skewHat,
      det_one_add_skewHat]
    exact mul_inv_cancel₀ (by positivity)
  · -- `cayleyInv (cayleyChart A) = A`
    have h1 := (cayley_skew hA).1
    have hdS := det_skew_ne (cayleyChart A)
    rw [hS A hA] at hdS
    rw [cayleyInv, hS A hA]
    set S := (1 - A) * (1 + A)⁻¹
    symm
    apply mul_inv_of_mul_eq3 hdS
    rw [Matrix.add_mul, Matrix.one_mul] at h1
    rw [Matrix.mul_add, Matrix.mul_one]
    calc A + A * S = 1 - (1 - A - A * S) := by abel
      _ = 1 - S := by rw [← h1]; abel
  · -- `cayleyChart (cayleyInv w) = w`
    rw [cayleyChart, ← mul_inv_of_mul_eq3 (hdet w) (hKA w), skewVee_skewHat]

/-- The cube identity `K³ = -|n|² K` for `K = n̂`. -/
private theorem skewHat_cube (n : Fin 3 → ℝ) :
    skewHat n * skewHat n * skewHat n =
      -(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) • skewHat n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewHat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem skewHat_smul (t : ℝ) (n : Fin 3 → ℝ) : skewHat (t • n) = t • skewHat n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewHat]

/-- **The Cayley chart (the formula).** For the rotation by $\theta < \pi$ about $\mathbf{n}$,
$c\big( R(\mathbf{n}, \theta) \big) = -\tan(\theta/2) \, \mathbf{n}$.

In Lean: the unit vector `n` has `n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1`, the angle is in `[0, π)`, and
the rotation `rotAxisAngle n θ` is in the domain `V` of the chart. -/
@[book "prop:smf-cayley"]
theorem cayley_rotAxisAngle {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {θ : ℝ}
    (h0 : 0 ≤ θ) (hπ : θ < Real.pi) :
    rotAxisAngle n θ ∈ cayleyDomain ∧ cayleyChart (rotAxisAngle n θ) = -Real.tan (θ / 2) • n := by
  obtain ⟨-, hmem, -, hc⟩ := cayley_chart_facts
  set K := skewHat n with hKdef
  set s := Real.sin θ with hsdef
  set c := Real.cos θ with hcdef
  set t := Real.tan (θ / 2) with htdef
  have hcos2 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith⟩
  have hs : s = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [hsdef, ← Real.sin_two_mul]; ring_nf
  have hcc : c = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [hcdef, ← Real.cos_two_mul]; ring_nf
  have ht : t = Real.sin (θ / 2) / Real.cos (θ / 2) := Real.tan_eq_sin_div_cos _
  have ht1 : t * (1 + c) = s := by
    rw [ht, hcc, hs]; field_simp; ring
  have ht2 : t * s = 1 - c := by
    rw [ht, hcc, hs]; field_simp
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hK3 : K * K * K = -K := by
    rw [hKdef, skewHat_cube, hn, neg_smul, one_smul]
  -- `R (I + K') = I - K'` for `K' = -t K`
  have hR : rotAxisAngle n θ * (1 + skewHat (-t • n)) = 1 - skewHat (-t • n) := by
    rw [skewHat_smul, ← hKdef, rotAxisAngle, ← hKdef]
    have e1 : (1 + s • K + (1 - c) • (K * K)) * (1 + (-t) • K) =
        1 + (s - t + (1 - c) * t) • K + ((1 - c) - s * t) • (K * K) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_smul, hK3]
      module
    have e2 : s - t + (1 - c) * t = t := by linear_combination -ht1
    have e3 : (1 - c) - s * t = 0 := by linear_combination -ht2
    rw [e1, e2, e3, zero_smul, add_zero, neg_smul, sub_neg_eq_add]
  have hRe : rotAxisAngle n θ = cayleyInv (-t • n) :=
    mul_inv_of_mul_eq3 (det_skew_ne _) hR
  rw [hRe]
  exact ⟨hmem _, hc _⟩

private theorem continuous_skewHat : Continuous skewHat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [skewHat, continuous_apply, continuous_const]

private theorem continuous_skewVee : Continuous skewVee := by
  have hent : ∀ a b : Fin 3, Continuous fun S : Matrix (Fin 3) (Fin 3) ℝ => S a b :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [skewVee, hent]

private theorem inv_eq_adj3 (B : Matrix (Fin 3) (Fin 3) ℝ) : B⁻¹ = (B.det)⁻¹ • B.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The Cayley chart as a homeomorphism of `V` onto `ℝ³`. -/
noncomputable def cayleyHomeomorph : cayleyDomain ≃ₜ (Fin 3 → ℝ) where
  toFun A := cayleyChart A
  invFun w := ⟨cayleyInv w, cayley_chart_facts.2.1 w⟩
  left_inv A := Subtype.ext (cayley_chart_facts.2.2.1 A A.2)
  right_inv w := cayley_chart_facts.2.2.2 w
  continuous_toFun := by
    have h : ContinuousOn (fun A : Matrix (Fin 3) (Fin 3) ℝ => (1 - A) * (1 + A)⁻¹)
        cayleyDomain := by
      simp only [inv_eq_adj3]
      have h1 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => 1 + A :=
        continuous_const.add continuous_id
      have h2 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => 1 - A :=
        continuous_const.sub continuous_id
      have h3 : ContinuousOn (fun A : Matrix (Fin 3) (Fin 3) ℝ => ((1 + A).det)⁻¹)
          cayleyDomain :=
        h1.matrix_det.continuousOn.inv₀ fun A hA => hA.2.2
      have h4 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => (1 + A).adjugate :=
        h1.matrix_adjugate
      exact h2.continuousOn.mul (h3.smul h4.continuousOn)
    exact continuous_skewVee.comp (h.comp_continuous continuous_subtype_val fun A => A.2)
  continuous_invFun := by
    refine Continuous.subtype_mk (f := cayleyInv) ?_ _
    have e : cayleyInv = fun w => (1 - skewHat w) * (((1 + skewHat w).det)⁻¹ •
        (1 + skewHat w).adjugate) := funext fun w => by rw [cayleyInv, inv_eq_adj3]
    rw [e]
    have h1 : Continuous fun w => 1 + skewHat w := continuous_const.add continuous_skewHat
    have h2 : Continuous fun w => 1 - skewHat w := continuous_const.sub continuous_skewHat
    have h3 : Continuous fun w => ((1 + skewHat w).det)⁻¹ :=
      h1.matrix_det.inv₀ fun w => det_skew_ne w
    exact h2.mul (h3.smul h1.matrix_adjugate)

/-- **The Cayley chart.** The map $c(A) = \mathbf{w}$, where
$\hat{\mathbf{w}} = (I - A)(I + A)^{-1}$, is a homeomorphism of $V$ onto $\mathbb{R}^3$, with the
inverse $\mathbf{w} \mapsto (I - \hat{\mathbf{w}})(I + \hat{\mathbf{w}})^{-1}$. For the rotation
by $\theta < \pi$ about $\mathbf{n}$, $c\big( R(\mathbf{n}, \theta) \big) = -\tan(\theta/2) \,
\mathbf{n}$.

In Lean: `V` is `cayleyDomain`, the set of the matrices with `Aᵀ A = I`, `det A = 1` and
`det (I + A) ≠ 0`. The homeomorphism is `cayleyHomeomorph`, and the formula is
`cayley_rotAxisAngle`. -/
@[book "prop:smf-cayley"]
theorem cayley_homeomorph : ∃ e : cayleyDomain ≃ₜ (Fin 3 → ℝ),
    (∀ A, e A = cayleyChart A) ∧ ∀ w, (e.symm w : Matrix (Fin 3) (Fin 3) ℝ) = cayleyInv w :=
  ⟨cayleyHomeomorph, fun _ => rfl, fun _ => rfl⟩

private theorem skewHat_sq (n : Fin 3 → ℝ) :
    skewHat n * skewHat n =
      vecMulVec n n - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewHat, vecMulVec_apply] <;> ring

private theorem dot_self_eq3 {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    n ⬝ᵥ n = 1 := by
  simp only [dotProduct, Fin.sum_univ_three]
  linear_combination hn

/-- **Each rotation has an axis (the formulas).** The angle is determined by
$\operatorname{tr} A = 1 + 2\cos\theta$. For $0 < \theta < \pi$ the axis $\mathbf{n}$ is
determined by $A - A^{\mathsf T} = 2\sin\theta \, \hat{\mathbf{n}}$. For $\theta = \pi$ it is
determined up to its sign by $A = 2\mathbf{n}\mathbf{n}^{\mathsf T} - I$, and for $\theta = 0$,
$A = I$ for every $\mathbf{n}$.

In Lean: the four identities hold for `A = rotAxisAngle n θ` with a unit vector `n`, and
`vecMulVec n n` is the matrix `n nᵀ`. -/
@[book "lem:smf-axis"]
theorem rotAxisAngle_props {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    (rotAxisAngle n θ).trace = 1 + 2 * Real.cos θ ∧
    rotAxisAngle n θ - (rotAxisAngle n θ)ᵀ = (2 * Real.sin θ) • skewHat n ∧
    rotAxisAngle n Real.pi = (2 : ℝ) • vecMulVec n n - 1 ∧ rotAxisAngle n 0 = 1 := by
  have hK2 : skewHat n * skewHat n = vecMulVec n n - 1 := by
    rw [skewHat_sq, hn, one_smul]
  have htr : (skewHat n).trace = 0 := by
    simp [skewHat, trace_fin_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rotAxisAngle, hK2]
    simp only [trace_add, trace_smul, trace_sub, trace_one, trace_vecMulVec, htr, dot_self_eq3 hn,
      Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  · simp only [rotAxisAngle, transpose_add, transpose_smul, transpose_one, transpose_mul,
      transpose_skewHat, neg_mul_neg]
    module
  · rw [rotAxisAngle, Real.sin_pi, Real.cos_pi, hK2]
    module
  · simp [rotAxisAngle]

private theorem eq_zero_of_trace_mul_transpose3 {X : Matrix (Fin 3) (Fin 3) ℝ}
    (h : (X * Xᵀ).trace = 0) : X = 0 := by
  have h2 : ∑ i, ∑ k, X i k * X i k = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using h
  ext i k
  rw [Matrix.zero_apply]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_self_nonneg (X i k)).1 h2 i (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_self_nonneg (X i k)).1 hi k (Finset.mem_univ _)
  exact mul_self_eq_zero.1 hk

private theorem cayley_hamilton3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A * A * A - A.trace • (A * A) + A.adjugate.trace • A - A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three, det_fin_three, trace_fin_three,
    Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem det_one_add3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 + A).det = 1 + A.trace + A.adjugate.trace + A.det := by
  simp [adjugate_fin_three, det_fin_three, trace_fin_three]
  ring

private theorem pos_of_ne_zero3 {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  by_contra h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i
  fin_cases i <;> simp [h0, h1, h2]

private theorem unit_smul3 {v : Fin 3 → ℝ} (hv : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (c : ℝ)
    (hc : c ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :
    (c⁻¹ • v) 0 ^ 2 + (c⁻¹ • v) 1 ^ 2 + (c⁻¹ • v) 2 ^ 2 = 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; linarith
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- The case `det (I + A) = 0`: then `A = 2 m mᵀ - I` for a unit vector `m`. -/
private theorem axis_of_det_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hO : Aᵀ * A = 1)
    (hd : A.det = 1) (hV : (1 + A).det = 0) :
    ∃ m : Fin 3 → ℝ, m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 ∧ A = (2 : ℝ) • vecMulVec m m - 1 := by
  have hOt : A * Aᵀ = 1 := mul_eq_one_comm.1 hO
  have hadj : A.adjugate = Aᵀ := by
    have h1 : A⁻¹ = Aᵀ := inv_eq_left_inv hO
    rwa [Matrix.inv_def, hd, Ring.inverse_one, one_smul] at h1
  have hτ : A.trace = -1 := by
    have := det_one_add3 A
    rw [hV, hadj, trace_transpose, hd] at this
    linarith
  have hCH := cayley_hamilton3 A
  rw [hadj, trace_transpose, hτ, hd] at hCH
  set B := A + 1 with hB
  set C := (A - 1) * B with hCdef
  have hCB : C * B = 0 := by
    calc C * B = A * A * A - (-1 : ℝ) • (A * A) + (-1 : ℝ) • A - (1 : ℝ) • 1 := by
          rw [neg_one_smul, neg_one_smul, one_smul, hCdef, hB]; noncomm_ring
      _ = 0 := hCH
  have hBB : B * Bᵀ = Bᵀ * B := by
    rw [hB, transpose_add, transpose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, hO, hOt]
    abel
  have hCBt : C * Bᵀ = 0 := by
    apply eq_zero_of_trace_mul_transpose3
    calc (C * Bᵀ * (C * Bᵀ)ᵀ).trace = (C * (Bᵀ * B) * Cᵀ).trace := by
          rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = (C * B * Bᵀ * Cᵀ).trace := by rw [← hBB]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hCB, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
  have hC : C = 0 := by
    apply eq_zero_of_trace_mul_transpose3
    have e : C * Cᵀ = C * Bᵀ * (A - 1)ᵀ := by
      rw [hCdef, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e, hCBt, Matrix.zero_mul, trace_zero]
  have hAA : A * A = 1 := by
    have e : C = A * A - 1 := by rw [hCdef, hB]; noncomm_ring
    rw [e] at hC
    exact sub_eq_zero.1 hC
  have hsym : Aᵀ = A := by
    calc Aᵀ = Aᵀ * (A * A) := by rw [hAA, Matrix.mul_one]
      _ = A := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
  have hdet1 : (A - 1).det = 0 := by
    have e : A - 1 = A * -(A - 1) := by
      rw [Matrix.mul_neg, Matrix.mul_sub, hAA, Matrix.mul_one]; abel
    have := congrArg det e
    rw [det_mul, hd, one_mul, det_neg] at this
    norm_num at this
    linarith
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet1
  have hAv : A *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv
  have hN := pos_of_ne_zero3 hv0
  set m := (Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))⁻¹ • v with hmdef
  have hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := unit_smul3 hN _ (Real.sq_sqrt hN.le)
  have hAm : A *ᵥ m = m := by rw [hmdef, mulVec_smul, hAv]
  have hmA : m ᵥ* A = m := by rw [← hsym, vecMul_transpose, hAm]
  refine ⟨m, hm, ?_⟩
  set M := vecMulVec m m with hM
  have hBM : B * M = (2 : ℝ) • M := by
    rw [hM, hB, mul_vecMulVec, add_mulVec, one_mulVec, hAm, ← two_smul ℝ m, smul_vecMulVec]
  have hMB : M * B = (2 : ℝ) • M := by
    rw [hM, hB, vecMulVec_mul, vecMul_add, vecMul_one, hmA, ← two_smul ℝ m, vecMulVec_smul]
  have hMM : M * M = M := by
    rw [hM, vecMulVec_mul_vecMulVec, dot_self_eq3 hm, one_smul]
  have hBB2 : B * B = (2 : ℝ) • B := by
    rw [hB, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAA, two_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    abel
  set Q := B - (2 : ℝ) • M with hQ
  have hQQ : Q * Q = (2 : ℝ) • Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hBB2, hBM, hMB, hMM]
    module
  have hQt : Qᵀ = Q := by
    rw [hQ, transpose_sub, transpose_smul, hM, transpose_vecMulVec, hB, transpose_add, hsym,
      transpose_one]
  have htQ : Q.trace = 0 := by
    rw [hQ, trace_sub, trace_smul, hM, trace_vecMulVec, dot_self_eq3 hm, hB, trace_add, hτ,
      trace_one, Fintype.card_fin]
    norm_num
  have hQ0 : Q = 0 := by
    apply eq_zero_of_trace_mul_transpose3
    rw [hQt, hQQ, trace_smul, htQ, smul_zero]
  rw [hQ, sub_eq_zero, hB] at hQ0
  rw [← hQ0]
  abel

/-- **Each rotation has an axis.** Each $A \in SO(3)$ equals $R(\mathbf{n}, \theta)$ for a unit
vector $\mathbf{n}$ and an angle $\theta \in [0, \pi]$.

In Lean: `A ∈ SO(3)` is `Aᵀ A = I` and `det A = 1`. The formulas of the lemma are
`rotAxisAngle_props`. -/
@[book "lem:smf-axis"]
theorem exists_rotAxisAngle {A : Matrix (Fin 3) (Fin 3) ℝ} (hO : Aᵀ * A = 1) (hd : A.det = 1) :
    ∃ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 ∧
      ∃ θ ∈ Icc 0 Real.pi, A = rotAxisAngle n θ := by
  obtain ⟨-, -, hinv, -⟩ := cayley_chart_facts
  by_cases hV : (1 + A).det = 0
  · obtain ⟨m, hm, hA⟩ := axis_of_det_eq_zero hO hd hV
    refine ⟨m, hm, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
    rw [hA, (rotAxisAngle_props hm Real.pi).2.2.1]
  have hA : A ∈ cayleyDomain := ⟨hO, hd, hV⟩
  set w := cayleyChart A with hw
  have hAw : A = cayleyInv w := (hinv A hA).symm
  by_cases hw0 : w = 0
  · have hn : (![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2 +
        (![1, 0, 0] : Fin 3 → ℝ) 2 ^ 2 = 1 := by simp
    refine ⟨![1, 0, 0], hn, 0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    have h0 : skewHat 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [skewHat]
    rw [(rotAxisAngle_props hn 0).2.2.2, hAw, hw0, cayleyInv, h0]
    simp
  have hN := pos_of_ne_zero3 hw0
  set r := Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hN
  have hn := unit_smul3 hN r (Real.sq_sqrt hN.le)
  have hn' : (-r⁻¹ • w) 0 ^ 2 + (-r⁻¹ • w) 1 ^ 2 + (-r⁻¹ • w) 2 ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul] at hn ⊢
    linear_combination hn
  have h0 : 0 ≤ 2 * Real.arctan r := by linarith [Real.arctan_pos.2 hr0]
  have hπ : 2 * Real.arctan r < Real.pi := by linarith [Real.arctan_lt_pi_div_two r]
  refine ⟨-r⁻¹ • w, hn', 2 * Real.arctan r, ⟨h0, hπ.le⟩, ?_⟩
  obtain ⟨hR, hc⟩ := cayley_rotAxisAngle hn' h0 hπ
  have ht : Real.tan (2 * Real.arctan r / 2) = r := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  rw [ht, smul_smul, show -r * -r⁻¹ = 1 by field_simp, one_smul] at hc
  exact hAw.trans ((congrArg cayleyInv hc).symm.trans (hinv _ hR))

end Rotations

end Math3.G4
