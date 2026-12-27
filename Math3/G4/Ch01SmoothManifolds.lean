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
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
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
* open subsets and products of smooth manifolds;
* the real projective space and the Grassmannian;
* the closed upper half-space, manifolds with boundary, and the boundary and interior of a
  manifold.

Not stated here: the line with two origins, the chart lemma, the charts of a graph, the spheres and
the projective spaces as manifolds, the dimension of the Grassmannian, the axis of a rotation, the
rotations near the identity, the Cayley map, the group `SO(3)` as a manifold, the boundary as a
manifold and the regular surfaces. The handbook gives the reasons.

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

end Math3.G4
