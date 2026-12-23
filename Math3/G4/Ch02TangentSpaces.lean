/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Math3.Core

/-!
# G4 Manifolds, Chapter 2: Tangent spaces

This file states the chapter on smooth maps and tangent spaces. It covers:

* smooth maps, smooth functions, composites and diffeomorphisms;
* derivations at a point and the tangent space, and the derivations of constants;
* a bump function at a point;
* the differential of a smooth map and the chain rule;
* the coordinate tangent vectors and the velocity of a curve;
* the tangent bundle as a manifold and the global differential;
* the cotangent space and the cotangent bundle.

The tangent space of the book is the space of derivations, Mathlib's `PointDerivation`. Mathlib
builds the tangent bundle and the derivative `mfderiv` on another model of the tangent space,
`TangentSpace I p`, which is the vector space `E` of the model, read in the chart at `p`. The
coordinate vectors, the velocity, the tangent bundle and the cotangent space use this model.

Not stated here: the map `t³`, the local nature of derivations, the tangent space of an open
set, Hadamard's lemma, the basis of the coordinate vectors and the dimension of the tangent
space, the Jacobian matrix, the change of coordinates, the velocity as a derivation, the tangent
space of a level set, the inverse function theorem, the double cover, the invariance of the
dimension, and the dual basis. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch02TangentSpaces`.
-/

namespace Math3.G4

open Set Module Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-! ### Smooth maps -/

/-- **Smooth map.** Let $M$ and $N$ be smooth manifolds. A map $F \colon M \to N$ is a smooth map
when each point $p \in M$ has a smooth chart $(U, \varphi)$ at $p$ and a smooth chart
$(V, \psi)$ at $F(p)$ with $F(U) \subseteq V$ such that the local representative
$\psi \circ F \circ \varphi^{-1}$ is smooth.

In Lean: Mathlib's `ContMDiff I I' ∞ F`. It asks that `F` is continuous and that its local
representatives in the chosen charts are smooth; by the continuity, a small chart at `p` maps into
the chart at `F p`. -/
@[book "def:tgt-smooth-map"]
def IsSmoothMap (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (F : M → M') :
    Prop :=
  ContMDiff I I' ∞ F

/-- **Smooth map.** The smooth functions on $M$ form the set $C^\infty(M)$.

In Lean: Mathlib's type `C^∞⟮I, M; ℝ⟯` of the smooth maps from `M` to `ℝ`, with the chart `id` of
`ℝ`. It is an algebra over `ℝ`. -/
@[book "def:tgt-smooth-map"]
abbrev smoothFunctions (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  C^∞⟮I, M; ℝ⟯

/-- **Composites of smooth maps.** Let $F \colon M \to N$ and $G \colon N \to P$ be smooth maps.
Then $G \circ F$ is smooth. The identity of $M$ is smooth, and each smooth chart
$\varphi \colon U \to \varphi(U)$ is a smooth map with a smooth inverse.

In Lean: `ContMDiff.comp`, `contMDiff_id`, and for a chart `e` in the maximal atlas,
`contMDiffOn_of_mem_maximalAtlas` and `contMDiffOn_symm_of_mem_maximalAtlas`. -/
@[book "prop:tgt-composition"]
theorem isSmoothMap_comp_id_chart [IsManifold I ∞ M] {F : M → M'} {G : M' → M''}
    (hF : IsSmoothMap I I' F) (hG : IsSmoothMap I' I'' G) :
    IsSmoothMap I I'' (G ∘ F) ∧ IsSmoothMap I I (id : M → M) ∧
      ∀ e ∈ IsManifold.maximalAtlas I ∞ M,
        ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target :=
  ⟨hG.comp hF, contMDiff_id, fun _ he =>
    ⟨contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he⟩⟩

/-- **Diffeomorphism.** A diffeomorphism of manifolds is a smooth map $F \colon M \to N$ that is a
bijection and whose inverse $F^{-1} \colon N \to M$ is smooth.

In Lean: Mathlib's structure `Diffeomorph`, an equivalence with both directions smooth. -/
@[book "def:tgt-diffeomorphism"]
abbrev Diffeo (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (M' : Type*) [TopologicalSpace M']
    [ChartedSpace H' M'] : Type _ :=
  M ≃ₘ^∞⟮I, I'⟯ M'

/-- **Diffeomorphism.** Two manifolds are diffeomorphic when there is a diffeomorphism between
them.

In Lean: the type `Diffeo I I' M M'` is not empty. -/
@[book "def:tgt-diffeomorphism"]
def Diffeomorphic (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (M' : Type*) [TopologicalSpace M']
    [ChartedSpace H' M'] : Prop :=
  Nonempty (Diffeo I I' M M')

/-! ### Derivations and the tangent space -/

/-- **Derivation at a point.** Let $M$ be a smooth manifold and $p \in M$. A derivation at $p$ is
a linear map $v \colon C^\infty(M) \to \mathbb{R}$ such that
$v(fg) = f(p) \, v(g) + g(p) \, v(f)$ for all $f, g \in C^\infty(M)$.

In Lean: Mathlib's `PointDerivation I p`, a derivation from `C^∞⟮I, M; ℝ⟯` to `ℝ`, where a
function `f` acts on `ℝ` by the product with `f p`. So the rule of Leibniz of a `Derivation` is
the rule of the book. -/
@[book "def:tgt-derivation"]
abbrev DerivationAt (I : ModelWithCorners ℝ E H) (p : M) : Type _ :=
  PointDerivation I p

/-- The rule of Leibniz of a derivation at `p`, in the form of the book. -/
theorem DerivationAt.leibniz (p : M) (v : DerivationAt I p) (f g : C^∞⟮I, M; ℝ⟯) :
    v (f * g) = f p * v g + g p * v f :=
  Derivation.leibniz v f g

/-- **Tangent space.** The set of the derivations at $p$ is the tangent space of the manifold $M$
at $p$, written $T_pM$. It is a vector space under $(v + w)(f) = v(f) + w(f)$ and
$(cv)(f) = c \, v(f)$.

In Lean: the vector space `PointDerivation I p` with Mathlib's structure of a module over `ℝ` on
derivations, where the sum and the multiples act on each `f` as in the book. -/
@[book "def:tgt-tangent-space"]
abbrev tangentSpaceDer (I : ModelWithCorners ℝ E H) (p : M) : Type _ :=
  PointDerivation I p

/-- **Tangent space.** The vector space structure acts on each function as in the book. -/
theorem tangentSpaceDer_add_smul (p : M) (v w : tangentSpaceDer I p) (c : ℝ)
    (f : C^∞⟮I, M; ℝ⟯) : (v + w) f = v f + w f ∧ (c • v) f = c * v f :=
  ⟨rfl, rfl⟩

/-- **Derivations kill constants.** Let $v \in T_pM$. Then $v(c) = 0$ for each constant function
$c$. If $f(p) = g(p) = 0$, then $v(fg) = 0$.

In Lean: a constant function is the image of `c` under `algebraMap`, and
`Derivation.map_algebraMap` gives the first part. The rule of Leibniz gives the second. -/
@[book "prop:tgt-constants"]
theorem derivationAt_const_mul (p : M) (v : DerivationAt I p) :
    (∀ c : ℝ, v (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) = 0) ∧
      ∀ f g : C^∞⟮I, M; ℝ⟯, f p = 0 → g p = 0 → v (f * g) = 0 := by
  refine ⟨fun c => Derivation.map_algebraMap v c, fun f g hf hg => ?_⟩
  rw [DerivationAt.leibniz, hf, hg, zero_mul, zero_mul, add_zero]

/-- **A bump function.** Let $W$ be an open neighbourhood of a point $p$ of $M$. There is a
$\beta \in C^\infty(M)$ with $0 \le \beta \le 1$, $\beta = 1$ on an open neighbourhood of $p$, and
$\beta = 0$ outside a compact set $K \subseteq W$.

In Lean: a `SmoothBumpFunction` at `p` whose closed support lies in `W`, from
`SmoothBumpFunction.nhds_basis_tsupport`. Its closed support is the compact set `K`. The manifold
is Hausdorff and its model space has finite dimension. -/
@[book "lem:tgt-bump"]
theorem exists_bump [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] {W : Set M}
    (hW : IsOpen W) {p : M} (hp : p ∈ W) :
    ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ᶠ x in 𝓝 p, β x = 1) ∧ ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, β x = 0 := by
  obtain ⟨f, -, hfW⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1
    (hW.mem_nhds hp)
  refine ⟨f, f.contMDiff, fun x => ⟨f.nonneg, f.le_one⟩, f.eventuallyEq_one, tsupport f,
    f.hasCompactSupport, hfW, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩

/-! ### The differential -/

/-- **Differential.** Let $F \colon M \to N$ be a smooth map and $p \in M$. The differential of
$F$ at $p$ is the map $dF_p \colon T_pM \to T_{F(p)}N$ given by $dF_p(v)(f) = v(f \circ F)$.

In Lean: Mathlib's `fdifferential`, a linear map between the spaces of derivations. -/
@[book "def:tgt-differential"]
noncomputable abbrev differential (F : C^∞⟮I, M; I', M'⟯) (p : M) :
    PointDerivation I p →ₗ[ℝ] PointDerivation I' (F p) :=
  fdifferential F p

/-- **The chain rule.** Let $F \colon M \to N$ and $G \colon N \to P$ be smooth maps and
$p \in M$. Then $d(G \circ F)_p = dG_{F(p)} \circ dF_p$. Also
$d(\mathrm{id}_M)_p = \mathrm{id}_{T_pM}$. If $F$ is a diffeomorphism, then $dF_p$ is an
isomorphism, with the inverse $d(F^{-1})_{F(p)}$.

In Lean: `fdifferential_comp` for the composite, and a direct proof for the identity. For a
diffeomorphism `F`, the map `hfdifferential` of `F⁻¹` at `F p`, read with `F⁻¹ (F p) = p`, is
the inverse of `dF_p` on both sides. -/
@[book "thm:tgt-chain-rule"]
theorem chain_rule (F : C^∞⟮I, M; I', M'⟯) (G : C^∞⟮I', M'; I'', M''⟯) (p : M) :
    differential (G.comp F) p = (differential G (F p)).comp (differential F p) ∧
      differential (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) p = LinearMap.id :=
  ⟨fdifferential_comp G F p, rfl⟩

/-- **The chain rule.** If $F$ is a diffeomorphism, then $dF_p$ is an isomorphism, with the
inverse $d(F^{-1})_{F(p)}$. -/
@[book "thm:tgt-chain-rule"]
theorem chain_rule_diffeo (F : M ≃ₘ^∞⟮I, I'⟯ M') (p : M) :
    (hfdifferential (f := F.symm.toContMDiffMap) (F.symm_apply_apply p)).comp
        (differential F.toContMDiffMap p) = LinearMap.id ∧
      (differential F.toContMDiffMap p).comp
        (hfdifferential (f := F.symm.toContMDiffMap) (F.symm_apply_apply p)) = LinearMap.id := by
  constructor
  · refine LinearMap.ext fun v => Derivation.ext fun g => ?_
    change v ((g.comp F.symm.toContMDiffMap).comp F.toContMDiffMap) = v g
    exact congrArg v (ContMDiffMap.ext fun x => congrArg g (F.symm_apply_apply x) :
      (g.comp F.symm.toContMDiffMap).comp F.toContMDiffMap = g)
  · refine LinearMap.ext fun v => Derivation.ext fun g => ?_
    change v ((g.comp F.toContMDiffMap).comp F.symm.toContMDiffMap) = v g
    exact congrArg v (ContMDiffMap.ext fun x => congrArg g (F.apply_symm_apply x) :
      (g.comp F.toContMDiffMap).comp F.symm.toContMDiffMap = g)

/-! ### Coordinate vectors and velocities -/

/-- **Coordinate tangent vectors.** The coordinate tangent vectors of the chart $(U, \varphi)$ at
$p$ are $\partial/\partial x^i|_p = (d\varphi_p)^{-1}(\partial/\partial x^i|_{\varphi(p)})$, for
$i = 1, \dots, n$.

In Lean: Mathlib's tangent space `TangentSpace I p` is the space `ℝ^n` of the model, read in the
chart at `p`, so `(dφ_p)⁻¹` is the identity there, and the coordinate vector is the basis vector
`EuclideanSpace.single i 1`. Its action on a function is `coordinateVector_apply`. -/
@[book "def:tgt-coordinate-vectors"]
noncomputable def coordinateVector {n : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    (p : M) (i : Fin n) : TangentSpace I p :=
  EuclideanSpace.single i 1

/-- **Coordinate tangent vectors.** They act on a function $f$ defined near $p$ by the partial
derivatives of its local representative: $\partial/\partial x^i|_p f$ is the partial derivative
of $f \circ \varphi^{-1}$ at $\varphi(p)$.

In Lean: for `f` differentiable at `p`, the derivative `mfderiv` of `f` at `p` on the coordinate
vector is the derivative of `f ∘ φ⁻¹` at `φ p` in the direction of the `i`-th basis vector, within
the range of the model. -/
theorem coordinateVector_apply {n : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {p : M} {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (i : Fin n) :
    mfderiv I 𝓘(ℝ, ℝ) f p (coordinateVector p i) =
      fderivWithin ℝ (f ∘ (extChartAt I p).symm) (range I) (extChartAt I p p)
        (EuclideanSpace.single i 1) := by
  rw [hf.mfderiv_abuse]
  rfl

/-- **Velocity of a curve.** Let $\gamma \colon J \to M$ be a smooth curve and $t_0 \in J$. The
velocity of $\gamma$ at $t_0$ is $\gamma'(t_0) = d\gamma_{t_0}(d/dt|_{t_0})$ in
$T_{\gamma(t_0)}M$.

In Lean: the curve is a map `γ : ℝ → M` read on a set `J`, and its velocity is the derivative
`mfderivWithin` of `γ` within `J` at `t₀`, applied to the vector `1`, the vector `d/dt`. -/
@[book "def:tgt-velocity"]
noncomputable def velocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (J : Set ℝ) (t₀ : ℝ) :
    TangentSpace I (γ t₀) :=
  mfderivWithin 𝓘(ℝ, ℝ) I γ J t₀ (1 : ℝ)

/-! ### The tangent bundle -/

/-- **Tangent bundle.** The tangent bundle of a smooth manifold $M$ is the disjoint union of its
tangent spaces, $TM = \{ (p, v) : p \in M, v \in T_pM \}$, with the projection
$\pi(p, v) = p$. The fibre $\pi^{-1}(p)$ is the tangent space $T_pM$.

In Lean: Mathlib's `TangentBundle I M`, the type of the pairs of a point and a vector of
`TangentSpace I p`, with the projection `Bundle.TotalSpace.proj`. -/
@[book "def:tgt-tangent-bundle"]
abbrev tangentBundle (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  TangentBundle I M

/-- **The tangent bundle is a manifold.** Let $M$ be a smooth $n$-manifold. Then $TM$ has
exactly one topology and smooth structure in which the natural charts are smooth charts. With them
$TM$ is a smooth manifold of dimension $2n$, and $\pi \colon TM \to M$ is smooth.

In Lean: Mathlib gives `TangentBundle I M` a topology and charts from the natural charts, and the
instance `IsManifold I.tangent ∞`. The model space is `E × E`, of dimension `2n`, and the
projection is smooth by `Bundle.contMDiff_proj`.

Partial: The uniqueness of the topology and of the smooth structure is left out. -/
@[book "thm:tgt-tangent-bundle"]
theorem tangentBundle_isManifold [FiniteDimensional ℝ E] [IsManifold I ∞ M] :
    IsManifold I.tangent ∞ (TangentBundle I M) ∧ finrank ℝ (E × E) = 2 * finrank ℝ E ∧
      ContMDiff I.tangent I ∞ (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
  ⟨inferInstance, by rw [finrank_prod, two_mul], Bundle.contMDiff_proj _⟩

/-- **The global differential.** Let $F \colon M \to N$ be smooth. The map
$dF \colon TM \to TN$, $dF(p, v) = (F(p), dF_p(v))$, is smooth, and
$d(G \circ F) = dG \circ dF$ for smooth $G \colon N \to P$.

In Lean: Mathlib's `tangentMap I I' F`, with `ContMDiff.contMDiff_tangentMap` and
`tangentMap_comp`. -/
@[book "prop:tgt-global-differential"]
theorem tangentMap_smooth_comp [IsManifold I ∞ M] [IsManifold I' ∞ M'] {F : M → M'}
    {G : M' → M''} (hF : ContMDiff I I' ∞ F) (hG : ContMDiff I' I'' ∞ G) :
    ContMDiff I.tangent I'.tangent ∞ (tangentMap I I' F) ∧
      tangentMap I I'' (G ∘ F) = tangentMap I' I'' G ∘ tangentMap I I' F :=
  ⟨hF.contMDiff_tangentMap le_rfl,
    tangentMap_comp (hG.mdifferentiable (by simp)) (hF.mdifferentiable (by simp))⟩

/-! ### The cotangent bundle -/

/-- **Cotangent space.** The cotangent space of $M$ at $p$ is the dual space $T_p^*M$ of
$T_pM$, the space of the linear maps $T_pM \to \mathbb{R}$. Its elements are the covectors at
$p$.

In Lean: the dual `Module.Dual ℝ (TangentSpace I p)` of Mathlib's tangent space. -/
@[book "def:tgt-cotangent-space"]
abbrev CotangentSpace (I : ModelWithCorners ℝ E H) (p : M) : Type _ :=
  Module.Dual ℝ (TangentSpace I p)

/-- **Cotangent bundle.** The cotangent bundle of $M$ is the disjoint union
$T^*M = \bigsqcup_{p \in M} T_p^*M$ of the cotangent spaces, with the projection
$\pi(p, \omega) = p$.

In Lean: the total space `Bundle.TotalSpace` of the family `CotangentSpace I`, with the projection
`Bundle.TotalSpace.proj`.

Partial: The natural charts of `T^*M` are left out. -/
@[book "def:tgt-cotangent-bundle"]
abbrev CotangentBundle (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  Bundle.TotalSpace (Module.Dual ℝ E) (CotangentSpace I : M → Type _)

end Math3.G4
