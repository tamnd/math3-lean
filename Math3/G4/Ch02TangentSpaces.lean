/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.G4.Ch01SmoothManifolds

/-!
# G4 Manifolds, Chapter 2: Tangent spaces

This file states the chapter on smooth maps and tangent spaces. It covers:

* smooth maps, smooth functions, composites and diffeomorphisms;
* the map `t³` from the line with the chart `t³` to the line, as a diffeomorphism;
* derivations at a point and the tangent space, and the derivations of constants;
* derivations are local;
* a bump function at a point;
* Hadamard's lemma, the basis of the tangent space of Euclidean space, the tangent space of an
  open set and the dimension of the tangent space;
* the differential of a smooth map and the chain rule;
* the differential of a map between Euclidean spaces as the Jacobian matrix;
* the coordinate tangent vectors, the change of coordinates and the velocity of a curve;
* each tangent vector as the velocity of a curve;
* the tangent bundle as a manifold and the global differential;
* the cotangent space, the dual basis of a chart and the cotangent bundle;
* the invariance of the dimension, and the interior and the boundary of a manifold with
  boundary.

The tangent space of the book is the space of derivations, Mathlib's `PointDerivation`. Mathlib
builds the tangent bundle and the derivative `mfderiv` on another model of the tangent space,
`TangentSpace I p`, which is the vector space `E` of the model, read in the chart at `p`. The
coordinate vectors, the velocity, the tangent bundle and the cotangent space use this model.

Not stated here: the tangent space of a level set, the inverse function theorem and the double
cover. The handbook gives the reasons.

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

/-- The map $F(t) = t^3$ from `RealCube` to `ℝ`, as a diffeomorphism. It is the single chart of
`RealCube`. -/
noncomputable def cubeDiffeo : Diffeo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) RealCube ℝ where
  toFun := RealCube.chart
  invFun := RealCube.chart.symm
  left_inv t := RealCube.chart.left_inv (mem_univ t)
  right_inv t := RealCube.chart.right_inv (mem_univ t)
  contMDiff_toFun := contMDiffOn_univ.1 (contMDiffOn_chart (M := RealCube) (x := (0 : ℝ)))
  contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_chart_symm (M := RealCube) (x := (0 : ℝ)))

/-- **The two lines are diffeomorphic.** The map $F \colon \mathbb{R}_\psi \to \mathbb{R}$,
$F(t) = t^3$, is a diffeomorphism. So two different smooth structures on one set can give
diffeomorphic manifolds.

In Lean: `RealCube` is the line with the single chart $\psi(t) = t^3$ of `cube_chart`. The map
`cubeDiffeo` is this chart. A chart is smooth on its domain with a smooth inverse on its image,
and here both sets are `univ`. -/
@[book "prop:tgt-cube-root"]
theorem cube_diffeo : ∃ F : Diffeo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) RealCube ℝ, ∀ t : ℝ, F t = t ^ 3 :=
  ⟨cubeDiffeo, fun _ => rfl⟩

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

/-- **Derivations are local.** Let $v \in T_pM$, and let $f, g \in C^\infty(M)$ agree on a
neighbourhood of $p$. Then $v(f) = v(g)$.

In Lean: `v` is a derivation at `p`, and `f` and `g` agree eventually near `p`. The proof takes a
bump function `β` of `exists_bump` that is `1` near `p` and vanishes outside a compact subset of
the interior of the set where `f = g`. Then `β (f - g) = 0`, and the rule of Leibniz gives
`v (f - g) = 0`. The manifold is Hausdorff and its model space has finite dimension. -/
@[book "prop:tgt-local"]
theorem derivationAt_local [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] {p : M}
    (v : DerivationAt I p) {f g : C^∞⟮I, M; ℝ⟯} (hfg : (f : M → ℝ) =ᶠ[𝓝 p] g) : v f = v g := by
  obtain ⟨β, hβ, -, hβ1, K, -, hKW, hK⟩ :=
    exists_bump (I := I) isOpen_interior (mem_interior_iff_mem_nhds.2 hfg)
  let b : C^∞⟮I, M; ℝ⟯ := ⟨β, hβ⟩
  have hb : b * (f - g) = 0 := by
    ext x
    change β x * (f x - g x) = 0
    by_cases hx : x ∈ K
    · rw [show f x = g x from interior_subset (hKW hx), sub_self, mul_zero]
    · rw [hK x hx, zero_mul]
  have h := DerivationAt.leibniz p v b (f - g)
  have h1 : b p = 1 := hβ1.self_of_nhds
  have h2 : (f - g) p = 0 := by
    change f p - g p = 0
    rw [hfg.self_of_nhds, sub_self]
  have h0 : v (b * (f - g)) = 0 := by
    rw [hb]
    exact map_zero v
  have h3 : v (f - g) = v f - v g := map_sub v f g
  rw [h0, h1, h2, one_mul, zero_mul, add_zero, h3] at h
  exact sub_eq_zero.1 h.symm

/-! ### Hadamard's lemma and the tangent space of Euclidean space -/

/-- **Hadamard's lemma.** The form without coordinates: on a convex open set `U` about `a`, a
smooth `f` is `f x = f a + g x (x - a)` with a smooth map `g` to the dual space and
`g a = Df(a)`.

In Lean: `g x` is the integral of `Df (a + t (x - a))` over `t ∈ [0, 1]`. It is smooth by the
differentiation under the integral sign, `ContDiffOn.parametric_intervalIntegral`, and the
formula is the fundamental theorem of calculus. -/
theorem exists_hadamard {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {a : E} (ha : a ∈ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ g U ∧ (∀ x ∈ U, f x = f a + g x (x - a)) ∧
      g a = fderiv ℝ f a := by
  have hseg : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ U := fun x hx t ht =>
    hc.add_smul_sub_mem ha hx ht
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hline : ContDiff ℝ ∞ fun q : E × ℝ => a + q.2 • (q.1 - a) := by fun_prop
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)), ?_, ?_, ?_⟩
  · apply ContDiffOn.parametric_intervalIntegral hU
    refine hdf.comp hline.contDiffOn ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact hseg x hx t ht
  · intro x hx
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ f (a + t • (x - a))) (uIcc 0 1) := by
      refine hdf.continuousOn.comp (by fun_prop) ?_
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hseg x hx t ht
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (a + t • (x - a)))
        (fderiv ℝ f (a + t • (x - a)) (x - a)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasFDerivAt f (fderiv ℝ f (a + t • (x - a))) (a + t • (x - a)) :=
        ((hf.contDiffAt (hU.mem_nhds (hseg x hx t ht))).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => a + t • (x - a)) (x - a) t :=
        HasDerivAt.congr_deriv
          (HasDerivAt.add (hasDerivAt_const t a) (HasDerivAt.smul_const (hasDerivAt_id t) (x - a)))
          (by simp)
      exact HasFDerivAt.comp_hasDerivAt t h1 h2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont.clm_apply continuousOn_const).intervalIntegrable)
    rw [ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable, hint]
    simp
  · simp

/-- **Hadamard's lemma.** Let $U \subseteq \mathbb{R}^n$ be an open ball about $\mathbf{a}$, or
$\mathbb{R}^n$, and let $f \in C^\infty(U)$. There are $g_1, \dots, g_n \in C^\infty(U)$ such that
$f(\mathbf{x}) = f(\mathbf{a}) + \sum_{i=1}^n (x^i - a^i) \, g_i(\mathbf{x})$ for
$\mathbf{x} \in U$, and $g_i(\mathbf{a}) = \partial f / \partial x^i(\mathbf{a})$.

In Lean: `U` is a convex open set about `a`, which covers a ball and the whole space. The
function `f` is defined on `ℝⁿ` and smooth on `U`, and `g i x` is the value of the map `g` of
`exists_hadamard` on the basis vector `eᵢ`. The partial derivative is `Df(a) eᵢ`. -/
@[book "prop:tgt-hadamard"]
theorem hadamard {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hc : Convex ℝ U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ, (∀ i, ContDiffOn ℝ ∞ (g i) U) ∧
      (∀ x ∈ U, f x = f a + ∑ i, (x i - a i) * g i x) ∧
      ∀ i, g i a = fderiv ℝ f a (EuclideanSpace.single i 1) := by
  obtain ⟨G, hG, hfG, hGa⟩ := exists_hadamard hU hc ha hf
  refine ⟨fun i x => G x (EuclideanSpace.single i 1), fun i => hG.clm_apply contDiffOn_const,
    fun x hx => ?_, fun i => congrArg (fun L => L (EuclideanSpace.single i 1)) hGa⟩
  rw [hfG x hx]
  congr 1
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (x - a)]
  simp [map_sum, EuclideanSpace.basisFun_apply]

/-- A smooth function on `E` is differentiable. -/
theorem smoothFun_differentiableAt (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (a : E) : DifferentiableAt ℝ f a :=
  (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) a

/-- The directional derivative `D_w` at `a` along a vector `w`, as a derivation at `a`. It sends
`f` to `Df(a) w`. -/
noncomputable def dirDerivation (a w : E) : DerivationAt 𝓘(ℝ, E) a :=
  Derivation.mk'
    { toFun := fun f => fderiv ℝ f a w
      map_add' := fun f g => by
        have hf : DifferentiableAt ℝ (fun x => f x) a := smoothFun_differentiableAt f a
        have hg : DifferentiableAt ℝ (fun x => g x) a := smoothFun_differentiableAt g a
        change fderiv ℝ (fun x => f x + g x) a w =
          fderiv ℝ (fun x => f x) a w + fderiv ℝ (fun x => g x) a w
        rw [fderiv_fun_add hf hg]
        rfl
      map_smul' := fun c f => by
        have hf : DifferentiableAt ℝ (fun x => f x) a := smoothFun_differentiableAt f a
        change fderiv ℝ (fun x => c * f x) a w = c * fderiv ℝ (fun x => f x) a w
        rw [fderiv_const_mul hf c]
        rfl }
    fun f g => by
      have hf : DifferentiableAt ℝ (fun x => f x) a := smoothFun_differentiableAt f a
      have hg : DifferentiableAt ℝ (fun x => g x) a := smoothFun_differentiableAt g a
      change fderiv ℝ (fun x => f x * g x) a w =
        f a * fderiv ℝ (fun x => g x) a w + g a * fderiv ℝ (fun x => f x) a w
      rw [fderiv_fun_mul hf hg]
      simp only [add_apply, smul_apply, smul_eq_mul]

/-- The value of `D_w` on a function. -/
theorem dirDerivation_apply (a w : E) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    dirDerivation a w f = fderiv ℝ f a w :=
  rfl

/-- The coordinate function `x ↦ x i` of `ℝⁿ`, as a smooth function. -/
noncomputable def coordFun {n : ℕ} (i : Fin n) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
    EuclideanSpace ℝ (Fin n); ℝ⟯ :=
  ⟨fun x => x i, contMDiff_iff_contDiff.2 (contDiff_piLp_apply 2)⟩

/-- Each derivation `v` at `a` acts on `f` as `∑ i, v (xⁱ) ∂f/∂xⁱ(a)`. The proof applies `v` to
Hadamard's lemma for `f` on `ℝⁿ`. -/
theorem derivationAt_eq_sum {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (v : DerivationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯) :
    v f = ∑ i, v (coordFun i) * fderiv ℝ f a (EuclideanSpace.single i 1) := by
  obtain ⟨g, hg, hfg, hga⟩ := hadamard isOpen_univ convex_univ (mem_univ a)
    (contMDiff_iff_contDiff.1 f.contMDiff).contDiffOn
  let G : Fin n → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯ := fun i =>
    ⟨g i, contMDiff_iff_contDiff.2 (contDiffOn_univ.1 (hg i))⟩
  let c : ℝ → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯ :=
    algebraMap ℝ _
  have hf : f = c (f a) + ∑ i, (coordFun i - c (a i)) * G i := by
    ext x
    have key : ∀ F : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯,
        F x = ContMDiffMap.coeFnAlgHom F x := fun _ => rfl
    rw [key (c (f a) + _)]
    simp only [map_add, map_sum, map_mul, map_sub, c, AlgHom.commutes, Pi.add_apply,
      Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact hfg x (mem_univ x)
  have hterm : ∀ i, v ((coordFun i - c (a i)) * G i) =
      v (coordFun i) * fderiv ℝ f a (EuclideanSpace.single i 1) := by
    intro i
    rw [DerivationAt.leibniz]
    have h1 : (coordFun i - c (a i)) a = 0 := sub_self (a i)
    have h2 : v (coordFun i - c (a i)) = v (coordFun i) - v (c (a i)) :=
      map_sub v (coordFun i) (c (a i))
    have h3 : v (c (a i)) = 0 := (derivationAt_const_mul a v).1 (a i)
    have h4 : G i a = fderiv ℝ f a (EuclideanSpace.single i 1) := hga i
    rw [h1, h2, h3, h4, zero_mul, zero_add, sub_zero, mul_comm]
  have e1 : v (c (f a) + ∑ i, (coordFun i - c (a i)) * G i) =
      v (c (f a)) + v (∑ i, (coordFun i - c (a i)) * G i) := map_add v _ _
  have e2 : v (∑ i, (coordFun i - c (a i)) * G i) = ∑ i, v ((coordFun i - c (a i)) * G i) :=
    map_sum v _ _
  have e3 : v (c (f a)) = 0 := (derivationAt_const_mul a v).1 (f a)
  conv_lhs => rw [hf]
  rw [e1, e2, e3, zero_add]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- The value of `D_w` on the coordinate `xʲ` is `wʲ`. -/
theorem dirDerivation_coordFun {n : ℕ} (a w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    dirDerivation a w (coordFun j) = w j := by
  rw [dirDerivation_apply]
  change fderiv ℝ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) → ℝ) a w = w j
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- The map `w ↦ D_w` at `a`, as a linear map. -/
noncomputable def dirDerivationₗ (a : E) : E →ₗ[ℝ] DerivationAt 𝓘(ℝ, E) a where
  toFun := dirDerivation a
  map_add' w w' := by
    ext f
    change fderiv ℝ f a (w + w') = fderiv ℝ f a w + fderiv ℝ f a w'
    exact map_add _ w w'
  map_smul' c w := by
    ext f
    change fderiv ℝ f a (c • w) = c * fderiv ℝ f a w
    exact map_smul _ c w

/-- **The tangent space of Euclidean space.** Let $\mathbf{a} \in \mathbb{R}^n$. The derivations
$\partial/\partial x^1|_{\mathbf{a}}, \dots, \partial/\partial x^n|_{\mathbf{a}}$ form a basis of
$T_{\mathbf{a}}\mathbb{R}^n$. Each $v \in T_{\mathbf{a}}\mathbb{R}^n$ is the directional derivative
$D_{\mathbf{v}}|_{\mathbf{a}}$ along the vector $\mathbf{v} = (v(x^1), \dots, v(x^n))$:
$v = \sum_{i=1}^n v(x^i) \, \partial/\partial x^i|_{\mathbf{a}}$. So
$\mathbf{v} \mapsto D_{\mathbf{v}}|_{\mathbf{a}}$ is an isomorphism
$\mathbb{R}^n \to T_{\mathbf{a}}\mathbb{R}^n$, and $\dim T_{\mathbf{a}}\mathbb{R}^n = n$. The same
holds for $T_{\mathbf{a}}U$, for each open set $U \ni \mathbf{a}$.

In Lean: the first part is the formula on each `f`, where `∂f/∂xⁱ(a)` is `Df(a) eᵢ`. The second
part is a linear isomorphism `e` from `ℝⁿ` with `e w f = Df(a) w`, so `e w` is `D_w` and the images
`e eᵢ` of the basis vectors are the coordinate derivations. The last part is the dimension.

Partial: the Lean statement is for the whole space `ℝⁿ`. For an open set `U`, the theorem
`tangentSpace_open` gives the isomorphism of `T_aU` with `T_aℝⁿ`, and `finrank_derivationAt`
gives the dimension, but the formula is not stated for `U` itself. -/
@[book "thm:tgt-basis"]
theorem tangentSpace_euclidean {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (∀ (v : DerivationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a)
        (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯),
        v f = ∑ i, v (coordFun i) * fderiv ℝ f a (EuclideanSpace.single i 1)) ∧
      ∃ e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] DerivationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a,
        (∀ w f, e w f = fderiv ℝ f a w) ∧
          finrank ℝ (DerivationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a) = n := by
  have hinj : Function.Injective (dirDerivationₗ a) := by
    intro w w' h
    ext j
    have := congrArg (fun v : DerivationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a => v (coordFun j)) h
    simpa [dirDerivationₗ, dirDerivation_coordFun] using this
  have hsurj : Function.Surjective (dirDerivationₗ a) := by
    intro v
    refine ⟨WithLp.toLp 2 fun i => v (coordFun i), ?_⟩
    ext f
    change fderiv ℝ f a _ = v f
    rw [derivationAt_eq_sum a v f]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 _)]
    simp [map_sum, EuclideanSpace.basisFun_apply]
    rfl
  let e := LinearEquiv.ofBijective (dirDerivationₗ a) ⟨hinj, hsurj⟩
  refine ⟨derivationAt_eq_sum a, e, fun w f => rfl, ?_⟩
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

/-! ### The tangent space of an open subset -/

section OpenSubset

open TopologicalSpace

/-- The restriction `f|_U` of a smooth function to an open set. -/
def restrictFun (U : Opens M) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, U; ℝ⟯ :=
  ⟨fun y => f y, f.contMDiff.comp contMDiff_subtype_val⟩

/-- The map `T_pU → T_pM` that sends `v` to the derivation `f ↦ v (f|_U)`. -/
noncomputable def derivationOfOpen (U : Opens M) (p : U) :
    DerivationAt I p →ₗ[ℝ] DerivationAt I (p : M) where
  toFun v := Derivation.mk'
    { toFun := fun f => v (restrictFun U f)
      map_add' := fun f g => map_add v (restrictFun U f) (restrictFun U g)
      map_smul' := fun c f => v.map_smul c (restrictFun U f) }
    fun f g => DerivationAt.leibniz p v (restrictFun U f) (restrictFun U g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the map `T_pU → T_pM`. -/
theorem derivationOfOpen_apply (U : Opens M) (p : U) (v : DerivationAt I p)
    (f : C^∞⟮I, M; ℝ⟯) : derivationOfOpen U p v f = v (restrictFun U f) :=
  rfl

variable [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- A bump function on `M` that is `1` near a point `p` of `U` and whose restriction to `U` has a
compact support. It comes from `exists_bump`. -/
theorem exists_bump_open (U : Opens M) (p : U) :
    ∃ β : C^∞⟮I, M; ℝ⟯, (∀ᶠ x in 𝓝 (p : M), β x = 1) ∧ HasCompactSupport fun y : U => β y := by
  obtain ⟨β, hβ, -, h1, K, hK, hKU, hK0⟩ := exists_bump (I := I) U.isOpen p.2
  refine ⟨⟨β, hβ⟩, h1, HasCompactSupport.intro (K := Subtype.val ⁻¹' K) ?_ fun y hy => hK0 y hy⟩
  rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩]
  exact hK

/-- A bump function that is `1` near `p` and has a compact support in `U`. -/
noncomputable def openBump (U : Opens M) (p : U) : C^∞⟮I, M; ℝ⟯ :=
  (exists_bump_open (I := I) U p).choose

/-- The extension `β f` by `0` of a smooth function on `U`. -/
noncomputable def extendFun (U : Opens M) (p : U) (f : C^∞⟮I, U; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Subtype.val.extend (fun y : U => openBump U p y * f y) 0,
    ContMDiff.extend_zero (HasCompactSupport.mul_right (exists_bump_open U p).choose_spec.2)
      (((openBump U p).contMDiff.comp contMDiff_subtype_val).mul f.contMDiff)⟩

/-- Near `p`, the extension `β f` agrees with `f`. -/
theorem extendFun_eventually (U : Opens M) (p : U) (f : C^∞⟮I, U; ℝ⟯) :
    ∀ᶠ x in 𝓝 (p : M), ∃ h : x ∈ U, extendFun U p f x = f ⟨x, h⟩ := by
  filter_upwards [U.isOpen.mem_nhds p.2, (exists_bump_open (I := I) U p).choose_spec.1]
    with x hx h1
  refine ⟨hx, ?_⟩
  change Subtype.val.extend (fun y : U => openBump U p y * f y) 0 ((⟨x, hx⟩ : U) : M) = _
  rw [Subtype.val_injective.extend_apply]
  change openBump U p x * f ⟨x, hx⟩ = f ⟨x, hx⟩
  rw [show openBump U p x = 1 from h1, one_mul]

/-- The extension `β f` has the value `f p` at `p`. -/
theorem extendFun_self (U : Opens M) (p : U) (f : C^∞⟮I, U; ℝ⟯) : extendFun U p f p = f p := by
  obtain ⟨_, h⟩ := (extendFun_eventually U p f).self_of_nhds
  exact h

/-- The inverse map `T_pM → T_pU`, which sends `w` to `f ↦ w (β f)`. -/
noncomputable def derivationToOpen (U : Opens M) (p : U) (w : DerivationAt I (p : M)) :
    DerivationAt I p :=
  Derivation.mk'
    { toFun := fun f => w (extendFun U p f)
      map_add' := fun f g => by
        change w (extendFun U p (f + g)) = w (extendFun U p f) + w (extendFun U p g)
        have e : w (extendFun U p f + extendFun U p g) =
            w (extendFun U p f) + w (extendFun U p g) := map_add w _ _
        rw [← e]
        apply derivationAt_local
        filter_upwards [extendFun_eventually U p (f + g), extendFun_eventually U p f,
          extendFun_eventually U p g] with x ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
        change _ = extendFun U p f x + extendFun U p g x
        rw [h1, h2, h3]
        rfl
      map_smul' := fun c f => by
        change w (extendFun U p (c • f)) = c • w (extendFun U p f)
        have e : w (c • extendFun U p f) = c • w (extendFun U p f) := w.map_smul c _
        rw [← e]
        apply derivationAt_local
        filter_upwards [extendFun_eventually U p (c • f), extendFun_eventually U p f]
          with x ⟨_, h1⟩ ⟨_, h2⟩
        change _ = c * extendFun U p f x
        rw [h1, h2]
        rfl }
    fun f g => by
      change w (extendFun U p (f * g)) = f p * w (extendFun U p g) + g p * w (extendFun U p f)
      have e : w (extendFun U p f * extendFun U p g) = extendFun U p f p * w (extendFun U p g) +
          extendFun U p g p * w (extendFun U p f) := DerivationAt.leibniz _ w _ _
      have s1 : extendFun U p f (p : M) = f p := extendFun_self U p f
      have s2 : extendFun U p g (p : M) = g p := extendFun_self U p g
      rw [s1, s2] at e
      rw [← e]
      apply derivationAt_local
      filter_upwards [extendFun_eventually U p (f * g), extendFun_eventually U p f,
        extendFun_eventually U p g] with x ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
      change _ = extendFun U p f x * extendFun U p g x
      rw [h1, h2, h3]
      rfl

/-- The value of the map `T_pM → T_pU`. -/
theorem derivationToOpen_apply (U : Opens M) (p : U) (w : DerivationAt I (p : M))
    (f : C^∞⟮I, U; ℝ⟯) : derivationToOpen U p w f = w (extendFun U p f) :=
  rfl

/-- **The tangent space of an open subset.** Let $U$ be an open subset of $M$ and $p \in U$. The
map $T_pU \to T_pM$ that sends $v$ to the derivation $f \mapsto v(f|_U)$ is an isomorphism of
vector spaces.

In Lean: `U` is an open set of `M`, a manifold with the induced charts, and `p` is a point of
`U`. The inverse sends `w` to `f ↦ w (β f)`, where `β f` is the product of `f` with a bump
function `β` at `p`, extended by `0` outside `U`. The two maps are inverse because derivations
are local, `derivationAt_local`, on `M` and on `U`. The manifold is Hausdorff and its model space
has finite dimension. -/
@[book "prop:tgt-open-subset"]
theorem tangentSpace_open (U : Opens M) (p : U) :
    ∃ e : DerivationAt I p ≃ₗ[ℝ] DerivationAt I (p : M),
      ∀ v f, e v f = v (restrictFun U f) := by
  refine ⟨{ derivationOfOpen U p with
    invFun := derivationToOpen U p
    left_inv := fun v => ?_
    right_inv := fun w => ?_ }, fun v f => rfl⟩
  · ext f
    change v (restrictFun U (extendFun U p f)) = v f
    apply derivationAt_local
    have h := (continuous_subtype_val.tendsto p).eventually (extendFun_eventually U p f)
    filter_upwards [h] with y ⟨_, hy⟩
    exact hy
  · ext f
    change w (extendFun U p (restrictFun U f)) = w f
    apply derivationAt_local
    filter_upwards [extendFun_eventually U p (restrictFun U f)] with x ⟨_, hx⟩
    exact hx

end OpenSubset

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

/-! ### The Jacobian matrix -/

/-- **The differential is the Jacobian.** Let $U \subseteq \mathbb{R}^n$ and
$V \subseteq \mathbb{R}^m$ be open, and let $F \colon U \to V$ be smooth. Then
$dF_{\mathbf{a}}(\partial/\partial x^j|_{\mathbf{a}}) = \sum_{i=1}^m
\partial F^i/\partial x^j(\mathbf{a}) \, \partial/\partial y^i|_{F(\mathbf{a})}$. So in the bases
of coordinate derivations, $dF_{\mathbf{a}}$ has the Jacobian matrix
$(\partial F^i/\partial x^j(\mathbf{a}))$, and $dF_{\mathbf{a}}(D_{\mathbf{v}}) = D_{\mathbf{w}}$
with $\mathbf{w} = DF(\mathbf{a})\mathbf{v}$.

In Lean: this is the last form, `dF_a (D_v) = D_w` with `w = DF(a) v`, for a smooth map between
two normed spaces. The proof is the chain rule `fderiv_comp`.

Partial: the Lean statement takes `U` and `V` to be the whole spaces. -/
@[book "prop:tgt-jacobian"]
theorem fdifferential_dirDerivation
    (F : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a w : E) :
    𝒅 F a (dirDerivation a w) = dirDerivation (F a) (fderiv ℝ F a w) := by
  ext g
  change fderiv ℝ (fun x => g (F x)) a w = fderiv ℝ (fun y => g y) (F a) (fderiv ℝ F a w)
  have hF : DifferentiableAt ℝ (fun x => F x) a :=
    ((contMDiff_iff_contDiff.1 F.contMDiff).differentiable (by simp)) a
  have hg : DifferentiableAt ℝ (fun y => g y) (F a) :=
    ((contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp)) (F a)
  change fderiv ℝ ((fun y => g y) ∘ fun x => F x) a w = _
  rw [fderiv_comp a hg hF]
  rfl

/-- **The differential is the Jacobian.** The form in the coordinate derivations:
$dF_{\mathbf{a}}(\partial/\partial x^j|_{\mathbf{a}}) = \sum_{i=1}^m
\partial F^i/\partial x^j(\mathbf{a}) \, \partial/\partial y^i|_{F(\mathbf{a})}$.

In Lean: the coordinate derivation `∂/∂xʲ` at `a` is `D_{eⱼ}`, and the entry
`∂Fⁱ/∂xʲ(a)` of the Jacobian matrix is the component `i` of `DF(a) eⱼ`.

Partial: the Lean statement takes `U` and `V` to be the whole spaces `ℝⁿ` and `ℝᵐ`. -/
@[book "prop:tgt-jacobian"]
theorem fdifferential_coordinates {n m : ℕ}
    (F : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n);
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯)
    (a : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    𝒅 F a (dirDerivation a (EuclideanSpace.single j 1)) =
      ∑ i, fderiv ℝ F a (EuclideanSpace.single j 1) i •
        dirDerivation (F a) (EuclideanSpace.single i 1) := by
  rw [fdifferential_dirDerivation]
  have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (fderiv ℝ F a (EuclideanSpace.single j 1))
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  conv_lhs => rw [← h]
  change dirDerivationₗ (F a) _ = _
  simp only [map_sum, map_smul]
  rfl

/-! ### The dimension of the tangent space -/

section Dimension

open TopologicalSpace

/-- **The dimension of the tangent space.** Let $M$ be a smooth $n$-manifold and $p \in M$. Then
$\dim T_pM = n$.

In Lean: `M` is a Hausdorff smooth manifold modelled on `ℝⁿ`. The chart at `p` is a
diffeomorphism from its source `U` onto its target `V`, so its differential is an isomorphism
`T_pU ≅ T_φ(p)V`. With `tangentSpace_open` for `U` and for `V`, and `tangentSpace_euclidean`,
this gives `T_pM ≅ ℝⁿ`. So the tangent space has finite dimension `n`. -/
@[book "cor:tgt-dimension"]
theorem finrank_derivationAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M] (p : M) :
    FiniteDimensional ℝ (DerivationAt (𝓡 n) p) ∧ finrank ℝ (DerivationAt (𝓡 n) p) = n := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  let U : Opens M := ⟨φ.source, φ.open_source⟩
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨φ.target, φ.open_target⟩
  let p' : U := ⟨p, mem_chart_source _ p⟩
  have hF : ContMDiff (𝓡 n) (𝓡 n) ∞ fun y : U => (⟨φ y, φ.map_source y.2⟩ : V) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro y
    exact contMDiffAt_subtype_iff.2
      ((contMDiffOn_chart (x := p)).contMDiffAt (φ.open_source.mem_nhds y.2))
  have hG : ContMDiff (𝓡 n) (𝓡 n) ∞ fun z : V => (⟨φ.symm z, φ.map_target z.2⟩ : U) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    exact contMDiffAt_subtype_iff.2
      ((contMDiffOn_chart_symm (x := p)).contMDiffAt (φ.open_target.mem_nhds z.2))
  let F : C^∞⟮𝓡 n, U; 𝓡 n, V⟯ := ⟨_, hF⟩
  let G : C^∞⟮𝓡 n, V; 𝓡 n, U⟯ := ⟨_, hG⟩
  have hGF : ∀ y, G (F y) = y := fun y => Subtype.ext (φ.left_inv y.2)
  have hFG : ∀ z, F (G z) = z := fun z => Subtype.ext (φ.right_inv z.2)
  let A : DerivationAt (𝓡 n) p' →ₗ[ℝ] DerivationAt (𝓡 n) (F p') := 𝒅 F p'
  let B : DerivationAt (𝓡 n) (F p') →ₗ[ℝ] DerivationAt (𝓡 n) p' := 𝒅ₕ (hGF p')
  have hAB : A.comp B = LinearMap.id := by
    refine LinearMap.ext fun w => Derivation.ext fun g => ?_
    change w ((g.comp F).comp G) = w g
    exact congrArg w (ContMDiffMap.ext fun z => congrArg g (hFG z))
  have hBA : B.comp A = LinearMap.id := by
    refine LinearMap.ext fun v => Derivation.ext fun g => ?_
    change v ((g.comp G).comp F) = v g
    exact congrArg v (ContMDiffMap.ext fun y => congrArg g (hGF y))
  let eUV : DerivationAt (𝓡 n) p' ≃ₗ[ℝ] DerivationAt (𝓡 n) (F p') :=
    LinearEquiv.ofLinearMap A B hAB hBA
  obtain ⟨eU, -⟩ := tangentSpace_open (I := 𝓡 n) U p'
  obtain ⟨eV, -⟩ := tangentSpace_open (I := 𝓡 n) V (F p')
  obtain ⟨-, eE, -, hE⟩ := tangentSpace_euclidean (φ p)
  let e : DerivationAt (𝓡 n) p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eU.symm.trans (eUV.trans (eV.trans eE.symm))
  have : FiniteDimensional ℝ (DerivationAt (𝓡 n) p) := e.symm.finiteDimensional
  exact ⟨this, by rw [e.finrank_eq, finrank_euclideanSpace_fin]⟩

end Dimension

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

/-- **Each tangent vector is a velocity.** Let $v \in T_pM$. There is a smooth curve
$\gamma \colon (-\delta, \delta) \to M$ with $\gamma(0) = p$ and $\gamma'(0) = v$. If
$F \colon M \to N$ is smooth, then $(F \circ \gamma)'(0) = dF_p(v)$.

In Lean: the curve is `γ = φ⁻¹ ∘ ℓ` for the chart `φ` at `p` and the line `ℓ t = φ p + t • v`,
with `δ` small enough that the line stays in the target of the chart. Its velocity at `0` is
`velocity I γ (Ioo (-δ) δ) 0`. The chain rule holds for each map `F` that is differentiable at
`p`, which a smooth map is. The manifolds of the book have no boundary, so the model `I` is
boundaryless. -/
@[book "prop:tgt-velocity-derivation"]
theorem exists_curve_velocity [I.Boundaryless] [IsManifold I ∞ M] (p : M)
    (v : TangentSpace I p) :
    ∃ δ > 0, ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-δ) δ) ∧ γ 0 = p ∧
      velocity I γ (Ioo (-δ) δ) 0 = v ∧
      ∀ F : M → M', MDifferentiableAt I I' F p →
        mfderivWithin 𝓘(ℝ, ℝ) I' (F ∘ γ) (Ioo (-δ) δ) 0 (1 : ℝ) = mfderiv I I' F p v := by
  let w : E := v
  have hT : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  have hw : 0 < ‖w‖ + 1 := by positivity
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * (‖w‖ + 1) = ε :=
    ⟨ε / (‖w‖ + 1), div_pos hε hw, div_mul_cancel₀ _ hw.ne'⟩
  let ℓ : ℝ → E := fun t => extChartAt I p p + t • w
  have hℓ : MapsTo ℓ (Ioo (-δ) δ) (extChartAt I p).target := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [ℓ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have ht' : |t| < δ := abs_lt.2 ht
    calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_right ht' hw
      _ = ε := hδε
  have hℓs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ℓ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hℓ0 : ℓ 0 = extChartAt I p p := by simp [ℓ]
  have hJ : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  let γ : ℝ → M := (extChartAt I p).symm ∘ ℓ
  have hγs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-δ) δ) :=
    (contMDiffOn_extChartAt_symm p).comp hℓs.contMDiffOn hℓ
  have hγ0 : γ 0 = p := by simp [γ, hℓ0]
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    ((hγs 0 (mem_of_mem_nhds hJ)).mdifferentiableWithinAt (by simp)).mdifferentiableAt hJ
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (ℓ 0) := by
    rw [hℓ0]
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (mem_extChartAt_target p)
    rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    exact h
  have hid : ∀ u : E, mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (ℓ 0) u = u := by
    rw [hℓ0]
    intro u
    have h := mfderivWithin_range_extChartAt_symm (I := I) (x := p)
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    rw [h]
    rfl
  have hder : HasDerivAt ℓ w 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (extChartAt I p p)
  have hℓd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ℓ 0 := hℓs.mdifferentiableAt (by simp)
  have hl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ℓ 0 (1 : ℝ) = w :=
    (DFunLike.congr_fun hder.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)).trans (by
      change ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w (1 : ℝ) = w
      simp)
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v := by
    refine (DFunLike.congr_fun (mfderiv_comp 0 hsymm hℓd) (1 : ℝ)).trans ?_
    change mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (ℓ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ℓ 0 (1 : ℝ)) = v
    exact (congrArg (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (ℓ 0)) hl).trans (hid w)
  refine ⟨δ, hδ, γ, hγs, hγ0, ?_, ?_⟩
  · unfold velocity
    rw [mfderivWithin_of_mem_nhds hJ]
    exact hvel
  · intro F hF
    rw [← hγ0] at hF
    rw [mfderivWithin_of_mem_nhds hJ]
    refine (DFunLike.congr_fun (mfderiv_comp 0 hF hγd) (1 : ℝ)).trans ?_
    change mfderiv I I' F (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = _
    rw [hvel]
    clear_value γ
    subst hγ0
    rfl

section Coordinates

variable {n : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

private theorem euclidean_eq_sum_single (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ i, u i • EuclideanSpace.single i 1 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
  simp


/-- **The change of coordinates rule.** Let $(x^i)$ and $(\tilde{x}^j)$ be the coordinates of
two smooth charts at $p$. Then
$\partial/\partial x^i|_p = \sum_j \partial \tilde{x}^j/\partial x^i(p) \,
\partial/\partial \tilde{x}^j|_p$, where $\partial \tilde{x}^j/\partial x^i(p)$ is the partial
derivative of the transition map $\tilde{\varphi} \circ \varphi^{-1}$ at $\varphi(p)$. The
components of $v \in T_pM$ change by $\tilde{v}^j = \sum_i \partial \tilde{x}^j/\partial x^i(p) \,
v^i$.

In Lean: the two charts are the charts at `x` and at `y`, and `e` and `e'` are the
trivializations of the tangent bundle at `x` and at `y`. The components of `v` in the chart at
`x` are `e.continuousLinearMapAt ℝ p v`, and the coordinate vector `∂/∂x^i|_p` is
`e.symmL ℝ p (EuclideanSpace.single i 1)`. The map `J` is the derivative of the transition map at
`φ p`, so `J (EuclideanSpace.single i 1) j` is the partial derivative of the `j`-th coordinate
of the chart at `y` by the `i`-th coordinate of the chart at `x`. The manifolds of the book have
no boundary, so the model `I` is boundaryless. -/
@[book "prop:tgt-change-of-coordinates"]
theorem change_of_coordinates [I.Boundaryless] [IsManifold I ∞ M] {x y p : M}
    (hx : p ∈ (chartAt H x).source) (hy : p ∈ (chartAt H y).source) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x
    let e' := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) y
    let J := fderiv ℝ (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x p)
    (∀ i, e.symmL ℝ p (EuclideanSpace.single i 1) =
      ∑ j, J (EuclideanSpace.single i 1) j • e'.symmL ℝ p (EuclideanSpace.single j 1)) ∧
    ∀ (v : TangentSpace I p) (j : Fin n),
      e'.continuousLinearMapAt ℝ p v j =
        ∑ i, J (EuclideanSpace.single i 1) j * e.continuousLinearMapAt ℝ p v i := by
  intro e e' J
  have hJ : J = tangentCoordChange I x y p := by
    rw [tangentCoordChange_def, I.range_eq_univ, fderivWithin_univ]
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hexp := euclidean_eq_sum_single (n := n)
  constructor
  · intro i
    have key : ∀ u, e'.symmL ℝ p (J u) = e.symmL ℝ p u := by
      intro u
      rw [TangentBundle.symmL_trivializationAt_eq_core hx,
        TangentBundle.symmL_trivializationAt_eq_core hy, hJ]
      exact tangentCoordChange_comp (I := I) (w := x) (x := y) (y := p) (z := p) (by
        simp only [extChartAt_source]; exact ⟨⟨hx, hy⟩, hp⟩)
    rw [← key]
    conv_lhs => rw [hexp (J (EuclideanSpace.single i 1))]
    rw [map_sum]
    simp_rw [map_smul]
  · intro v j
    have key : e'.continuousLinearMapAt ℝ p v = J (e.continuousLinearMapAt ℝ p v) := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy, hJ]
      exact (tangentCoordChange_comp (I := I) (w := p) (x := x) (y := y) (z := p) (by
        simp only [extChartAt_source]; exact ⟨⟨hp, hx⟩, hy⟩)).symm
    rw [key]
    set u := e.continuousLinearMapAt ℝ p v
    conv_lhs => rw [hexp u, map_sum]
    simp [mul_comm]

private theorem mfderiv_chart_coord [IsManifold I ∞ M] {x p : M}
    (hx : p ∈ (chartAt H x).source) (i : Fin n) (w : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) (fun q => extChartAt I x q i) p w =
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x).continuousLinearMapAt ℝ p
        w i := by
  have hc := mfderiv_comp p
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).mdifferentiableAt
    (mdifferentiableAt_extChartAt (I := I) hx)
  refine (DFunLike.congr_fun hc w).trans ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mfderiv_eq,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl

end Coordinates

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

section Coordinates

variable {n : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

/-- **The dual basis of a chart.** Let $(x^i)$ be the coordinates of a smooth chart at $p$. The
covectors $dx^1|_p, \dots, dx^n|_p$ form the dual basis of the basis
$\partial/\partial x^1|_p, \dots, \partial/\partial x^n|_p$. For a smooth $f$ near $p$, and for
each covector $\omega \in T_p^*M$,
$df_p = \sum_i \partial f/\partial x^i(p) \, dx^i|_p$ and
$\omega = \sum_i \omega(\partial/\partial x^i|_p) \, dx^i|_p$. If $(\tilde{x}^j)$ are the
coordinates of a second chart, then
$d\tilde{x}^j|_p = \sum_i \partial \tilde{x}^j/\partial x^i(p) \, dx^i|_p$ and
$\omega_i = \sum_j \partial \tilde{x}^j/\partial x^i(p) \, \tilde{\omega}_j$, where $\omega_i$ and
$\tilde{\omega}_j$ are the components of $\omega$ in the two dual bases.

In Lean: the two charts are the charts at `x` and at `y`. The covector `dx i` is the derivative
`mfderiv` of the coordinate function `q ↦ (extChartAt I x q) i`, and `dv i` is the coordinate
vector `∂/∂x^i|_p`, as in `change_of_coordinates`. The covectors `dx'` and the vectors `dv'` are
those of the chart at `y`, and `J` is the derivative of the transition map. The partial
derivative `∂f/∂x^i (p)` is the derivative of `f ∘ φ⁻¹` at `φ p` on the `i`-th basis vector. The
covector `φ` is an element of `CotangentSpace I p`, with the components `φ (dv i)` and
`φ (dv' j)`. The formula for `df_p` holds for each `f` that is differentiable at `p`. -/
@[book "prop:tgt-dual-basis"]
theorem dual_basis [I.Boundaryless] [IsManifold I ∞ M] {x y p : M}
    (hx : p ∈ (chartAt H x).source) (hy : p ∈ (chartAt H y).source) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x
    let e' := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) y
    let dx : Fin n → TangentSpace I p →L[ℝ] ℝ := fun i =>
      mfderiv I 𝓘(ℝ, ℝ) (fun q => extChartAt I x q i) p
    let dx' : Fin n → TangentSpace I p →L[ℝ] ℝ := fun j =>
      mfderiv I 𝓘(ℝ, ℝ) (fun q => extChartAt I y q j) p
    let dv : Fin n → TangentSpace I p := fun i => e.symmL ℝ p (EuclideanSpace.single i 1)
    let dv' : Fin n → TangentSpace I p := fun j => e'.symmL ℝ p (EuclideanSpace.single j 1)
    let J := fderiv ℝ (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x p)
    (∀ i j, dx i (dv j) = if i = j then 1 else 0) ∧
    (∀ f : M → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f p → ∀ w,
      mfderiv I 𝓘(ℝ, ℝ) f p w = ∑ i,
        fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x p) (EuclideanSpace.single i 1) *
          dx i w) ∧
    (∀ (φ : CotangentSpace I p) w, φ w = ∑ i, φ (dv i) * dx i w) ∧
    (∀ j w, dx' j w = ∑ i, J (EuclideanSpace.single i 1) j * dx i w) ∧
    ∀ (φ : CotangentSpace I p) i, φ (dv i) = ∑ j, J (EuclideanSpace.single i 1) j * φ (dv' j) := by
  intro e e' dx dx' dv dv' J
  have hb : p ∈ e.baseSet := by simpa [e] using hx
  have hdx : ∀ i w, dx i w = e.continuousLinearMapAt ℝ p w i := mfderiv_chart_coord hx
  have hexp := euclidean_eq_sum_single (n := n)
  have hcoc := change_of_coordinates (I := I) hx hy
  have hL : ∀ (L : TangentSpace I p →ₗ[ℝ] ℝ) w, L w = ∑ i, L (dv i) * dx i w := by
    intro L w
    conv_lhs =>
      rw [← e.symmL_continuousLinearMapAt (R := ℝ) hb w, hexp (e.continuousLinearMapAt ℝ p w)]
    simp [dv, hdx, mul_comm]
  refine ⟨?_, ?_, fun φ w => hL φ w, ?_, ?_⟩
  · intro i j
    rw [hdx]
    simp only [dv]
    rw [e.continuousLinearMapAt_symmL (R := ℝ) hb]
    simp [PiLp.single_apply]
  · intro f hf w
    have hpt : (extChartAt I x).symm (extChartAt I x p) = p :=
      (extChartAt I x).left_inv (by simpa using hx)
    have hf' : MDifferentiableAt I 𝓘(ℝ, ℝ) f ((extChartAt I x).symm (extChartAt I x p)) := by
      rw [hpt]; exact hf
    have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm
        (extChartAt I x p) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I)
        ((extChartAt I x).map_source (by simpa using hx))
      rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
      exact h
    have hS : (e.symmL ℝ p : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I p) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I x).symm
          (extChartAt I x p) := by
      rw [TangentBundle.symmL_trivializationAt hx, I.range_eq_univ, mfderivWithin_univ]
    have hq : ∀ q, (extChartAt I x).symm (extChartAt I x p) = q →
        (mfderiv I 𝓘(ℝ, ℝ) f q : TangentSpace I p →L[ℝ] ℝ) =
          mfderiv I 𝓘(ℝ, ℝ) f ((extChartAt I x).symm (extChartAt I x p)) := by
      rintro q rfl; rfl
    have hpart : ∀ i, mfderiv I 𝓘(ℝ, ℝ) f p (dv i) =
        fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x p)
          (EuclideanSpace.single i 1) := by
      intro i
      refine (DFunLike.congr_fun (hq p hpt) (dv i)).trans ?_
      refine (congrArg (mfderiv I 𝓘(ℝ, ℝ) f ((extChartAt I x).symm (extChartAt I x p)))
        (DFunLike.congr_fun hS (EuclideanSpace.single i 1))).trans ?_
      refine (DFunLike.congr_fun (mfderiv_comp (extChartAt I x p) hf' hsymm) _).symm.trans ?_
      exact DFunLike.congr_fun mfderiv_eq_fderiv _
    exact (hL (mfderiv I 𝓘(ℝ, ℝ) f p).toLinearMap w).trans
      (Finset.sum_congr rfl fun i _ => by rw [← hpart i]; rfl)
  · intro j w
    refine ((mfderiv_chart_coord hy j w).trans (hcoc.2 w j)).trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [hdx]
  · intro φ i
    rw [show dv i = _ from hcoc.1 i, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl

end Coordinates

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

/-! ### The invariance of the dimension -/

/-- **Invariance of dimension, part 1.** If a nonempty open set of $\mathbb{R}^m$ is
diffeomorphic to an open set of $\mathbb{R}^n$, then $m = n$.

In Lean: the open sets are `U` and `V`, and the maps `f` and `g` are inverse to each other between
them. The proof asks only that `f` and `g` are differentiable, which a diffeomorphism is. At a
point `a ∈ U` the chain rule makes the derivatives of `f` and `g` inverse linear maps, and a linear
isomorphism keeps the dimension. -/
@[book "thm:tgt-invariance"]
theorem eq_of_diffeomorphic_open {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hV : IsOpen V) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g V) (hfUV : MapsTo f U V) (hgf : ∀ x ∈ U, g (f x) = x)
    (hfg : ∀ y ∈ V, f (g y) = y) : m = n := by
  obtain ⟨a, ha⟩ := hne
  have hb : f a ∈ V := hfUV ha
  have hfa : HasFDerivAt f (fderiv ℝ f a) a :=
    ((hf a ha).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  have hgb : HasFDerivAt g (fderiv ℝ g (f a)) (f a) :=
    ((hg _ hb).differentiableAt (hV.mem_nhds hb)).hasFDerivAt
  have hfa' : HasFDerivAt f (fderiv ℝ f a) (g (f a)) := by
    rw [hgf a ha]
    exact hfa
  have h1 : (fderiv ℝ g (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ _ :=
    (hgb.comp a hfa).unique ((hasFDerivAt_id a).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds ha) fun x hx => hgf x hx))
  have h2 : (fderiv ℝ f a).comp (fderiv ℝ g (f a)) = ContinuousLinearMap.id ℝ _ :=
    (hfa'.comp (f a) hgb).unique ((hasFDerivAt_id (f a)).congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hb) fun y hy => hfg y hy))
  let L := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f a) (fderiv ℝ g (f a))
    (fun x => DFunLike.congr_fun h1 x) (fun y => DFunLike.congr_fun h2 y)
  simpa [finrank_euclideanSpace_fin] using L.toLinearEquiv.finrank_eq

/-- **Invariance of dimension, part 1.** A nonempty smooth manifold has one dimension.

In Lean: two charts at a point `p`, one into $\mathbb{R}^m$ and one into $\mathbb{R}^n$, whose
transition map `φ` and its inverse are differentiable, give `m = n`. The charts of a smooth atlas
have smooth transition maps. The proof applies `eq_of_diffeomorphic_open` to `φ` on its source,
which contains the image of `p`. -/
@[book "thm:tgt-invariance"]
theorem eq_of_charts {m n : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)))
    (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {p : X} (hp : p ∈ e.source)
    (hp' : p ∈ e'.source) (hφ : DifferentiableOn ℝ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source)
    (hφ' : DifferentiableOn ℝ (e.symm ≫ₕ e').symm (e.symm ≫ₕ e').target) : m = n := by
  set φ := e.symm ≫ₕ e'
  have hpφ : e p ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨e.map_source hp, by rw [mem_preimage, e.left_inv hp]; exact hp'⟩
  exact eq_of_diffeomorphic_open φ.open_source φ.open_target ⟨_, hpφ⟩ hφ hφ' φ.mapsTo
    (fun x hx => φ.left_inv hx) fun y hy => φ.right_inv hy

/-- Two smooth charts at a point `p` of a smooth manifold with boundary agree on whether `p` goes
to the interior of the model. This is Mathlib's
`ModelWithCorners.mem_interior_range_iff_of_mem_atlas` for the charts of the maximal atlas. The
proof makes the maximal atlas the atlas of a charted space on `M`. -/
theorem mem_interior_extend_target_iff [IsManifold I ∞ M] {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M) {p : M}
    (hp : p ∈ e.source) (hp' : p ∈ e'.source) :
    e.extend I p ∈ interior (e.extend I).target ↔
      e'.extend I p ∈ interior (e'.extend I).target := by
  have key : ∀ c ∈ IsManifold.maximalAtlas I ∞ M, ∀ c' ∈ IsManifold.maximalAtlas I ∞ M,
      c.symm ≫ₕ c' ∈ contDiffGroupoid ∞ I :=
    fun _ hc _ hc' => StructureGroupoid.compatible_of_mem_maximalAtlas hc hc'
  let _ : ChartedSpace H M :=
    ⟨IsManifold.maximalAtlas I ∞ M, chartAt H, mem_chart_source H,
      IsManifold.chart_mem_maximalAtlas⟩
  have : IsManifold I ∞ M := { compatible := fun hc hc' => key _ hc _ hc' }
  exact ModelWithCorners.mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp) he he' hp hp'

/-- A smooth chart `e` of a manifold with boundary maps a point `p` to the interior of the model
exactly when the first coordinate of `e p` is positive. -/
theorem mem_interior_extend_target_iff_pos {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace n)} {p : X} (hp : p ∈ e.source) :
    e.extend (𝓡∂ n) p ∈ interior (e.extend (𝓡∂ n)).target ↔ 0 < (e p).1 0 := by
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  constructor
  · intro h
    have h' := e.interior_extend_target_subset_interior_range (I := 𝓡∂ n) h
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h'
  · intro h
    refine e.mem_interior_extend_target (e.map_source hp) ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h

/-- **Invariance of dimension, part 2.** Let $M$ be a smooth manifold with boundary. No point of
$M$ is both an interior point and a boundary point. So $M$ is the disjoint union of
$\operatorname{Int} M$ and $\partial M$.

In Lean: the charts are the smooth charts, the members of Mathlib's maximal atlas
`IsManifold.maximalAtlas (𝓡∂ n) ∞ X`. The first set is the interior: the points that a smooth
chart maps to a point with positive first coordinate. The second set is the boundary: the points
that a smooth chart maps to a point with first coordinate `0`. The two sets are disjoint, and
their union is `X`. The sets `manifoldInterior` and `manifoldBoundary` of chapter 1 take all the
topological charts; for them the statement needs the invariance of domain. -/
@[book "thm:tgt-invariance"]
theorem interior_boundary_partition {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] :
    Disjoint {p : X | ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ X, p ∈ e.source ∧ 0 < (e p).1 0}
        {p : X | ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ X, p ∈ e.source ∧ (e p).1 0 = 0} ∧
      {p : X | ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ X, p ∈ e.source ∧ 0 < (e p).1 0} ∪
        {p : X | ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ X, p ∈ e.source ∧ (e p).1 0 = 0} =
        univ := by
  refine ⟨disjoint_left.2 fun p ⟨e, he, hp, h1⟩ ⟨e', he', hp', h2⟩ => ?_, ?_⟩
  · have h := (mem_interior_extend_target_iff_pos hp).2 h1
    rw [mem_interior_extend_target_iff he he' hp hp', mem_interior_extend_target_iff_pos hp'] at h
    exact h.ne' h2
  · refine eq_univ_of_forall fun p => ?_
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ n) (n := ∞) p
    rcases (chartAt (EuclideanHalfSpace n) p p).2.lt_or_eq with h | h
    · exact Or.inl ⟨_, hc, mem_chart_source _ p, h⟩
    · exact Or.inr ⟨_, hc, mem_chart_source _ p, h.symm⟩

end Math3.G4
