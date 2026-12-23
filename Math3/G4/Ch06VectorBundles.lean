/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.VectorBundle.Constructions
import Math3.G4.Ch01SmoothManifolds
import Math3.G4.Ch05VectorFieldsFlows

/-!
# G4 Manifolds, Chapter 6: Vector bundles

This file states the chapter on vector bundles. It covers:

* smooth vector bundles of rank `k`, local trivializations and transition functions;
* the cocycle condition, and the bundle built from a cocycle;
* bundle homomorphisms and isomorphisms, sections and local frames;
* trivial bundles and parallelizable manifolds;
* the Whitney sum, the pullback, the normal bundle and the tautological bundle.

A vector bundle is given as in Mathlib: a family `E : B → Type*` of fibres, the total space
`Bundle.TotalSpace F E` with the model fibre `F`, and the classes `FiberBundle F E`,
`VectorBundle ℝ F E` and `ContMDiffVectorBundle ∞ F E IB`.

Not stated here: the fibrewise criterion for isomorphisms, the Möbius bundle, the link of global
frames with trivializations, the triviality of `TS³` and the nontriviality of `TS²`, the sum of
`TS²` with the normal bundle, the normal bundle as a subbundle, the tubular neighbourhood theorem,
the tautological bundle as the Möbius bundle and its nontriviality, clutching maps, the homotopy
invariance of the winding number, the degree of a clutching map and the line bundles over the
circle. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch06VectorBundles`.
-/

namespace Math3.G4

open Set Bundle Module Function
open scoped Manifold ContDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-! ### Vector bundles and trivializations -/

/-- **Vector bundle.** Let $M$ be a smooth manifold and $k \ge 0$ an integer. A smooth vector
bundle of rank $k$ over $M$ is a smooth manifold $E$ with a smooth surjective map
$\pi \colon E \to M$ such that each fibre $E_p$ is a real vector space of dimension $k$, and each
point of $M$ has an open neighbourhood $U$ with a diffeomorphism
$\Phi \colon \pi^{-1}(U) \to U \times \mathbb{R}^k$ that maps each fibre $E_p$ onto
$\{ p \} \times \mathbb{R}^k$ by a linear isomorphism.

In Lean: the fibres are modelled on a space `F` of dimension `k`. The classes `FiberBundle F E`
and `VectorBundle ℝ F E` give the local trivializations, linear on each fibre. The class
`ContMDiffVectorBundle ∞ F E IB` asks that their coordinate changes are smooth. It makes the total
space a smooth manifold, with a smooth projection, on which the trivializations of the atlas are
diffeomorphisms onto their images. -/
@[book "def:vbd-vector-bundle"]
def IsSmoothVectorBundleOfRank (IB : ModelWithCorners ℝ EB HB) (k : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] : Prop :=
  FiniteDimensional ℝ F ∧ finrank ℝ F = k ∧ ContMDiffVectorBundle ∞ F E IB

/-- **Local trivialization.** A map $\Phi \colon \pi^{-1}(U) \to U \times \mathbb{R}^k$ as in
condition 2 of the definition of a vector bundle is a local trivialization of $E$ over $U$.

In Lean: a Mathlib trivialization `e` over the open set `e.baseSet` that is linear on each fibre
and is smooth, with a smooth inverse. Its map on the fibre over `b` is
`e.continuousLinearEquivAt ℝ b`. -/
@[book "def:vbd-trivialization"]
def IsLocalTrivialization (IB : ModelWithCorners ℝ EB HB) (e : Trivialization F (π F E)) :
    Prop :=
  e.IsLinear ℝ ∧ ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e e.source ∧
    ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e.toOpenPartialHomeomorph.symm e.target

/-- **Local trivialization.** A local trivialization over all of $M$ is a global
trivialization. -/
@[book "def:vbd-trivialization"]
def IsGlobalTrivialization (IB : ModelWithCorners ℝ EB HB) (e : Trivialization F (π F E)) :
    Prop :=
  IsLocalTrivialization IB e ∧ e.baseSet = univ

/-- **Transition function.** Let $\Phi_\alpha$ and $\Phi_\beta$ be local trivializations of $E$
over $U_\alpha$ and $U_\beta$. For $p \in U_\alpha \cap U_\beta$ the map
$\Phi_{\alpha, p} \circ \Phi_{\beta, p}^{-1}$ is a linear isomorphism $g_{\alpha\beta}(p)$ of
$\mathbb{R}^k$, with $\Phi_\alpha \circ \Phi_\beta^{-1}(p, v) = (p, g_{\alpha\beta}(p) v)$. The map
$g_{\alpha\beta}$ is the transition function from $\Phi_\beta$ to $\Phi_\alpha$.

In Lean: Mathlib's coordinate change `eβ.coordChangeL ℝ eα b`, an invertible continuous linear
map of `F`. For `b` in both base sets it maps `v` to the second component of
`eα (eβ.symm (b, v))`, by `Trivialization.coordChangeL_apply'`. -/
@[book "def:vbd-transition"]
noncomputable def transitionFunction (eα eβ : Trivialization F (π F E)) [eα.IsLinear ℝ]
    [eβ.IsLinear ℝ] (b : B) : F ≃L[ℝ] F :=
  eβ.coordChangeL ℝ eα b

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **Transition functions and the cocycle condition.**
1. Let $(\Phi_\alpha)$ be local trivializations of a vector bundle with the transition functions
   $g_{\alpha\beta}$. Then $g_{\alpha\alpha}(p) = I$ for $p \in U_\alpha$, and
   $g_{\alpha\beta}(p) g_{\beta\gamma}(p) = g_{\alpha\gamma}(p)$ for
   $p \in U_\alpha \cap U_\beta \cap U_\gamma$.
2. Conversely, let $(U_\alpha)$ be an open cover of $M$, and let $g_{\alpha\beta}$ be smooth maps
   with $g_{\alpha\alpha} = I$ and the cocycle condition. Then there is a vector bundle over $M$
   with local trivializations $\Phi_\alpha$ over $U_\alpha$ whose transition functions are the maps
   $g_{\alpha\beta}$.

In Lean: part 1 comes from Mathlib's `Trivialization.coordChange_coordChange`. For part 2 the
cover and the maps form a Mathlib `VectorBundleCore` `Z`, in which `Z.coordChange β α` is the map
$g_{\alpha\beta}$ from the index `β` to the index `α`, and the class `Z.IsContMDiff IB ∞` says
that these maps are smooth. The bundle is `Z.Fiber`, with the local trivializations
`Z.localTriv α`. -/
@[book "thm:vbd-cocycle"]
theorem cocycle (eα eβ eγ : Trivialization F (π F E)) [eα.IsLinear ℝ] [eβ.IsLinear ℝ]
    [eγ.IsLinear ℝ] :
    (∀ b ∈ eα.baseSet, ∀ v, transitionFunction eα eα b v = v) ∧
    (∀ b ∈ eα.baseSet ∩ eβ.baseSet ∩ eγ.baseSet, ∀ v,
      transitionFunction eα eβ b (transitionFunction eβ eγ b v) = transitionFunction eα eγ b v) ∧
    (∀ {ι : Type*} (Z : VectorBundleCore ℝ B F ι) [Z.IsContMDiff IB ∞],
      ContMDiffVectorBundle ∞ F Z.Fiber IB ∧
      ∀ (α β : ι) (b : B), b ∈ Z.baseSet α ∩ Z.baseSet β → ∀ v,
        transitionFunction (Z.localTriv α) (Z.localTriv β) b v = Z.coordChange β α b v) := by
  have hc : ∀ (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ] (b : B),
      b ∈ e.baseSet ∩ e'.baseSet → ∀ v, e.coordChangeL ℝ e' b v = e.coordChange e' b v :=
    fun e e' _ _ _ hb v ↦ e.coordChangeL_apply' e' hb v
  refine ⟨fun b hb v ↦ ?_, fun b hb v ↦ ?_, fun Z _ ↦ ⟨inferInstance, fun α β b hb v ↦ ?_⟩⟩
  · rw [transitionFunction, hc eα eα b ⟨hb, hb⟩]
    exact eα.coordChange_same_apply hb v
  · obtain ⟨⟨hα, hβ⟩, hγ⟩ := hb
    rw [transitionFunction, transitionFunction, transitionFunction, hc eγ eβ b ⟨hγ, hβ⟩,
      hc eβ eα b ⟨hβ, hα⟩, hc eγ eα b ⟨hγ, hα⟩]
    exact eγ.coordChange_coordChange eβ eα hγ hβ v
  · exact Z.localTriv_coordChange_eq β α ⟨hb.2, hb.1⟩ v

/-! ### Bundle maps, sections and frames -/

variable {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B' → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
  [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- **Bundle homomorphism.** Let $\pi \colon E \to M$ and $\pi' \colon E' \to M'$ be vector
bundles. A bundle homomorphism over a smooth map $f \colon M \to M'$ is a smooth map
$F \colon E \to E'$ with $\pi' \circ F = f \circ \pi$ that is linear on each fibre, as a map
$E_p \to E'_{f(p)}$.

In Lean: `Φ` is smooth between the total spaces, and on the fibre over each `b` it is given by a
linear map `E b → E' (f b)`. This form contains the condition $\pi' \circ F = f \circ \pi$. -/
@[book "def:vbd-bundle-map"]
def IsBundleHom (IB : ModelWithCorners ℝ EB HB) (IB' : ModelWithCorners ℝ EB' HB') (f : B → B')
    (Φ : TotalSpace F E → TotalSpace F' E') : Prop :=
  ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) ∞ Φ ∧
    ∀ b : B, ∃ L : E b →ₗ[ℝ] E' (f b), ∀ v : E b, Φ ⟨b, v⟩ = ⟨f b, L v⟩

/-- **Bundle homomorphism.** A bundle isomorphism is a bundle homomorphism over $M$ with an
inverse that is also a bundle homomorphism.

In Lean: both bundles are over the same base `B`, and both maps lie over the identity. -/
@[book "def:vbd-bundle-map"]
def IsBundleIso (IB : ModelWithCorners ℝ EB HB) {F₂ : Type*} [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] (Φ : TotalSpace F E → TotalSpace F₂ E₂) : Prop :=
  IsBundleHom IB IB id Φ ∧
    ∃ Ψ : TotalSpace F₂ E₂ → TotalSpace F E, IsBundleHom IB IB id Ψ ∧ LeftInverse Ψ Φ ∧
      RightInverse Ψ Φ

/-- **Section.** Let $\pi \colon E \to M$ be a vector bundle. A section of $E$ is a map
$s \colon M \to E$ with $\pi \circ s = \mathrm{id}_M$. It is a smooth section when $s$ is smooth.
The smooth sections of $E$ form a vector space $\Gamma(E)$.

In Lean: Mathlib's type `Cₛ^∞⟮IB; F, E⟯` of the smooth sections, with its structure of a vector
space over `ℝ`. A section is a dependent function `Π b, E b`, so $\pi \circ s = \mathrm{id}$
holds by its type. -/
@[book "def:vbd-section"]
abbrev SmoothSection (IB : ModelWithCorners ℝ EB HB) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] : Type _ :=
  Cₛ^∞⟮IB; F, E⟯

/-- **Section.** A section over an open set $U$ is a local section.

In Lean: a section `s` of `E` whose map `b ↦ (b, s b)` is smooth on the open set `U`; its values
outside `U` play no role.

Partial: The product `f s` of a smooth section by a smooth function is not stated here; Mathlib
proves that it is smooth in `ContMDiff.smul_section`. -/
@[book "def:vbd-section"]
def IsSmoothLocalSection (IB : ModelWithCorners ℝ EB HB) (s : Π b, E b) (U : Set B) : Prop :=
  IsOpen U ∧ ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun b ↦ TotalSpace.mk' F b (s b)) U

/-- **Local frame.** Let $E$ be a bundle of rank $k$. A local frame of $E$ over an open set $U$
is a family of smooth sections $s_1, \dots, s_k$ over $U$ such that $s_1(p), \dots, s_k(p)$ is a
basis of $E_p$ for each $p \in U$. It is a global frame when $U = M$.

In Lean: the basis condition is linear independence and spanning. Mathlib's `IsLocalFrameOn`
states the same three conditions. -/
@[book "def:vbd-frame"]
def IsLocalFrame (IB : ModelWithCorners ℝ EB HB) {k : ℕ} (s : Fin k → Π b, E b) (U : Set B) :
    Prop :=
  (∀ i, IsSmoothLocalSection (F := F) IB (s i) U) ∧
    ∀ b ∈ U, LinearIndependent ℝ (fun i ↦ s i b) ∧
      Submodule.span ℝ (range fun i ↦ s i b) = ⊤

/-! ### Trivial bundles and parallelizable manifolds -/

/-- **Trivial bundle.** A vector bundle $E$ of rank $k$ over $M$ is a trivial bundle if it is
isomorphic to the product $M \times \mathbb{R}^k$, that is, if it has a global trivialization.

In Lean: the second form, a global trivialization in the sense of `IsGlobalTrivialization`. -/
@[book "def:vbd-trivial"]
def IsTrivialBundle (IB : ModelWithCorners ℝ EB HB) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] : Prop :=
  ∃ e : Trivialization F (π F E), IsGlobalTrivialization IB e

/-- **Trivial bundle.** We write $\varepsilon^k$ for the product bundle $M \times \mathbb{R}^k$.

In Lean: Mathlib's `Bundle.Trivial B (EuclideanSpace ℝ (Fin k))`. -/
@[book "def:vbd-trivial"]
abbrev productBundle (B : Type*) (k : ℕ) : B → Type :=
  Bundle.Trivial B (EuclideanSpace ℝ (Fin k))

/-- **Parallelizable manifold.** A smooth manifold $M$ is parallelizable if its tangent bundle
$TM$ is trivial.

In Lean: the tangent bundle `TangentSpace I` of `M`, with the model fibre `E`, is trivial. -/
@[book "def:vbd-parallelizable"]
def IsParallelizable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Prop :=
  IsTrivialBundle I E (fun p : M ↦ TangentSpace I p)

/-! ### Constructions -/

/-- **Whitney sum.** Let $E$ and $F$ be vector bundles over $M$. Their Whitney sum $E \oplus F$ is
the bundle with the fibre $E_p \oplus F_p$ at $p$. If $E$ and $F$ have the transition functions
$g_{\alpha\beta}$ and $h_{\alpha\beta}$ on one cover, then $E \oplus F$ has the block diagonal
transition functions with the blocks $g_{\alpha\beta}$ and $h_{\alpha\beta}$.

In Lean: Mathlib's bundle `E₁ ×ᵇ E₂`, with the instance `VectorBundle.prod`. The transition
functions are in `whitneySum_transition`. -/
@[book "def:vbd-whitney-sum"]
abbrev WhitneySum (E₁ E₂ : B → Type*) : B → Type _ :=
  E₁ ×ᵇ E₂

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The transition functions of the Whitney sum are block diagonal. -/
theorem whitneySum_transition {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂]
    [VectorBundle ℝ F₂ E₂] (eα eβ : Trivialization F (π F E)) (fα fβ : Trivialization F₂ (π F₂ E₂))
    [eα.IsLinear ℝ] [eβ.IsLinear ℝ] [fα.IsLinear ℝ] [fβ.IsLinear ℝ] {b : B}
    (hb : (b ∈ eβ.baseSet ∧ b ∈ fβ.baseSet) ∧ b ∈ eα.baseSet ∧ b ∈ fα.baseSet) :
    (transitionFunction (eα.prod fα) (eβ.prod fβ) b : F × F₂ →L[ℝ] F × F₂) =
      (transitionFunction eα eβ b : F →L[ℝ] F).prodMap (transitionFunction fα fβ b) :=
  Trivialization.coordChangeL_prod ℝ eβ eα fβ fα hb

/-- **Pullback bundle.** Let $\pi \colon E \to M$ be a vector bundle of rank $k$, and
$f \colon N \to M$ a smooth map. The pullback bundle $f^*E$ has the fibre $E_{f(q)}$ at
$q \in N$.

In Lean: Mathlib's bundle `f *ᵖ E`, with the instance `VectorBundle.pullback`, and
`ContMDiffVectorBundle.pullback` when `f` is smooth.

Partial: The formula for the transition functions of `f^*E`, the maps `g_{αβ} ∘ f`, is left
out. -/
@[book "def:vbd-pullback"]
abbrev pullbackBundle (f : B' → B) (E : B → Type*) : B' → Type _ :=
  f *ᵖ E

/-- **Normal bundle.** Let $M \subseteq \mathbb{R}^n$ be an embedded submanifold of dimension $m$.
The normal space at $p \in M$ is $N_pM = (T_pM)^\perp$, the orthogonal complement of $T_pM$ in
$\mathbb{R}^n$.

In Lean: `S` is a subset of `ℝ^n` with an atlas into `ℝ^m`, as in `IsEmbeddedSubmanifold`. The
tangent space $T_pM$ is the image of the differential of the inclusion at `p`. -/
@[book "def:vbd-normal-bundle"]
noncomputable def normalSpace {n m : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] (p : S) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (LinearMap.range (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (Subtype.val : S → EuclideanSpace ℝ (Fin n)) p).toLinearMap :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ

/-- **Normal bundle.** The normal bundle of $M$ is
$NM = \{ (p, v) \in M \times \mathbb{R}^n : v \perp T_pM \}$, with the projection
$(p, v) \mapsto p$.

In Lean: the set of these pairs; the projection is `Prod.fst`. -/
@[book "def:vbd-normal-bundle"]
def normalBundle {n m : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] : Set (S × EuclideanSpace ℝ (Fin n)) :=
  {x | x.2 ∈ normalSpace (m := m) S x.1}

/-- **Tautological bundle.** The tautological bundle over $\mathbb{R}P^n$ is
$\gamma^1_n = \{ ([\mathbf{x}], \mathbf{v}) \in \mathbb{R}P^n \times \mathbb{R}^{n+1} :
\mathbf{v} \in \mathbb{R}\mathbf{x} \}$, with the projection $([\mathbf{x}], \mathbf{v}) \mapsto
[\mathbf{x}]$. The fibre over $[\mathbf{x}]$ is the line $\mathbb{R}\mathbf{x}$ itself.

In Lean: the line of a point `L` of `ℝP^n` is Mathlib's `Projectivization.submodule L`. -/
@[book "def:vbd-tautological"]
def tautologicalBundle (n : ℕ) :
    Set (RealProjectiveSpace n × EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x.2 ∈ Projectivization.submodule (K := ℝ) (V := EuclideanSpace ℝ (Fin (n + 1))) x.1}

/-- **Tautological bundle.** The tautological bundle over the Grassmannian
$\mathrm{Gr}(k, \mathbb{R}^n)$ has the fibre $S$ over the point $S$.

In Lean: the set of the pairs `(S, v)` with `v ∈ S`. -/
@[book "def:vbd-tautological"]
def tautologicalBundleGr (k n : ℕ) : Set (Grassmannian k n × EuclideanSpace ℝ (Fin n)) :=
  {x | x.2 ∈ (Subtype.val (p := fun V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦
    finrank ℝ V = k) x.1)}

end Math3.G4
