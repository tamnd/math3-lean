/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Notation
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.G4.Ch11Frobenius

/-!
# G4 Manifolds, Chapter 12: Lie groups

This file states the definitions and results of the chapter on Lie groups. It covers:

* Lie groups, left and right translations, and matrix Lie groups;
* the fact that a neighbourhood of the identity generates a connected group;
* left-invariant vector fields, Lie algebras, and the Lie algebra of a Lie group;
* the rotation algebra `so(3)` as `ℝ³` with the cross product;
* one-parameter subgroups, homomorphisms of Lie groups, smooth actions and smooth homogeneous
  spaces.

The Lie algebra of a Lie group is Mathlib's `GroupLieAlgebra`, the tangent space at the identity
with the bracket of the invariant vector fields `mulInvariantVectorField`.

Not stated here: Lie groups are parallelizable, the classical groups as Lie groups, the bracket of
a matrix group is the commutator, the theorem on one-parameter subgroups, the exponential map and
its properties, the formula of Rodrigues, the exponential map of `SL(2, ℝ)` is not onto,
homomorphisms and their derivatives, the determinant and the trace, the closed subgroup theorem,
subalgebras give subgroups, the sphere as a quotient, homogeneous spaces are quotients, the double
cover of `SO(3)`, lifting, and the loop of rotations. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch12LieGroups`.
-/

namespace Math3.G4

open Set
open scoped Manifold ContDiff Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G']
  [Group G']

/-! ### Lie groups -/

/-- **Lie group.** A Lie group is a group $G$ with the structure of a smooth manifold such that
the multiplication $m \colon G \times G \to G$, $m(g, h) = gh$, and the inversion
$i \colon G \to G$, $i(g) = g^{-1}$, are smooth maps.

In Lean: this is Mathlib's class `LieGroup I ∞ G`, which asks that the multiplication and the
inversion are smooth. -/
@[book "def:lgp-lie-group"]
abbrev IsLieGroup (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] : Prop :=
  LieGroup I ∞ G

/-- **Left translation.** For $g \in G$, the left translation by $g$ is the map
$L_g \colon G \to G$, $L_g(h) = gh$. -/
@[book "def:lgp-left-translation"]
def leftTranslation {K : Type*} [Mul K] (g : K) : K → K := fun h ↦ g * h

/-- **Left translation.** The right translation by $g$ is the map $R_g(h) = hg$. -/
@[book "def:lgp-left-translation"]
def rightTranslation {K : Type*} [Mul K] (g : K) : K → K := fun h ↦ h * g

/-- The general linear group `GL_n(ℝ)`, as the group of the invertible linear maps of `ℝⁿ`. Its
smooth structure is the one of an open subset of the normed algebra of the linear maps. -/
abbrev GLn (n : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ

/-- **Matrix Lie group.** A matrix Lie group is a subgroup of $\mathrm{GL}_n(\mathbb{R})$ that is
a closed subset and an embedded submanifold of $\mathrm{GL}_n(\mathbb{R})$.

In Lean: `GL_n(ℝ)` is the group `GLn n` of the invertible linear maps of `ℝⁿ`, the same group as
the invertible matrices. The subgroup is closed, and for some dimension `k` it has an atlas
modelled on `ℝ^k` that makes it an embedded submanifold in the sense of
`IsEmbeddedSubmanifold`. -/
@[book "def:lgp-matrix-lie-group"]
def IsMatrixLieGroup {n : ℕ} (K : Subgroup (GLn n)) : Prop :=
  IsClosed (K : Set (GLn n)) ∧
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (K : Set (GLn n))),
    IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (K : Set (GLn n)) k

/-- **Lemma (a neighbourhood generates).** Let $G$ be a connected Lie group, and let $U$ be an
open set that contains $e$. Then each element of $G$ is a product $u_1 u_2 \cdots u_k$ of elements
of $U$ and their inverses.

In Lean: the group only needs to be a connected topological group. The product is the product of
a list whose entries lie in `U` or have their inverse in `U`. -/
@[book "lem:lgp-generated"]
theorem exists_list_prod_of_isOpen {K : Type*} [TopologicalSpace K] [Group K]
    [IsTopologicalGroup K] [ConnectedSpace K] {U : Set K} (hU : IsOpen U) (h1 : (1 : K) ∈ U)
    (g : K) : ∃ l : List K, (∀ x ∈ l, x ∈ U ∨ x⁻¹ ∈ U) ∧ l.prod = g := by
  have hS : IsOpen (Subgroup.closure U : Set K) :=
    Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset (hU.mem_nhds h1) Subgroup.subset_closure)
  have hc : IsClopen (Subgroup.closure U : Set K) := ⟨Subgroup.isClosed_of_isOpen _ hS, hS⟩
  have hU' := hc.eq_univ ⟨1, (Subgroup.closure U).one_mem⟩
  have hg : g ∈ (Subgroup.closure U).toSubmonoid := by
    change g ∈ (Subgroup.closure U : Set K)
    rw [hU']
    trivial
  rw [Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hg
  exact ⟨l, hl, hp⟩

/-! ### The Lie algebra -/

/-- **Left-invariant vector field.** A vector field $X$ on a Lie group $G$ is a left-invariant
vector field if $d(L_g)_h X(h) = X(gh)$ for all $g, h \in G$.

In Lean: `d(L_g)_h` is the differential `mfderiv I I (g * ·) h`. -/
@[book "def:lgp-left-invariant"]
def IsLeftInvariant (X : Π g : G, TangentSpace I g) : Prop :=
  ∀ g h : G, mfderiv I I (fun x ↦ g * x) h (X h) = X (g * h)

/-- **Lie algebra.** A Lie algebra is a real vector space $\mathfrak{g}$ with a bilinear map
$[\cdot, \cdot] \colon \mathfrak{g} \times \mathfrak{g} \to \mathfrak{g}$, the bracket, that is
antisymmetric, $[y, x] = -[x, y]$, and satisfies the Jacobi identity
$[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0$.

In Lean: the bracket is a bilinear map `b`. Mathlib's classes `LieRing` and `LieAlgebra ℝ` give the
same structure. -/
@[book "def:lgp-lie-algebra"]
def IsLieBracket {L : Type*} [AddCommGroup L] [Module ℝ L] (b : L →ₗ[ℝ] L →ₗ[ℝ] L) : Prop :=
  (∀ x y, b y x = -b x y) ∧ ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0

/-- **Theorem (the Lie algebra of a Lie group).** Let $G$ be a Lie group. For $v \in T_eG$ let
$v^L$ be the field $v^L(g) = d(L_g)_e v$. Then $[v, w] = [v^L, w^L](e)$ defines a Lie algebra
structure on $T_eG$, with $[v, w]^L = [v^L, w^L]$.

In Lean: `T_eG` is `GroupLieAlgebra I G` and `v^L` is `mulInvariantVectorField v`. The bracket is
the bracket of Mathlib, which is the bracket of the fields at the identity. It is bilinear,
antisymmetric, satisfies the Jacobi identity, and `[v, w]^L = [v^L, w^L]`.

Partial: Part 1 of the book, that each field `v^L` is smooth and left-invariant and that the map
`v ↦ v^L` is an isomorphism onto the left-invariant fields, is left out. Part 2 is stated only for
the fields of the form `v^L`, through the formula `[v, w]^L = [v^L, w^L]`. -/
@[book "thm:lgp-lie-algebra"]
theorem groupLieAlgebra_isLieAlgebra [CompleteSpace E] [LieGroup I ∞ G]
    (u v w : GroupLieAlgebra I G) (c : ℝ) :
    ⁅v, w⁆ = VectorField.mlieBracket I (mulInvariantVectorField v) (mulInvariantVectorField w) 1 ∧
    mulInvariantVectorField ⁅v, w⁆ =
      VectorField.mlieBracket I (mulInvariantVectorField v) (mulInvariantVectorField w) ∧
    ⁅u + v, w⁆ = ⁅u, w⁆ + ⁅v, w⁆ ∧ ⁅c • v, w⁆ = c • ⁅v, w⁆ ∧ ⁅w, v⁆ = -⁅v, w⁆ ∧
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (by simp)
  exact ⟨GroupLieAlgebra.bracket_def v w, mulInvariantVector_mlieBracket v w, add_lie u v w,
    smul_lie c v w, (lie_skew w v).symm, lie_jacobi u v w⟩

/-- The skew matrix `ŵ` of a vector `w ∈ ℝ³`, with `ŵ x = w × x`. -/
def hatMap (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]

/-- **Proposition (the rotation algebra is the cross product).** The map
$\mathbf{w} \mapsto \hat{\mathbf{w}}$ is a linear isomorphism from $\mathbb{R}^3$ onto
$\mathfrak{so}(3)$, and
$[\hat{\mathbf{a}}, \hat{\mathbf{b}}] = (\mathbf{a} \times \mathbf{b})^\wedge$.

In Lean: `so(3)` is Mathlib's `LieAlgebra.Orthogonal.so (Fin 3) ℝ`, the skew `3 × 3` matrices. The
map `hatMap` is additive, commutes with scalars, is one-to-one, takes values in `so(3)` and reaches
each element of `so(3)`. The bracket of matrices is the commutator `AB - BA`. -/
@[book "prop:lgp-so3-cross"]
theorem hatMap_cross :
    (∀ a b, hatMap (a + b) = hatMap a + hatMap b) ∧
    (∀ (c : ℝ) a, hatMap (c • a) = c • hatMap a) ∧
    Function.Injective hatMap ∧ (∀ w, hatMap w ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
    (∀ A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ, ∃ w, hatMap w = A) ∧
    ∀ a b, hatMap (a ⨯₃ b) = hatMap a * hatMap b - hatMap b * hatMap a := by
  refine ⟨fun a b ↦ ?_, fun c a ↦ ?_, fun a b h ↦ ?_, fun w ↦ ?_, fun A hA ↦ ?_, fun a b ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hatMap] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hatMap]
  · have e : ∀ w : Fin 3 → ℝ, w = ![hatMap w 2 1, hatMap w 0 2, hatMap w 1 0] := fun w ↦ by
      ext i
      fin_cases i <;> simp [hatMap]
    rw [e a, e b, h]
  · rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hatMap]
  · rw [LieAlgebra.Orthogonal.mem_so] at hA
    have h1 : ∀ i j, A j i = -A i j := fun i j ↦
      congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ ↦ B i j) hA
    have h2 : ∀ i, A i i = 0 := fun i ↦ by linarith [h1 i i]
    refine ⟨![A 2 1, A 0 2, A 1 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hatMap] <;>
      linarith [h1 0 1, h1 0 2, h1 1 2, h2 0, h2 1, h2 2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hatMap, Matrix.mul_apply, Fin.sum_univ_three, cross_apply] <;> ring

/-! ### Subgroups, homomorphisms and actions -/

/-- **One-parameter subgroup.** A one-parameter subgroup of a Lie group $G$ is a smooth map
$\gamma \colon \mathbb{R} \to G$ that is a homomorphism, $\gamma(s + t) = \gamma(s) \gamma(t)$. -/
@[book "def:lgp-one-parameter-subgroup"]
def IsOneParameterSubgroup (γ : ℝ → G) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ s t, γ (s + t) = γ s * γ t

/-- **Lie group homomorphism.** A Lie group homomorphism is a smooth map $F \colon G \to H$
between Lie groups with $F(gh) = F(g) F(h)$ for all $g, h \in G$. -/
@[book "def:lgp-homomorphism"]
def IsLieGroupHom (F : G → G') : Prop :=
  ContMDiff I I' ∞ F ∧ ∀ g h, F (g * h) = F g * F h

/-- **Lie group homomorphism.** If a Lie group homomorphism $F$ is also a diffeomorphism, it is an
isomorphism of Lie groups.

In Lean: `F` is a smooth diffeomorphism that respects the products. -/
@[book "def:lgp-homomorphism"]
def IsLieGroupIso (F : G ≃ₘ^∞⟮I, I'⟯ G') : Prop :=
  ∀ g h, F (g * h) = F g * F h

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]

/-- **Smooth action.** A smooth action of a Lie group $G$ on a manifold $M$ is a smooth map
$G \times M \to M$, $(g, x) \mapsto g \cdot x$, with $e \cdot x = x$ and
$g \cdot (h \cdot x) = (gh) \cdot x$ for all $g, h \in G$ and $x \in M$. -/
@[book "def:lgp-smooth-action"]
def IsSmoothAction (act : G → M → M) : Prop :=
  ContMDiff (I.prod IM) IM ∞ (fun x : G × M ↦ act x.1 x.2) ∧ (∀ x, act 1 x = x) ∧
    ∀ g h x, act g (act h x) = act (g * h) x

/-- **Smooth homogeneous space.** A smooth homogeneous space of a Lie group $G$ is a manifold $M$
with a transitive smooth action of $G$. -/
@[book "def:lgp-homogeneous-space"]
def IsSmoothHomogeneousSpace (act : G → M → M) : Prop :=
  IsSmoothAction (I := I) (IM := IM) act ∧ ∀ x y : M, ∃ g : G, act g x = y

end Math3.G4
