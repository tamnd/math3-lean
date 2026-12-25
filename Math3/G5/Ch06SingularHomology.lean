/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.LinearAlgebra.Dimension.Finrank
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 6: Simplicial and singular homology

This file states the part of the chapter on homology that Mathlib supports. It covers:

* chain complexes, chain maps, chain homotopies, and their action on homology;
* the standard simplex and its face maps;
* simplicial complexes, Delta complexes, the boundary of a Delta complex and its homology;
* singular homology, its functoriality, its value on a point, the group in degree zero, and its
  homotopy invariance;
* the homology of a contractible space and Betti numbers.

Mathlib's singular homology `AlgebraicTopology.singularHomologyFunctor` takes coefficients in a
category. Here the coefficients are the group `ℤ` in the category `AddCommGrpCat` of abelian
groups. Mathlib builds the singular chains from the simplicial set of a space, with the
topological simplices of `SimplexCategory.toTop`.

Not stated here: homology by the Smith normal form, the homology of the torus, of the projective
plane and of the Klein bottle as Delta complexes, the splitting over path components, reduced
homology, the prism operator, paths up to boundaries, the Hurewicz map and its theorem, the first
homology of the running spaces, the comparison of simplicial and singular homology, and the Euler
characteristic of a chain complex. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch06SingularHomology`.
-/

universe u

namespace Math3.G5

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

/-! ### Chain complexes -/

/-- **Chain complex.** A chain complex of abelian groups $C$ is a family of abelian groups $C_n$,
one for each $n \in \mathbb{Z}$, with homomorphisms $\partial_n \colon C_n \to C_{n-1}$ such that
$\partial_{n-1} \circ \partial_n = 0$ for each $n$. The map $\partial_n$ is the boundary
homomorphism of degree $n$. The elements of $Z_n(C) = \ker \partial_n$ are the $n$-cycles, and the
elements of $B_n(C) = \operatorname{im} \partial_{n+1}$ are the $n$-boundaries. The homology group
of degree $n$ is the quotient $H_n(C) = Z_n(C) / B_n(C)$.

In Lean: Mathlib's `ChainComplex AddCommGrpCat ℤ`. The boundary is `C.d n (n - 1)`, the identity
$\partial \circ \partial = 0$ is `C.d_comp_d`, and the homology group of degree `n` is
`C.homology n`. -/
@[book "def:shom-chain-complex"]
abbrev ChainCx : Type (u + 1) :=
  ChainComplex AddCommGrpCat.{u} ℤ

/-- **Chain map.** Let $C$ and $D$ be chain complexes. A chain map $f \colon C \to D$ is a family
of homomorphisms $f_n \colon C_n \to D_n$ with $\partial_n \circ f_n = f_{n-1} \circ \partial_n$
for each $n$.

In Lean: a morphism `C ⟶ D` of Mathlib's chain complexes. Its maps are `f.f n`, and the identity
with the boundaries is `f.comm`. -/
@[book "def:shom-chain-map"]
abbrev ChainMap (C D : ChainCx.{u}) : Type _ :=
  C ⟶ D

/-- **Chain maps act on homology.** A chain map $f \colon C \to D$ sends cycles to cycles and
boundaries to boundaries. So it induces homomorphisms $f_* \colon H_n(C) \to H_n(D)$,
$f_*[z] = [f_n(z)]$. For chain maps $f \colon C \to D$ and $g \colon D \to E$ we have
$(g \circ f)_* = g_* \circ f_*$, and the identity of $C$ induces the identity of $H_n(C)$.

In Lean: the map `f_*` is Mathlib's `HomologicalComplex.homologyMap f n`. The statement gives the
two rules for compositions and identities.

Partial: The formula $f_*[z] = [f_n(z)]$ is not stated. -/
@[book "prop:shom-chain-map-homology"]
theorem homologyMap_comp_id {C D E : ChainCx.{u}} (f : C ⟶ D) (g : D ⟶ E) (n : ℤ) :
    HomologicalComplex.homologyMap (f ≫ g) n =
        HomologicalComplex.homologyMap f n ≫ HomologicalComplex.homologyMap g n ∧
      HomologicalComplex.homologyMap (𝟙 C) n = 𝟙 _ :=
  ⟨HomologicalComplex.homologyMap_comp .., HomologicalComplex.homologyMap_id ..⟩

/-- **Chain homotopy.** Let $f, g \colon C \to D$ be chain maps. A chain homotopy from $f$ to $g$
is a family of homomorphisms $s_n \colon C_n \to D_{n+1}$ with
$\partial_{n+1} \circ s_n + s_{n-1} \circ \partial_n = g_n - f_n$ for each $n$. When there is
one, $f$ and $g$ are chain homotopic.

In Lean: Mathlib's `Homotopy g f`. Its field `comm` says that
$g_n = \partial_{n+1} s_n + s_{n-1} \partial_n + f_n$, which is the identity of the book. -/
@[book "def:shom-chain-homotopy"]
abbrev ChainHomotopy {C D : ChainCx.{u}} (f g : C ⟶ D) : Type _ :=
  Homotopy g f

/-- **Chain homotopic maps agree on homology.** If $f, g \colon C \to D$ are chain homotopic,
then $f_* = g_* \colon H_n(C) \to H_n(D)$ for each $n$. -/
@[book "prop:shom-chain-homotopy"]
theorem homologyMap_eq_of_chainHomotopy {C D : ChainCx.{u}} {f g : C ⟶ D}
    (s : ChainHomotopy f g) (n : ℤ) :
    HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n :=
  (s.homologyMap_eq n).symm

/-! ### Simplices and simplicial complexes -/

/-- **Standard simplex.** The standard simplex of dimension $n$ is the set
$\Delta^n = \{ (t_0, \ldots, t_n) \in \mathbb{R}^{n+1} : t_i \ge 0, \ t_0 + \cdots + t_n = 1 \}$.
Its vertices are the unit vectors $e_0, \ldots, e_n$. For $0 \le i \le n$ the face map
$\delta_i \colon \Delta^{n-1} \to \Delta^n$ puts a $0$ at the place $i$.

In Lean: the simplex is a set of functions `Fin (n + 1) → ℝ`, and the face map is `faceMap`
below, from dimension `n` to dimension `n + 1`. The theorem `faceMap_mem` shows that the face map
takes $\Delta^{n}$ into $\Delta^{n+1}$. -/
@[book "def:shom-standard-simplex"]
def standardSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

/-- The face map $\delta_i$, which puts a $0$ at the place `i`. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) (t : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.insertNth i 0 t

/-- The face map $\delta_i$ takes the simplex of dimension $n$ into the simplex of
dimension $n + 1$. -/
theorem faceMap_mem {n : ℕ} (i : Fin (n + 2)) {t : Fin (n + 1) → ℝ}
    (ht : t ∈ standardSimplex n) : faceMap i t ∈ standardSimplex (n + 1) := by
  refine ⟨fun j => ?_, ?_⟩
  · refine Fin.succAboveCases (α := fun j => 0 ≤ faceMap i t j) i ?_ (fun k => ?_) j
    · simp [faceMap]
    · simpa [faceMap] using ht.1 k
  · rw [Fin.sum_univ_succAbove _ i]
    simpa [faceMap] using ht.2

/-- **Simplicial complex.** A simplicial complex $\mathcal{K}$ on a set $V$ is a set of finite
nonempty subsets of $V$, the simplices. Each one point set $\{ v \}$ must be a simplex, and each
nonempty subset of a simplex must be a simplex. A simplex with $n + 1$ elements has dimension
$n$. The complex is ordered if $V$ has a total order.

In Lean: the structure below. Its simplices are finite sets of vertices. Mathlib's
`Geometry.SimplicialComplex` is the geometric form, with simplices in a vector space. -/
@[book "def:shom-simplicial-complex"]
structure AbstractSimplicialComplex (V : Type u) where
  /-- The simplices. -/
  faces : Set (Finset V)
  /-- Each simplex is nonempty. -/
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  /-- Each one point set is a simplex. -/
  singleton_mem : ∀ v : V, {v} ∈ faces
  /-- Each nonempty subset of a simplex is a simplex. -/
  mem_of_subset : ∀ s ∈ faces, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ faces

/-! ### Delta complexes and simplicial homology -/

/-- **Delta complex.** A Delta complex $X$ is a family of sets $X_0, X_1, X_2, \ldots$ with maps
$d_i \colon X_n \to X_{n-1}$ for $n \ge 1$ and $0 \le i \le n$, the face maps, such that
$d_i \circ d_j = d_{j-1} \circ d_i$ for $i < j$. The elements of $X_n$ are the $n$-simplices.
The space $|X|$ of $X$ is the quotient of the disjoint union of the spaces
$X_n \times \Delta^n$ by the face relations.

In Lean: the structure below. The face map `d n i` goes from `X (n + 1)` to `X n`, and the
identity is written for `i ≤ j` with the index `j + 1` in place of the book's `j`.

Partial: The space $|X|$ is not defined. -/
@[book "def:shom-delta-complex"]
structure DeltaComplex where
  /-- The simplices of each dimension. -/
  X : ℕ → Type u
  /-- The face maps. -/
  d : ∀ n : ℕ, Fin (n + 2) → X (n + 1) → X n
  /-- The identity of the face maps. -/
  d_comp_d : ∀ (n : ℕ) (i j : Fin (n + 2)), i ≤ j → ∀ x : X (n + 2),
    d n i (d (n + 1) j.succ x) = d n j (d (n + 1) i.castSucc x)

namespace DeltaComplex

variable (K : DeltaComplex.{u})

/-- The free abelian group with the `n`-simplices as a basis, as a `ℤ`-module. -/
noncomputable abbrev chains (n : ℕ) : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (K.X n →₀ ℤ)

/-- The map of chains given by the face map `d n i`. -/
noncomputable def face (n : ℕ) (i : Fin (n + 2)) : K.chains (n + 1) ⟶ K.chains n :=
  ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (K.d n i))

/-- The boundary $\partial = \sum_i (-1)^i d_i$ of the chains. -/
noncomputable def boundary (n : ℕ) : K.chains (n + 1) ⟶ K.chains n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • K.face n i

theorem face_comp_face {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)} (H : i ≤ Fin.castSucc j) :
    K.face (n + 1) j.succ ≫
        K.face n (i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp H) j.is_lt)) =
      K.face (n + 1) i ≫ K.face n j := by
  apply ModuleCat.hom_ext
  simp only [face, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ← Finsupp.lmapDomain_comp]
  congr 1
  funext x
  have hle : i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp H) j.is_lt) ≤ j :=
    Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp H)
  rw [Function.comp_apply, Function.comp_apply, K.d_comp_d n _ j hle x, Fin.castSucc_castLT]

/-- **Two boundaries give zero.** Let $X$ be a family of sets $X_n$ with maps
$d_i \colon X_n \to X_{n-1}$ that satisfy the identity of the face maps, and let $\partial$ be
given by $\partial = \sum_i (-1)^i d_i$ on the free abelian groups with the bases $X_n$. Then
$\partial \circ \partial = 0$.

In Lean: the groups are the `ℤ`-modules `K.X n →₀ ℤ`. The proof follows Mathlib's proof of
`AlgebraicTopology.AlternatingFaceMapComplex.d_squared`. -/
@[book "prop:shom-dd"]
theorem boundary_comp_boundary (n : ℕ) : K.boundary (n + 1) ≫ K.boundary n = 0 := by
  simp only [boundary, comp_sum, sum_comp, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr($(h).snd),
      by simpa [φ, Fin.castSucc_castLT] using! congr(Fin.castSucc $(h).fst)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp
    simp only [zsmul_comp, comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
      apply mul_comm
    · rw [K.face_comp_face]
      simpa [S] using! hij

/-- The chain complex of a Delta complex, with the free abelian groups on the simplices. -/
noncomputable def chainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of K.chains K.boundary K.boundary_comp_boundary

/-- **Simplicial homology.** The simplicial homology of a Delta complex $X$ is the homology of
its chain complex: $H^\Delta_n(X) = H_n(C^\Delta(X))$.

In Lean: the homology of `K.chainComplex`, as a `ℤ`-module. -/
@[book "def:shom-simplicial-homology"]
noncomputable def simplicialHomology (n : ℕ) : ModuleCat.{u} ℤ :=
  K.chainComplex.homology n

end DeltaComplex

/-! ### Singular homology -/

/-- **Singular homology.** Let $X$ be a space. A singular simplex of dimension $n$ in $X$ is a
map $\sigma \colon \Delta^n \to X$. The free abelian group $C_n(X)$ with the singular
$n$-simplices as a basis is the group of singular chains of degree $n$. The boundary of a
singular simplex is $\partial \sigma = \sum_{i=0}^{n} (-1)^i \, \sigma \circ \delta_i$, extended
to chains by linearity. The homology of this chain complex is the singular homology $H_n(X)$.

In Lean: Mathlib's `AlgebraicTopology.singularHomologyFunctor` in degree `n`, with the
coefficients `ℤ` in `AddCommGrpCat`, at the space `X`. -/
@[book "def:shom-singular"]
noncomputable abbrev singularHomology (n : ℕ) (X : TopCat.{0}) : AddCommGrpCat.{0} :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℤ)).obj X

/-- The map $f_* \colon H_n(X) \to H_n(Y)$ of a map $f \colon X \to Y$. -/
noncomputable abbrev singularMap (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomology n X ⟶ singularHomology n Y :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℤ)).map f

/-- **Maps act on homology.** The map $f_\sharp$ is a chain map. So $f$ induces homomorphisms
$f_* \colon H_n(X) \to H_n(Y)$. For maps $f \colon X \to Y$ and $g \colon Y \to Z$ we have
$(g \circ f)_* = g_* \circ f_*$, and $(\mathrm{id}_X)_* = \mathrm{id}$.

In Lean: `singularMap n f` is the map `f_*`. Mathlib's singular homology is a functor, which
gives the two rules. -/
@[book "lem:shom-functor"]
theorem singularMap_comp_id (n : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularMap n (f ≫ g) = singularMap n f ≫ singularMap n g ∧
      singularMap n (𝟙 X) = 𝟙 _ :=
  ⟨CategoryTheory.Functor.map_comp _ _ _, CategoryTheory.Functor.map_id _ _⟩

/-- **Homology in degree zero.** For each space $X$, $H_0(X)$ is the free abelian group with one
basis element for each path component of $X$. Two points have the same class in $H_0(X)$ exactly
when they lie in the same path component.

In Lean: Mathlib's `TopCat.singularHomology₀Iso` identifies $H_0(X)$ with the coproduct of copies
of `ℤ`, one for each element of `ZerothHomotopy X`, the type of the path components of `X`.

Partial: The second sentence, on the classes of points, is not stated. -/
@[book "thm:shom-h0"]
theorem singularHomology_zero (X : TopCat.{0}) :
    Nonempty (singularHomology 0 X ≅ ∐ fun _ : ZerothHomotopy X => AddCommGrpCat.of ℤ) :=
  ⟨TopCat.singularHomology₀Iso X (AddCommGrpCat.of ℤ)⟩

/-- **The homology of a point.** For a one point space $P$, $H_0(P) \cong \mathbb{Z}$ and
$H_n(P) = 0$ for $n \ne 0$.

In Lean: a one point space is totally disconnected, and Mathlib computes the singular homology
of a totally disconnected space. -/
@[book "thm:shom-point"]
theorem singularHomology_point (P : TopCat.{0}) [Unique P] :
    Nonempty (singularHomology 0 P ≅ AddCommGrpCat.of ℤ) ∧
      ∀ n : ℕ, n ≠ 0 → IsZero (singularHomology n P) := by
  have : TotallyDisconnectedSpace P := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  exact ⟨⟨AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) P ≪≫ coproductUniqueIso _⟩,
    fun n hn => AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat.{0} n (AddCommGrpCat.of ℤ) P hn⟩

/-- Homotopic maps induce the same map on singular homology. -/
theorem singularMap_eq_of_homotopic (n : ℕ) {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) : singularMap n f = singularMap n g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h.some (AddCommGrpCat.of ℤ) n

/-- **Homotopy invariance.** If $f, g \colon X \to Y$ are homotopic, then
$f_* = g_* \colon H_n(X) \to H_n(Y)$ for each $n$, and the same holds for reduced homology. If
$f \colon X \to Y$ is a homotopy equivalence, then $f_* \colon H_n(X) \to H_n(Y)$ is an
isomorphism for each $n$, and so is $f_* \colon \tilde{H}_n(X) \to \tilde{H}_n(Y)$.

In Lean: the statement gives both claims for the singular homology `singularHomology n`. A
homotopy equivalence is a map `f` with a map `g` such that `g ∘ f` and `f ∘ g` are homotopic to
the identities.

Partial: The claims for reduced homology are not stated. -/
@[book "thm:shom-homotopy-invariance"]
theorem singular_homotopy_invariance (n : ℕ) {X Y : TopCat.{0}} :
    (∀ f g : X ⟶ Y, f.hom.Homotopic g.hom → singularMap n f = singularMap n g) ∧
      ∀ (f : X ⟶ Y) (g : Y ⟶ X), (f ≫ g).hom.Homotopic (ContinuousMap.id X) →
        (g ≫ f).hom.Homotopic (ContinuousMap.id Y) → IsIso (singularMap n f) := by
  refine ⟨fun f g h => singularMap_eq_of_homotopic n h, fun f g hgf hfg => ?_⟩
  refine ⟨⟨singularMap n g, ?_, ?_⟩⟩
  · rw [← (singularMap_comp_id n f g).1, singularMap_eq_of_homotopic n (g := 𝟙 X) hgf,
      (singularMap_comp_id n f g).2]
  · rw [← (singularMap_comp_id n g f).1, singularMap_eq_of_homotopic n (g := 𝟙 Y) hfg,
      (singularMap_comp_id n g f).2]

/-- **Contractible spaces.** If $X$ is contractible, then $\tilde{H}_n(X) = 0$ for all $n$. So
$H_0(X) \cong \mathbb{Z}$ and $H_n(X) = 0$ for $n \ge 1$.

In Lean: Mathlib gives a homotopy equivalence of a contractible space with the one point space
`Unit`. Homotopy invariance and the homology of a point then give the second sentence.

Partial: The first sentence, on reduced homology, is not stated. -/
@[book "cor:shom-contractible"]
theorem singularHomology_contractible (X : TopCat.{0}) [ContractibleSpace X] :
    Nonempty (singularHomology 0 X ≅ AddCommGrpCat.of ℤ) ∧
      ∀ n : ℕ, n ≠ 0 → IsZero (singularHomology n X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let f : X ⟶ TopCat.of Unit := TopCat.ofHom e.toFun
  let g : TopCat.of Unit ⟶ X := TopCat.ofHom e.invFun
  have hf : ∀ n : ℕ, IsIso (singularMap n f) := fun n =>
    (singular_homotopy_invariance n).2 f g e.left_inv e.right_inv
  have : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
  obtain ⟨⟨i⟩, hz⟩ := singularHomology_point (TopCat.of Unit)
  exact ⟨⟨asIso (singularMap 0 f) ≪≫ i⟩,
    fun n hn => (hz n hn).of_iso (asIso (singularMap n f))⟩

/-- **Betti number.** Let $X$ be a space whose homology groups are finitely generated. The
**Betti number of a space** $X$ in degree $n$ is the rank $b_n(X)$ of $H_n(X)$. The invariant
factors of the torsion subgroup of $H_n(X)$ are its torsion coefficients.

In Lean: the rank is `Module.finrank ℤ` of the group $H_n(X)$. It is `0` when the group is not
finitely generated.

Partial: The torsion coefficients are not defined. -/
@[book "def:shom-betti"]
noncomputable def bettiNumber (n : ℕ) (X : TopCat.{0}) : ℕ :=
  Module.finrank ℤ (singularHomology n X)

end Math3.G5
