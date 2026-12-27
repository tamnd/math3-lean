/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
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
* the matrix exponential: the formula of Rodrigues on `so(3)`, the identity
  `det e^A = e^(tr A)`, and the trace of `e^X` on `sl(2, ℝ)`, so that the exponential map of
  `SL(2, ℝ)` is not onto;
* one-parameter subgroups, homomorphisms of Lie groups, smooth actions and smooth homogeneous
  spaces.

The Lie algebra of a Lie group is Mathlib's `GroupLieAlgebra`, the tangent space at the identity
with the bracket of the invariant vector fields `mulInvariantVectorField`.

Not stated here: Lie groups are parallelizable, the classical groups as Lie groups, the bracket of
a matrix group is the commutator, the theorem on one-parameter subgroups, the exponential map and
its properties, homomorphisms and their derivatives, the closed subgroup theorem, subalgebras give
subgroups, the sphere as a quotient, homogeneous spaces are quotients, the double cover of
`SO(3)`, lifting, and the loop of rotations. The handbook gives the reasons.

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
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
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
      simp [hatMap, cross_apply] <;> ring

/-! ### The exponential map of matrices -/

section MatrixExp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- If a curve $R$ of square matrices satisfies $R' = K R$ and $R(0) = I$, then
$R(t) = e^{tK}$ for each $t$. This is the uniqueness of the solution of a linear equation. -/
theorem exp_smul_eq_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m] (K : Matrix m m ℝ)
    {R : ℝ → Matrix m m ℝ} (hR : ∀ s, HasDerivAt R (K * R s) s) (h0 : R 0 = 1) (t : ℝ) :
    NormedSpace.exp (t • K) = R t := by
  let Z : ℝ → Matrix m m ℝ := fun s => NormedSpace.exp (s • -K) * R s
  have hZ : ∀ s, HasDerivAt Z 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • -K))
        (NormedSpace.exp (s • -K) * -K) s :=
      hasDerivAt_exp_smul_const (-K) s
    have h2 := HasDerivAt.mul h1 (hR s)
    refine HasDerivAt.congr_deriv h2 ?_
    rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst : Z t = Z 0 :=
    is_const_of_deriv_eq_zero (fun x => (hZ x).differentiableAt) (fun x => (hZ x).deriv) t 0
  have hZ0 : Z 0 = 1 := by simp [Z, h0]
  have hinv : NormedSpace.exp (t • K) * NormedSpace.exp (t • -K) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (t • K))),
      add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • K) = NormedSpace.exp (t • K) * Z t := by rw [hconst, hZ0, mul_one]
    _ = R t := by rw [← mul_assoc, hinv, one_mul]

/-- For a unit vector $\mathbf{n}$, the skew matrix $K = \hat{\mathbf{n}}$ satisfies
$K^3 = -K$. -/
theorem hatMap_cube {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    hatMap n * hatMap n * hatMap n = -hatMap n := by
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  have h : hatMap n * hatMap n * hatMap n =
      -(n 0 * n 0 + n 1 * n 1 + n 2 * n 2) • hatMap n := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hatMap] <;> ring
  rw [h, hn', neg_smul, one_smul]

/-- **Proposition (Rodrigues' formula).** For a unit vector $\mathbf{n}$ and $t \in \mathbb{R}$,
with $K = \hat{\mathbf{n}}$,
$$ \exp(tK) = e^{tK} = I + \sin t \, K + (1 - \cos t) \, K^2 = R(\mathbf{n}, t) . $$
So $\exp \colon \mathfrak{so}(3) \to SO(3)$ is onto, and the one-parameter subgroups of $SO(3)$
are the rotations $t \mapsto R(\mathbf{n}, ct)$ about a fixed axis at a constant speed $c$.

In Lean: the exponential is Mathlib's `NormedSpace.exp` of matrices, and a unit vector is a
vector `n` with `n ⬝ᵥ n = 1`. The proof shows that the right side $R(t)$ satisfies $R' = K R$
and $R(0) = I$, with `exp_smul_eq_of_hasDerivAt`.

Partial: the Lean statement gives the formula. It does not show that $\exp$ is onto $SO(3)$,
and it does not give the one-parameter subgroups of $SO(3)$. -/
@[book "prop:lgp-rodrigues"]
theorem exp_hatMap {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (t : ℝ) :
    NormedSpace.exp (t • hatMap n) =
      1 + Real.sin t • hatMap n + (1 - Real.cos t) • (hatMap n * hatMap n) := by
  set K := hatMap n with hKdef
  have hK3 : K * K * K = -K := hatMap_cube hn
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => 1 + Real.sin s • K + (1 - Real.cos s) • (K * K)
  have hR : ∀ s, HasDerivAt R (Real.cos s • K + Real.sin s • (K * K)) s := by
    intro s
    have h1 := HasDerivAt.smul_const (Real.hasDerivAt_sin s) K
    have h2 := HasDerivAt.smul_const (HasDerivAt.const_sub 1 (Real.hasDerivAt_cos s)) (K * K)
    have h3 := HasDerivAt.add (HasDerivAt.const_add (1 : Matrix (Fin 3) (Fin 3) ℝ) h1) h2
    exact HasDerivAt.congr_deriv h3 (by simp)
  have hKR : ∀ s, K * R s = Real.cos s • K + Real.sin s • (K * K) := by
    intro s
    simp only [R, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hK3]
    module
  exact exp_smul_eq_of_hasDerivAt K (fun s => HasDerivAt.congr_deriv (hR s) (hKR s).symm)
    (by simp [R]) t

/-- **Proposition (determinant and trace).** For each $A \in M(n, \mathbb{R})$,
$$ \det e^A = e^{\operatorname{tr} A} . $$

In Lean: the exponential is Mathlib's `NormedSpace.exp` of real `n × n` matrices. The proof
shows that $g(t) = \det e^{tA}$ satisfies $g' = (\operatorname{tr} A) \, g$ and $g(0) = 1$,
because the derivative of $\det$ at $I$ is the trace. -/
@[book "prop:lgp-det-exp"]
theorem det_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp A).det = Real.exp A.trace := by
  have hent : ∀ i j, Differentiable ℝ fun M : Matrix (Fin n) (Fin n) ℝ => M i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).differentiable
  have hdet : ∀ N : Matrix (Fin n) (Fin n) ℝ,
      DifferentiableAt ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) N := by
    intro N
    simp only [Matrix.det_apply']
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    exact (HasFDerivAt.finsetProd (u := Finset.univ)
      (g := fun i (M : Matrix (Fin n) (Fin n) ℝ) => M (σ i) i)
      fun i _ => (hent (σ i) i N).hasFDerivAt).differentiableAt
  have hD : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) 1 M = M.trace := by
    intro M
    have hline : HasDerivAt (fun r : ℝ => 1 + r • M) M 0 :=
      HasDerivAt.congr_deriv
        (HasDerivAt.const_add 1 (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) M)) (by simp)
    have h1 : HasDerivAt (fun r : ℝ => (1 + r • M).det)
        (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) 1 M) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hdet 1).hasFDerivAt hline (by simp)
    have h2 : HasDerivAt (fun r : ℝ => (1 + r • M).det) M.trace 0 := by
      let p := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
      have e : (fun r : ℝ => (1 + r • M).det) = fun r =>
          (1 + Polynomial.C M.trace * Polynomial.X + p * Polynomial.X ^ 2).eval r := by
        funext r
        rw [Matrix.det_one_add_smul]
        simp [p]
      rw [e]
      refine HasDerivAt.congr_deriv (Polynomial.hasDerivAt _ 0) ?_
      simp
    exact h1.unique h2
  let g : ℝ → ℝ := fun t => (NormedSpace.exp (t • A)).det
  have hg0 : HasDerivAt g A.trace 0 := by
    have he : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
        (NormedSpace.exp ((0 : ℝ) • A) * A) 0 := hasDerivAt_exp_smul_const A 0
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hdet 1).hasFDerivAt he (by simp)
    refine HasDerivAt.congr_deriv h ?_
    simp only [zero_smul, NormedSpace.exp_zero, one_mul]
    exact hD A
  have hmul : ∀ s t, g (s + t) = g s * g t := by
    intro s t
    simp only [g, add_smul]
    rw [Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
      Matrix.det_mul]
  have hg : ∀ t, HasDerivAt g (g t * A.trace) t := by
    intro t
    have h1 : HasDerivAt (fun s => g (s - t)) A.trace t :=
      HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hg0)
    have h2 := HasDerivAt.const_mul (g t) h1
    have e : (fun s => g t * g (s - t)) = g := funext fun s => by rw [← hmul, add_sub_cancel]
    rw [e] at h2
    exact h2
  have hh : ∀ t, HasDerivAt (fun t => g t * Real.exp (-(t * A.trace))) 0 t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (-(t * A.trace)))
        (Real.exp (-(t * A.trace)) * -(1 * A.trace)) t :=
      HasDerivAt.exp (HasDerivAt.neg (HasDerivAt.mul_const (hasDerivAt_id' t) A.trace))
    have h := HasDerivAt.mul (hg t) he
    refine HasDerivAt.congr_deriv h ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt)
    (fun x => (hh x).deriv) 1 0
  simp only [g, one_smul, zero_smul, NormedSpace.exp_zero, Matrix.det_one, one_mul, zero_mul,
    neg_zero, Real.exp_zero, mul_one] at hc
  calc (NormedSpace.exp A).det
      = (NormedSpace.exp A).det * Real.exp (-A.trace) * Real.exp A.trace := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp A.trace := by rw [hc, one_mul]

/-- Let $X$ be a real `2 × 2` matrix with $X^2 = \delta I$. If $c' = \delta s$ and $s' = c$, with
$c(0) = 1$ and $s(0) = 0$, then $e^X = c(1) \, I + s(1) \, X$. -/
theorem exp_of_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} (hXX : X * X = δ • 1)
    {c s : ℝ → ℝ} (hc : ∀ t, HasDerivAt c (δ * s t) t) (hs : ∀ t, HasDerivAt s (c t) t)
    (hc0 : c 0 = 1) (hs0 : s 0 = 0) : NormedSpace.exp X = c 1 • 1 + s 1 • X := by
  have h := exp_smul_eq_of_hasDerivAt X (R := fun t => c t • 1 + s t • X) (fun t => by
    refine HasDerivAt.congr_deriv
      (HasDerivAt.add (HasDerivAt.smul_const (hc t) 1) (HasDerivAt.smul_const (hs t) X)) ?_
    simp only [mul_add, mul_smul_comm, mul_one, hXX]
    module) (by simp [hc0, hs0]) 1
  rwa [one_smul] at h

/-- For each real `2 × 2` matrix $X$ of trace $0$, $\operatorname{tr} e^X \ge -2$, with
equality only if $e^X = -I$. The proof uses $X^2 = -\det X \cdot I$, and the three cases of
the sign of $-\det X$ give $\cos$ and $\sin$, polynomials, or $\cosh$ and $\sinh$. -/
theorem trace_exp_sl2 (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0) :
    -2 ≤ (NormedSpace.exp X).trace ∧ ((NormedSpace.exp X).trace = -2 → NormedSpace.exp X = -1) := by
  have h11 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at hX
    linarith
  have hXX : X * X = (-X.det) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11] <;> ring
  have htr : ∀ a b : ℝ, (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X).trace = 2 * a := by
    intro a b
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX, Matrix.trace_one]
    simp
    ring
  rcases lt_trichotomy (-X.det) 0 with hδ | hδ | hδ
  · set κ := Real.sqrt (-(-X.det)) with hκ
    have hκ0 : 0 < κ := Real.sqrt_pos.2 (by linarith)
    have hκ2 : κ ^ 2 = -(-X.det) := Real.sq_sqrt (by linarith)
    have hc : ∀ t, HasDerivAt (fun t => Real.cos (κ * t))
        (-X.det * (Real.sin (κ * t) / κ)) t := by
      intro t
      refine HasDerivAt.congr_deriv
        (HasDerivAt.cos (HasDerivAt.const_mul κ (hasDerivAt_id' t))) ?_
      field_simp
      linear_combination (-Real.sin (κ * t)) * hκ2
    have hs : ∀ t, HasDerivAt (fun t => Real.sin (κ * t) / κ) (Real.cos (κ * t)) t := by
      intro t
      refine HasDerivAt.congr_deriv
        (HasDerivAt.div_const (HasDerivAt.sin (HasDerivAt.const_mul κ (hasDerivAt_id' t))) κ) ?_
      field_simp
    have he := exp_of_mul_self hXX hc hs (by simp) (by simp)
    rw [he, htr]
    simp only [mul_one]
    refine ⟨by linarith [Real.neg_one_le_cos κ], fun h => ?_⟩
    have hcos : Real.cos κ = -1 := by linarith
    have hsin : Real.sin κ = 0 := by
      have := Real.sin_sq_add_cos_sq κ
      rw [hcos] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    rw [hcos, hsin, zero_div, zero_smul, add_zero, neg_one_smul]
  · have hc : ∀ t, HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-X.det * t) t := fun t => by
      rw [hδ, zero_mul]
      exact hasDerivAt_const t 1
    have he := exp_of_mul_self hXX hc (fun t => hasDerivAt_id' t) rfl rfl
    rw [he, htr]
    exact ⟨by norm_num, fun h => by norm_num at h⟩
  · set κ := Real.sqrt (-X.det) with hκ
    have hκ0 : 0 < κ := Real.sqrt_pos.2 hδ
    have hκ2 : κ ^ 2 = -X.det := Real.sq_sqrt hδ.le
    have hc : ∀ t, HasDerivAt (fun t => Real.cosh (κ * t))
        (-X.det * (Real.sinh (κ * t) / κ)) t := by
      intro t
      refine HasDerivAt.congr_deriv
        (HasDerivAt.cosh (HasDerivAt.const_mul κ (hasDerivAt_id' t))) ?_
      field_simp
      linear_combination Real.sinh (κ * t) * hκ2
    have hs : ∀ t, HasDerivAt (fun t => Real.sinh (κ * t) / κ) (Real.cosh (κ * t)) t := by
      intro t
      refine HasDerivAt.congr_deriv
        (HasDerivAt.div_const (HasDerivAt.sinh (HasDerivAt.const_mul κ (hasDerivAt_id' t))) κ) ?_
      field_simp
    have he := exp_of_mul_self hXX hc hs (by simp) (by simp)
    rw [he, htr]
    simp only [mul_one]
    have := Real.one_le_cosh κ
    exact ⟨by linarith, fun h => by linarith⟩

/-- **Proposition (the exponential map of `SL(2, ℝ)` is not onto).** For each
$X \in \mathfrak{sl}(2, \mathbb{R})$, $\operatorname{tr} e^X \ge -2$, with equality only if
$e^X = -I$. So the matrix
$$ g = \begin{pmatrix} -2 & 0 \\ 0 & -1/2 \end{pmatrix} \in SL(2, \mathbb{R}) $$
is not $\exp(X)$ for any $X \in \mathfrak{sl}(2, \mathbb{R})$.

In Lean: $\mathfrak{sl}(2, \mathbb{R})$ is the set of real `2 × 2` matrices of trace $0$, the
statement $g \in SL(2, \mathbb{R})$ is $\det g = 1$, and the exponential is Mathlib's
`NormedSpace.exp`. -/
@[book "prop:lgp-sl2-not-onto"]
theorem exp_sl2_not_onto :
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 → -2 ≤ (NormedSpace.exp X).trace ∧
      ((NormedSpace.exp X).trace = -2 → NormedSpace.exp X = -1)) ∧
    (!![-2, 0; 0, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 →
        NormedSpace.exp X ≠ !![-2, 0; 0, -1 / 2] := by
  refine ⟨trace_exp_sl2, by simp [Matrix.det_fin_two]; norm_num, fun X hX h => ?_⟩
  have := (trace_exp_sl2 X hX).1
  rw [h, Matrix.trace_fin_two] at this
  norm_num at this

end MatrixExp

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
