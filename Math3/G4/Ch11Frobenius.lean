/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.G4.Ch10DeRham

/-!
# G4 Manifolds, Chapter 11: Distributions and the Frobenius theorem

This file states the definitions of the chapter on distributions. It covers:

* distributions of rank `k`, their local frames and the vector fields that lie in them;
* integral manifolds and integrable distributions;
* involutive distributions;
* flat charts.

The model of the manifold is `EuclideanSpace ℝ (Fin n)`, so that the coordinate vectors of a
chart are the images of the standard basis vectors under the differential of the inverse chart.

Not stated here: integrable distributions are involutive, the criterion of the forms, contact
forms and the contact planes, the Frobenius theorem, commuting frames, foliations and leaves, the
global Frobenius theorem, the foliation by spheres, the Kronecker foliation, total equations,
parallel parking and Chow's theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch11Frobenius`.
-/

namespace Math3.G4

open Set
open scoped Manifold ContDiff

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}

/-- **Distribution.** Let $M$ be a smooth manifold of dimension $n$, and let $1 \le k \le n$. A
distribution on $M$ of rank $k$ is a choice of a linear subspace $\mathcal{D}_p \subseteq T_pM$
of dimension $k$ at each $p \in M$, which is smooth in this sense. Each point of $M$ has a
neighbourhood $U$ with smooth vector fields $X_1, \dots, X_k$ on $U$ that are a basis of
$\mathcal{D}_q$ at each $q \in U$.

In Lean: `D p` is a submodule of `TangentSpace I p`. The fields `X i` are smooth on the open set
`U`, and at each `q ∈ U` they are linearly independent and span `D q`, so `D q` has the
dimension `k`. -/
@[book "def:frb-distribution"]
def IsDistribution [IsManifold I 1 M] (k : ℕ) (D : Π p : M, Submodule ℝ (TangentSpace I p)) :
    Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ X : Fin k → Π q : M, TangentSpace I q,
    (∀ i, ContMDiffOn I I.tangent ∞ (fun q ↦ (⟨q, X i q⟩ : TangentBundle I M)) U) ∧
    ∀ q ∈ U, LinearIndependent ℝ (fun i ↦ X i q) ∧ Submodule.span ℝ (range fun i ↦ X i q) = D q

/-- **Distribution.** A vector field $X$ on an open set $U$ lies in $\mathcal{D}$ when
$X_q \in \mathcal{D}_q$ for each $q \in U$. -/
@[book "def:frb-distribution"]
def LiesIn (D : Π p : M, Submodule ℝ (TangentSpace I p)) (X : Π p : M, TangentSpace I p)
    (U : Set M) : Prop :=
  ∀ q ∈ U, X q ∈ D q

/-- **Integral manifold.** Let $\mathcal{D}$ be a distribution on $M$. An integral manifold of
$\mathcal{D}$ is an immersed submanifold $S \subseteq M$ with $T_pS = \mathcal{D}_p$ at each
$p \in S$.

In Lean: `S` is an immersed submanifold in the sense of `IsImmersedSubmanifold`, and the tangent
space `T_pS` is the range of the differential of the inclusion at `p`. -/
@[book "def:frb-integral-manifold"]
def IsIntegralManifold (D : Π p : M, Submodule ℝ (TangentSpace I p)) (S : Set M)
    [TopologicalSpace S] [ChartedSpace H' S] : Prop :=
  IsImmersedSubmanifold (I := I) (I' := I') S ∧
    ∀ p : S, LinearMap.range (mfderiv I' I (Subtype.val : S → M) p).toLinearMap = D p

/-- **Integrable distribution.** A distribution $\mathcal{D}$ on $M$ is an integrable
distribution when each point of $M$ lies in an integral manifold of $\mathcal{D}$.

In Lean: the integral manifold through `p` has a topology and an atlas modelled on `ℝ^k`, where
`k` is the rank of `D`. -/
@[book "def:frb-integrable"]
def IsIntegrable (k : ℕ) (D : Π p : M, Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ p : M, ∃ (S : Set M) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) S),
    p ∈ S ∧ IsIntegralManifold (I' := 𝓡 k) D S

/-- **Involutive distribution.** A distribution $\mathcal{D}$ on $M$ is involutive when for each
open set $U$ and any two fields $X$, $Y$ that lie in $\mathcal{D}$ on $U$, the bracket $[X, Y]$
lies in $\mathcal{D}$ on $U$.

In Lean: the fields are smooth on `U`, and the bracket is Mathlib's `VectorField.mlieBracket`. -/
@[book "def:frb-involutive"]
def IsInvolutive [IsManifold I 1 M] (D : Π p : M, Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ (U : Set M) (X Y : Π p : M, TangentSpace I p), IsOpen U →
    ContMDiffOn I I.tangent ∞ (fun q ↦ (⟨q, X q⟩ : TangentBundle I M)) U →
    ContMDiffOn I I.tangent ∞ (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) U →
    LiesIn D X U → LiesIn D Y U → LiesIn D (VectorField.mlieBracket I X Y) U

/-- The coordinate vector `∂/∂x^i` at `q` of the chart `e`: the image of the standard basis
vector `eᵢ` under the differential of the inverse chart at the point `e(q)`. -/
noncomputable def chartCoordinateVector (e : OpenPartialHomeomorph M H) (q : M) (i : Fin n) :
    TangentSpace I q :=
  mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (e.extend I).symm (range I) (e.extend I q)
    (EuclideanSpace.single i 1)

/-- **Flat chart.** Let $\mathcal{D}$ be a distribution of rank $k$ on $M$. A chart
$(U, (x^i))$ is flat for $\mathcal{D}$ when $\mathcal{D}_q$ is spanned by
$\partial/\partial x^1, \dots, \partial/\partial x^k$ at $q$, for each $q \in U$.

In Lean: the chart `e` is a chart of the maximal smooth atlas, and the first `k` coordinate
vectors are those with the indices `Fin.castLE hk i`. -/
@[book "def:frb-flat-chart"]
def IsFlatChart [IsManifold I ∞ M] {k : ℕ} (hk : k ≤ n)
    (D : Π p : M, Submodule ℝ (TangentSpace I p)) (e : OpenPartialHomeomorph M H) : Prop :=
  e ∈ IsManifold.maximalAtlas I ∞ M ∧ ∀ q ∈ e.source,
    D q = Submodule.span ℝ (range fun i : Fin k ↦ chartCoordinateVector e q (Fin.castLE hk i))

end Math3.G4
