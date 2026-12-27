/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.G4.Ch06VectorBundles

/-!
# G4 Manifolds, Chapter 7: Tensors and the Lie derivative

This file states the chapter on covector fields, tensor fields and Riemannian metrics. It covers:

* covector fields and their line integrals;
* covariant tensor fields, smooth and symmetric ones;
* Riemannian metrics and Riemannian manifolds;
* the round metric of `S²` in the stereographic chart;
* the length of a piecewise smooth curve and the Riemannian distance;
* isometries and local isometries;
* the Riemannian gradient of a function;
* the gradient as an orthogonal projection, and the gradient of the height on `S²`.

A covector at `p` is a continuous linear map `TangentSpace I p →L[ℝ] ℝ`, and the cotangent bundle
is Mathlib's bundle of these maps, with the model fibre `E →L[ℝ] ℝ`.

Not stated here: the angle form, the change of the components of a tensor, the induced metric, the
existence of Riemannian metrics, the distance as a metric for the topology, the Lie derivative and
its formulas, the Lie derivative of a vector field as the bracket, the product rule, the Lie
derivative and `d`, the derivative along a flow, the invariance of a tensor under a flow, Killing
fields and the Killing fields of the plane and of the sphere. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch07TensorsLieDerivative`.
-/

namespace Math3.G4

open Set Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Covector fields -/

/-- **Covector field.** Let $M$ be a smooth manifold. A covector field on $M$ is a section
$\omega$ of the cotangent bundle $T^*M$: it assigns to each point $p$ a covector
$\omega_p \in T_p^*M$. It is a smooth covector field when $\omega \colon M \to T^*M$ is smooth.

In Lean: `θ p` is a continuous linear map from `TangentSpace I p` to `ℝ`. The field is smooth when
the map `p ↦ (p, θ p)` into Mathlib's bundle of these maps is smooth. -/
@[book "def:tlie-covector-field"]
def IsSmoothCovectorField (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (θ : Π p : M, TangentSpace I p →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) p (θ p))

/-- **Covector field.** The smooth covector fields on $M$ form a vector space
$\mathfrak{X}^*(M)$.

In Lean: Mathlib's type of the smooth sections of the cotangent bundle, with its structure of a
vector space over `ℝ`. -/
@[book "def:tlie-covector-field"]
abbrev SmoothCovectorField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Cₛ^∞⟮I; E →L[ℝ] ℝ, fun p : M ↦ TangentSpace I p →L[ℝ] ℝ⟯

/-- **Line integral of a covector field.** Let $\omega$ be a smooth covector field on $M$, and let
$\gamma \colon [a, b] \to M$ be piecewise smooth with the partition $t_0 < \dots < t_k$. The line
integral of $\omega$ along $\gamma$ is
$\int_\gamma \omega = \sum_{m=1}^k \int_{t_{m-1}}^{t_m} \omega_{\gamma(t)}(\gamma'(t)) \, dt$.

In Lean: one integral over `[a, b]`, with the velocity `mfderiv 𝓘(ℝ, ℝ) I γ t 1`. At the finitely
many corners of `γ` the derivative does not exist and Mathlib's `mfderiv` is `0`. These points do
not change the integral, so it is the sum of the integrals over the pieces. -/
@[book "def:tlie-line-integral"]
noncomputable def lineIntegral (I : ModelWithCorners ℝ E H)
    (θ : Π p : M, TangentSpace I p →L[ℝ] ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, θ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))

/-! ### Tensor fields -/

/-- **Tensor field.** A covariant tensor field of order $k$ on $M$ is a section $A$ of
$T^kT^*M$: it assigns to each point $p$ a $k$-tensor $A_p$ on $T_pM$.

In Lean: `A p` is a continuous `k`-linear map from `TangentSpace I p` to `ℝ`. -/
@[book "def:tlie-tensor-field"]
abbrev TensorField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (k : ℕ) : Type _ :=
  Π p : M, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I p) ℝ

/-- **Tensor field.** A tensor field $A$ is smooth when it is smooth as a map
$M \to T^kT^*M$.

In Lean: the test by vector fields. For all smooth vector fields `X₁, …, X_k` the function
`p ↦ A_p (X₁ p, …, X_k p)` is smooth.

Partial: The equivalence of this test with the smoothness of `A` as a map into the bundle
`T^k T^*M` is not proved here, since Mathlib has no bundle of `k`-linear maps. -/
@[book "def:tlie-tensor-field"]
def TensorField.IsSmooth [IsManifold I 1 M] {k : ℕ} (A : TensorField I M k) : Prop :=
  ∀ X : Fin k → Π p : M, TangentSpace I p, (∀ i, IsSmoothVectorField I (X i)) →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p ↦ A p (fun i ↦ X i p))

/-- **Tensor field.** A tensor field $A$ is symmetric when each $A_p$ is symmetric. -/
@[book "def:tlie-tensor-field"]
def TensorField.IsSymmetric {k : ℕ} (A : TensorField I M k) : Prop :=
  ∀ (p : M) (v : Fin k → TangentSpace I p) (σ : Equiv.Perm (Fin k)), A p (v ∘ σ) = A p v

/-! ### Riemannian metrics -/

/-- **Riemannian metric.** A Riemannian metric on a smooth manifold $M$ is a smooth symmetric
covariant $2$-tensor field $g$ on $M$ that is positive definite at each point: $g_p(v, v) > 0$ for
each $p \in M$ and each $v \ne 0$ in $T_pM$.

In Lean: `inner p` is a continuous bilinear form on `TangentSpace I p`, and the map
`p ↦ (p, inner p)` into Mathlib's bundle of these forms is smooth. Mathlib's
`ContMDiffRiemannianMetric` has the same fields and one more, `isVonNBounded`, which asks that the
inner product gives the topology of the fibre; it holds by itself in finite dimension. -/
@[book "def:tlie-riemannian-metric"]
structure RiemannianMetricOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The inner product on the tangent space at `p`. -/
  inner (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  /-- The inner product is symmetric. -/
  symm (p : M) (v w : TangentSpace I p) : inner p v w = inner p w v
  /-- The inner product is positive definite. -/
  pos (p : M) (v : TangentSpace I p) (hv : v ≠ 0) : 0 < inner p v v
  /-- The inner product depends smoothly on the point. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (inner p))

/-- **Riemannian manifold.** A Riemannian manifold is a pair $(M, g)$ of a smooth manifold $M$ and
a Riemannian metric $g$ on $M$.

In Lean: the structure of a Riemannian manifold on the type `M`, with the proof that `M` is a
smooth manifold and the metric `g`. -/
@[book "def:tlie-riemannian-manifold"]
structure RiemannianManifold (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- `M` is a smooth manifold. -/
  isSmoothManifold : IsSmoothManifold I M
  /-- The Riemannian metric. -/
  metric : RiemannianMetricOn I M

/-! ### The round metric in the stereographic chart -/

/-- The inverse
$\varphi_N^{-1}(u, v) = (2u, \ 2v, \ u^2 + v^2 - 1) / (1 + u^2 + v^2)$ of the stereographic
chart $\varphi_N(x, y, z) = (x, y)/(1 - z)$ of $S^2$, as a map into $\mathbb{R}^3$. -/
noncomputable def stereoInv (u v : ℝ) : Fin 3 → ℝ :=
  ![2 * u / (1 + u ^ 2 + v ^ 2), 2 * v / (1 + u ^ 2 + v ^ 2),
    (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2)]

/-- **The round metric in the stereographic chart.** In the stereographic chart $\varphi_N$, with
the coordinates $(u, v)$, the round metric of $S^2$ is
$g = 4 \, (du^2 + dv^2) / (1 + u^2 + v^2)^2$.

In Lean: the round metric is the metric that $S^2$ gets from $\mathbb{R}^3$. So in the chart its
components are $g_{ij} = \partial_i \sigma \cdot \partial_j \sigma$, where
$\sigma = \varphi_N^{-1}$ is `stereoInv`. The statement says that `σ (u, v)` lies on the sphere
and is not the north pole, that $\varphi_N(\sigma(u, v)) = (u, v)$, and that the partial
derivatives `σu` and `σv` of `σ` at `(u, v)` have the dot products
$g_{11} = g_{22} = 4/(1 + u^2 + v^2)^2$ and $g_{12} = 0$.

Partial: The metric as a Riemannian metric on Mathlib's sphere, and the stereographic chart as a
chart of this sphere, are left out. -/
@[book "prop:tlie-round-metric"]
theorem round_metric_stereographic (u v : ℝ) :
    ∑ i, stereoInv u v i ^ 2 = 1 ∧ stereoInv u v 2 ≠ 1 ∧
      stereoInv u v 0 / (1 - stereoInv u v 2) = u ∧
      stereoInv u v 1 / (1 - stereoInv u v 2) = v ∧
      ∃ σu σv : Fin 3 → ℝ, HasDerivAt (fun s => stereoInv s v) σu u ∧
        HasDerivAt (fun t => stereoInv u t) σv v ∧
        σu ⬝ᵥ σu = 4 / (1 + u ^ 2 + v ^ 2) ^ 2 ∧ σu ⬝ᵥ σv = 0 ∧
        σv ⬝ᵥ σv = 4 / (1 + u ^ 2 + v ^ 2) ^ 2 := by
  have hs : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have hs' := hs.ne'
  have h2 : 1 - stereoInv u v 2 = 2 / (1 + u ^ 2 + v ^ 2) := by
    simp only [stereoInv, Matrix.cons_val]
    field_simp
    ring
  have hp : ∀ w : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * w) w := fun w =>
    HasDerivAt.congr_deriv (hasDerivAt_pow 2 w) (by norm_num)
  have hDu : HasDerivAt (fun s => 1 + s ^ 2 + v ^ 2) (2 * u) u :=
    HasDerivAt.congr_deriv
      (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const u 1) (hp u)) (hasDerivAt_const u (v ^ 2)))
      (by ring)
  have hDv : HasDerivAt (fun t => 1 + u ^ 2 + t ^ 2) (2 * v) v :=
    HasDerivAt.congr_deriv (HasDerivAt.add (hasDerivAt_const v (1 + u ^ 2)) (hp v)) (by ring)
  have hNu : HasDerivAt (fun s => s ^ 2 + v ^ 2 - 1) (2 * u) u :=
    HasDerivAt.congr_deriv
      (HasDerivAt.sub (HasDerivAt.add (hp u) (hasDerivAt_const u (v ^ 2))) (hasDerivAt_const u 1))
      (by ring)
  have hNv : HasDerivAt (fun t => u ^ 2 + t ^ 2 - 1) (2 * v) v :=
    HasDerivAt.congr_deriv
      (HasDerivAt.sub (HasDerivAt.add (hasDerivAt_const v (u ^ 2)) (hp v)) (hasDerivAt_const v 1))
      (by ring)
  refine ⟨?_, ?_, ?_, ?_, ![2 * (1 + v ^ 2 - u ^ 2) / (1 + u ^ 2 + v ^ 2) ^ 2,
      -4 * u * v / (1 + u ^ 2 + v ^ 2) ^ 2, 4 * u / (1 + u ^ 2 + v ^ 2) ^ 2],
    ![-4 * u * v / (1 + u ^ 2 + v ^ 2) ^ 2, 2 * (1 + u ^ 2 - v ^ 2) / (1 + u ^ 2 + v ^ 2) ^ 2,
      4 * v / (1 + u ^ 2 + v ^ 2) ^ 2], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stereoInv, Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    ring
  · rw [ne_eq, ← sub_eq_zero, ← neg_eq_zero, neg_sub, h2]
    positivity
  · rw [h2]
    simp only [stereoInv, Matrix.cons_val]
    field_simp
  · rw [h2]
    simp only [stereoInv, Matrix.cons_val]
    field_simp
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s => 2 * s / (1 + s ^ 2 + v ^ 2))
        (2 * (1 + v ^ 2 - u ^ 2) / (1 + u ^ 2 + v ^ 2) ^ 2) u
      have h := HasDerivAt.div (HasDerivAt.const_mul 2 (hasDerivAt_id' u)) hDu hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
    · change HasDerivAt (fun s => 2 * v / (1 + s ^ 2 + v ^ 2))
        (-4 * u * v / (1 + u ^ 2 + v ^ 2) ^ 2) u
      have h := HasDerivAt.div (hasDerivAt_const u (2 * v)) hDu hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
    · change HasDerivAt (fun s => (s ^ 2 + v ^ 2 - 1) / (1 + s ^ 2 + v ^ 2))
        (4 * u / (1 + u ^ 2 + v ^ 2) ^ 2) u
      have h := HasDerivAt.div hNu hDu hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun t => 2 * u / (1 + u ^ 2 + t ^ 2))
        (-4 * u * v / (1 + u ^ 2 + v ^ 2) ^ 2) v
      have h := HasDerivAt.div (hasDerivAt_const v (2 * u)) hDv hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
    · change HasDerivAt (fun t => 2 * t / (1 + u ^ 2 + t ^ 2))
        (2 * (1 + u ^ 2 - v ^ 2) / (1 + u ^ 2 + v ^ 2) ^ 2) v
      have h := HasDerivAt.div (HasDerivAt.const_mul 2 (hasDerivAt_id' v)) hDv hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
    · change HasDerivAt (fun t => (u ^ 2 + t ^ 2 - 1) / (1 + u ^ 2 + t ^ 2))
        (4 * v / (1 + u ^ 2 + v ^ 2) ^ 2) v
      have h := HasDerivAt.div hNv hDv hs'
      refine HasDerivAt.congr_deriv h ?_
      ring
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    ring
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    ring
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    ring

/-! ### Length and distance -/

/-- **Length of a curve.** Let $(M, g)$ be a Riemannian manifold, and let
$\gamma \colon [a, b] \to M$ be piecewise smooth. Its length is
$L_g(\gamma) = \int_a^b \lvert \gamma'(t) \rvert_g \, dt$, the sum of the integrals over the
intervals of a partition on which $\gamma$ is smooth.

In Lean: one integral over `[a, b]` of the norm `√(g(γ'(t), γ'(t)))`. At the finitely many corners
of `γ` the derivative `mfderiv` is `0`, which does not change the integral. Mathlib's
`Manifold.pathELength` is the same integral for a norm on the tangent spaces. -/
@[book "def:tlie-length"]
noncomputable def curveLength [IsManifold I ∞ M] (g : RiemannianMetricOn I M) (γ : ℝ → M)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))

/-- A piecewise smooth curve on `[a, b]`: it is continuous, and smooth on each interval of a finite
partition of `[a, b]`. -/
def IsPiecewiseSmoothCurve (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ ∃ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t ∧ t 0 = a ∧
    t (Fin.last n) = b ∧ ∀ i : Fin n, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (t i.castSucc) (t i.succ))

/-- **Riemannian distance.** Let $(M, g)$ be a connected Riemannian manifold. The Riemannian
distance of $p, q \in M$ is
$d_g(p, q) = \inf \{ L_g(\gamma) : \gamma \text{ is a piecewise smooth curve from } p
\text{ to } q \}$.

In Lean: the infimum of the set of these lengths in `ℝ`. Mathlib's `Manifold.riemannianEDist` is
an infimum over the `C^1` paths. -/
@[book "def:tlie-riemannian-distance"]
noncomputable def riemannianDistance [IsManifold I ∞ M] (g : RiemannianMetricOn I M) (p q : M) :
    ℝ :=
  sInf {L | ∃ (γ : ℝ → M) (a b : ℝ), IsPiecewiseSmoothCurve I γ a b ∧ γ a = p ∧ γ b = q ∧
    L = curveLength g γ a b}

/-! ### Isometries and the gradient -/

/-- **Isometry.** Let $(M, g)$ and $(N, h)$ be Riemannian manifolds. An isometry is a
diffeomorphism $F \colon M \to N$ with $F^*h = g$, so that
$\langle dF_p v, dF_p w \rangle_h = \langle v, w \rangle_g$ for all $p$ and all
$v, w \in T_pM$.

In Lean: the second form, for a Mathlib diffeomorphism `F : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
@[book "def:tlie-isometry"]
def IsRiemannianIsometry [IsManifold I ∞ M] [IsManifold I' ∞ M'] (g : RiemannianMetricOn I M)
    (h : RiemannianMetricOn I' M') (F : M ≃ₘ^∞⟮I, I'⟯ M') : Prop :=
  ∀ (p : M) (v w : TangentSpace I p),
    h.inner (F p) (mfderiv I I' F p v) (mfderiv I I' F p w) = g.inner p v w

/-- **Isometry.** A local diffeomorphism with $F^*h = g$ is a local isometry.

In Lean: Mathlib's `IsLocalDiffeomorph I I' ∞ F`. -/
@[book "def:tlie-isometry"]
def IsLocalIsometry [IsManifold I ∞ M] [IsManifold I' ∞ M'] (g : RiemannianMetricOn I M)
    (h : RiemannianMetricOn I' M') (F : M → M') : Prop :=
  IsLocalDiffeomorph I I' ∞ F ∧ ∀ (p : M) (v w : TangentSpace I p),
    h.inner (F p) (mfderiv I I' F p v) (mfderiv I I' F p w) = g.inner p v w

/-- The metric at `p` as a bilinear form on the tangent space. -/
noncomputable def RiemannianMetricOn.bilin [IsManifold I ∞ M] (g : RiemannianMetricOn I M) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace I p) :=
  (ContinuousLinearMap.coeLM ℝ).comp (g.inner p).toLinearMap

/-- The metric at `p` is nondegenerate. -/
theorem RiemannianMetricOn.bilin_nondegenerate [IsManifold I ∞ M] (g : RiemannianMetricOn I M)
    (p : M) : (g.bilin p).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra h
    exact (g.pos p x h).ne' (hx x)
  · by_contra h
    exact (g.pos p y h).ne' (hy y)

/-- **Gradient.** Let $(M, g)$ be a Riemannian manifold and $f \in C^\infty(M)$. The Riemannian
gradient of $f$ is the smooth vector field $\operatorname{grad} f = (df)^\sharp$. So at each point
$p$, $\langle \operatorname{grad} f(p), v \rangle_g = df_p(v) = v f$ for all $v \in T_pM$.

In Lean: the map `♯` at `p` is the inverse of the map from `T_pM` to its dual given by the
nondegenerate form `g_p`, Mathlib's `LinearMap.BilinForm.toDual`. The equation is
`gradient_inner`.

Partial: The smoothness of the vector field `grad f` is not proved here. -/
@[book "def:tlie-gradient"]
noncomputable def gradient [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g : RiemannianMetricOn I M)
    (f : M → ℝ) : Π p : M, TangentSpace I p :=
  fun p ↦
    let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
    ((g.bilin p).toDual (g.bilin_nondegenerate p)).symm
      ((mfderiv I 𝓘(ℝ, ℝ) f p).toLinearMap : Module.Dual ℝ (TangentSpace I p))

/-- The gradient satisfies `⟨grad f(p), v⟩_g = df_p(v)`. -/
theorem gradient_inner [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g : RiemannianMetricOn I M)
    (f : M → ℝ) (p : M) (v : TangentSpace I p) :
    g.inner p (gradient g f p) v = mfderiv I 𝓘(ℝ, ℝ) f p v :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := g.bilin p) _ v

/-! ### The gradient on a submanifold -/

/-- The field `e₃ - z p` on `ℝ³`, where `z = p 2` is the height of `p`. -/
noncomputable def heightGradient (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1 - p 2 • p

/-- **The gradient of the height on the sphere.** Let $M \subseteq \mathbb{R}^N$ be an embedded
submanifold with the induced metric, and let $f = F|_M$ for a smooth function $F$ on an open set
of $\mathbb{R}^N$ that contains $M$. Then $\operatorname{grad} f(p)$ is the orthogonal projection
of $\nabla F(p)$ onto $T_pM$. For the height $h(x, y, z) = z$ on the round $S^2$,
$\operatorname{grad} h(p) = \mathbf{e}_3 - z \, p$, with $p = (x, y, z)$. This field is $0$ only
at the poles. At every other point it is tangent to the meridian through $p$, it points to the
north pole, and it has the length $\sqrt{1 - z^2}$.

In Lean: the first part says that a vector `g` of the subspace `T` with
`⟨g, v⟩ = ⟨∇F(p), v⟩` for all `v ∈ T` is the orthogonal projection of `G = ∇F(p)` onto `T`, and
the converse. The second part is for a unit vector `p` of `ℝ³`: the projection of `e₃` onto
`p^⊥` is `e₃ - z p`, its product with each `v ⊥ p` is `dh(v) = v³`, it is `0` only for `z = ±1`,
it has the length `√(1 - z²)`, its product with `e₃` is `1 - z²`, and it lies in the plane of
`p` and `e₃`, which cuts `S²` in the meridian through `p`.

Partial: The induced metric of an embedded submanifold is not defined here. The tangent space
`T_pM` is a subspace `T` of `ℝ^N`, the vector `G` is `∇F(p)`, and the gradient is given by its
property `⟨grad f(p), v⟩ = df_p(v) = ∇F(p) · v` for `v ∈ T`. -/
@[book "prop:tlie-gradient-height"]
theorem gradient_height {N : ℕ} (T : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (G g : EuclideanSpace ℝ (Fin N)) :
    ((g ∈ T ∧ ∀ v ∈ T, inner ℝ g v = inner ℝ G v) ↔ g = T.starProjection G) ∧
    ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
      (ℝ ∙ p)ᗮ.starProjection (EuclideanSpace.single 2 1) = heightGradient p ∧
      (∀ v, inner ℝ p v = 0 → inner ℝ (heightGradient p) v = v 2) ∧
      (heightGradient p = 0 ↔ p 2 = 1 ∨ p 2 = -1) ∧
      ‖heightGradient p‖ = Real.sqrt (1 - p 2 ^ 2) ∧
      inner ℝ (heightGradient p) (EuclideanSpace.single 2 1) = 1 - p 2 ^ 2 ∧
      heightGradient p ∈ Submodule.span ℝ {p, EuclideanSpace.single 2 1} := by
  refine ⟨⟨fun ⟨hg, h⟩ => ?_, ?_⟩, fun p hp => ?_⟩
  · refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg fun w hw => ?_).symm
    rw [inner_sub_left, h w hw, sub_self]
  · rintro rfl
    refine ⟨Submodule.starProjection_apply_mem _ _, fun v hv => ?_⟩
    have := Submodule.starProjection_inner_eq_zero G v hv
    rw [inner_sub_left, sub_eq_zero] at this
    exact this.symm
  set e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he3
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have he3p : inner ℝ e3 p = p 2 := by simp [he3, EuclideanSpace.inner_single_left]
  have he3v : ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ v e3 = v 2 := fun v => by
    simp [he3, EuclideanSpace.inner_single_right]
  have hee : ‖e3‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, he3v, he3]
    simp
  have hnorm2 : ‖heightGradient p‖ ^ 2 = 1 - p 2 ^ 2 := by
    rw [heightGradient, ← he3, norm_sub_sq_real, norm_smul, inner_smul_right, he3p, hp, hee,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have horth : ∀ v, inner ℝ p v = 0 → inner ℝ (heightGradient p) v = v 2 := fun v hv => by
    rw [heightGradient, ← he3, inner_sub_left, inner_smul_left, hv, real_inner_comm, he3v]
    simp
  refine ⟨?_, horth, ?_, ?_, ?_, ?_⟩
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, heightGradient, ← he3,
        inner_sub_right, inner_smul_right, hpp, real_inner_comm, he3p]
      ring
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
      rw [heightGradient, ← he3, sub_sub_cancel, inner_smul_left, hw]
      simp
  · rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, hnorm2]
    constructor
    · intro h
      have : (p 2 - 1) * (p 2 + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num
  · rw [← hnorm2, Real.sqrt_sq (norm_nonneg _)]
  · rw [heightGradient, ← he3, inner_sub_left, inner_smul_left, he3v, he3v, he3]
    simp
    ring
  · rw [heightGradient]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

end Math3.G4
