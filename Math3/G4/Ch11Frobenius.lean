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
* flat charts;
* the contact planes of `dz - y dx` on `ℝ³`, and the plane field of `jq` and `kq` on `S³`.

The model of the manifold is `EuclideanSpace ℝ (Fin n)`, so that the coordinate vectors of a
chart are the images of the standard basis vectors under the differential of the inverse chart.

Not stated here: integrable distributions are involutive, the criterion of the forms, contact forms
in general, the Frobenius theorem, commuting frames, foliations and leaves, the global Frobenius
theorem, the foliation by spheres, the Kronecker foliation, total equations, parallel parking and
Chow's theorem. The handbook gives the reasons.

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

/-! ### The contact planes -/

/-- The vector field `(-y, 0, 1)` of the contact form `dz - y dx`. -/
noncomputable def contactField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x •
    EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1

/-- The contact form `θ = dz - y dx` on `ℝ³`. -/
noncomputable def contactForm : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  workForm3 contactField

/-- The covector `θ_p`, with `θ_p(v) = v³ - p² v¹`. -/
noncomputable def contactCov (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap -
    p 1 • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap

/-- The value `θ_p(v) = v³ - p² v¹` of the contact form. -/
theorem contactForm_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    contactForm p ![v] = contactCov p v := by
  simp [contactForm, workForm3, dx3, contactField, contactCov, Fin.sum_univ_three]
  ring

/-- The contact planes `ker θ_p`. -/
noncomputable def contactPlanes (p : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (TangentSpace (𝓡 3) p) :=
  LinearMap.ker (contactCov p)

/-- The field `X = ∂/∂x + y ∂/∂z` of the frame of the contact planes. -/
noncomputable def contactFrameX (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1 +
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q •
      EuclideanSpace.single 2 1

/-- The field `Y = ∂/∂y` of the frame of the contact planes. -/
noncomputable def contactFrameY (_ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 1 1

/-- **The contact planes.** The $1$-form $\theta = dz - y \, dx$ on $\mathbb{R}^3$ is a contact
form, with $\theta \wedge d\theta = dx \wedge dy \wedge dz$. So $\ker\theta$ is not involutive,
and no surface is tangent to it near any point. The plane field $\mathcal{H}$ of the example of
the four fields on $S^3$ is not involutive either.

In Lean: `contactForm` is `θ`, the work form of the field `(-y, 0, 1)`. Its derivative is the flux
form of `e₃`, that is `dx ∧ dy`. The value of `θ ∧ dθ` on `u, v, w` is the alternating sum in
the second part, and it equals the determinant `volForm3 ![u, v, w]`. The field of the planes
`ker θ_p` is not involutive. The plane field on `S³` is in `s3_planes`.

Partial: The claim that no surface is tangent to `ker θ` near a point is not proved here. It needs
the result that an integrable distribution is involutive, which this library does not state
yet. -/
@[book "prop:frb-contact"]
theorem contact_planes (x : EuclideanSpace ℝ (Fin 3)) :
    extDeriv contactForm x = fluxForm3 (fun _ => EuclideanSpace.single 2 1) x ∧
    (∀ u v w : EuclideanSpace ℝ (Fin 3),
      contactForm x ![u] * extDeriv contactForm x ![v, w] -
        contactForm x ![v] * extDeriv contactForm x ![u, w] +
        contactForm x ![w] * extDeriv contactForm x ![u, v] = volForm3 ![u, v, w]) ∧
    ¬IsInvolutive (I := 𝓡 3) contactPlanes := by
  have hF : ∀ y, HasFDerivAt contactField
      ((-(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1)) y := fun y => by
    have hL := (-(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt
      (x := y)
    exact (hL.smul_const _).add_const _
  have hd : extDeriv contactForm x = fluxForm3 (fun _ => EuclideanSpace.single 2 1) x := by
    rw [contactForm, (grad_curl_div (fun _ => 0) contactField x).2.1 (hF x).differentiableAt]
    congr 1
    funext y
    ext i
    fin_cases i <;> simp [curl3, pd3, (hF y).fderiv]
  refine ⟨hd, fun u v w => ?_, fun h => ?_⟩
  · rw [hd]
    simp [contactForm_apply, contactCov, fluxForm3, volForm3_apply]
    ring
  · have hX : ContDiff ℝ ∞ contactFrameY := contDiff_const
    have hYd : ∀ q, HasFDerivAt contactFrameX
        ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 2 1)) q := fun q => by
      unfold contactFrameX
      have hL := (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := q)
      exact (hL.smul_const _).const_add _
    have hY : ContDiff ℝ ∞ contactFrameX := by
      unfold contactFrameX
      fun_prop
    have h0 := h univ _ _ isOpen_univ
      (contMDiffOn_univ.2 (contMDiff_vectorSpace_iff_contDiff.2 hX))
      (contMDiffOn_univ.2 (contMDiff_vectorSpace_iff_contDiff.2 hY))
      (fun q _ => by
        change _ ∈ LinearMap.ker (contactCov q)
        rw [LinearMap.mem_ker]
        simp [contactCov, contactFrameY])
      (fun q _ => by
        change _ ∈ LinearMap.ker (contactCov q)
        rw [LinearMap.mem_ker]
        simp [contactCov, contactFrameX]) 0 (mem_univ _)
    have h1 := VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 3)) (V := contactFrameY) (W := contactFrameX) (s := univ)
    have h2 : VectorField.lieBracketWithin ℝ contactFrameY contactFrameX univ 0 ∈
        LinearMap.ker (contactCov 0) := (congrFun h1 0) ▸ h0
    have hXd : fderiv ℝ contactFrameY 0 = 0 :=
      (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) _).fderiv
    rw [LinearMap.mem_ker] at h2
    simp [VectorField.lieBracketWithin, fderivWithin_univ, (hYd 0).fderiv, hXd, contactCov,
      contactFrameY] at h2

/-- The field `X₁(q) = iq` on `ℝ⁴`, the product of quaternions. -/
noncomputable def s3Field1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 1, x 0, -x 3, x 2]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

/-- The field `X₂(q) = jq` on `ℝ⁴`, the product of quaternions. -/
noncomputable def s3Field2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 2, x 3, x 0, -x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

/-- The field `X₃(q) = kq` on `ℝ⁴`, the product of quaternions. -/
noncomputable def s3Field3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 3, -x 2, x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

/-- **The contact planes (the sphere).** The plane field $\mathcal{H}$ of the example of the four
fields on $S^3$ is not involutive.

In Lean: the fields `X₁(q) = iq`, `X₂(q) = jq` and `X₃(q) = kq` are linear fields on `ℝ⁴`, and
`H_q` is the span of `X₂(q)` and `X₃(q)`. At each unit vector `q` the bracket `[X₂, X₃](q)` is
`-2 X₁(q)`, and it is not in `H_q`.

Partial: The fields and their bracket are taken on `ℝ⁴`, where they are defined. The plane field
is not stated as a distribution on the manifold `S³`. -/
@[book "prop:frb-contact"]
theorem s3_planes {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    VectorField.lieBracket ℝ s3Field2 s3Field3 q = -2 • s3Field1 q ∧
    VectorField.lieBracket ℝ s3Field2 s3Field3 q ∉ Submodule.span ℝ {s3Field2 q, s3Field3 q} := by
  have hb : VectorField.lieBracket ℝ s3Field2 s3Field3 q = -2 • s3Field1 q := by
    simp only [VectorField.lieBracket, ContinuousLinearMap.fderiv]
    ext i
    fin_cases i <;> simp [s3Field1, s3Field2, s3Field3] <;> ring
  refine ⟨hb, fun hm => ?_⟩
  rw [hb] at hm
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hm
  have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) hab
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) hab
  have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) hab
  have e3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) hab
  simp only [Fin.isValue, s3Field2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, s3Field3, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    mul_neg, Int.reduceNeg, s3Field1, neg_smul, PiLp.neg_apply, smul_neg, zsmul_eq_mul,
    Int.cast_ofNat, neg_neg, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
  have hn : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq q
    rw [hq, PiLp.inner_apply, Fin.sum_univ_four] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linear_combination h
  have h10 : (1 : ℝ) = 0 := by
    linear_combination (1 / 2) * (-q 1 * e0 + q 0 * e1 - q 3 * e2 + q 2 * e3) - hn
  exact one_ne_zero h10

end Math3.G4
