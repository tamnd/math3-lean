/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Math3.G3.Ch03RegularSurfaces

/-!
# G3 Chapter 5: the Gauss map

This module states and proves the results of Chapter 5 of the volume G3.

* The Gauss map, the shape operator `W_p = -dN_p` and the second fundamental form.
* In a chart `x` with a normal `N` that is orthogonal to the image of `dx`, the identity
  `⟨dN(a), dx(b)⟩ = -⟨N, d²x(a, b)⟩`, the self-adjointness of `W`, and the coefficients `e`, `f`,
  `g` of the second form.
* The normal curvature and the theorem of Meusnier.
* Principal curvatures and directions, the formula of Euler, umbilical points, lines of curvature
  and the theorem of Rodrigues.
* Asymptotic directions, the types of points, the indicatrix of Dupin, the equations of
  Weingarten, and the algorithm of the principal curvatures.

The shape operator is the relation `GmapShapeOperator S N p w w'` for `W_p(w) = w'`, built on the
differential `RsfDifferential` of Chapter 3. In a chart, the maps `x` and `N` are maps on `ℝ × ℝ`,
and `fderiv ℝ x q`, `fderiv ℝ N q` and `fderiv ℝ (fderiv ℝ x) q` are their derivatives at `q`.

Not stated here: the second form as the Hessian of the height (`prop:gmap-height`), normal sections
(`prop:gmap-normal-sections`), surfaces of umbilics (`thm:gmap-umbilical`), the osculating circles
of Meusnier, the shape of the indicatrix at elliptic, hyperbolic and parabolic points, and the
asymptotic curves of `prop:gmap-asymptotic`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Filter Matrix
open scoped Topology

/-! ### The Gauss map and the shape operator -/

/-- The unit sphere `S^2 = {v | ⟨v, v⟩ = 1}`. -/
def gmapSphere : Set (Fin 3 → ℝ) := {v | v ⬝ᵥ v = 1}

/-- Gauss map: the Gauss map of the oriented surface `S` is the map `N : S → S^2` that sends each
point `p` to its unit normal `N(p)`.

In Lean: the unit normal field `N` on `S`; it maps `S` into `S^2` by `gmap_gauss_map_sphere`. -/
@[book "def:gmap-gauss-map"]
def GmapGaussMap (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  RsfUnitNormalField S S N

/-- The Gauss map takes its values in `S^2`. -/
theorem gmap_gauss_map_sphere {S : Set (Fin 3 → ℝ)} {N : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (h : GmapGaussMap S N) : MapsTo N S gmapSphere :=
  fun _ hp => (h.2 _ hp).1

/-- Shape operator: let `S` be an oriented regular surface with the Gauss map `N`, and let
`p ∈ S`. The shape operator of `S` at `p` is the linear map `W_p = -dN_p : T_pS → T_pS`.

In Lean: the relation `W_p(w) = w'`, that is, `dN_p(w) = -w'`. -/
@[book "def:gmap-shape-operator"]
def GmapShapeOperator (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p w w' : Fin 3 → ℝ) :
    Prop :=
  RsfDifferential S N p w (-w')

/-- The derivative of `t ↦ ⟨f(t), g(t)⟩`. -/
theorem gmap_hasDerivAt_dot {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_pi.1 hf i).mul (hasDerivAt_pi.1 hg i))
  convert h using 1
  · ext s
    simp [dotProduct]
  · simp [dotProduct, Finset.sum_add_distrib]

/-- In a chart `x` with a normal `N` that is orthogonal to the image of `dx` near `q`, the
derivative of `⟨N, dx(b)⟩ = 0` in the direction `a` gives `⟨dN(a), dx(b)⟩ = -⟨N, d²x(a, b)⟩`. -/
theorem gmap_dN_dx {x N : ℝ × ℝ → Fin 3 → ℝ} {q : ℝ × ℝ} (hx : ContDiffAt ℝ 2 x q)
    (hN : DifferentiableAt ℝ N q) (hperp : ∀ᶠ q' in 𝓝 q, ∀ b, N q' ⬝ᵥ fderiv ℝ x q' b = 0)
    (a b : ℝ × ℝ) :
    fderiv ℝ N q a ⬝ᵥ fderiv ℝ x q b = -(N q ⬝ᵥ fderiv ℝ (fderiv ℝ x) q a b) := by
  have hline : HasDerivAt (fun t : ℝ => q + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have h1 : HasDerivAt (N ∘ fun t : ℝ => q + t • a) (fderiv ℝ N q a) 0 :=
    hN.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hdx : DifferentiableAt ℝ (fderiv ℝ x) q :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fderiv ℝ x ∘ fun t : ℝ => q + t • a) (fderiv ℝ (fderiv ℝ x) q a) 0 :=
    hdx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ x (q + t • a) b) (fderiv ℝ (fderiv ℝ x) q a b) 0 := by
    simpa using h2.clm_apply (hasDerivAt_const (0 : ℝ) b)
  have h4 := gmap_hasDerivAt_dot h1 h3
  have ht : Tendsto (fun t : ℝ => q + t • a) (𝓝 0) (𝓝 q) := by
    simpa using hline.continuousAt.tendsto
  have hev : (fun t : ℝ => (N ∘ fun t : ℝ => q + t • a) t ⬝ᵥ fderiv ℝ x (q + t • a) b) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) :=
    (ht.eventually hperp).mono fun t ht => ht b
  have h5 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have h6 := h4.unique h5
  simp only [Function.comp_apply, zero_smul, add_zero] at h6
  linarith

/-- The shape operator is self-adjoint: for all `w₁, w₂ ∈ T_pS`,
`⟨W_p(w₁), w₂⟩ = ⟨w₁, W_p(w₂)⟩`.

In Lean: in a chart `x` of class `C^2` at `q` with a normal `N` that is orthogonal to the image
of `dx` near `q`, for `w₁ = dx_q(a)`, `w₂ = dx_q(b)` and `W(dx_q(a)) = -dN_q(a)`. -/
@[book "thm:gmap-self-adjoint"]
theorem gmap_self_adjoint {x N : ℝ × ℝ → Fin 3 → ℝ} {q : ℝ × ℝ} (hx : ContDiffAt ℝ 2 x q)
    (hN : DifferentiableAt ℝ N q) (hperp : ∀ᶠ q' in 𝓝 q, ∀ b, N q' ⬝ᵥ fderiv ℝ x q' b = 0)
    (a b : ℝ × ℝ) :
    -fderiv ℝ N q a ⬝ᵥ fderiv ℝ x q b = fderiv ℝ x q a ⬝ᵥ -fderiv ℝ N q b := by
  rw [neg_dotProduct, dotProduct_neg, dotProduct_comm (fderiv ℝ x q a), gmap_dN_dx hx hN hperp,
    gmap_dN_dx hx hN hperp, hx.isSymmSndFDerivAt (by simp) a b]

/-- Second fundamental form: the second fundamental form of `S` at `p` is the quadratic form on
`T_pS` given by `II_p(w) = ⟨W_p(w), w⟩ = -⟨dN_p(w), w⟩`.

In Lean: the relation `II_p(w) = c`. -/
@[book "def:gmap-second-form"]
def GmapSecondForm (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p w : Fin 3 → ℝ)
    (c : ℝ) : Prop :=
  ∃ w', GmapShapeOperator S N p w w' ∧ c = w' ⬝ᵥ w

/-- The bilinear form `⟨N, d²x(a, b)⟩` of a chart; `e`, `f`, `g` are its values on the
basis vectors. -/
noncomputable def gmapB (x N : ℝ × ℝ → Fin 3 → ℝ) (q a b : ℝ × ℝ) : ℝ :=
  N q ⬝ᵥ fderiv ℝ (fderiv ℝ x) q a b

/-- The coefficients of the second form: in a chart `x` with the chart normal `N`, let
`e = ⟨N, x_uu⟩`, `f = ⟨N, x_uv⟩` and `g = ⟨N, x_vv⟩`. Then `e = -⟨N_u, x_u⟩`,
`f = -⟨N_u, x_v⟩ = -⟨N_v, x_u⟩`, `g = -⟨N_v, x_v⟩`, and
`II_p(a x_u + b x_v) = e a^2 + 2f ab + g b^2`.

In Lean: `x_u = dx_q(1, 0)`, `x_v = dx_q(0, 1)`, and `N` is any normal that is orthogonal to the
image of `dx` near `q`. -/
@[book "lem:gmap-second-form-coefficients"]
theorem gmap_second_form_coefficients {x N : ℝ × ℝ → Fin 3 → ℝ} {q : ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x q) (hN : DifferentiableAt ℝ N q)
    (hperp : ∀ᶠ q' in 𝓝 q, ∀ b, N q' ⬝ᵥ fderiv ℝ x q' b = 0) (a b : ℝ) :
    gmapB x N q (1, 0) (1, 0) = -(fderiv ℝ N q (1, 0) ⬝ᵥ fderiv ℝ x q (1, 0)) ∧
      gmapB x N q (1, 0) (0, 1) = -(fderiv ℝ N q (1, 0) ⬝ᵥ fderiv ℝ x q (0, 1)) ∧
      gmapB x N q (1, 0) (0, 1) = -(fderiv ℝ N q (0, 1) ⬝ᵥ fderiv ℝ x q (1, 0)) ∧
      gmapB x N q (0, 1) (0, 1) = -(fderiv ℝ N q (0, 1) ⬝ᵥ fderiv ℝ x q (0, 1)) ∧
      -(fderiv ℝ N q (a, b) ⬝ᵥ fderiv ℝ x q (a, b)) =
        gmapB x N q (1, 0) (1, 0) * a ^ 2 + 2 * gmapB x N q (1, 0) (0, 1) * a * b +
          gmapB x N q (0, 1) (0, 1) * b ^ 2 := by
  have hsym := hx.isSymmSndFDerivAt (by simp) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gmap_dN_dx hx hN hperp, neg_neg, gmapB]
  · rw [gmap_dN_dx hx hN hperp, neg_neg, gmapB]
  · rw [gmap_dN_dx hx hN hperp, neg_neg, gmapB, hsym]
  · rw [gmap_dN_dx hx hN hperp, neg_neg, gmapB]
  · have hab : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hab]
    simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, gmap_dN_dx hx hN hperp]
    rw [hsym]
    simp only [gmapB]
    ring

/-! ### Normal curvature -/

/-- Normal curvature: the normal curvature of `α` at `p` is the component of its acceleration
along the normal of the surface, `k_n = ⟨α''(0), N(p)⟩ = κ cos θ`, where `θ` is the angle between
`n` and `N(p)`. When `κ = 0` we have `k_n = 0`.

In Lean: `p = α(0)`. -/
@[book "def:gmap-normal-curvature"]
noncomputable def gmapNormalCurvature (α : ℝ → Fin 3 → ℝ) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  deriv (deriv α) 0 ⬝ᵥ N (α 0)

/-- Meusnier: all curves on `S` through `p` with the same unit tangent `T` have the same normal
curvature `II_p(T)`. If `k_n = II_p(T) ≠ 0`, the osculating circles at `p` of all these curves
with `κ ≠ 0` lie on the sphere with the centre `p + N(p)/k_n` and the radius `1/|k_n|`.

In Lean: the first claim. The normal `N` has the derivative `L` at `p = α(0)`, so that
`II_p(T) = -⟨L T, T⟩`, and `α'(t)` is orthogonal to `N(α(t))` near `0`.

Partial: The second claim, that the osculating circles lie on one sphere, is left out. -/
@[book "thm:gmap-meusnier"]
theorem gmap_meusnier {N : (Fin 3 → ℝ) → Fin 3 → ℝ} {L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    {α : ℝ → Fin 3 → ℝ} {T : Fin 3 → ℝ} (hN : HasFDerivAt N L (α 0)) (hα : HasDerivAt α T 0)
    (hα' : DifferentiableAt ℝ (deriv α) 0)
    (hperp : ∀ᶠ t in 𝓝 0, deriv α t ⬝ᵥ N (α t) = 0) :
    gmapNormalCurvature α N = -(L T ⬝ᵥ T) := by
  have h1 := gmap_hasDerivAt_dot hα'.hasDerivAt (hN.comp_hasDerivAt 0 hα)
  have h2 : HasDerivAt (fun s => deriv α s ⬝ᵥ (N ∘ α) s) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hperp
  have h3 := h1.unique h2
  rw [hα.deriv] at h3
  simp only [Function.comp_apply] at h3
  rw [gmapNormalCurvature, dotProduct_comm (L T)]
  linarith

/-! ### Principal curvatures -/

/-- Principal curvatures and principal directions: the eigenvalues `k₁ ≥ k₂` of the shape
operator `W_p` are the principal curvatures of `S` at `p`. A unit eigenvector of `W_p` is a
principal direction of `S` at `p`.

In Lean: `e` is a principal direction with the principal curvature `k`. -/
@[book "def:gmap-principal-curvatures"]
def GmapPrincipal (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) (k : ℝ)
    (e : Fin 3 → ℝ) : Prop :=
  e ∈ rsfTangentPlane S p ∧ e ⬝ᵥ e = 1 ∧ GmapShapeOperator S N p e (k • e)

/-- Euler's formula: let `e₁`, `e₂` be orthonormal principal directions at `p` with the principal
curvatures `k₁`, `k₂`. The unit vector `T = cos θ e₁ + sin θ e₂` has the normal curvature
`k_n(θ) = II_p(T) = k₁ cos^2 θ + k₂ sin^2 θ`. In particular `k₁` is the largest and `k₂` the
smallest normal curvature at `p`.

In Lean: for a linear map `W` with `W e₁ = k₁ e₁` and `W e₂ = k₂ e₂`. -/
@[book "thm:gmap-euler"]
theorem gmap_euler (W : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) {e₁ e₂ : Fin 3 → ℝ} {k₁ k₂ : ℝ}
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (h₁₂ : e₁ ⬝ᵥ e₂ = 0) (hW₁ : W e₁ = k₁ • e₁)
    (hW₂ : W e₂ = k₂ • e₂) (θ : ℝ) :
    W (cos θ • e₁ + sin θ • e₂) ⬝ᵥ (cos θ • e₁ + sin θ • e₂) =
        k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 ∧
      (k₂ ≤ k₁ → k₂ ≤ k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 ∧ k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 ≤ k₁) := by
  refine ⟨?_, fun hk => ?_⟩
  · simp only [map_add, map_smul, hW₁, hW₂, smul_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h₁, h₂, h₁₂, dotProduct_comm e₂ e₁]
    ring
  · have hs := sin_sq_add_cos_sq θ
    constructor
    · have h1 : k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 - k₂ = (k₁ - k₂) * cos θ ^ 2 := by
        linear_combination k₂ * hs
      linarith [mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (cos θ))]
    · have h2 : k₁ - (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2) = (k₁ - k₂) * sin θ ^ 2 := by
        linear_combination -k₁ * hs
      linarith [mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (sin θ))]

/-- Umbilical point: a point `p` of `S` is an umbilical point, or an umbilic, when `k₁ = k₂`.
Then `W_p = k id` with `k = k₁ = k₂`, and all normal sections at `p` have the same curvature
`|k|`.

In Lean: `W_p = k id` on `T_pS`. -/
@[book "def:gmap-umbilical"]
def GmapUmbilic (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∃ k : ℝ, ∀ w ∈ rsfTangentPlane S p, GmapShapeOperator S N p w (k • w)

/-! ### Lines of curvature and asymptotic directions -/

/-- Line of curvature: a regular connected curve on `S` is a line of curvature when its tangent
at each point is a principal direction.

In Lean: `α` on a preconnected set `I`, and `α'(t)` is an eigenvector of `W`. -/
@[book "def:gmap-line-of-curvature"]
def GmapLineOfCurvature (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (α : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsPreconnected I ∧ ∀ t ∈ I, α t ∈ S ∧ deriv α t ≠ 0 ∧
    ∃ k : ℝ, GmapShapeOperator S N (α t) (deriv α t) (k • deriv α t)

/-- Rodrigues: a regular curve `α` on `S` is a line of curvature if and only if
`(N ∘ α)'(t) = λ(t) α'(t)` for a function `λ`. Then `-λ(t)` is the principal curvature in the
direction `α'(t)`.

In Lean: at one point, with `W = -L` for the derivative `L` of `N` at `α(t)`. -/
@[book "thm:gmap-rodrigues"]
theorem gmap_rodrigues {N : (Fin 3 → ℝ) → Fin 3 → ℝ} {L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    {α : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ} (hN : HasFDerivAt N L (α t))
    (hα : HasDerivAt α v t) (k : ℝ) :
    -L v = k • v ↔ deriv (N ∘ α) t = (-k) • v := by
  rw [(hN.comp_hasDerivAt t hα).deriv, neg_smul]
  constructor <;> intro h
  · rw [← h, neg_neg]
  · rw [h, neg_neg]

/-- Asymptotic directions and curves: a unit vector `T ∈ T_pS` is an asymptotic direction of `S`
at `p` when `II_p(T) = 0`. A regular connected curve on `S` is an asymptotic curve when its
tangent at each point is an asymptotic direction.

In Lean: asymptotic directions. -/
@[book "def:gmap-asymptotic"]
def GmapAsymptotic (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p T : Fin 3 → ℝ) :
    Prop :=
  T ∈ rsfTangentPlane S p ∧ T ⬝ᵥ T = 1 ∧ GmapSecondForm S N p T 0

/-- Asymptotic directions: let `k₁ ≥ k₂` be the principal curvatures at `p` with the principal
directions `e₁`, `e₂`. If `k₁ k₂ > 0` there is no asymptotic direction at `p`. If `k₁ k₂ < 0`
there are two lines of them, at the angles `±θ₀` from `e₁` with `tan^2 θ₀ = -k₁/k₂`.

In Lean: part 1, by Euler's formula `k_n(θ) = k₁ cos^2 θ + k₂ sin^2 θ` for the angle `θ` from
`e₁`. It has no zero when `k₁ k₂ > 0`, and its zeros with `cos θ ≠ 0` are the angles with
`tan^2 θ = -k₁/k₂`. With a zero at `θ₀` it also has the zeros `-θ₀` and `π - θ₀`, so the
principal directions bisect the angles between the two lines. If only `k₂ = 0` the zeros are the
angles with `cos θ = 0`, the direction `e₂`; if only `k₁ = 0` they are the angles with
`sin θ = 0`, the direction `e₁`; and if `k₁ = k₂ = 0` each angle is a zero.

Partial: Part 2 on asymptotic curves, with `⟨α'', N⟩ = 0`, the osculating plane and the
straight lines on `S`, is left out. -/
@[book "prop:gmap-asymptotic"]
theorem gmap_asymptotic {k₁ k₂ : ℝ} (θ : ℝ) :
    (0 < k₁ * k₂ → k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 ≠ 0) ∧
      (k₂ ≠ 0 → cos θ ≠ 0 → (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0 ↔ tan θ ^ 2 = -k₁ / k₂)) ∧
      (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0 → k₁ * cos (-θ) ^ 2 + k₂ * sin (-θ) ^ 2 = 0 ∧
        k₁ * cos (π - θ) ^ 2 + k₂ * sin (π - θ) ^ 2 = 0) ∧
      (k₁ ≠ 0 → k₂ = 0 → (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0 ↔ cos θ = 0)) ∧
      (k₁ = 0 → k₂ ≠ 0 → (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0 ↔ sin θ = 0)) ∧
      (k₁ = 0 → k₂ = 0 → k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0) := by
  refine ⟨fun hk h => ?_, fun hk hc => ?_,
    fun h => by simp only [cos_neg, sin_neg, cos_pi_sub, sin_pi_sub, neg_sq]; exact ⟨h, h⟩,
    fun h1 h2 => by subst h2; simp [h1], fun h1 h2 => by subst h1; simp [h2],
    fun h1 h2 => by subst h1 h2; simp⟩
  · have h2 : k₁ * (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2) = 0 := by rw [h, mul_zero]
    have hs : sin θ ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg k₁) (sq_nonneg (cos θ)), sq_nonneg (sin θ)]
    have hc : cos θ ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq θ]
    rw [hs, hc] at h
    have h1 : k₁ = 0 := by linarith
    rw [h1, zero_mul] at hk
    exact lt_irrefl _ hk
  · rw [tan_eq_sin_div_cos, div_pow, div_eq_div_iff (pow_ne_zero 2 hc) hk]
    constructor <;> intro h <;> linear_combination h

/-- The types of points. -/
inductive GmapPointType
  | elliptic
  | hyperbolic
  | parabolic
  | planar

/-- Elliptic, hyperbolic, parabolic and planar points: a point `p` of `S` is an elliptic point
when `det W_p > 0`, a hyperbolic point when `det W_p < 0`, a parabolic point when `det W_p = 0`
and `W_p ≠ 0`, and a planar point when `W_p = 0`.

In Lean: for the matrix `A` of `W_p` in a basis of `T_pS`. -/
@[book "def:gmap-point-types"]
def GmapPointType.Holds : GmapPointType → Matrix (Fin 2) (Fin 2) ℝ → Prop
  | .elliptic, A => 0 < A.det
  | .hyperbolic, A => A.det < 0
  | .parabolic, A => A.det = 0 ∧ A ≠ 0
  | .planar, A => A = 0

/-! ### The indicatrix of Dupin -/

/-- Dupin's indicatrix: the Dupin indicatrix of `S` at `p` is the set of `w ∈ T_pS` with
`II_p(w) = ±1`. -/
@[book "def:gmap-dupin"]
def GmapDupin (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    Set (Fin 3 → ℝ) :=
  {w | w ∈ rsfTangentPlane S p ∧ (GmapSecondForm S N p w 1 ∨ GmapSecondForm S N p w (-1))}

/-- The indicatrix `k₁ ξ^2 + k₂ η^2 = ±1` in principal coordinates `(ξ, η)`. -/
def gmapDupinPrincipal (k₁ k₂ : ℝ) : Set (ℝ × ℝ) :=
  {w | k₁ * w.1 ^ 2 + k₂ * w.2 ^ 2 = 1 ∨ k₁ * w.1 ^ 2 + k₂ * w.2 ^ 2 = -1}

/-- The shape of the indicatrix: write `w = ξ e₁ + η e₂` in principal directions. Then the
indicatrix is the set `k₁ ξ^2 + k₂ η^2 = ±1`, and at a planar point it is empty. For a unit
vector `T` with `k_n(T) ≠ 0`, the indicatrix meets the ray of `T` at the distance `1/√|k_n(T)|`
from `0`, and the ray misses it when `k_n(T) = 0`.

In Lean: the planar point and the rays, for `T = (cos θ, sin θ)` and the point at the distance
`r` on its ray.

Partial: The shapes at an elliptic, a hyperbolic and a parabolic point, parts 1 to 3, are left
out. -/
theorem gmap_dupin (k₁ k₂ θ r : ℝ) :
    (k₁ = 0 → k₂ = 0 → gmapDupinPrincipal k₁ k₂ = ∅) ∧
      (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 ≠ 0 →
        ((r * cos θ, r * sin θ) ∈ gmapDupinPrincipal k₁ k₂ ↔
          r ^ 2 * |k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2| = 1)) ∧
      (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = 0 →
        (r * cos θ, r * sin θ) ∉ gmapDupinPrincipal k₁ k₂) := by
  have key : k₁ * (r * cos θ) ^ 2 + k₂ * (r * sin θ) ^ 2 =
      r ^ 2 * (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2) := by ring
  refine ⟨fun h₁ h₂ => ?_, fun hk => ?_, fun hk h => ?_⟩
  · subst h₁ h₂
    ext w
    simp [gmapDupinPrincipal]
  · change k₁ * (r * cos θ) ^ 2 + k₂ * (r * sin θ) ^ 2 = 1 ∨
      k₁ * (r * cos θ) ^ 2 + k₂ * (r * sin θ) ^ 2 = -1 ↔ _
    rw [key]
    generalize k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2 = K at hk ⊢
    rcases hk.lt_or_gt with h | h
    · rw [abs_of_neg h]
      constructor
      · rintro (h1 | h1)
        · nlinarith [mul_nonneg (sq_nonneg r) (neg_nonneg.2 h.le)]
        · linarith
      · intro h1
        right
        linarith
    · rw [abs_of_pos h]
      constructor
      · rintro (h1 | h1)
        · exact h1
        · nlinarith [mul_nonneg (sq_nonneg r) h.le]
      · intro h1
        left
        exact h1
  · change k₁ * (r * cos θ) ^ 2 + k₂ * (r * sin θ) ^ 2 = 1 ∨
      k₁ * (r * cos θ) ^ 2 + k₂ * (r * sin θ) ^ 2 = -1 at h
    rw [key, hk, mul_zero] at h
    norm_num at h

/-! ### The equations of Weingarten -/

/-- The Weingarten equations: with the matrices `M` of the first form and `B` of the second form,
`A = -M⁻¹ B`, that is `a₁₁ = (fF - eG)/(EG - F^2)`, `a₁₂ = (gF - fG)/(EG - F^2)`,
`a₂₁ = (eF - fE)/(EG - F^2)` and `a₂₂ = (fF - gE)/(EG - F^2)`.

In Lean: at one point, with `N_u = a₁₁ x_u + a₂₁ x_v`, `N_v = a₁₂ x_u + a₂₂ x_v`, and the
coefficients `e`, `f`, `g` given by `gmap_second_form_coefficients`. -/
@[book "thm:gmap-weingarten"]
theorem gmap_weingarten {xu xv Nu Nv : Fin 3 → ℝ} {E F G e f g a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hE : xu ⬝ᵥ xu = E) (hF : xu ⬝ᵥ xv = F) (hG : xv ⬝ᵥ xv = G) (he : Nu ⬝ᵥ xu = -e)
    (hf : Nu ⬝ᵥ xv = -f) (hf' : Nv ⬝ᵥ xu = -f) (hg : Nv ⬝ᵥ xv = -g)
    (hu : Nu = a₁₁ • xu + a₂₁ • xv) (hv : Nv = a₁₂ • xu + a₂₂ • xv) (hD : E * G - F ^ 2 ≠ 0) :
    a₁₁ = (f * F - e * G) / (E * G - F ^ 2) ∧ a₁₂ = (g * F - f * G) / (E * G - F ^ 2) ∧
      a₂₁ = (e * F - f * E) / (E * G - F ^ 2) ∧ a₂₂ = (f * F - g * E) / (E * G - F ^ 2) := by
  have h1 : Nu ⬝ᵥ xu = a₁₁ * (xu ⬝ᵥ xu) + a₂₁ * (xu ⬝ᵥ xv) := by
    rw [hu]
    simp [add_dotProduct, dotProduct_comm xv xu]
  have h2 : Nu ⬝ᵥ xv = a₁₁ * (xu ⬝ᵥ xv) + a₂₁ * (xv ⬝ᵥ xv) := by
    rw [hu]
    simp [add_dotProduct]
  have h3 : Nv ⬝ᵥ xu = a₁₂ * (xu ⬝ᵥ xu) + a₂₂ * (xu ⬝ᵥ xv) := by
    rw [hv]
    simp [add_dotProduct, dotProduct_comm xv xu]
  have h4 : Nv ⬝ᵥ xv = a₁₂ * (xu ⬝ᵥ xv) + a₂₂ * (xv ⬝ᵥ xv) := by
    rw [hv]
    simp [add_dotProduct]
  rw [he, hE, hF] at h1
  rw [hf, hF, hG] at h2
  rw [hf', hE, hF] at h3
  rw [hg, hF, hG] at h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff hD]
  · linear_combination (-G) * h1 + F * h2
  · linear_combination (-G) * h3 + F * h4
  · linear_combination F * h1 - E * h2
  · linear_combination F * h3 - E * h4

/-- Steps 1 and 2 of `alg:gmap-principal`: the coefficients `(E, F, G)` and `(e, f, g)` at
`(u, v)` from central differences with the step `h`. -/
noncomputable def gmapFormsAlg (x : ℝ × ℝ → Fin 3 → ℝ) (u v h : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let xu := (2 * h)⁻¹ • (x (u + h, v) - x (u - h, v))
  let xv := (2 * h)⁻¹ • (x (u, v + h) - x (u, v - h))
  let n := xu ⨯₃ xv
  let N := (√(n ⬝ᵥ n))⁻¹ • n
  let xuu := (h ^ 2)⁻¹ • (x (u + h, v) - (2 : ℝ) • x (u, v) + x (u - h, v))
  let xvv := (h ^ 2)⁻¹ • (x (u, v + h) - (2 : ℝ) • x (u, v) + x (u, v - h))
  let xuv := (4 * h ^ 2)⁻¹ •
    (x (u + h, v + h) - x (u + h, v - h) - x (u - h, v + h) + x (u - h, v - h))
  ((xu ⬝ᵥ xu, xu ⬝ᵥ xv, xv ⬝ᵥ xv), (N ⬝ᵥ xuu, N ⬝ᵥ xuv, N ⬝ᵥ xvv))

/-- Principal curvatures in a chart: the input is a chart `x`, a point `(u, v)` and a step `h`.
Compute `E`, `F`, `G` as in `alg:ffm-coefficients`, and the chart normal `N`. Compute `x_uu`,
`x_uv`, `x_vv` by central differences with the step `h`, and `e`, `f`, `g`. Let
`m = (eG - 2fF + gE)/(2(EG - F^2))` and `d = (eg - f^2)/(EG - F^2)`, half the trace and the
determinant of `M⁻¹B`. Return `k_{1,2} = m ± √(max(m^2 - d, 0))`.

In Lean: steps 1 to 3, with steps 1 and 2 in `gmapFormsAlg`.

Partial: The principal directions of step 4 are left out. -/
@[book "alg:gmap-principal"]
noncomputable def gmapPrincipalAlg (x : ℝ × ℝ → Fin 3 → ℝ) (u v h : ℝ) : ℝ × ℝ :=
  let c := gmapFormsAlg x u v h
  let E := c.1.1
  let F := c.1.2.1
  let G := c.1.2.2
  let e := c.2.1
  let f := c.2.2.1
  let g := c.2.2.2
  let m := (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2))
  let d := (e * g - f ^ 2) / (E * G - F ^ 2)
  (m + √(max (m ^ 2 - d) 0), m - √(max (m ^ 2 - d) 0))

end Math3.G3
