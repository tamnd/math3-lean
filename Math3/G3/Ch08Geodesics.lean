/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Math3.G3.Ch05GaussMap
import Math3.G3.Ch07TheoremaEgregium

/-!
# G3 Chapter 8: geodesics

This module states and proves the results of Chapter 8 of the volume G3.

* The covariant derivative as the tangent part of the derivative, its form in a chart and its
  rules, parallel fields and parallel transport, which keeps inner products.
* The geodesic curvature and the split of the acceleration into a normal and a tangent part.
* Geodesics, their constant speed, the principal normal test, the geodesic equations, the great
  circles of the sphere and the relation of Clairaut.
* The exponential map, the intrinsic distance, the energy of a curve and the formula of
  Bertrand, Diguet and Puiseux for the curvature.
* The algorithms of Runge and Kutta for a geodesic, of shooting and of parallel transport.

A unit normal along a curve is a map `N : ℝ → Fin 3 → ℝ`, and the tangent part of a vector `y`
is `geoProj N y = y - ⟨y, N⟩ N`. The Christoffel symbols are a map `Γ : Fin 2 → Fin 2 → Fin 2 → ℝ`
as in Chapter 7.

Not stated here: the existence and uniqueness of parallel fields (`prop:geo-transport-exists`),
the formula of Liouville (`thm:geo-liouville`), isometries and geodesics (`prop:geo-isometry`),
the existence of geodesics (`thm:geo-existence`), the geodesics of the cylinder
(`prop:geo-cylinder`), the exponential map as a local diffeomorphism (`thm:geo-exp-diffeo`),
normal neighbourhoods and geodesic polar coordinates (`def:geo-normal-neighbourhood`,
`def:geo-polar-coordinates`), the lemma of Gauss (`thm:geo-gauss-lemma`), shortest curves
(`thm:geo-locally-shortest`, `prop:geo-shortest-is-geodesic`), the first variation of length
(`thm:geo-first-variation`), the metric in polar coordinates (`thm:geo-jacobi-polar`) and flat
surfaces (`cor:geo-flat`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Filter Matrix
open scoped Topology

/-! ### The covariant derivative -/

/-- The tangent part `y - ⟨y, N⟩ N` of a vector `y` for the unit normal `N`. -/
def geoProj (N y : Fin 3 → ℝ) : Fin 3 → ℝ := y - (y ⬝ᵥ N) • N

/-- Covariant derivative: let `w` be a tangent field along a curve `α : I → S`, and let `N` be a
unit normal of `S` at the points of `α`. The covariant derivative of `w` is the orthogonal
projection of `w'(t)` onto `T_{α(t)}S`, `Dw/dt = w' - ⟨w', N⟩ N`.

In Lean: `N` is the unit normal along the curve, as a function of `t`. -/
@[book "def:geo-covariant-derivative"]
noncomputable def geoCovDeriv (w N : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  geoProj (N t) (deriv w t)

/-- The tangent part of `p x_u + q x_v + r N` is `p x_u + q x_v`. -/
theorem geo_proj_frame {xu xv N : Fin 3 → ℝ} (hN : N ⬝ᵥ N = 1) (hu : N ⬝ᵥ xu = 0)
    (hv : N ⬝ᵥ xv = 0) (p q r : ℝ) : geoProj N (p • xu + q • xv + r • N) = p • xu + q • xv := by
  have hd : (p • xu + q • xv + r • N) ⬝ᵥ N = r := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm xu N,
      dotProduct_comm xv N, hu, hv, hN]
    ring
  rw [geoProj, hd, add_sub_cancel_right]

/-- The covariant derivative in a chart: let `x` be a chart, let `α(t) = x(u(t), v(t))`, and let
`w = a x_u + b x_v` be a tangent field along `α`, with smooth functions `a`, `b` of `t`. Then
`Dw/dt = (a' + Γ^1_11 a u' + Γ^1_12 (a v' + b u') + Γ^1_22 b v') x_u
+ (b' + Γ^2_11 a u' + Γ^2_12 (a v' + b u') + Γ^2_22 b v') x_v`, with the Christoffel symbols at
`(u(t), v(t))`. So `Dw/dt` depends only on the curve, on `a`, `b`, and on `E`, `F`, `G` and
their first derivatives.

In Lean: at one point, where by the chain rule
`w' = a' x_u + b' x_v + a (u' x_uu + v' x_uv) + b (u' x_uv + v' x_vv)`.

Partial: The sentence that `Dw/dt` depends only on the curve, on `a`, `b`, and on `E`, `F`, `G`
and their first derivatives is left out. Here the symbols come from `x_uu`, `x_uv`, `x_vv` and
`N`, and their link to `E`, `F`, `G` is `egr_christoffel_formulas`. -/
@[book "thm:geo-covariant-intrinsic"]
theorem geo_covariant_chart (xu xv N xuu xuv xvv : Fin 3 → ℝ) (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hΓ : EgrChristoffel xu xv N xuu xuv xvv Γ) (hN : N ⬝ᵥ N = 1) (hu : N ⬝ᵥ xu = 0)
    (hv : N ⬝ᵥ xv = 0) (a b a' b' u' v' : ℝ) :
    geoProj N (a' • xu + b' • xv + a • (u' • xuu + v' • xuv) + b • (u' • xuv + v' • xvv)) =
      (a' + Γ 0 0 0 * a * u' + Γ 0 0 1 * (a * v' + b * u') + Γ 0 1 1 * b * v') • xu +
        (b' + Γ 1 0 0 * a * u' + Γ 1 0 1 * (a * v' + b * u') + Γ 1 1 1 * b * v') • xv := by
  obtain ⟨h1, h2, h3, -⟩ := hΓ
  generalize N ⬝ᵥ xuu = c₁ at h1
  generalize N ⬝ᵥ xuv = c₂ at h2
  generalize N ⬝ᵥ xvv = c₃ at h3
  subst h1 h2 h3
  refine (congrArg (geoProj N) ?_).trans
    (geo_proj_frame hN hu hv _ _ (a * (u' * c₁ + v' * c₂) + b * (u' * c₂ + v' * c₃)))
  module

/-- Rules of the covariant derivative: let `v` and `w` be tangent fields along `α`, and let `f`
be a smooth function on `I`. Then `D(v + w)/dt = Dv/dt + Dw/dt`, `D(f w)/dt = f' w + f Dw/dt`,
and `d/dt ⟨v, w⟩ = ⟨Dv/dt, w⟩ + ⟨v, Dw/dt⟩`.

In Lean: at one point, for the tangent part of the derivatives. In the second rule `c' • w + c • z`
is the derivative of `f w` with `c = f`, `c' = f'` and `z = w'`. In the third rule `y = v'` and
`z = w'`, and the right side is the derivative of `⟨v, w⟩` by `gmap_hasDerivAt_dot`. -/
@[book "prop:geo-covariant-rules"]
theorem geo_covariant_rules (N y z v w : Fin 3 → ℝ) (c c' : ℝ) (hv : v ⬝ᵥ N = 0)
    (hw : w ⬝ᵥ N = 0) :
    geoProj N (y + z) = geoProj N y + geoProj N z ∧
      geoProj N (c' • w + c • z) = c' • w + c • geoProj N z ∧
      geoProj N y ⬝ᵥ w + v ⬝ᵥ geoProj N z = y ⬝ᵥ w + v ⬝ᵥ z := by
  have hw' : N ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hw
  refine ⟨?_, ?_, ?_⟩
  · simp only [geoProj, add_dotProduct, add_smul]
    abel
  · simp only [geoProj, add_dotProduct, smul_dotProduct, hw, smul_eq_mul]
    module
  · simp only [geoProj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hw', hv,
      smul_zero, sub_zero]

/-- Parallel field: a tangent field `w` along `α` is a parallel field, or is parallel, if
`Dw/dt = 0` at all `t`. -/
@[book "def:geo-parallel-field"]
def GeoParallel (w N : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, geoCovDeriv w N t = 0

/-- Parallel transport: let `α : [t₀, t₁] → S` be a curve from `p = α(t₀)` to `q = α(t₁)`. The
parallel transport along `α` is the map `P_α : T_pS → T_qS` that sends `w₀` to `w(t₁)`, where
`w` is the parallel field with `w(t₀) = w₀`. For a piecewise smooth curve, transport along each
smooth piece in turn.

In Lean: the relation `w₁ = P_α(w₀)` for a smooth curve, with the unit normal field `N` of `S`.

Partial: That the parallel field is unique, so that `P_α` is a map, and the transport along a
piecewise smooth curve are left out. -/
@[book "def:geo-parallel-transport"]
def GeoTransport (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (α : ℝ → Fin 3 → ℝ) (t₀ t₁ : ℝ)
    (w₀ w₁ : Fin 3 → ℝ) : Prop :=
  ∃ w : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ w t ∧ w t ⬝ᵥ N (α t) = 0) ∧
    GeoParallel w (N ∘ α) (Icc t₀ t₁) ∧ w t₀ = w₀ ∧ w t₁ = w₁

/-- Transport keeps inner products: the parallel transport `P_α` is a linear isometry of `T_pS`
onto `T_qS`.

In Lean: two parallel tangent fields `v`, `w` along a curve have a constant inner product.

Partial: That `P_α` is linear and onto is left out. -/
@[book "thm:geo-transport-isometry"]
theorem geo_transport_isometry {v w v' w' N : ℝ → Fin 3 → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hvN : ∀ t, v t ⬝ᵥ N t = 0) (hwN : ∀ t, w t ⬝ᵥ N t = 0)
    (hpv : ∀ t, geoProj (N t) (v' t) = 0) (hpw : ∀ t, geoProj (N t) (w' t) = 0) (s t : ℝ) :
    v s ⬝ᵥ w s = v t ⬝ᵥ w t := by
  have hd : ∀ t, HasDerivAt (fun s => v s ⬝ᵥ w s) 0 t := by
    intro t
    have h := gmap_hasDerivAt_dot (hv t) (hw t)
    have h1 : v' t = (v' t ⬝ᵥ N t) • N t := sub_eq_zero.1 (hpv t)
    have h2 : w' t = (w' t ⬝ᵥ N t) • N t := sub_eq_zero.1 (hpw t)
    have h3 : v' t ⬝ᵥ w t + v t ⬝ᵥ w' t = 0 := by
      rw [h1, h2, smul_dotProduct, dotProduct_smul, dotProduct_comm (N t) (w t), hwN, hvN,
        smul_zero, smul_zero, add_zero]
    rwa [h3] at h
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-! ### The geodesic curvature -/

/-- Geodesic curvature: the geodesic curvature of the unit speed curve `α` on the oriented surface
`S` is the function `κ_g = ⟨α'', N × T⟩`. For a regular curve with any parameter, `κ_g` at a point
is the geodesic curvature at that point of the reparametrization by arc length in the same
direction.

In Lean: for a unit speed curve, with the unit normal `N` along the curve. -/
@[book "def:geo-geodesic-curvature"]
noncomputable def geoGeodesicCurvature (α N : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  deriv (deriv α) s ⬝ᵥ (N s ⨯₃ deriv α s)

/-- The curvature splits in two: let `α` be a unit speed curve on the oriented surface `S`, with
the curvature `κ`, the normal curvature `k_n` and the geodesic curvature `κ_g`. Then
`α'' = k_n N + κ_g N × T`, `Dα'/ds = κ_g N × T` and `κ^2 = k_n^2 + κ_g^2`. The geodesic curvature
depends only on the first fundamental form and the orientation: a local isometry that keeps the
orientation keeps `κ_g`.

In Lean: the three formulas at one point, with `a = α''`, `k_n = ⟨a, N⟩`, `κ_g = ⟨a, N × T⟩` and
`κ^2 = ⟨a, a⟩`. Unit speed gives `⟨a, T⟩ = 0`.

Partial: The last claim, that a local isometry that keeps the orientation keeps `κ_g`, is left
out. -/
@[book "thm:geo-curvature-split"]
theorem geo_curvature_split (T N a : Fin 3 → ℝ) (hT : T ⬝ᵥ T = 1) (hN : N ⬝ᵥ N = 1)
    (hTN : T ⬝ᵥ N = 0) (ha : a ⬝ᵥ T = 0) :
    a = (a ⬝ᵥ N) • N + (a ⬝ᵥ (N ⨯₃ T)) • (N ⨯₃ T) ∧
      geoProj N a = (a ⬝ᵥ (N ⨯₃ T)) • (N ⨯₃ T) ∧
      a ⬝ᵥ a = (a ⬝ᵥ N) ^ 2 + (a ⬝ᵥ (N ⨯₃ T)) ^ 2 := by
  have hB : (N ⨯₃ T) ⬝ᵥ (N ⨯₃ T) = 1 := by
    rw [cross_dot_cross, hN, hT, dotProduct_comm N T, hTN]
    ring
  have h1 : a ⨯₃ (N ⨯₃ T) = -(N ⬝ᵥ a) • T := by
    rw [cross_cross_eq_smul_sub_smul', ha, zero_smul, zero_sub, neg_smul]
  have h2 : (N ⨯₃ T) ⨯₃ T = -N := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm N T, hTN, hT, zero_smul, one_smul, zero_sub]
  have h3 := cross_cross_eq_smul_sub_smul' (N ⨯₃ T) a (N ⨯₃ T)
  rw [h1, hB, one_smul, map_smul, h2, smul_neg, neg_smul, neg_neg, dotProduct_comm N a] at h3
  have hd : a = (a ⬝ᵥ N) • N + (a ⬝ᵥ (N ⨯₃ T)) • (N ⨯₃ T) := by
    rw [h3, sub_add_cancel]
  have hNB : N ⬝ᵥ (N ⨯₃ T) = 0 := dot_self_cross N T
  have hBN : (N ⨯₃ T) ⬝ᵥ N = 0 := by rw [dotProduct_comm]; exact hNB
  refine ⟨hd, ?_, ?_⟩
  · rw [geoProj]
    nth_rw 1 [hd]
    abel
  · conv_lhs => rw [hd]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hN,
      hB, hNB, hBN]
    ring

/-! ### Geodesics -/

/-- Geodesic: a curve `γ : I → S` on an open interval `I` is a geodesic if its velocity is a
parallel field along it, that is, if `Dγ'/dt = 0` for all `t ∈ I`. On an abstract surface with the
metric `E`, `F`, `G` on an open set `U`, a curve `(u(t), v(t))` in `U` is a geodesic if it solves
the geodesic equations.

In Lean: for a surface `S` in `ℝ^3` with the unit normal field `N`. The geodesic equations are
`geo_equations`. -/
@[book "def:geo-geodesic"]
def GeoGeodesic (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, γ t ∈ S ∧ ContDiffAt ℝ 2 γ t ∧ geoCovDeriv (deriv γ) (N ∘ γ) t = 0

/-- Geodesics have constant speed: a geodesic has constant speed. A regular curve on an oriented
surface is a geodesic if and only if it has constant speed and `κ_g = 0` at all points.

In Lean: the first claim, for a curve with the velocity `γ'` and the acceleration `γ''`, as a
case of `geo_transport_isometry`.

Partial: The second claim, that a curve is a geodesic exactly when it has constant speed and
`κ_g = 0`, is left out. -/
@[book "prop:geo-constant-speed"]
theorem geo_constant_speed {γ' γ'' N : ℝ → Fin 3 → ℝ} (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hT : ∀ t, γ' t ⬝ᵥ N t = 0) (hgeo : ∀ t, geoProj (N t) (γ'' t) = 0) (s t : ℝ) :
    γ' s ⬝ᵥ γ' s = γ' t ⬝ᵥ γ' t :=
  geo_transport_isometry hγ' hγ' hT hT hgeo hgeo s t

/-- At one point, the tangent part of a vector `a` is zero if and only if `a` is a multiple of the
unit normal `N`. -/
theorem geo_principal_normal (N a : Fin 3 → ℝ) (hN : N ⬝ᵥ N = 1) :
    geoProj N a = 0 ↔ ∃ c : ℝ, a = c • N := by
  constructor
  · intro h
    exact ⟨a ⬝ᵥ N, sub_eq_zero.1 h⟩
  · rintro ⟨c, rfl⟩
    rw [geoProj, smul_dotProduct, hN, smul_eq_mul, mul_one, sub_self]

/-- For `a ⟂ b`, `‖a × b‖ = ‖a‖ ‖b‖`. -/
theorem scvLen_cross_of_orth {a b : Fin 3 → ℝ} (hab : a ⬝ᵥ b = 0) :
    scvLen (a ⨯₃ b) = scvLen a * scvLen b := by
  rw [scvLen, scvLen, scvLen, cross_dot_cross, hab, dotProduct_comm b a, hab, mul_zero, sub_zero,
    Real.sqrt_mul (scv_dot_self_nonneg a)]

/-- For `a ≠ 0`, `a ⟂ b` and `a × b ≠ 0`, the vector `B × T` of `scvNormal` is `b / ‖b‖`. -/
theorem scv_normal_of_orth {a b : Fin 3 → ℝ} (ha : a ≠ 0) (hab : a ⬝ᵥ b = 0)
    (hc : a ⨯₃ b ≠ 0) :
    ((scvLen (a ⨯₃ b))⁻¹ • (a ⨯₃ b)) ⨯₃ ((scvLen a)⁻¹ • a) = (scvLen b)⁻¹ • b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hc
  have hla := (scvLen_pos_iff a).2 ha
  have hlb := (scvLen_pos_iff b).2 hb
  rw [LinearMap.map_smul₂, map_smul, cross_cross_eq_smul_sub_smul, dotProduct_comm b a, hab,
    zero_smul, sub_zero, ← scvLen_sq, scvLen_cross_of_orth hab, smul_smul, smul_smul]
  congr 1
  field_simp

/-- For `a ≠ 0` and `a ⟂ b`, `a × b = 0` only when `b = 0`. -/
theorem scv_cross_eq_zero_of_orth {a b : Fin 3 → ℝ} (ha : a ≠ 0) (hab : a ⬝ᵥ b = 0)
    (hc : a ⨯₃ b = 0) : b = 0 := by
  have h := scvLen_cross_of_orth hab
  rw [hc, scvLen, dotProduct_zero, Real.sqrt_zero] at h
  have hla := (scvLen_pos_iff a).2 ha
  have hlb : scvLen b = 0 := by
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 hla.ne'
    · exact h1
  by_contra hb
  exact absurd hlb ((scvLen_pos_iff b).2 hb).ne'

/-- A multiple of the unit normal has no tangent part. -/
theorem geoProj_smul_self {N : Fin 3 → ℝ} (hN : N ⬝ᵥ N = 1) (c : ℝ) : geoProj N (c • N) = 0 := by
  rw [geoProj, smul_dotProduct, hN, smul_eq_mul, mul_one, sub_self]

/-- The principal normal test: a curve `γ` on `S` with constant speed is a geodesic if and only
if, at each `t` where its curvature is not zero, its principal normal is `±N`.

In Lean: `γ` is of class `C^2` with nonzero velocity on an open set `I`, and `N` is a unit
normal along `γ`. -/
@[book "prop:geo-principal-normal"]
theorem geo_principal_normal_curve {S : Set (Fin 3 → ℝ)} {N : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {γ : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hI : IsOpen I) (hS : ∀ t ∈ I, γ t ∈ S)
    (hC : ∀ t ∈ I, ContDiffAt ℝ 2 γ t) (hN : ∀ t ∈ I, N (γ t) ⬝ᵥ N (γ t) = 1)
    (hreg : ∀ t ∈ I, deriv γ t ≠ 0) {c : ℝ} (hspeed : ∀ t ∈ I, deriv γ t ⬝ᵥ deriv γ t = c) :
    GeoGeodesic S N γ I ↔
      ∀ t ∈ I, 0 < scvCurvature γ t → scvNormal γ t = N (γ t) ∨ scvNormal γ t = -N (γ t) := by
  have horth : ∀ t ∈ I, deriv γ t ⬝ᵥ deriv (deriv γ) t = 0 := by
    intro t ht
    have hdx : DifferentiableAt ℝ (fderiv ℝ γ) t :=
      ((hC t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hd : DifferentiableAt ℝ (deriv γ) t := hdx.clm_apply (differentiableAt_const 1)
    have h1 := gmap_hasDerivAt_dot hd.hasDerivAt hd.hasDerivAt
    have h2 : HasDerivAt (fun s => deriv γ s ⬝ᵥ deriv γ s) 0 t :=
      (hasDerivAt_const t c).congr_of_eventuallyEq
        (eventually_of_mem (hI.mem_nhds ht) fun s hs => hspeed s hs)
    have h3 := h1.unique h2
    rw [dotProduct_comm (deriv (deriv γ) t)] at h3
    linarith
  have hcross : ∀ t ∈ I, 0 < scvCurvature γ t → deriv γ t ⨯₃ deriv (deriv γ) t ≠ 0 := by
    intro t ht hk
    rw [scvCurvature, div_pos_iff_of_pos_right (pow_pos ((scvLen_pos_iff _).2 (hreg t ht)) 3)]
      at hk
    exact (scvLen_pos_iff _).1 hk
  have hb0 : ∀ t ∈ I, 0 < scvCurvature γ t → deriv (deriv γ) t ≠ 0 := by
    intro t ht hk h
    apply hcross t ht hk
    rw [h, map_zero]
  have hnorm : ∀ t ∈ I, 0 < scvCurvature γ t →
      scvNormal γ t = (scvLen (deriv (deriv γ) t))⁻¹ • deriv (deriv γ) t := fun t ht hk =>
    scv_normal_of_orth (hreg t ht) (horth t ht) (hcross t ht hk)
  have hn1 : ∀ t ∈ I, scvLen (N (γ t)) = 1 := fun t ht => by
    rw [scvLen, hN t ht, Real.sqrt_one]
  constructor
  · intro hg t ht hk
    have hgeo : geoProj (N (γ t)) (deriv (deriv γ) t) = 0 := (hg t ht).2.2
    obtain ⟨d, hbd⟩ : ∃ d : ℝ, deriv (deriv γ) t = d • N (γ t) := ⟨_, sub_eq_zero.1 hgeo⟩
    have hd : d ≠ 0 := by
      rintro rfl
      exact hb0 t ht hk (by rw [hbd, zero_smul])
    rw [hnorm t ht hk, hbd, scvLen_smul, hn1 t ht, smul_smul]
    rcases lt_or_gt_of_ne hd with h | h
    · right
      have e : (|d| * 1)⁻¹ * d = -1 := by
        rw [abs_of_neg h]
        field_simp
      rw [e, neg_one_smul]
    · left
      have e : (|d| * 1)⁻¹ * d = 1 := by
        rw [abs_of_pos h]
        field_simp
      rw [e, one_smul]
  · intro hP t ht
    refine ⟨hS t ht, hC t ht, ?_⟩
    change geoProj (N (γ t)) (deriv (deriv γ) t) = 0
    by_cases hk : 0 < scvCurvature γ t
    · have hl : scvLen (deriv (deriv γ) t) ≠ 0 := ((scvLen_pos_iff _).2 (hb0 t ht hk)).ne'
      have hb : deriv (deriv γ) t =
          scvLen (deriv (deriv γ) t) • ((scvLen (deriv (deriv γ) t))⁻¹ • deriv (deriv γ) t) := by
        rw [smul_smul, mul_inv_cancel₀ hl, one_smul]
      rw [hb, ← hnorm t ht hk]
      rcases hP t ht hk with h | h
      · rw [h]
        exact geoProj_smul_self (hN t ht) _
      · rw [h, smul_neg, ← neg_smul]
        exact geoProj_smul_self (hN t ht) _
    · have hz : scvLen (deriv γ t ⨯₃ deriv (deriv γ) t) = 0 := by
        have hv := pow_pos ((scvLen_pos_iff _).2 (hreg t ht)) 3
        rw [scvCurvature, div_pos_iff_of_pos_right hv] at hk
        exact le_antisymm (not_lt.1 hk) (Real.sqrt_nonneg _)
      have hc : deriv γ t ⨯₃ deriv (deriv γ) t = 0 := by
        by_contra h
        exact absurd hz ((scvLen_pos_iff _).2 h).ne'
      rw [scv_cross_eq_zero_of_orth (hreg t ht) (horth t ht) hc]
      simp [geoProj]

/-- The geodesic equations: let `x` be a chart and `γ(t) = x(u(t), v(t))`. Then `γ` is a geodesic
if and only if `u'' + Γ^1_11 u'^2 + 2Γ^1_12 u'v' + Γ^1_22 v'^2 = 0` and
`v'' + Γ^2_11 u'^2 + 2Γ^2_12 u'v' + Γ^2_22 v'^2 = 0`, with the symbols at `(u(t), v(t))`. These are
the geodesic equations.

In Lean: at one point, where
`γ'' = u'' x_u + v'' x_v + u' (u' x_uu + v' x_uv) + v' (u' x_uv + v' x_vv)` and `x_u`, `x_v` are
linearly independent. -/
@[book "prop:geo-equations"]
theorem geo_equations (xu xv N xuu xuv xvv : Fin 3 → ℝ) (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hΓ : EgrChristoffel xu xv N xuu xuv xvv Γ) (hN : N ⬝ᵥ N = 1) (hu : N ⬝ᵥ xu = 0)
    (hv : N ⬝ᵥ xv = 0) (hind : ∀ p q : ℝ, p • xu + q • xv = 0 → p = 0 ∧ q = 0)
    (u' v' u'' v'' : ℝ) :
    geoProj N (u'' • xu + v'' • xv + u' • (u' • xuu + v' • xuv) + v' • (u' • xuv + v' • xvv)) =
        0 ↔
      u'' + Γ 0 0 0 * u' ^ 2 + 2 * Γ 0 0 1 * u' * v' + Γ 0 1 1 * v' ^ 2 = 0 ∧
        v'' + Γ 1 0 0 * u' ^ 2 + 2 * Γ 1 0 1 * u' * v' + Γ 1 1 1 * v' ^ 2 = 0 := by
  rw [geo_covariant_chart xu xv N xuu xuv xvv Γ hΓ hN hu hv u' v' u'' v'' u' v']
  have e1 : u'' + Γ 0 0 0 * u' * u' + Γ 0 0 1 * (u' * v' + v' * u') + Γ 0 1 1 * v' * v' =
      u'' + Γ 0 0 0 * u' ^ 2 + 2 * Γ 0 0 1 * u' * v' + Γ 0 1 1 * v' ^ 2 := by ring
  have e2 : v'' + Γ 1 0 0 * u' * u' + Γ 1 0 1 * (u' * v' + v' * u') + Γ 1 1 1 * v' * v' =
      v'' + Γ 1 0 0 * u' ^ 2 + 2 * Γ 1 0 1 * u' * v' + Γ 1 1 1 * v' ^ 2 := by ring
  rw [e1, e2]
  constructor
  · exact hind _ _
  · rintro ⟨h1, h2⟩
    rw [h1, h2, zero_smul, zero_smul, add_zero]

/-- Geodesics of the sphere: let `p` be a point of the unit sphere and `w ∈ T_pS^2` with `w ≠ 0`.
The geodesic with `γ(0) = p` and `γ'(0) = w` is `γ_w(t) = cos(‖w‖t) p + sin(‖w‖t) w/‖w‖`. So the
geodesics of the sphere are the great circles, run with constant speed, and the constant curves.

In Lean: with `r = ‖w‖` and `e = w/‖w‖`, the curve starts at `γ(0) = p` with `γ'(0) = r e = w`,
it stays on the sphere, its acceleration is `-r^2 γ`, and the tangent part of the acceleration
for the normal `N = γ` is zero.

Partial: The uniqueness of the geodesic with given initial point and velocity is left out, and
so is the consequence that each geodesic of the sphere is a great circle run with constant speed
or a constant curve. -/
@[book "prop:geo-sphere"]
theorem geo_sphere (p e : Fin 3 → ℝ) (r : ℝ) (hp : p ⬝ᵥ p = 1) (he : e ⬝ᵥ e = 1)
    (hpe : p ⬝ᵥ e = 0) (t : ℝ) :
    let γ := fun s : ℝ => Real.cos (r * s) • p + Real.sin (r * s) • e
    let γ' := fun s : ℝ => (-(r * Real.sin (r * s))) • p + (r * Real.cos (r * s)) • e
    γ 0 = p ∧ γ' 0 = r • e ∧
    γ t ⬝ᵥ γ t = 1 ∧ HasDerivAt γ (γ' t) t ∧ HasDerivAt γ' (-(r ^ 2) • γ t) t ∧
      geoProj (γ t) (-(r ^ 2) • γ t) = 0 := by
  intro γ γ'
  refine ⟨by simp [γ], by simp [γ'], ?_⟩
  have hl : ∀ s, HasDerivAt (fun s => r * s) r s := fun s => by
    simpa using (hasDerivAt_id' (x := s)).const_mul r
  have h1 : γ t ⬝ᵥ γ t = 1 := by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hp, he, hpe, dotProduct_comm e p]
    linear_combination Real.cos_sq_add_sin_sq (r * t)
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h := (((Real.hasDerivAt_cos (r * t)).comp t (hl t)).smul_const p).add
      (((Real.hasDerivAt_sin (r * t)).comp t (hl t)).smul_const e)
    exact h.congr_deriv (by simp only [γ']; module)
  · have h := ((((Real.hasDerivAt_sin (r * t)).comp t (hl t)).const_mul r).neg.smul_const p).add
      ((((Real.hasDerivAt_cos (r * t)).comp t (hl t)).const_mul r).smul_const e)
    exact h.congr_deriv (by simp only [γ]; module)
  · exact (geo_principal_normal _ _ h1).2 ⟨_, rfl⟩

/-- Clairaut's relation: let `γ` be a geodesic with unit speed on the surface of revolution. Then
`r cos θ = φ^2 u' = c` is constant along `γ`. This is Clairaut's relation. Conversely, a curve
with unit speed for which `φ^2 u'` is constant, and which is not a parallel on any interval of
`t`, is a geodesic.

In Lean: the first claim, from the first geodesic equation `u'' + 2 (φ'/φ) u'v' = 0` of the surface
of revolution, written as `φ u'' + 2 φ' u'v' = 0`.

Partial: The converse is left out. -/
@[book "thm:geo-clairaut"]
theorem geo_clairaut {φ φ' u' u'' v v' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hu : ∀ t, HasDerivAt u' (u'' t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (heq : ∀ t, φ (v t) * u'' t + 2 * φ' (v t) * u' t * v' t = 0) (s t : ℝ) :
    φ (v s) ^ 2 * u' s = φ (v t) ^ 2 * u' t := by
  have hd : ∀ t, HasDerivAt (fun t => φ (v t) ^ 2 * u' t) 0 t := by
    intro t
    have h0 := (hφ (v t)).comp t (hv t)
    have h1 : HasDerivAt (fun t => φ (v t)) (φ' (v t) * v' t) t := h0
    have h := (h1.fun_pow 2).fun_mul (hu t)
    convert h using 1
    linear_combination (-φ (v t)) * heq t
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-! ### The exponential map and distance -/

/-- Exponential map: let `p ∈ S`. For `w ∈ T_pS` such that the geodesic `γ_w` with `γ_w(0) = p`
and `γ_w'(0) = w` is defined on `[0, 1]`, the exponential map at `p` is `exp_p(w) = γ_w(1)`.

In Lean: the relation `q = exp_p(w)`, with a geodesic on an open interval that contains
`[0, 1]`. -/
@[book "def:geo-exponential-map"]
def GeoExp (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (p w q : Fin 3 → ℝ) : Prop :=
  ∃ (γ : ℝ → Fin 3 → ℝ) (ε : ℝ), 0 < ε ∧ GeoGeodesic S N γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
    deriv γ 0 = w ∧ γ 1 = q

/-- Intrinsic distance: let `S` be a connected surface. The intrinsic distance `d(p, q)` between
two points of `S` is the infimum of the lengths of the piecewise smooth curves on `S` from `p` to
`q`.

In Lean: a piecewise smooth curve is continuous on `[a, b]` and `C^1` outside a finite set. -/
@[book "def:geo-distance"]
noncomputable def geoDist (S : Set (Fin 3 → ℝ)) (p q : Fin 3 → ℝ) : ℝ :=
  sInf {L | ∃ (α : ℝ → Fin 3 → ℝ) (a b : ℝ) (P : Finset ℝ), a ≤ b ∧ α a = p ∧ α b = q ∧
    (∀ t ∈ Icc a b, α t ∈ S) ∧ ContinuousOn α (Icc a b) ∧
    (∀ t ∈ Icc a b, t ∉ P → ContDiffAt ℝ 1 α t) ∧ L = ffmLength α a b}

/-- Energy of a curve: the energy of a piecewise smooth curve `α : [a, b] → S` is
`E(α) = 1/2 ∫_a^b ‖α'(t)‖^2 dt`. -/
@[book "def:geo-energy"]
noncomputable def geoEnergy (α : ℝ → Fin 3 → ℝ) (a b : ℝ) : ℝ :=
  1 / 2 * ∫ t in a..b, deriv α t ⬝ᵥ deriv α t

/-- Bertrand, Diguet and Puiseux: let `C(r)` be the length of the geodesic circle of radius `r`
about `p`. Then `C(r) = 2πr - (π/3) K(p) r^3 + O(r^4)` and
`K(p) = lim_{r → 0} (3/π) (2πr - C(r))/r^3`.

In Lean: the second formula from the first.

Partial: The first formula, the expansion of `C(r)` for the geodesic circle, is left out. -/
theorem geo_circumference (C R : ℝ → ℝ) (K M δ : ℝ) (hδ : 0 < δ)
    (hC : ∀ r, C r = 2 * π * r - π / 3 * K * r ^ 3 + R r)
    (hR : ∀ r, 0 < r → r < δ → |R r| ≤ M * r ^ 4) :
    Tendsto (fun r => 3 / π * ((2 * π * r - C r) / r ^ 3)) (𝓝[>] 0) (𝓝 K) := by
  have h0 : Tendsto (fun r => R r / r ^ 3) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r => M * r)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have h3 : 0 < r ^ 3 := pow_pos hr.1 3
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3]
      calc |R r| ≤ M * r ^ 4 := hR r hr.1 hr.2
        _ = M * r * r ^ 3 := by ring
    · have h : Tendsto (fun r : ℝ => M * r) (𝓝 0) (𝓝 (M * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r => K - 3 / π * (R r / r ^ 3)) (𝓝[>] 0) (𝓝 K) := by
    simpa using (tendsto_const_nhds (x := K)).sub (h0.const_mul (3 / π))
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [hC]
  field_simp
  ring

/-! ### Algorithms -/

/-- One step of the method of Runge and Kutta for `y' = f(y)` with the step `h`. -/
noncomputable def geoRK4Step (f : (Fin 4 → ℝ) → Fin 4 → ℝ) (h : ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  let k₁ := f y
  let k₂ := f (y + (h / 2) • k₁)
  let k₃ := f (y + (h / 2) • k₂)
  let k₄ := f (y + h • k₃)
  y + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- A geodesic by the Runge-Kutta method: the input is the symbols, an initial state
`y₀ = (u₀, v₀, u₀', v₀')`, a time `T` and a number `n` of steps. Set `h = T/n`. For
`i = 0, 1, ..., n - 1`, compute `k₁ = f(y_i)`, `k₂ = f(y_i + h k₁/2)`, `k₃ = f(y_i + h k₂/2)` and
`k₄ = f(y_i + h k₃)`, and set `y_{i+1} = y_i + h(k₁ + 2k₂ + 2k₃ + k₄)/6`. Return `y₀, ..., y_n`.

In Lean: for any field `f`; `geoGeodesicField Γ` is the field of the geodesic equations. The
value at `i ≤ n` is `y_i`. -/
@[book "alg:geo-integrate"]
noncomputable def geoIntegrateAlg (f : (Fin 4 → ℝ) → Fin 4 → ℝ) (y₀ : Fin 4 → ℝ) (T : ℝ) (n : ℕ)
    (i : ℕ) : Fin 4 → ℝ :=
  (geoRK4Step f (T / n))^[i] y₀

/-- The field `(u', v', -Σ Γ^1_ij x^i' x^j', -Σ Γ^2_ij x^i' x^j')` of the geodesic equations for
the symbols `Γ` as functions of `(u, v)`. -/
noncomputable def geoGeodesicField (Γ : ℝ × ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![y 2, y 3, -∑ i, ∑ j, Γ (y 0, y 1) 0 i j * ![y 2, y 3] i * ![y 2, y 3] j,
    -∑ i, ∑ j, Γ (y 0, y 1) 1 i j * ![y 2, y 3] i * ![y 2, y 3] j]

/-- The miss `F(w)` of the shooting method: the end point at time `1` of the geodesic from `p`
with the velocity `w`, minus `q`. -/
noncomputable def geoShootMiss (Γ : ℝ × ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ) (p q : ℝ × ℝ) (n : ℕ)
    (w : ℝ × ℝ) : ℝ × ℝ :=
  let y := geoIntegrateAlg (geoGeodesicField Γ) ![p.1, p.2, w.1, w.2] 1 n n
  (y 0 - q.1, y 1 - q.2)

/-- A geodesic between two points by shooting: the input is the symbols, the points `(p₁, p₂)`
and `(q₁, q₂)` in the chart, a first guess `w`, the number `n` of steps, a step `δ` for the
differences, a tolerance and a largest number of iterations. Compute `F(w)` with
`alg:geo-integrate`, from the state `(p₁, p₂, w₁, w₂)` to the time `1`. If `‖F(w)‖` is below the
tolerance, or the iterations are used up, return `w` and `‖F(w)‖`. For `j = 1, 2`, form the `j`-th
column of the matrix `J` of `F'(w)` as `(F(w + δe_j) - F(w - δe_j))/(2δ)`. Replace `w` by
`w - J⁻¹F(w)`, and go to step 1.

In Lean: the first argument after `tol` is the number of iterations that are left. `J⁻¹F(w)` is
found by Cramer's rule. -/
@[book "alg:geo-shooting"]
noncomputable def geoShootAlg (Γ : ℝ × ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ) (p q : ℝ × ℝ) (n : ℕ)
    (δ tol : ℝ) : ℕ → ℝ × ℝ → (ℝ × ℝ) × ℝ
  | 0, w =>
    let F := geoShootMiss Γ p q n w
    (w, √(F.1 ^ 2 + F.2 ^ 2))
  | k + 1, w =>
    let F := geoShootMiss Γ p q n w
    if √(F.1 ^ 2 + F.2 ^ 2) < tol then (w, √(F.1 ^ 2 + F.2 ^ 2)) else
      let c₁ := (2 * δ)⁻¹ • (geoShootMiss Γ p q n (w + (δ, 0)) - geoShootMiss Γ p q n (w - (δ, 0)))
      let c₂ := (2 * δ)⁻¹ • (geoShootMiss Γ p q n (w + (0, δ)) - geoShootMiss Γ p q n (w - (0, δ)))
      let d := c₁.1 * c₂.2 - c₂.1 * c₁.2
      geoShootAlg Γ p q n δ tol k
        (w - ((F.1 * c₂.2 - c₂.1 * F.2) / d, (c₁.1 * F.2 - c₁.2 * F.1) / d))

/-- Parallel transport along a curve: the input is the symbols, a curve `c(t) = (u(t), v(t))`
with its derivative, the components `(a₀, b₀)` of a tangent vector in the basis `x_u`, `x_v` at
`c(0)`, a time `T` and a number `n` of steps. Let `f(t, 0, a, b) = (1, 0, r₁, r₂)`, where
`r_k = -Σ_{i,j} Γ^k_ij(c(t)) c_i'(t) w_j` with `w = (a, b)`. Solve `y' = f(y)` from
`(0, 0, a₀, b₀)` by `alg:geo-integrate` with the time `T` and `n` steps. Return the last two
components of `y_n`. -/
@[book "alg:geo-transport"]
noncomputable def geoTransportAlg (Γ : ℝ × ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ) (c : ℝ → ℝ × ℝ)
    (c' : ℝ → Fin 2 → ℝ) (a₀ b₀ T : ℝ) (n : ℕ) : ℝ × ℝ :=
  let f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y =>
    ![1, 0, -∑ i, ∑ j, Γ (c (y 0)) 0 i j * c' (y 0) i * ![y 2, y 3] j,
      -∑ i, ∑ j, Γ (c (y 0)) 1 i j * c' (y 0) i * ![y 2, y 3] j]
  let y := geoIntegrateAlg f ![0, 0, a₀, b₀] T n n
  (y 2, y 3)

end Math3.G3
