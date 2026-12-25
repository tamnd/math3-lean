/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Math3.G3.Ch08Geodesics

/-!
# G3 Chapter 9: the local Gauss-Bonnet theorem

This module states and proves the results of Chapter 9 of the volume G3.

* The algebraic value of the covariant derivative of a unit field in a positive frame, and the
  derivative of the angle between two unit fields.
* Curvilinear polygons and their exterior angles, and the geodesic curvature of the equator.
* The angle sum of a geodesic polygon and the theorem of Girard, as consequences of the
  Gauss-Bonnet formula.
* The holonomy angle and the algorithm that finds it.

A positive orthonormal frame `e₁`, `e₂` of the tangent plane has `N × e₁ = e₂` and
`N × e₂ = -e₁`. A unit field at the angle `ψ` against `e₁` is `w = cos ψ e₁ + sin ψ e₂`, and the
algebraic value `[Dw/dt] = ⟨w', N × w⟩` uses `N × w = -sin ψ e₁ + cos ψ e₂`.

Not stated here: the hemisphere example (`prop:lgb-hemisphere`, only the geodesic curvature of the
equator is checked), the curvature claim `b_u - a_v = -K √(EG - F^2)` of `lem:lgb-frame`, simple
regions (`def:lgb-simple-region`), the theorem of turning tangents in a chart
(`thm:lgb-turning-tangents-patch`), the local Gauss-Bonnet theorem (`thm:lgb-gauss-bonnet`),
geodesic triangles (`def:lgb-geodesic-triangle`), the theorem of Legendre (`thm:lgb-legendre`),
holonomy and curvature (`thm:lgb-holonomy`), transport around a latitude (`prop:lgb-foucault`),
closed geodesics where `K ≤ 0` (`cor:lgb-no-closed-geodesic`) and curvature as holonomy per area
(`prop:lgb-small-loop`). The theorems `thm:lgb-angle-sum`, `thm:lgb-girard` and `prop:lgb-no-digon`
are stated with the Gauss-Bonnet formula as a hypothesis.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Matrix

/-! ### Angles and the covariant derivative -/

/-- The frame lemma: let `x : U → S` be a positive chart with the frame `e₁`, `e₂` and the
functions `a` and `b`. Let `α(t) = x(u(t), v(t))` be a differentiable curve, `w` a differentiable
unit tangent field along it and `ψ` an angle of `w` against `e₁`. Then `[Dw/dt] = ψ' + a u' + b v'`.
The functions `a` and `b` satisfy `b_u - a_v = -K √(EG - F^2)`.

In Lean: the first claim at one point, with the derivatives `e₁'`, `e₂'` of the frame along the
curve and `c = ⟨e₁', e₂⟩ = a u' + b v'`. Then
`w' = ψ'(-sin ψ e₁ + cos ψ e₂) + cos ψ e₁' + sin ψ e₂'`
by the product rule.

Partial: The second claim, the formula for `b_u - a_v` with the curvature `K`, is left out. -/
theorem lgb_frame (e₁ e₂ e₁' e₂' : Fin 3 → ℝ) (ψ ψ' : ℝ) (h₁₁ : e₁ ⬝ᵥ e₁ = 1)
    (h₂₂ : e₂ ⬝ᵥ e₂ = 1) (h₁₂ : e₁ ⬝ᵥ e₂ = 0) (hd₁ : e₁' ⬝ᵥ e₁ = 0) (hd₂ : e₂' ⬝ᵥ e₂ = 0)
    (hc : e₂' ⬝ᵥ e₁ = -(e₁' ⬝ᵥ e₂)) :
    (ψ' • (-sin ψ • e₁ + cos ψ • e₂) + cos ψ • e₁' + sin ψ • e₂') ⬝ᵥ
        (-sin ψ • e₁ + cos ψ • e₂) = ψ' + e₁' ⬝ᵥ e₂ := by
  have h₂₁ : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm]; exact h₁₂
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h₁₁,
    h₂₂, h₁₂, h₂₁, hd₁, hd₂, hc]
  linear_combination (ψ' + e₁' ⬝ᵥ e₂) * sin_sq_add_cos_sq ψ

/-- The derivative of the angle between two fields: let `v` and `w` be differentiable unit
tangent fields along a curve on an oriented surface, and let `φ` be a differentiable angle from
`v` to `w`. Then `[Dw/dt] - [Dv/dt] = dφ/dt`.

In Lean: at one point, with the angles `ψ` of `w` and `χ` of `v` against `e₁` and `φ = ψ - χ`, so
`φ' = ψ' - χ'`. -/
@[book "thm:lgb-angle-derivative"]
theorem lgb_angle_derivative (e₁ e₂ e₁' e₂' : Fin 3 → ℝ) (ψ ψ' χ χ' : ℝ) (h₁₁ : e₁ ⬝ᵥ e₁ = 1)
    (h₂₂ : e₂ ⬝ᵥ e₂ = 1) (h₁₂ : e₁ ⬝ᵥ e₂ = 0) (hd₁ : e₁' ⬝ᵥ e₁ = 0) (hd₂ : e₂' ⬝ᵥ e₂ = 0)
    (hc : e₂' ⬝ᵥ e₁ = -(e₁' ⬝ᵥ e₂)) :
    (ψ' • (-sin ψ • e₁ + cos ψ • e₂) + cos ψ • e₁' + sin ψ • e₂') ⬝ᵥ
          (-sin ψ • e₁ + cos ψ • e₂) -
        (χ' • (-sin χ • e₁ + cos χ • e₂) + cos χ • e₁' + sin χ • e₂') ⬝ᵥ
          (-sin χ • e₁ + cos χ • e₂) = ψ' - χ' := by
  rw [lgb_frame e₁ e₂ e₁' e₂' ψ ψ' h₁₁ h₂₂ h₁₂ hd₁ hd₂ hc,
    lgb_frame e₁ e₂ e₁' e₂' χ χ' h₁₁ h₂₂ h₁₂ hd₁ hd₂ hc]
  ring

/-! ### Curvilinear polygons -/

/-- Curvilinear polygon: let `S` be an oriented surface. A curvilinear polygon on `S` is a
continuous closed curve `α : [0, ℓ] → S` with `α(s) ≠ α(s')` for `0 ≤ s < s' < ℓ`, together with a
partition `0 = s₀ < s₁ < ... < s_k = ℓ` such that the restriction `α_i` of `α` to
`[s_{i-1}, s_i]` is of class `C^2` with `‖α_i'‖ = 1`, for each `i`. The points `α(s_i)` are its
vertices and the curves `α_i` are its sides.

In Lean: the partition is `s : Fin (k + 1) → ℝ`, and the derivatives on a side are taken within
the side. -/
@[book "def:lgb-curvilinear-polygon"]
def LgbPolygon (S : Set (Fin 3 → ℝ)) (α : ℝ → Fin 3 → ℝ) (ℓ : ℝ) (k : ℕ) (s : Fin (k + 1) → ℝ) :
    Prop :=
  ContinuousOn α (Icc 0 ℓ) ∧ (∀ t ∈ Icc 0 ℓ, α t ∈ S) ∧ α 0 = α ℓ ∧ InjOn α (Ico 0 ℓ) ∧
    StrictMono s ∧ s 0 = 0 ∧ s (Fin.last k) = ℓ ∧
    ∀ i : Fin k, ContDiffOn ℝ 2 α (Icc (s i.castSucc) (s i.succ)) ∧
      ∀ t ∈ Icc (s i.castSucc) (s i.succ),
        scvLen (derivWithin α (Icc (s i.castSucc) (s i.succ)) t) = 1

/-- Exterior angle: let `α(s_i)` be a vertex of a curvilinear polygon that is not a cusp. The
exterior angle of a curvilinear polygon at this vertex is the number `θ_i ∈ (-π, π)` with
`T_i^+ = cos θ_i T_i^- + sin θ_i (N × T_i^-)`.

In Lean: the relation between `θ` and the unit tangents `T⁻`, `T⁺` before and after the vertex. -/
@[book "def:lgb-exterior-angle"]
def LgbExteriorAngle (Tm Tp N : Fin 3 → ℝ) (θ : ℝ) : Prop :=
  θ ∈ Ioo (-π) π ∧ Tp = cos θ • Tm + sin θ • (N ⨯₃ Tm)

/-- The geodesic curvature of the equator `α(s) = (cos s, sin s, 0)` of the unit sphere is `0`,
since the outward normal is `N = α` and `α'' = -α`.

This is not the statement of `prop:lgb-hemisphere`: Lean checks only that the geodesic
curvature of the equator is `0`, not the region `x(D)`, the turning of the tangent, the line
integral or the integral of `K` over the hemisphere. -/
theorem lgb_hemisphere (s : ℝ) :
    (-![cos s, sin s, 0]) ⬝ᵥ (![cos s, sin s, 0] ⨯₃ ![-sin s, cos s, 0]) = 0 := by
  rw [neg_dotProduct, dot_self_cross, neg_zero]

/-! ### Geodesic polygons -/

/-- The angle sum of a geodesic polygon: let `P` be a geodesic polygon with `n` vertices and the
interior angles `α_1, ..., α_n`. Then `α_1 + ... + α_n = (n - 2)π + ∬_P K dA`. In particular a
geodesic triangle `T` with the interior angles `α`, `β`, `γ` has `α + β + γ = π + ∬_T K dA`.

In Lean: the step from the Gauss-Bonnet formula `∬_P K dA + Σ θ_i = 2π` with the sides geodesics,
and `θ_i = π - α_i`.

Partial: The Gauss-Bonnet formula is a hypothesis, so the theorem itself is left out. -/
theorem lgb_angle_sum (n : ℕ) (θ α : Fin n → ℝ) (I : ℝ) (hgb : I + ∑ i, θ i = 2 * π)
    (hθ : ∀ i, θ i = π - α i) : ∑ i, α i = (n - 2) * π + I := by
  simp only [hθ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hgb
  linarith

/-- Girard's theorem: a geodesic triangle `T` on a sphere of radius `r` with the interior angles
`α`, `β`, `γ` has the area `A(T) = r^2 (α + β + γ - π)`.

In Lean: the step from the angle sum `α + β + γ = π + ∬_T K dA` with `K = 1/r^2`, so that
`∬_T K dA = A/r^2`.

Partial: The angle sum is a hypothesis, so the theorem itself is left out. -/
theorem lgb_girard (r A α β γ : ℝ) (hr : r ≠ 0) (h : α + β + γ = π + A / r ^ 2) :
    A = r ^ 2 * (α + β + γ - π) := by
  rw [h]
  field_simp
  ring

/-- No geodesic digons where `K ≤ 0`: let `S` be an oriented surface with `K ≤ 0` at each point.
Then there is no geodesic polygon on `S` with two vertices. So two arcs of geodesics from a point
`p` to a point `q ≠ p` never bound a simple region together.

In Lean: the angle sum `α_1 + α_2 = ∬ K dA` of a digon, with the interior angles in `(0, π)`,
is not possible when `∬ K dA ≤ 0`.

Partial: There is no surface and no geodesic polygon here. The angle sum of a digon from
`thm:lgb-angle-sum` is a hypothesis, and the claim on two arcs of geodesics from `p` to `q` is
left out. -/
@[book "prop:lgb-no-digon"]
theorem lgb_no_digon (α₁ α₂ I : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hK : I ≤ 0)
    (hsum : α₁ + α₂ = I) : False := by
  linarith

/-! ### Holonomy -/

/-- Holonomy angle: let `α` be a closed curvilinear polygon on an oriented surface, with
`α(0) = α(ℓ) = p`. The holonomy angle of `α` is the number `Δ`, defined up to a multiple of `2π`,
such that parallel transport along `α` maps each tangent vector at `p` to the same vector turned
by `Δ` in `T_pS`.

In Lean: for a smooth closed curve, with the unit normal field `N` and the parallel transport
`GeoTransport`. -/
@[book "def:lgb-holonomy"]
def LgbHolonomy (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (α : ℝ → Fin 3 → ℝ) (ℓ Δ : ℝ) :
    Prop :=
  ∀ w ∈ rsfTangentPlane S (α 0), GeoTransport N α 0 ℓ w (cos Δ • w + sin Δ • (N (α 0) ⨯₃ w))

/-- The unit normal of a chart at `q`, with `x_u` and `x_v` from central differences with the
step `h`. -/
noncomputable def lgbNormal (x : ℝ × ℝ → Fin 3 → ℝ) (h : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let xu := (2 * h)⁻¹ • (x (q.1 + h, q.2) - x (q.1 - h, q.2))
  let xv := (2 * h)⁻¹ • (x (q.1, q.2 + h) - x (q.1, q.2 - h))
  (scvLen (xu ⨯₃ xv))⁻¹ • (xu ⨯₃ xv)

/-- One step of the transport along the piece `c` from the time `t` with the step `τ`: a step of
the method of Runge and Kutta for `w' = -⟨w, N'⟩ N`, then the normal part of `w` is taken away and
its length is restored. -/
noncomputable def lgbTransportStep (x : ℝ × ℝ → Fin 3 → ℝ) (h : ℝ) (c : ℝ → ℝ × ℝ) (τ t : ℝ)
    (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let N := fun s => lgbNormal x h (c s)
  let f := fun s (y : Fin 3 → ℝ) => -(y ⬝ᵥ ((2 * h)⁻¹ • (N (s + h) - N (s - h)))) • N s
  let k₁ := f t w
  let k₂ := f (t + τ / 2) (w + (τ / 2) • k₁)
  let k₃ := f (t + τ / 2) (w + (τ / 2) • k₂)
  let k₄ := f (t + τ) (w + τ • k₃)
  let y := w + (τ / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)
  let y' := y - (y ⬝ᵥ N (t + τ)) • N (t + τ)
  (scvLen w / scvLen y') • y'

/-- The holonomy of a closed curve: the input is a chart `x`, a closed curve given as pieces
`t ↦ (u(t), v(t))`, `0 ≤ t ≤ 1`, and a number `n` of steps on each piece. Start with
`w = x_u/‖x_u‖` at the first point. On each piece, take `n` steps of the classical Runge-Kutta
method for the transport equation, with `N'` from central differences. After each step, take away
the normal part of `w` at the new point and restore its length. Return the angle from the first
vector `w₀` to the last vector `w₁`, as `atan2(N · (w₀ × w₁), w₀ · w₁)`.

In Lean: the derivatives use central differences with the step `h`, and `atan2(y, x)` is the
argument of `x + iy`. -/
@[book "alg:lgb-holonomy"]
noncomputable def lgbHolonomyAlg (x : ℝ × ℝ → Fin 3 → ℝ) (h : ℝ) (c₀ : ℝ → ℝ × ℝ)
    (pieces : List (ℝ → ℝ × ℝ)) (n : ℕ) : ℝ :=
  let q := c₀ 0
  let xu := (2 * h)⁻¹ • (x (q.1 + h, q.2) - x (q.1 - h, q.2))
  let w₀ := (scvLen xu)⁻¹ • xu
  let piece := fun (w : Fin 3 → ℝ) (c : ℝ → ℝ × ℝ) =>
    (List.range n).foldl (fun y i => lgbTransportStep x h c (1 / n) (i / n) y) w
  let w₁ := (c₀ :: pieces).foldl piece w₀
  Complex.arg ⟨w₀ ⬝ᵥ w₁, lgbNormal x h q ⬝ᵥ (w₀ ⨯₃ w₁)⟩

end Math3.G3
