/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Math3.G3.Ch06GaussCurvature

/-!
# G3 Chapter 11: minimal surfaces

This module states and proves the results of Chapter 11 of the volume G3.

* Normal variations, the first variation of the area at one point, minimal surfaces and the
  minimal surface equation of a graph.
* The mean curvature of a surface of revolution, the catenoid, and the surfaces of Scherk and
  Enneper.
* Isothermal charts: `x_uu + x_vv = 2λ^2 H N`.
* Weierstrass data, the formulas `E = G` and `F = 0` for their surfaces, the associate family,
  and the algorithm of the surface of polynomial data.
* The curvature `K = -k₁^2` and the conformal Gauss map of a minimal surface.
* The problem of Plateau, and the algorithms of the catenoids through two rings and of a
  minimal graph by relaxation.

Not stated here: minimal charts as the critical points of the area (`cor:msf-critical`), the
theorem of Catalan (`thm:msf-catalan`), isothermal coordinates on minimal surfaces
(`thm:msf-isothermal`), compact minimal surfaces (`thm:msf-no-compact`), the curvature of the
surface of Weierstrass data (`prop:msf-curvature-data`), the total curvature of the surface of
Enneper (`prop:msf-enneper-total`), the theorem of Douglas and Radó (`thm:msf-douglas-rado`)
and the theorem of Bernstein (`thm:msf-bernstein`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Matrix
open Complex (I normSq)

/-! ### Variations of the area -/

/-- Normal variation: let `D ⊆ U` be a bounded open set whose closure lies in `U`, and let
`φ : U → ℝ` be a smooth function. The normal variation of `x(D̄)` by `φ` is the family of maps
`x^t(u, v) = x(u, v) + t φ(u, v) N(u, v)` for `(u, v) ∈ D̄` and `t ∈ (-ε, ε)`. Its area function
is `A(t) = ∬_D ‖x^t_u × x^t_v‖ du dv`.

In Lean: the unit normal `N` of the chart is a function of `(u, v)`. The area function is
`msfVariationArea`. -/
@[book "def:msf-normal-variation"]
def msfVariation (x N : ℝ × ℝ → Fin 3 → ℝ) (φ : ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    Fin 3 → ℝ :=
  x q + (t * φ q) • N q

/-- The area function `A(t)` of a normal variation, with the area element `√(EG - F^2)`, which
is `‖x^t_u × x^t_v‖`. -/
noncomputable def msfVariationArea (x N : ℝ × ℝ → Fin 3 → ℝ) (φ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ))
    (t : ℝ) : ℝ :=
  ffmArea (msfVariation x N φ t) D

/-- The first variation of area: let `x^t` be the normal variation of `x(D̄)` by `φ`. Then
`A(t)` is defined for small `|t|`, and `A'(0) = -2 ∬_D H φ √(EG - F^2) du dv`.

In Lean: the derivative at `t = 0` of the area element `√(E^t G^t - (F^t)^2)` at one point, with
`x^t_u = x_u + t (φ_u N + φ N_u)` and `x^t_v = x_v + t (φ_v N + φ N_v)`, and with `e = -⟨x_u, N_u⟩`,
`f = -⟨x_u, N_v⟩ = -⟨x_v, N_u⟩` and `g = -⟨x_v, N_v⟩`.

Partial: The derivative under the integral sign, and so the formula for `A'(0)`, is left out. -/
theorem msf_first_variation {xu xv N Nu Nv : Fin 3 → ℝ} {φ φu φv : ℝ}
    (hu : N ⬝ᵥ xu = 0) (hv : N ⬝ᵥ xv = 0) (hs : xu ⬝ᵥ Nv = xv ⬝ᵥ Nu)
    (hD : 0 < xu ⬝ᵥ xu * (xv ⬝ᵥ xv) - (xu ⬝ᵥ xv) ^ 2) :
    let E := xu ⬝ᵥ xu
    let F := xu ⬝ᵥ xv
    let G := xv ⬝ᵥ xv
    let e := -(xu ⬝ᵥ Nu)
    let f := -(xu ⬝ᵥ Nv)
    let g := -(xv ⬝ᵥ Nv)
    let H := (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2))
    let a := fun t : ℝ => xu + t • (φu • N + φ • Nu)
    let b := fun t : ℝ => xv + t • (φv • N + φ • Nv)
    HasDerivAt (fun t => √(a t ⬝ᵥ a t * (b t ⬝ᵥ b t) - (a t ⬝ᵥ b t) ^ 2))
      (-2 * H * φ * √(E * G - F ^ 2)) 0 := by
  intro E F G e f g H a b
  have ha : ∀ t, HasDerivAt a (φu • N + φ • Nu) t := fun t => by
    have h := ((hasDerivAt_id' (x := t)).smul_const (φu • N + φ • Nu)).const_add xu
    rwa [one_smul] at h
  have hb : ∀ t, HasDerivAt b (φv • N + φ • Nv) t := fun t => by
    have h := ((hasDerivAt_id' (x := t)).smul_const (φv • N + φ • Nv)).const_add xv
    rwa [one_smul] at h
  have hP := ((gmap_hasDerivAt_dot (ha 0) (ha 0)).fun_mul
    (gmap_hasDerivAt_dot (hb 0) (hb 0))).fun_sub ((gmap_hasDerivAt_dot (ha 0) (hb 0)).fun_pow 2)
  have ha0 : a 0 = xu := by simp [a]
  have hb0 : b 0 = xv := by simp [b]
  rw [ha0, hb0] at hP
  refine (hP.sqrt ?_).congr_deriv ?_
  · simpa only [ha0, hb0] using hD.ne'
  simp only [ha0, hb0, H, E, F, G, e, f, g]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm xu N, dotProduct_comm xv N, hu, hv, dotProduct_comm Nu xu,
    dotProduct_comm Nv xv, dotProduct_comm Nu xv, ← hs, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize hsq : √(xu ⬝ᵥ xu * (xv ⬝ᵥ xv) - (xu ⬝ᵥ xv) ^ 2) = s
  have hs2 : s ^ 2 = xu ⬝ᵥ xu * (xv ⬝ᵥ xv) - (xu ⬝ᵥ xv) ^ 2 := by
    rw [← hsq]
    exact Real.sq_sqrt hD.le
  have hs0 : s ≠ 0 := by
    rw [← hsq]
    exact (Real.sqrt_pos.2 hD).ne'
  rw [← hs2]
  field_simp
  ring

/-- Minimal surface: a regular surface is a minimal surface if its mean curvature is `0` at
each point. A parametrization `x` is minimal if `H = 0` on its domain.

In Lean: with the matrix `W p` of the shape operator at each point `p` of `S`. -/
@[book "def:msf-minimal-surface"]
def MsfMinimal (S : Set (Fin 3 → ℝ)) (W : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ p ∈ S, gcvMean (W p) = 0

/-- The minimal surface equation: let `h` be smooth on an open set `V ⊆ ℝ^2`, and let
`W = √(1 + h_x^2 + h_y^2)`. The graph of `h` has the mean curvature
`H = ((1 + h_y^2) h_xx - 2 h_x h_y h_xy + (1 + h_x^2) h_yy)/(2W^3)` for the normal
`N = (-h_x, -h_y, 1)/W`. So the graph is minimal if and only if
`(1 + h_y^2) h_xx - 2 h_x h_y h_xy + (1 + h_x^2) h_yy = 0`.

In Lean: at one point, with `h_x = p`, `h_y = q`, `h_xx = r`, `h_xy = s` and `h_yy = t`, as in
`prop:gcv-graph`. -/
@[book "prop:msf-minimal-equation"]
theorem msf_minimal_equation (p q r s t : ℝ) :
    let w := √(1 + p ^ 2 + q ^ 2)
    let N : Fin 3 → ℝ := w⁻¹ • ![-p, -q, 1]
    let xu : Fin 3 → ℝ := ![1, 0, p]
    let xv : Fin 3 → ℝ := ![0, 1, q]
    let E := xu ⬝ᵥ xu
    let F := xu ⬝ᵥ xv
    let G := xv ⬝ᵥ xv
    let e := N ⬝ᵥ ![0, 0, r]
    let f := N ⬝ᵥ ![0, 0, s]
    let g := N ⬝ᵥ ![0, 0, t]
    (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) =
        ((1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t) / (2 * w ^ 3) ∧
      ((e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) = 0 ↔
        (1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t = 0) := by
  intro w N xu xv E F G e f g
  have hH : (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) =
      ((1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t) / (2 * w ^ 3) :=
    (gcv_graph p q r s t).2.1
  have hw : w ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨hH, ?_⟩
  rw [hH, div_eq_zero_iff]
  simp [hw]

/-! ### Examples -/

/-- The mean curvature of a surface of revolution: the chart
`x(u, z) = (ρ(z) cos u, ρ(z) sin u, z)` with `ρ > 0` has
`H = (ρρ'' - 1 - ρ'^2)/(2ρ (1 + ρ'^2)^(3/2))` for the unit normal
`N = (cos u, sin u, -ρ')/√(1 + ρ'^2)`.

In Lean: at one point, with the derivatives of the chart written with `ρ`, `ρ'` and `ρ''`. -/
@[book "lem:msf-revolution-mean"]
theorem msf_revolution_mean (ρ ρ' ρ'' u : ℝ) (hρ : 0 < ρ) :
    let w := √(1 + ρ' ^ 2)
    let N : Fin 3 → ℝ := w⁻¹ • ![cos u, sin u, -ρ']
    let xu : Fin 3 → ℝ := ![-(ρ * sin u), ρ * cos u, 0]
    let xv : Fin 3 → ℝ := ![ρ' * cos u, ρ' * sin u, 1]
    let E := xu ⬝ᵥ xu
    let F := xu ⬝ᵥ xv
    let G := xv ⬝ᵥ xv
    let e := N ⬝ᵥ ![-(ρ * cos u), -(ρ * sin u), 0]
    let f := N ⬝ᵥ ![-(ρ' * sin u), ρ' * cos u, 0]
    let g := N ⬝ᵥ ![ρ'' * cos u, ρ'' * sin u, 0]
    (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) =
      (ρ * ρ'' - 1 - ρ' ^ 2) / (2 * ρ * w ^ 3) := by
  intro w N xu xv E F G e f g
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = 1 + ρ' ^ 2 := Real.sq_sqrt (by positivity)
  have hw : w ≠ 0 := hw0.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hc := sin_sq_add_cos_sq u
  have hE : E = ρ ^ 2 := by
    simp only [E, xu, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination ρ ^ 2 * hc
  have hF : F = 0 := by
    simp only [F, xu, xv, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have hG : G = 1 + ρ' ^ 2 := by
    simp only [G, xv, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination ρ' ^ 2 * hc
  have he : e = -ρ / w := by
    simp only [e, N, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination (-ρ / w) * hc
  have hf : f = 0 := by
    simp only [f, N, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have hg : g = ρ'' / w := by
    simp only [g, N, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination (ρ'' / w) * hc
  rw [hE, hF, hG, he, hf, hg, show ρ * ρ'' - 1 - ρ' ^ 2 = ρ * ρ'' - (1 + ρ' ^ 2) by ring, ← hw2]
  field_simp
  ring

/-- The catenoid: a connected minimal surface of revolution is a piece of a plane perpendicular
to the axis or a piece of a catenoid.

In Lean: the catenary `ρ(z) = a cosh(z/a)` has `ρ' = sinh(z/a)` and `ρ'' = cosh(z/a)/a`, and it
solves `ρρ'' - 1 - ρ'^2 = 0`, so the catenoid is minimal by `lem:msf-revolution-mean`.

Partial: That each connected minimal surface of revolution is a piece of a plane or of a catenoid is
left out. -/
theorem msf_catenoid (a v : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun z => a * cosh (z / a)) (sinh (v / a)) v ∧
      HasDerivAt (fun z => sinh (z / a)) (cosh (v / a) / a) v ∧
      a * cosh (v / a) * (cosh (v / a) / a) - 1 - sinh (v / a) ^ 2 = 0 := by
  have hd : HasDerivAt (fun z : ℝ => z / a) (1 / a) v := (hasDerivAt_id' (x := v)).div_const a
  refine ⟨?_, ?_, ?_⟩
  · convert hd.cosh.const_mul a using 1
    field_simp
  · convert hd.sinh using 1
    ring
  · rw [show a * cosh (v / a) * (cosh (v / a) / a) = cosh (v / a) ^ 2 by field_simp]
    linear_combination Real.cosh_sq_sub_sinh_sq (v / a)

/-- Scherk's surface: Scherk's surface is the graph of `h(x, y) = log(cos y / cos x)` for
`|x| < π/2` and `|y| < π/2`.

In Lean: the function `h` on `ℝ × ℝ`; its graph over the open square is the surface. -/
@[book "def:msf-scherk"]
noncomputable def msfScherk (q : ℝ × ℝ) : ℝ := log (cos q.2 / cos q.1)

/-- Enneper's surface: Enneper's surface is the image of the map
`x(u, v) = (u - u^3/3 + uv^2, v - v^3/3 + vu^2, u^2 - v^2)` for `(u, v) ∈ ℝ^2`. -/
@[book "def:msf-enneper"]
noncomputable def msfEnneper (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![q.1 - q.1 ^ 3 / 3 + q.1 * q.2 ^ 2, q.2 - q.2 ^ 3 / 3 + q.2 * q.1 ^ 2, q.1 ^ 2 - q.2 ^ 2]

/-! ### Isothermal charts -/

/-- Minimal surfaces and harmonic functions: let `x : U → ℝ^3` be a parametrization with
isothermal coordinates, `E = G = λ^2` and `F = 0`. Then `x_uu + x_vv = 2λ^2 H N`. So `x` is
minimal if and only if its three coordinate functions are harmonic.

In Lean: at one point, with the chart normal `N = x_u × x_v / λ^2`. The hypotheses on the second
derivatives are the derivatives of `E = G` and `F = 0` in `u` and in `v`. The surface is minimal at
the point when `H = 0`, and the coordinate function `x_i` is harmonic at the point when
`(x_i)_uu + (x_i)_vv = 0`. -/
@[book "thm:msf-harmonic"]
theorem msf_harmonic {xu xv xuu xuv xvv : Fin 3 → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hE : xu ⬝ᵥ xu = l ^ 2) (hG : xv ⬝ᵥ xv = l ^ 2) (hF : xu ⬝ᵥ xv = 0)
    (hEu : xu ⬝ᵥ xuu = xv ⬝ᵥ xuv) (hEv : xu ⬝ᵥ xuv = xv ⬝ᵥ xvv)
    (hFu : xuu ⬝ᵥ xv + xu ⬝ᵥ xuv = 0) (hFv : xuv ⬝ᵥ xv + xu ⬝ᵥ xvv = 0) :
    let N := (l ^ 2)⁻¹ • (xu ⨯₃ xv)
    let E := xu ⬝ᵥ xu
    let F := xu ⬝ᵥ xv
    let G := xv ⬝ᵥ xv
    let H := ((N ⬝ᵥ xuu) * G - 2 * (N ⬝ᵥ xuv) * F + (N ⬝ᵥ xvv) * E) / (2 * (E * G - F ^ 2))
    xuu + xvv = (2 * l ^ 2 * H) • N ∧ (H = 0 ↔ ∀ i, xuu i + xvv i = 0) := by
  intro N E F G H
  have h1 : (xuu + xvv) ⬝ᵥ xu = 0 := by
    rw [add_dotProduct, dotProduct_comm xuu, dotProduct_comm xvv]
    linarith [dotProduct_comm xuv xv]
  have h2 : (xuu + xvv) ⬝ᵥ xv = 0 := by
    rw [add_dotProduct]
    linarith [dotProduct_comm xvv xv]
  have h3 : (xuu + xvv) ⨯₃ (xu ⨯₃ xv) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', h2, dotProduct_comm xu, h1, zero_smul, zero_smul,
      sub_zero]
  have h4 : ((xu ⨯₃ xv) ⬝ᵥ (xu ⨯₃ xv)) • (xuu + xvv) =
      ((xuu + xvv) ⬝ᵥ (xu ⨯₃ xv)) • (xu ⨯₃ xv) := by
    have h := cross_cross_eq_smul_sub_smul' (xu ⨯₃ xv) (xuu + xvv) (xu ⨯₃ xv)
    rw [h3, map_zero] at h
    exact sub_eq_zero.1 h.symm
  have hnn : (xu ⨯₃ xv) ⬝ᵥ (xu ⨯₃ xv) = l ^ 2 * l ^ 2 := by
    rw [cross_dot_cross, hE, hG, dotProduct_comm xv xu, hF]
    ring
  have hl2 : l ^ 2 * l ^ 2 ≠ 0 := by positivity
  have hH : 2 * l ^ 2 * H * (l ^ 2)⁻¹ = ((xuu + xvv) ⬝ᵥ (xu ⨯₃ xv)) / (l ^ 2 * l ^ 2) := by
    simp only [H, N, E, F, G, hE, hG, hF, smul_dotProduct, smul_eq_mul, add_dotProduct,
      dotProduct_comm xuu, dotProduct_comm xvv]
    field_simp
    ring
  have hmain : xuu + xvv = (2 * l ^ 2 * H) • N := by
    change xuu + xvv = (2 * l ^ 2 * H) • ((l ^ 2)⁻¹ • (xu ⨯₃ xv))
    rw [smul_smul, hH, div_eq_inv_mul, ← smul_smul, ← h4, hnn, smul_smul, inv_mul_cancel₀ hl2,
      one_smul]
  refine ⟨hmain, fun h0 i => ?_, fun h0 => ?_⟩
  · have hi := congrFun hmain i
    rwa [h0, mul_zero, zero_smul] at hi
  · have hN : N ≠ 0 := by
      intro hN
      have hc : xu ⨯₃ xv = 0 := (smul_eq_zero.1 hN).resolve_left (inv_ne_zero (pow_ne_zero 2 hl))
      rw [hc, zero_dotProduct] at hnn
      exact hl2 hnn.symm
    have hz : (2 * l ^ 2 * H) • N = 0 := hmain.symm.trans (funext h0)
    exact (mul_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right hN)).resolve_left (by positivity)

/-! ### The Weierstrass-Enneper formulas -/

/-- The three polynomials `φ₁ = f(1 - g^2)/2`, `φ₂ = i f(1 + g^2)/2` and `φ₃ = fg`. -/
noncomputable def msfPhiPoly (f g : Polynomial ℂ) : Fin 3 → Polynomial ℂ :=
  ![Polynomial.C (1 / 2) * f * (1 - g ^ 2), Polynomial.C (I / 2) * f * (1 + g ^ 2), f * g]

/-- Weierstrass data: Weierstrass data are two polynomials `f` and `g` with complex
coefficients, with `f ≠ 0`. Their surface is `x = Re(Φ₁, Φ₂, Φ₃)`, where `Φ_k` is the
polynomial with `Φ_k(0) = 0` and `Φ_k' = φ_k` for `φ₁ = f(1 - g^2)/2`, `φ₂ = i f(1 + g^2)/2`
and `φ₃ = fg`.

In Lean: `x` is the surface of the data `(f, g)`, with `(u, v)` taken to `u + iv`. -/
@[book "def:msf-weierstrass-data"]
def MsfWeierstrassSurface (f g : Polynomial ℂ) (x : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  f ≠ 0 ∧ ∃ Φ : Fin 3 → Polynomial ℂ, ∀ k, (Φ k).eval 0 = 0 ∧
    Polynomial.derivative (Φ k) = msfPhiPoly f g k ∧
    ∀ q : ℝ × ℝ, x q k = ((Φ k).eval (q.1 + q.2 * I)).re

/-- The values `φ_k(z)` for the values `f(z)` and `g(z)` of the data. -/
noncomputable def msfPhiAt (f g : ℂ) : Fin 3 → ℂ :=
  ![f * (1 - g ^ 2) / 2, I * f * (1 + g ^ 2) / 2, f * g]

/-- If `∑ φ_k^2 = 0`, then `E = ∑ (Re φ_k)^2` and `G = ∑ (Im φ_k)^2` are both half of
`∑ |φ_k|^2`, and `F = -∑ Re φ_k Im φ_k` is `0`. -/
theorem msf_isotropic (φ : Fin 3 → ℂ) (h : ∑ k, φ k ^ 2 = 0) :
    ∑ k, (φ k).re ^ 2 = (∑ k, normSq (φ k)) / 2 ∧
      ∑ k, (φ k).im ^ 2 = (∑ k, normSq (φ k)) / 2 ∧ ∑ k, (φ k).re * (φ k).im = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im, sq, Complex.mul_re,
    Complex.mul_im, Complex.zero_re, Complex.zero_im] at hr hi
  simp only [Fin.sum_univ_three, Complex.normSq_apply]
  exact ⟨by linear_combination hr / 2, by linear_combination -hr / 2,
    by linear_combination hi / 2⟩

/-- The values `φ_k` of Weierstrass data have `∑ φ_k^2 = 0`. -/
theorem msf_phi_isotropic (f g : ℂ) : ∑ k, msfPhiAt f g k ^ 2 = 0 := by
  rw [Fin.sum_univ_three]
  change (f * (1 - g ^ 2) / 2) ^ 2 + (I * f * (1 + g ^ 2) / 2) ^ 2 + (f * g) ^ 2 = 0
  linear_combination (f * (1 + g ^ 2) / 2) ^ 2 * Complex.I_sq

/-- The values `φ_k` of Weierstrass data have `∑ |φ_k|^2 = |f|^2 (1 + |g|^2)^2/2`. -/
theorem msf_phi_normSq (f g : ℂ) :
    ∑ k, normSq (msfPhiAt f g k) = normSq f * (1 + normSq g) ^ 2 / 2 := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g
  simp [msfPhiAt, Fin.sum_univ_three, Complex.normSq_apply, sq]
  ring

/-- The Weierstrass-Enneper formulas: let `(f, g)` be Weierstrass data with the surface `x`.
Then `E = G = λ^2 = |f|^2 (1 + |g|^2)^2/4` and `F = 0`. So `x` is regular exactly at the points
with `f(z) ≠ 0`. There it is minimal, and its unit normal is
`N = (2 Re g, 2 Im g, |g|^2 - 1)/(1 + |g|^2)`.

In Lean: at one point, for the values `f(z)` and `g(z)`. Since `x_u = Re φ` and `x_v = -Im φ`,
`E = ∑ (Re φ_k)^2`, `G = ∑ (Im φ_k)^2` and `F = -∑ Re φ_k Im φ_k`.

Partial: The regular points, the minimality and the normal are left out. -/
theorem msf_weierstrass (f g : ℂ) :
    ∑ k, (msfPhiAt f g k).re ^ 2 = normSq f * (1 + normSq g) ^ 2 / 4 ∧
      ∑ k, (msfPhiAt f g k).im ^ 2 = normSq f * (1 + normSq g) ^ 2 / 4 ∧
      ∑ k, (msfPhiAt f g k).re * (msfPhiAt f g k).im = 0 := by
  obtain ⟨h1, h2, h3⟩ := msf_isotropic _ (msf_phi_isotropic f g)
  rw [msf_phi_normSq] at h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring, h3⟩

/-- The sum of two polynomials, as lists of coefficients from the constant term up. -/
noncomputable def msfPolyAdd : List ℂ → List ℂ → List ℂ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: msfPolyAdd p q

/-- The product of two polynomials, as lists of coefficients. -/
noncomputable def msfPolyMul (p q : List ℂ) : List ℂ :=
  p.foldr (fun a acc => msfPolyAdd (q.map (a * ·)) (0 :: acc)) []

/-- The primitive with the value `0` at `0`: `c_n z^n` goes to `c_n z^(n+1)/(n + 1)`. -/
noncomputable def msfIntegrate (p : List ℂ) : List ℂ :=
  0 :: p.mapIdx fun n c => c / (n + 1)

/-- The value of a polynomial by Horner's rule. -/
noncomputable def msfHorner (p : List ℂ) (z : ℂ) : ℂ :=
  p.foldr (fun c acc => c + z * acc) 0

/-- Minimal surfaces from polynomial data: input the coefficients of the polynomials `f` and
`g`, a point `(u, v)` and an angle `t`. Form the polynomials `φ₁`, `φ₂`, `φ₃`. Replace
`c_n z^n` by `c_n z^(n+1)/(n + 1)` in each, to get `Φ₁`, `Φ₂`, `Φ₃`. Return
`Re(e^(it) Φ_k(u + iv))` for `k = 1, 2, 3`, with each polynomial evaluated by Horner's rule. -/
@[book "alg:msf-weierstrass"]
noncomputable def msfWeierstrassAlg (f g : List ℂ) (u v t : ℝ) : Fin 3 → ℝ :=
  let g2 := msfPolyMul g g
  let φ : Fin 3 → List ℂ :=
    ![(msfPolyMul f (msfPolyAdd [1] (g2.map (-·)))).map (· / 2),
      (msfPolyMul f (msfPolyAdd [1] g2)).map (I * · / 2), msfPolyMul f g]
  fun k => (Complex.exp (t * I) * msfHorner (msfIntegrate (φ k)) (u + v * I)).re

/-- The associate family: let `x : B → ℝ^3` be a minimal chart with isothermal coordinates on
an open disc `B`. Then there is a minimal chart `x*` on `B` with `φ* = iφ`, unique up to a
translation. For each `t` the map `x_t = cos t x + sin t x*` is minimal and isothermal with the
same `λ` as `x`, and it has the same unit normal `N(u, v)`. So the maps `x(u, v) ↦ x_t(u, v)`
are local isometries.

In Lean: at one point, for `φ` with `∑ φ_k^2 = 0`. The map `x_t` has `φ_t = e^(it) φ`, and its `E`,
`F` and `G` are those of `x`.

Partial: The existence of `x*` and the normal are left out. -/
theorem msf_associate_family (φ : Fin 3 → ℂ) (h : ∑ k, φ k ^ 2 = 0) (t : ℝ) :
    let ψ : Fin 3 → ℂ := fun k => Complex.exp (t * I) * φ k
    ∑ k, ψ k ^ 2 = 0 ∧ ∑ k, (ψ k).re ^ 2 = ∑ k, (φ k).re ^ 2 ∧
      ∑ k, (ψ k).im ^ 2 = ∑ k, (φ k).im ^ 2 ∧
      ∑ k, (ψ k).re * (ψ k).im = ∑ k, (φ k).re * (φ k).im := by
  intro ψ
  have h0 : ∑ k, ψ k ^ 2 = 0 := by
    simp only [ψ, mul_pow, ← Finset.mul_sum, h, mul_zero]
  have he : normSq (Complex.exp (t * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hn : ∑ k, normSq (ψ k) = ∑ k, normSq (φ k) := by
    simp only [ψ, map_mul, he, one_mul]
  obtain ⟨a1, a2, a3⟩ := msf_isotropic φ h
  obtain ⟨b1, b2, b3⟩ := msf_isotropic ψ h0
  exact ⟨h0, by rw [b1, hn, a1], by rw [b2, hn, a2], by rw [b3, a3]⟩

/-! ### The Gauss map -/

/-- Minimal surfaces have `K ≤ 0`: a minimal surface has `K = -k₁^2 ≤ 0` at each point, and
`K = 0` exactly at its planar points.

In Lean: for the principal curvatures `k₁`, `k₂` at one point with `H = 0`. -/
@[book "prop:msf-nonpositive"]
theorem msf_nonpositive {k₁ k₂ : ℝ} (h : (k₁ + k₂) / 2 = 0) :
    k₁ * k₂ = -k₁ ^ 2 ∧ k₁ * k₂ ≤ 0 ∧ (k₁ * k₂ = 0 ↔ k₁ = 0 ∧ k₂ = 0) := by
  have h2 : k₂ = -k₁ := by linarith
  subst h2
  refine ⟨by ring, by nlinarith [sq_nonneg k₁], ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have hk : k₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact ⟨hk, by rw [hk, neg_zero]⟩
  · rw [h0.1]
    ring

/-- The Gauss map is conformal: let `S` be a minimal surface. Then for all `a, b ∈ T_pS`
`⟨dN_p(a), dN_p(b)⟩ = -K(p) ⟨a, b⟩`. So near each point with `K ≠ 0` the Gauss map is a
conformal map of `S` into the unit sphere, with `μ^2 = -K` in `def:ffm-conformal`.

In Lean: for the shape operator `W = -dN_p` with an orthonormal basis `e₁`, `e₂` of principal
directions, with the principal curvatures `k` and `-k`, so that `K = k(-k)`.

Partial: The statement that the Gauss map is a conformal map near each point with `K ≠ 0` is left
out. -/
@[book "thm:msf-gauss-map-conformal"]
theorem msf_gauss_map_conformal (W : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) {e₁ e₂ : Fin 3 → ℝ} {k : ℝ}
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (h₁₂ : e₁ ⬝ᵥ e₂ = 0) (hW₁ : W e₁ = k • e₁)
    (hW₂ : W e₂ = (-k) • e₂) (a₁ a₂ b₁ b₂ : ℝ) :
    W (a₁ • e₁ + a₂ • e₂) ⬝ᵥ W (b₁ • e₁ + b₂ • e₂) =
      -(k * -k) * ((a₁ • e₁ + a₂ • e₂) ⬝ᵥ (b₁ • e₁ + b₂ • e₂)) := by
  simp only [map_add, map_smul, hW₁, hW₂, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm e₂ e₁, h₁, h₂, h₁₂]
  ring

/-! ### The problem of Plateau -/

/-- Plateau's problem: Plateau's problem asks, for a given simple closed curve `Γ` in `ℝ^3`,
for a minimal surface of the type of a disc with the boundary `Γ`.

In Lean: `x` solves the problem for `Γ` when it is continuous on the closed unit disc, maps the
unit circle one to one onto `Γ`, is smooth on the open disc, and has the mean curvature `H = 0`
there, with `H` as a function of `(u, v)`. -/
@[book "def:msf-plateau-problem"]
def MsfPlateauSolution (Γ : Set (Fin 3 → ℝ)) (x : ℝ × ℝ → Fin 3 → ℝ) (H : ℝ × ℝ → ℝ) :
    Prop :=
  ContinuousOn x {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1} ∧ BijOn x {q | q.1 ^ 2 + q.2 ^ 2 = 1} Γ ∧
    ContDiffOn ℝ 2 x {q | q.1 ^ 2 + q.2 ^ 2 < 1} ∧ ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 → H q = 0

/-- Bisection for a root of `F` in `[lo, hi]`, with `n` steps. -/
noncomputable def msfBisect (F : ℝ → ℝ) : ℝ → ℝ → ℕ → ℝ
  | lo, hi, 0 => (lo + hi) / 2
  | lo, hi, n + 1 =>
    let m := (lo + hi) / 2
    if F lo * F m ≤ 0 then msfBisect F lo m n else msfBisect F m hi n

/-- The catenoids through two rings: input the half distance `c > 0` of two rings of radius
`1`. Find the root `t*` of `t tanh t = 1` in `[0.5, 2]` by bisection, and put
`c* = t*/cosh t*`. If `c > c*`, report that no catenoid joins the rings. Otherwise find the roots
`t₁ ≤ t* ≤ t₂` of `t/cosh t = c` by bisection in `[0, t*]` and in `[t*, 50]`, and return
`a₁ = c/t₁` and `a₂ = c/t₂`.

In Lean: with `n` steps of bisection; `none` reports that no catenoid joins the rings. -/
@[book "alg:msf-catenoid"]
noncomputable def msfCatenoidAlg (c : ℝ) (n : ℕ) : Option (ℝ × ℝ) :=
  let ts := msfBisect (fun t => t * tanh t - 1) (1 / 2) 2 n
  let cs := ts / cosh ts
  if cs < c then none else
    let F := fun t => t / cosh t - c
    some (c / msfBisect F 0 ts n, c / msfBisect F ts 50 n)

/-- The new value at the inner grid point `(i, j)` from its neighbours. -/
noncomputable def msfRelaxPoint (d : ℝ) (h : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  let p := (h (i + 1) j - h (i - 1) j) / (2 * d)
  let q := (h i (j + 1) - h i (j - 1)) / (2 * d)
  let hxy := (h (i + 1) (j + 1) - h (i + 1) (j - 1) - h (i - 1) (j + 1) + h (i - 1) (j - 1)) / 4
  let A := 1 + q ^ 2
  let C := 1 + p ^ 2
  (A * (h (i + 1) j + h (i - 1) j) + C * (h i (j + 1) + h i (j - 1)) - 2 * p * q * hxy) /
    (2 * (A + C))

/-- One sweep over the inner points in order, with the largest change of a value. -/
noncomputable def msfRelaxSweep (n : ℕ) (d : ℝ) (h : ℕ → ℕ → ℝ) : (ℕ → ℕ → ℝ) × ℝ :=
  ((List.range (n - 1)).flatMap fun i => (List.range (n - 1)).map fun j => (i + 1, j + 1)).foldl
    (fun acc ij =>
      let v := msfRelaxPoint d acc.1 ij.1 ij.2
      (fun a b => if a = ij.1 ∧ b = ij.2 then v else acc.1 a b,
        max acc.2 |v - acc.1 ij.1 ij.2|))
    (h, 0)

/-- A minimal graph by relaxation: input the values of `h` on the boundary of a grid of
`(n + 1) × (n + 1)` points of step `d`, a first guess inside, and the number of sweeps. In each
sweep, visit the inner points in order, and replace `h_ij` by
`(A(h_(i+1,j) + h_(i-1,j)) + C(h_(i,j+1) + h_(i,j-1)) - 2pq d^2 h_xy)/(2(A + C))` with the
current values of the neighbours. Record the largest change of a value in the sweep. Return
the grid and the list of the changes.

In Lean: the grid is a function on `ℕ × ℕ`, and its values at `0` and `n` are the boundary. -/
@[book "alg:msf-relax"]
noncomputable def msfRelaxAlg (n : ℕ) (d : ℝ) (h : ℕ → ℕ → ℝ) :
    ℕ → (ℕ → ℕ → ℝ) × List ℝ
  | 0 => (h, [])
  | m + 1 =>
    let r := msfRelaxAlg n d h m
    let s := msfRelaxSweep n d r.1
    (s.1, r.2 ++ [s.2])

end Math3.G3
