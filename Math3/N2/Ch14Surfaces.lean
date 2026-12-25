/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Math3.Core

/-!
# N2 Chapter 14: surfaces and surface integrals

This module states and proves the results of Chapter 14 of the volume N2.

* Parametrized surfaces `SurfParam`, the normal vector `surfNormal`, regular surface patches
  `SurfRegular` and the tangent plane `surfTangentPlane`.
* The surface area `surfArea`, the area `4πa^2` of the sphere and the area of a graph.
* The area of the Schwarz lantern `surfLanternArea`, as the sum of the areas of its triangles.
* The surface integral `surfIntegral` of a function, orientations `SurfOrientation` and the flux
  integral `surfFlux`.
* The normal under a change of parameters, and the invariance of the area and of the flux.
* The Möbius band `surfMobius` has no orientation.

The space `ℝ^3` is `Fin 3 → ℝ` with the cross product `u ⨯₃ v` and the dot product `u ⬝ᵥ v` of
Mathlib. Its norm in Mathlib is the max norm, so the length of a vector is
`surfLen x = √(x ⬝ᵥ x)`. The parameter plane is `ℝ × ℝ`, and the partial derivatives `r_u` and
`r_v` are `fderiv ℝ r p (1, 0)` and `fderiv ℝ r p (0, 1)`.

Not stated here: the fact that the Jacobian determinant of a change of parameters has the same
sign on a path connected set, in `thm:flux-reparametrization`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set Real Matrix

/-! ### Parametrized surfaces and the normal vector -/

/-- Parametrized surface: let `D ⊆ ℝ^2` be a closed and bounded Jordan measurable set. A
parametrized surface with the parameter domain `D` is a map `r : U → ℝ^3` of class `C^1` on an open
set `U` that contains `D`, of which we use the values on `D`. The image `S = r(D)` is the surface
that `r` parametrizes.

In Lean: Jordan measurable is replaced by its consequence that the boundary of `D` has measure
zero, and `r` is a map on all of `ℝ × ℝ`. -/
@[book "def:parametrized-surface"]
def SurfParam (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  IsCompact D ∧ volume (frontier D) = 0 ∧ ∃ U, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 r U

/-- The partial derivative `r_u` of a map of the parameter plane. -/
noncomputable def surfRu (r : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ := fderiv ℝ r p (1, 0)

/-- The partial derivative `r_v` of a map of the parameter plane. -/
noncomputable def surfRv (r : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ := fderiv ℝ r p (0, 1)

/-- Normal vector of a patch: let `r` be a parametrized surface with the parameter domain `D`. The
normal vector of the patch at `(u, v) ∈ D` is `N(u, v) = r_u(u, v) × r_v(u, v)`. -/
@[book "def:normal-vector"]
noncomputable def surfNormal (r : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  surfRu r p ⨯₃ surfRv r p

/-- Regular surface patch: a parametrized surface `r` with the parameter domain `D` is a regular
surface patch if `r` is one to one on the interior of `D` and `N(u, v) ≠ 0` for each `(u, v)` in
the interior of `D`. -/
@[book "def:regular-surface-patch"]
def SurfRegular (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  SurfParam D r ∧ InjOn r (interior D) ∧ ∀ p ∈ interior D, surfNormal r p ≠ 0

/-- Tangent plane of a patch: let `r` be a regular surface patch, let `(u₀, v₀)` be an interior
point of `D`, and let `p = r(u₀, v₀)` and `N = N(u₀, v₀)`. The tangent plane of the patch at `p` is
the plane through `p` spanned by `r_u(u₀, v₀)` and `r_v(u₀, v₀)`. Its equation is
`N · (x - p) = 0`.

In Lean: the set given by the equation. The theorem `surf_mem_tangentPlane` shows that it contains
the plane through `p` spanned by `r_u` and `r_v`. -/
@[book "def:surf-tangent-plane"]
def surfTangentPlane (r : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : Set (Fin 3 → ℝ) :=
  {x | surfNormal r p ⬝ᵥ (x - r p) = 0}

/-- The points `p + s r_u + t r_v` lie on the tangent plane. -/
theorem surf_mem_tangentPlane (r : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) (s t : ℝ) :
    r p + s • surfRu r p + t • surfRv r p ∈ surfTangentPlane r p := by
  have h1 : surfNormal r p ⬝ᵥ surfRu r p = 0 := by
    rw [surfNormal, dotProduct_comm]
    exact dot_self_cross _ _
  have h2 : surfNormal r p ⬝ᵥ surfRv r p = 0 := by
    rw [surfNormal, dotProduct_comm]
    exact dot_cross_self _ _
  rw [surfTangentPlane, mem_ofPred_eq, add_assoc, add_sub_cancel_left, dotProduct_add,
    dotProduct_smul, dotProduct_smul, h1, h2, smul_zero, smul_zero, add_zero]

/-! ### Partial derivatives -/

/-- The partial derivative in `u` as the derivative of a function of one variable. -/
theorem surf_hasDerivAt_u {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ × ℝ → E} {u v : ℝ} (h : DifferentiableAt ℝ r (u, v)) :
    HasDerivAt (fun s => r (s, v)) (fderiv ℝ r (u, v) (1, 0)) u := by
  have h1 : HasDerivAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) u :=
    HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v)
  exact h.hasFDerivAt.comp_hasDerivAt u h1

/-- The partial derivative in `v` as the derivative of a function of one variable. -/
theorem surf_hasDerivAt_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ × ℝ → E} {u v : ℝ} (h : DifferentiableAt ℝ r (u, v)) :
    HasDerivAt (fun s => r (u, s)) (fderiv ℝ r (u, v) (0, 1)) v := by
  have h1 : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) v :=
    HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id v)
  exact h.hasFDerivAt.comp_hasDerivAt v h1

/-- The derivative of a curve in `ℝ^3` by its coordinates. -/
theorem surf_hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun s => ![f s, g s, h s]) ![f', g', h'] x :=
  hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa

/-! ### Surface area -/

/-- The length `√(x · x)` of a vector of `ℝ^3`. -/
noncomputable def surfLen (x : Fin 3 → ℝ) : ℝ := √(x ⬝ᵥ x)

theorem surfLen_smul (c : ℝ) (x : Fin 3 → ℝ) : surfLen (c • x) = |c| * surfLen x := by
  rw [surfLen, surfLen, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Surface area: let `r` be a regular surface patch with the parameter domain `D`, and let
`S = r(D)`. The surface area of `S` is `area(S) = ∬_D ‖r_u × r_v‖ dA`.

In Lean: the integral over `D` of the length of the normal vector. -/
@[book "def:surface-area"]
noncomputable def surfArea (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ p in D, surfLen (surfNormal r p)

/-- The sphere of radius `a`, with the parameters `(φ, θ)`. -/
noncomputable def surfSphere (a : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![a * sin p.1 * cos p.2, a * sin p.1 * sin p.2, a * cos p.1]

/-- The square of the length of the normal vector of the sphere. -/
theorem surfSphere_normal_dot (a φ θ : ℝ) :
    surfNormal (surfSphere a) (φ, θ) ⬝ᵥ surfNormal (surfSphere a) (φ, θ) =
      (a ^ 2 * sin φ) ^ 2 := by
  have hd : DifferentiableAt ℝ (surfSphere a) (φ, θ) :=
    differentiableAt_pi.2 fun i => by
      fin_cases i <;>
        simp only [surfSphere, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have e1 : surfRu (surfSphere a) (φ, θ) = ![a * cos φ * cos θ, a * cos φ * sin θ, a * -sin φ] :=
    (surf_hasDerivAt_u hd).unique (surf_hasDerivAt_vec
      (((hasDerivAt_sin φ).const_mul a).mul_const (cos θ))
      (((hasDerivAt_sin φ).const_mul a).mul_const (sin θ)) ((hasDerivAt_cos φ).const_mul a))
  have e2 : surfRv (surfSphere a) (φ, θ) = ![a * sin φ * -sin θ, a * sin φ * cos θ, 0] :=
    (surf_hasDerivAt_v hd).unique (surf_hasDerivAt_vec
      ((hasDerivAt_cos θ).const_mul (a * sin φ)) ((hasDerivAt_sin θ).const_mul (a * sin φ))
      (hasDerivAt_const θ (a * cos φ)))
  rw [surfNormal, e1, e2, cross_apply, vec3_dotProduct]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination (a ^ 4 * sin φ ^ 4 + a ^ 4 * cos φ ^ 2 * sin φ ^ 2 *
    (sin θ ^ 2 + cos θ ^ 2 + 1)) * h1 + a ^ 4 * sin φ ^ 2 * h2

/-- Area of the sphere: the sphere of radius `a` has the area `4πa^2`.

In Lean: the area of the patch `surfSphere a` on `[0, π] × [0, 2π]`. -/
@[book "prop:sphere-area"]
theorem sphere_area (a : ℝ) :
    surfArea (Icc 0 π ×ˢ Icc 0 (2 * π)) (surfSphere a) = 4 * π * a ^ 2 := by
  have key : ∀ p ∈ Icc 0 π ×ˢ Icc 0 (2 * π),
      surfLen (surfNormal (surfSphere a) p) = a ^ 2 * sin p.1 * 1 := by
    rintro ⟨φ, θ⟩ ⟨hφ, -⟩
    rw [surfLen, surfSphere_normal_dot, mul_one,
      Real.sqrt_sq (mul_nonneg (sq_nonneg a) (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2))]
  rw [surfArea, setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) key,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => a ^ 2 * sin x) (fun _ : ℝ => (1 : ℝ))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sin, setIntegral_const,
    volume_real_Icc_of_le (by positivity : (0 : ℝ) ≤ 2 * π), cos_pi, cos_zero, smul_eq_mul]
  ring

/-- The graph `(u, v) ↦ (u, v, f(u, v))` of a function `f`. -/
def surfGraph (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, f p]

/-- Area of a graph: let `f` be of class `C^1` on an open set that contains the region `D`. The
graph of `f` over `D` has the area `∬_D √(1 + f_x^2 + f_y^2) dA`.

In Lean: `D` is a measurable set and `f` is differentiable at each point of `D`. -/
@[book "prop:graph-surface-area"]
theorem graph_surface_area {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D, DifferentiableAt ℝ f p) :
    surfArea D (surfGraph f) =
      ∫ p in D, √(1 + fderiv ℝ f p (1, 0) ^ 2 + fderiv ℝ f p (0, 1) ^ 2) := by
  rw [surfArea]
  refine setIntegral_congr_fun hD fun p hp => ?_
  obtain ⟨u, v⟩ := p
  have hfp := hf (u, v) hp
  have hd : DifferentiableAt ℝ (surfGraph f) (u, v) :=
    differentiableAt_pi.2 fun i => by
      fin_cases i <;>
        simp only [surfGraph, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have e1 : surfRu (surfGraph f) (u, v) = ![1, 0, fderiv ℝ f (u, v) (1, 0)] :=
    (surf_hasDerivAt_u hd).unique
      (surf_hasDerivAt_vec (hasDerivAt_id' u) (hasDerivAt_const u v) (surf_hasDerivAt_u hfp))
  have e2 : surfRv (surfGraph f) (u, v) = ![0, 1, fderiv ℝ f (u, v) (0, 1)] :=
    (surf_hasDerivAt_v hd).unique
      (surf_hasDerivAt_vec (hasDerivAt_const v u) (hasDerivAt_id' v) (surf_hasDerivAt_v hfp))
  simp only [surfLen, surfNormal, e1, e2, cross_apply, vec3_dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  congr 1
  ring

/-! ### The Schwarz lantern -/

/-- The area `‖(B - A) × (C - A)‖ / 2` of the triangle with the vertices `A`, `B` and `C`. -/
noncomputable def surfTriArea (A B C : Fin 3 → ℝ) : ℝ := surfLen ((B - A) ⨯₃ (C - A)) / 2

/-- The point `(cos θ, sin θ, z)` of the cylinder of radius 1 around the `z`-axis. -/
noncomputable def surfCylPt (θ z : ℝ) : Fin 3 → ℝ := ![cos θ, sin θ, z]

/-- The area of a triangle of the lantern: one vertex is at the angle `θ` and the height `z`, and
the two other vertices are at the angles `θ - π/m` and `θ + π/m` and the height `z'`. -/
noncomputable def surfLanternTri (m : ℕ) (θ z z' : ℝ) : ℝ :=
  surfTriArea (surfCylPt θ z) (surfCylPt (θ - π / m) z') (surfCylPt (θ + π / m) z')

/-- The area of the Schwarz lantern `L(m, n)`, the sum of the areas of its `2mn` triangles. The
circle `k` is at the height `k/n` and has the marked points at the angles `(2j + k)π/m`. Each
marked point of the circle `k < n` and the two nearest points of the circle `k + 1` form a
triangle, and so does each marked point of the circle `k + 1` with the two nearest points of the
circle `k`. -/
noncomputable def surfLanternArea (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range m,
    (surfLanternTri m ((2 * j + k) * π / m) (k / n) ((k + 1) / n) +
      surfLanternTri m ((2 * j + k + 1) * π / m) ((k + 1) / n) (k / n))

/-- The area of a triangle with one vertex on a circle of the cylinder and the two other vertices
at the angles `±a` from it on a second circle. -/
theorem surf_tri_cyl (θ a z z' : ℝ) :
    surfTriArea (surfCylPt θ z) (surfCylPt (θ - a) z') (surfCylPt (θ + a) z') =
      |sin a| * √((1 - cos a) ^ 2 + (z - z') ^ 2) := by
  have hX : (surfCylPt (θ - a) z' - surfCylPt θ z) ⨯₃ (surfCylPt (θ + a) z' - surfCylPt θ z) ⬝ᵥ
      (surfCylPt (θ - a) z' - surfCylPt θ z) ⨯₃ (surfCylPt (θ + a) z' - surfCylPt θ z) =
      (2 * sin a) ^ 2 * ((1 - cos a) ^ 2 + (z - z') ^ 2) := by
    simp only [surfCylPt, cos_sub, sin_sub, cos_add, sin_add, cons_sub_cons, empty_sub_empty,
      cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons]
    linear_combination (4 * (z - z') ^ 2 * sin a ^ 2 +
      4 * (cos a - 1) ^ 2 * sin a ^ 2 * (cos θ ^ 2 + sin θ ^ 2 + 1)) * sin_sq_add_cos_sq θ
  rw [surfTriArea, surfLen, hX, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_two]
  ring

/-- Area of the Schwarz lantern: the Schwarz lantern `L(m, n)` has the area
`A(m, n) = 2m sin(π/m) √(1 + n^2 (1 - cos(π/m))^2)`. -/
@[book "prop:schwarz-lantern"]
theorem schwarz_lantern {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    surfLanternArea m n = 2 * m * sin (π / m) * √(1 + n ^ 2 * (1 - cos (π / m)) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hS : 0 ≤ sin (π / m) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le hm1)
  set T := sin (π / m) * √((1 - cos (π / m)) ^ 2 + 1 / (n : ℝ) ^ 2) with hT
  have hterm : ∀ θ z z' : ℝ, (z - z') ^ 2 = 1 / (n : ℝ) ^ 2 → surfLanternTri m θ z z' = T :=
    fun θ z z' h => by rw [surfLanternTri, surf_tri_cyl, abs_of_nonneg hS, h]
  have h1 : ∀ k : ℕ, ((k : ℝ) / n - (k + 1) / n) ^ 2 = 1 / (n : ℝ) ^ 2 := fun k => by
    field_simp
    ring
  have h2 : ∀ k : ℕ, (((k : ℝ) + 1) / n - k / n) ^ 2 = 1 / (n : ℝ) ^ 2 := fun k => by
    field_simp
    ring
  have hsum : surfLanternArea m n = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range m, 2 * T := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hterm _ _ _ (h1 k), hterm _ _ _ (h2 k)]
    ring
  have hsq : √(1 + (n : ℝ) ^ 2 * (1 - cos (π / m)) ^ 2) =
      n * √((1 - cos (π / m)) ^ 2 + 1 / (n : ℝ) ^ 2) := by
    have h : (1 : ℝ) + n ^ 2 * (1 - cos (π / m)) ^ 2 =
        n ^ 2 * ((1 - cos (π / m)) ^ 2 + 1 / (n : ℝ) ^ 2) := by
      rw [mul_add, mul_one_div_cancel (pow_ne_zero 2 hn0.ne')]
      ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0.le]
  rw [hsum, hsq, hT]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Surface integrals and flux -/

/-- Surface integral of a function: let `r` be a regular surface patch with the parameter domain
`D`, let `S = r(D)`, and let `f` be a continuous function on `S`. The surface integral of `f` over
`S` is `∬_S f dS = ∬_D f(r(u, v)) ‖r_u × r_v‖ dA`. -/
@[book "def:surface-integral-scalar"]
noncomputable def surfIntegral (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    ℝ :=
  ∫ p in D, f (r p) * surfLen (surfNormal r p)

/-- Orientation of a surface: let `S` be a surface. An orientation of `S` is a continuous map `n`
that assigns to each smooth point `p` of `S` a unit vector `n(p)` orthogonal to the tangent plane
of `S` at `p`.

In Lean: for the surface `r(D)` of a patch, whose smooth points are taken to be the images of the
interior points of `D`. The vector `n` is orthogonal to `r_u` and `r_v` there. -/
@[book "def:orientation-surface"]
def SurfOrientation (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ) (n : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    Prop :=
  ContinuousOn n (r '' D) ∧ ∀ p ∈ interior D,
    n (r p) ⬝ᵥ n (r p) = 1 ∧ n (r p) ⬝ᵥ surfRu r p = 0 ∧ n (r p) ⬝ᵥ surfRv r p = 0

/-- Flux integral: let `r` be a regular surface patch with the parameter domain `D`, let
`S = r(D)`, and let `F` be a continuous vector field on an open set that contains `S`. The flux
integral of `F` through `S` is `∬_S F · dS = ∬_D F(r(u, v)) · (r_u × r_v) dA`. -/
@[book "def:flux-integral"]
noncomputable def surfFlux (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → Fin 3 → ℝ)
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ p in D, F (r p) ⬝ᵥ surfNormal r p

/-! ### Change of parameters -/

/-- The Jacobian determinant of a map `φ` of the parameter plane. -/
noncomputable def surfJac (φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ φ p (1, 0)).1 * (fderiv ℝ φ p (0, 1)).2 -
    (fderiv ℝ φ p (0, 1)).1 * (fderiv ℝ φ p (1, 0)).2

/-- The determinant of a linear map of the plane `ℝ × ℝ`. -/
theorem surf_det_eq (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The normal under a change of parameters: let `r̃ = r ∘ φ`. Then
`r̃_s × r̃_t = det Dφ(s, t) (r_u × r_v)(φ(s, t))`.

In Lean: at a point `p` where `φ` is differentiable and `r` is differentiable at `φ(p)`. -/
@[book "lem:surf-normal-reparametrization"]
theorem surf_normal_reparametrization {r : ℝ × ℝ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hr : DifferentiableAt ℝ r (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    surfNormal (r ∘ φ) p = surfJac φ p • surfNormal r (φ p) := by
  have hsplit : ∀ w : ℝ × ℝ, fderiv ℝ r (φ p) w =
      w.1 • fderiv ℝ r (φ p) (1, 0) + w.2 • fderiv ℝ r (φ p) (0, 1) := by
    intro w
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  simp only [surfNormal, surfRu, surfRv, fderiv_comp p hr hφ, ContinuousLinearMap.comp_apply]
  rw [hsplit (fderiv ℝ φ p (1, 0)), hsplit (fderiv ℝ φ p (0, 1)), surfJac]
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Area does not depend on the parametrization: in the situation of the lemma, let `f` be a
continuous function on `S`. Then
`∬_{D̃} f(r̃(s, t)) ‖r̃_s × r̃_t‖ dA = ∬_D f(r(u, v)) ‖r_u × r_v‖ dA`. In particular, for `f = 1`,
both patches give the same area.

In Lean: `D = φ(D̃)` with `D̃` measurable and `φ` one to one on `D̃`. The formula holds for each
function `f`. -/
@[book "thm:surface-area-reparametrization"]
theorem surface_area_reparametrization {D' : Set (ℝ × ℝ)} (hD' : MeasurableSet D')
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p ∈ D', DifferentiableAt ℝ φ p) (hinj : InjOn φ D')
    {r : ℝ × ℝ → Fin 3 → ℝ} (hr : ∀ p ∈ D', DifferentiableAt ℝ r (φ p))
    (f : (Fin 3 → ℝ) → ℝ) :
    surfIntegral D' (r ∘ φ) f = surfIntegral (φ '' D') r f := by
  rw [surfIntegral, surfIntegral, integral_image_eq_integral_abs_det_fderiv_smul volume hD'
    (fun p hp => (hφ p hp).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hD' fun p hp => ?_
  simp only [Function.comp_apply, smul_eq_mul]
  rw [surf_normal_reparametrization (hr p hp) (hφ p hp), surfLen_smul, surf_det_eq, surfJac]
  ring

/-- Flux does not depend on the parametrization: in the situation of the lemma, let `F` be a
continuous vector field on an open set that contains `S`. Suppose that `D̃` is path connected.
Then `det Dφ` has the same sign at all points of `D̃`, and
`∬_{D̃} F(r̃) · (r̃_s × r̃_t) dA = ± ∬_D F(r) · (r_u × r_v) dA`, with the sign `+` if `det Dφ > 0`
and the sign `-` if `det Dφ < 0`.

In Lean: the two formulas, with the sign of `det Dφ` given on all of `D̃`.

Partial: The claim that `det Dφ` has the same sign at all points of a path connected `D̃` is left
out. The sign is a hypothesis. -/
@[book "thm:flux-reparametrization"]
theorem flux_reparametrization {D' : Set (ℝ × ℝ)} (hD' : MeasurableSet D')
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p ∈ D', DifferentiableAt ℝ φ p) (hinj : InjOn φ D')
    {r : ℝ × ℝ → Fin 3 → ℝ} (hr : ∀ p ∈ D', DifferentiableAt ℝ r (φ p))
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    ((∀ p ∈ D', 0 < surfJac φ p) → surfFlux D' (r ∘ φ) F = surfFlux (φ '' D') r F) ∧
    ((∀ p ∈ D', surfJac φ p < 0) → surfFlux D' (r ∘ φ) F = -surfFlux (φ '' D') r F) := by
  have himg := integral_image_eq_integral_abs_det_fderiv_smul volume hD'
    (fun p hp => (hφ p hp).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun q => F (r q) ⬝ᵥ surfNormal r q)
  have hpt : ∀ p ∈ D', F ((r ∘ φ) p) ⬝ᵥ surfNormal (r ∘ φ) p =
      surfJac φ p * (F (r (φ p)) ⬝ᵥ surfNormal r (φ p)) := fun p hp => by
    rw [surf_normal_reparametrization (hr p hp) (hφ p hp), dotProduct_smul, smul_eq_mul,
      Function.comp_apply]
  have hdet : ∀ p, (fderiv ℝ φ p).det = surfJac φ p := fun p => by rw [surf_det_eq, surfJac]
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · rw [surfFlux, surfFlux, himg]
    refine setIntegral_congr_fun hD' fun p hp => ?_
    simp only [hpt p hp, hdet, abs_of_pos (hJ p hp), smul_eq_mul]
  · rw [surfFlux, surfFlux, himg, ← integral_neg]
    refine setIntegral_congr_fun hD' fun p hp => ?_
    simp only [hpt p hp, hdet, abs_of_neg (hJ p hp), smul_eq_mul]
    ring

/-! ### The Möbius band -/

/-- The Möbius band: a segment of length 1 whose centre runs around the circle of radius 2 in the
`xy`-plane, and which turns by half a turn while the centre goes once around. -/
noncomputable def surfMobius (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(2 + p.2 * cos (p.1 / 2)) * cos p.1, (2 + p.2 * cos (p.1 / 2)) * sin p.1, p.2 * sin (p.1 / 2)]

/-- If `x` is a unit vector orthogonal to `a` and `b`, then `(x · (a × b))^2 = ‖a × b‖^2`. -/
theorem surf_dot_cross_sq {x a b : Fin 3 → ℝ} (h1 : x ⬝ᵥ x = 1) (h2 : x ⬝ᵥ a = 0)
    (h3 : x ⬝ᵥ b = 0) : (x ⬝ᵥ a ⨯₃ b) ^ 2 = a ⨯₃ b ⬝ᵥ a ⨯₃ b := by
  simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons] at h1 h2 h3 ⊢
  linear_combination ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
      (a 0 * b 1 - a 1 * b 0) ^ 2) * h1 -
    ((x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) -
      (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * h3 -
    ((x 0 * a 0 + x 1 * a 1 + x 2 * a 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
      (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * h2

/-- The normal vector of the Möbius band on its centre circle `v = 0`. -/
noncomputable def surfMobiusN (u : ℝ) : Fin 3 → ℝ :=
  ![2 * cos u * sin (u / 2), 2 * sin u * sin (u / 2), -2 * cos (u / 2)]

theorem surfMobius_normal (u : ℝ) : surfNormal surfMobius (u, 0) = surfMobiusN u := by
  have hd : DifferentiableAt ℝ surfMobius (u, 0) :=
    differentiableAt_pi.2 fun i => by
      fin_cases i <;>
        simp only [surfMobius, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have e1 : surfRu surfMobius (u, 0) = ![-(2 * sin u), 2 * cos u, 0] :=
    (surf_hasDerivAt_u hd).unique (surf_hasDerivAt_vec
      (by simpa using (hasDerivAt_cos u).const_mul 2)
      (by simpa using (hasDerivAt_sin u).const_mul 2) (by simpa using hasDerivAt_const u (0 : ℝ)))
  have d1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (cos (u / 2))).const_add 2
  have e2 : surfRv surfMobius (u, 0) = ![cos (u / 2) * cos u, cos (u / 2) * sin u, sin (u / 2)] :=
    (surf_hasDerivAt_v hd).unique (surf_hasDerivAt_vec
      (by simpa using d1.mul_const (cos u)) (by simpa using d1.mul_const (sin u))
      (by simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (sin (u / 2))))
  rw [surfNormal, e1, e2, cross_apply, surfMobiusN]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons]
    ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons]
    linear_combination (-2 * cos (u / 2)) * sin_sq_add_cos_sq u

theorem surfMobiusN_dot (u : ℝ) : surfMobiusN u ⬝ᵥ surfMobiusN u = 4 := by
  simp only [surfMobiusN, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons]
  linear_combination 4 * sin (u / 2) ^ 2 * sin_sq_add_cos_sq u + 4 * sin_sq_add_cos_sq (u / 2)

/-- The Möbius band has no orientation: the Möbius band `r(u, v)` with
`(u, v) ∈ [0, 2π] × [-1/2, 1/2]` is not orientable.

In Lean: no map `n` is an orientation of the patch `surfMobius` on this rectangle. -/
@[book "prop:mobius-not-orientable"]
theorem mobius_not_orientable :
    ¬ ∃ n, SurfOrientation (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2)) surfMobius n := by
  rintro ⟨n, hcont, hn⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun u => n (surfMobius (u, 0)) ⬝ᵥ surfMobiusN u := ⟨_, rfl⟩
  have hc : Continuous fun u : ℝ => surfMobius (u, 0) :=
    continuous_pi fun i => by
      fin_cases i <;>
        simp only [surfMobius, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have hN : Continuous surfMobiusN :=
    continuous_pi fun i => by
      fin_cases i <;>
        simp only [surfMobiusN, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have hnc : ContinuousOn (fun u => n (surfMobius (u, 0))) (Icc 0 (2 * π)) :=
    hcont.comp hc.continuousOn fun u hu => ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, rfl⟩
  have hgc : ContinuousOn g (Icc 0 (2 * π)) := by
    have hi : ∀ i : Fin 3, ContinuousOn (fun u => n (surfMobius (u, 0)) i * surfMobiusN u i)
        (Icc 0 (2 * π)) := fun i =>
      ((continuous_apply i).comp_continuousOn hnc).mul ((continuous_apply i).comp hN).continuousOn
    have h : g = fun u => n (surfMobius (u, 0)) 0 * surfMobiusN u 0 +
        n (surfMobius (u, 0)) 1 * surfMobiusN u 1 + n (surfMobius (u, 0)) 2 * surfMobiusN u 2 := by
      rw [hg]
      funext u
      exact vec3_dotProduct _ _
    rw [h]
    exact ((hi 0).add (hi 1)).add (hi 2)
  have hsq : EqOn (fun u => g u ^ 2) (fun _ => 4) (Icc 0 (2 * π)) := by
    refine EqOn.of_subset_closure (s := Ioo 0 (2 * π)) (fun u hu => ?_) (hgc.pow 2)
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo two_pi_pos.ne).ge
    have hin : (u, (0 : ℝ)) ∈ interior (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨hu, by norm_num, by norm_num⟩
    obtain ⟨h1, h2, h3⟩ := hn _ hin
    simp only [hg]
    rw [← surfMobius_normal, surfNormal, surf_dot_cross_sq h1 h2 h3, ← surfNormal,
      surfMobius_normal, surfMobiusN_dot]
  have hp : surfMobius (2 * π, 0) = surfMobius (0, 0) := by simp [surfMobius]
  have hN2 : surfMobiusN (2 * π) = -surfMobiusN 0 := by
    have h : 2 * π / 2 = π := by ring
    ext i
    fin_cases i <;> simp [surfMobiusN, h]
  have hg2 : g (2 * π) = -g 0 := by
    simp only [hg, hp, hN2, dotProduct_neg]
  have hg0 : g 0 ^ 2 = 4 := hsq ⟨le_rfl, by positivity⟩
  have hivt := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * π)
    (hgc.mul (continuousOn_const (c := g 0)))
  obtain ⟨u, hu, hu0⟩ := hivt (show (0 : ℝ) ∈ Icc (g (2 * π) * g 0) (g 0 * g 0) by
    rw [hg2]
    constructor <;> nlinarith)
  have hgu : g u ^ 2 = 4 := hsq hu
  have hu1 : g u * g 0 = 0 := hu0
  rcases mul_eq_zero.1 hu1 with h | h
  · rw [h] at hgu
    norm_num at hgu
  · rw [h] at hg0
    norm_num at hg0

end Math3.N2
