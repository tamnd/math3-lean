/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Math3.Core

/-!
# N2 Chapter 4: the total derivative

This module states and proves the results of Chapter 4 of the volume N2.

* Directional derivatives `TotHasDirDeriv` and partial derivatives `TotHasPartial`, with the
  value `totPartial`. They agree with the line derivatives `HasLineDerivAt` of Mathlib.
* The total derivative `TotHasDeriv`, which agrees with `HasFDerivAt`, its uniqueness, the
  directional derivatives it gives, the continuity of differentiable maps, and differentiability
  by coordinates.
* The Jacobian matrix `totJacobian` and the theorem that it represents the derivative.
* Maps of class `C^1` (`TotC1`).
* The gradient `totGradient`, which agrees with `gradient` of Mathlib, directional derivatives
  from the gradient, the direction of steepest ascent, and the tangent plane `totTangentPlane`.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and `e_i` is `EuclideanSpace.single i 1`. The maps
are defined on all of `ℝ^n`; an open set `U` of the book is a hypothesis where it is needed.

Not stated here: the theorem that continuous partial derivatives give a derivative
(`thm:c1-implies-differentiable`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology
open scoped InnerProductSpace Matrix

variable {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Directional and partial derivatives -/

/-- Directional derivative: let `f : U → ℝ`, let `a ∈ U` and let `u ∈ ℝ^n`. The directional
derivative of `f` at `a` along `u` is `D_u f(a) = lim_{t → 0} (f(a + t u) - f(a)) / t`, when the
limit exists.

In Lean: `TotHasDirDeriv f a u c` says that the limit exists and equals `c`. The map `f` may
take values in any normed space `F`, and the quotient is `t⁻¹ • (f(a + t u) - f(a))`. By
`totHasDirDeriv_iff`, this is `HasLineDerivAt ℝ f c a u` of Mathlib, and then the value is
`lineDeriv ℝ f a u`. -/
@[book "def:directional-derivative"]
def TotHasDirDeriv (f : EuclideanSpace ℝ (Fin n) → F) (a u : EuclideanSpace ℝ (Fin n)) (c : F) :
    Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (a + t • u) - f a)) (𝓝[≠] 0) (𝓝 c)

/-- The directional derivative of the book is the line derivative of Mathlib. -/
theorem totHasDirDeriv_iff (f : EuclideanSpace ℝ (Fin n) → F) (a u : EuclideanSpace ℝ (Fin n))
    (c : F) : TotHasDirDeriv f a u c ↔ HasLineDerivAt ℝ f c a u := by
  rw [TotHasDirDeriv, HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero]

/-- Partial derivative: let `f : U → ℝ`, let `a ∈ U` and let `1 ≤ i ≤ n`. The partial derivative
of `f` with respect to `x_i` at `a` is `∂_i f(a) = lim_{t → 0} (f(a + t e_i) - f(a)) / t`, when
the limit exists.

In Lean: `TotHasPartial f a i c` says that the limit exists and equals `c`, with the index
`i : Fin n`. The map `f` may take values in any normed space `F`. By `totHasPartial_iff`, this is
`HasLineDerivAt ℝ f c a (EuclideanSpace.single i 1)` of Mathlib, and the value is `totPartial`. -/
@[book "def:partial-derivative"]
def TotHasPartial (f : EuclideanSpace ℝ (Fin n) → F) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (c : F) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (a + t • EuclideanSpace.single i 1) - f a)) (𝓝[≠] 0) (𝓝 c)

/-- The partial derivative of the book is a line derivative of Mathlib. -/
theorem totHasPartial_iff (f : EuclideanSpace ℝ (Fin n) → F) (a : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (c : F) :
    TotHasPartial f a i c ↔ HasLineDerivAt ℝ f c a (EuclideanSpace.single i 1) :=
  totHasDirDeriv_iff f a _ c

/-- The value `∂_i f(a)` of the partial derivative, as the line derivative of Mathlib along
`e_i`. -/
noncomputable def totPartial (f : EuclideanSpace ℝ (Fin n) → F) (a : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : F :=
  lineDeriv ℝ f a (EuclideanSpace.single i 1)

/-! ### The total derivative -/

/-- Total derivative: let `f : U → ℝ^m` and `a ∈ U`. The map `f` is differentiable at `a` if there
is a linear map `T : ℝ^n → ℝ^m` with `lim_{h → 0} ‖f(a + h) - f(a) - T h‖ / ‖h‖ = 0`. Then `T` is
the total derivative of `f` at `a`.

In Lean: the quotient is `0` at `h = 0`, since `x / 0 = 0`, so the limit is taken along all of
`𝓝 0`. By `totHasDeriv_iff`, this is `HasFDerivAt f T a` of Mathlib, with `T` as a continuous
linear map. -/
@[book "def:total-derivative"]
def TotHasDeriv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  Tendsto (fun h => ‖f (a + h) - f a - T h‖ / ‖h‖) (𝓝 0) (𝓝 0)

/-- The total derivative of the book is the derivative `HasFDerivAt` of Mathlib. -/
theorem totHasDeriv_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    TotHasDeriv f a T ↔ HasFDerivAt f (LinearMap.toContinuousLinearMap T) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_norm,
    Asymptotics.isLittleO_iff_tendsto]
  · simp only [TotHasDeriv, LinearMap.coe_toContinuousLinearMap']
  · intro h hh
    rw [norm_eq_zero.1 hh]
    simp

/-- The total derivative is unique: let `f : U → ℝ^m` and `a ∈ U`. If the linear maps `T` and
`S` both satisfy the condition of the total derivative, then `T = S`. -/
@[book "thm:total-derivative-unique"]
theorem total_derivative_unique {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin n)}
    {T S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hT : TotHasDeriv f a T) (hS : TotHasDeriv f a S) : T = S :=
  LinearMap.toContinuousLinearMap.injective
    (((totHasDeriv_iff f a T).1 hT).unique ((totHasDeriv_iff f a S).1 hS))

/-- The derivative gives the directional derivatives: let `f` be differentiable at `a`. Then for
each `u ∈ ℝ^n` the directional derivative `D_u f(a)` exists, and `D_u f(a) = Df(a) u`. In
particular `∂_i f(a) = Df(a) e_i`, and `u ↦ D_u f(a)` is linear.

In Lean: the value `D_u f(a)` is `lineDeriv ℝ f a u`. -/
@[book "prop:tot-directional-linear"]
theorem tot_directional_linear {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)} (hT : TotHasDeriv f a T) :
    (∀ u, TotHasDirDeriv f a u (T u)) ∧
      (∀ i, TotHasPartial f a i (T (EuclideanSpace.single i 1))) ∧
      ∀ (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
        lineDeriv ℝ f a (c • u + v) = c • lineDeriv ℝ f a u + lineDeriv ℝ f a v := by
  have hf := (totHasDeriv_iff f a T).1 hT
  have hd : ∀ u, TotHasDirDeriv f a u (T u) := fun u => by
    have h := hf.hasLineDerivAt u
    rw [LinearMap.coe_toContinuousLinearMap'] at h
    exact (totHasDirDeriv_iff f a u _).2 h
  refine ⟨hd, fun i => hd (EuclideanSpace.single i 1), fun c u v => ?_⟩
  rw [(hf.hasLineDerivAt (c • u + v)).lineDeriv, (hf.hasLineDerivAt u).lineDeriv,
    (hf.hasLineDerivAt v).lineDeriv]
  simp

/-- Differentiable maps are continuous: if `f` is differentiable at `a`, then `f` is continuous
at `a`. -/
@[book "prop:differentiable-continuous-rn"]
theorem differentiable_continuous_rn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)} (hT : TotHasDeriv f a T) :
    ContinuousAt f a :=
  ((totHasDeriv_iff f a T).1 hT).continuousAt

/-- Differentiability by coordinates: the map `f = (f_1, ..., f_m)` is differentiable at `a` if
and only if each `f_i` is differentiable at `a`. Then `Df(a) h = (Df_1(a) h, ..., Df_m(a) h)`.

In Lean: differentiability is `DifferentiableAt` of Mathlib, and `Df(a)` is `fderiv ℝ f a`. -/
@[book "prop:tot-coordinates"]
theorem tot_coordinates (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin n)) :
    (DifferentiableAt ℝ f a ↔ ∀ i, DifferentiableAt ℝ (fun x => f x i) a) ∧
      (DifferentiableAt ℝ f a →
        ∀ h i, fderiv ℝ f a h i = fderiv ℝ (fun x => f x i) a h) := by
  refine ⟨differentiableAt_euclidean, fun hf h i => ?_⟩
  have hi := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).hasFDerivAt.comp a
    hf.hasFDerivAt).fderiv
  rw [show (fun x => f x i) = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i ∘ f from rfl, hi]
  rfl

/-! ### The Jacobian matrix -/

/-- A linear map `T : ℝ^n → ℝ^m` is given by its values on the vectors `e_j`. -/
theorem linearMap_apply_eq_sum (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    T h i = ∑ j, T (EuclideanSpace.single j 1) i * h j := by
  have hh : h = ∑ j, h j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h).symm
  have := congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i) (congrArg T hh)
  simpa [map_sum, WithLp.ofLp_sum, mul_comm] using this

/-- A linear form `L : ℝ^n → ℝ` is given by its values on the vectors `e_j`. -/
theorem clm_apply_eq_sum (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    L h = ∑ j, L (EuclideanSpace.single j 1) * h j := by
  have hh : h = ∑ j, h j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h).symm
  have := congrArg L hh
  simpa [map_sum, mul_comm] using this

/-- Jacobian matrix: let `f = (f_1, ..., f_m) : U → ℝ^m` have all its partial derivatives at
`a ∈ U`. The Jacobian matrix of `f` at `a` is the `m × n` matrix `J_f(a)` with the entry
`∂_j f_i(a)` in row `i` and column `j`.

In Lean: the entries are the values `totPartial (fun x => f x i) a j`. By `totJacobian_apply`,
where `f` has the derivative `T` of Mathlib, the entry is the coordinate `i` of `T e_j`. -/
@[book "def:jacobian-matrix"]
noncomputable def totJacobian (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => totPartial (fun x => f x i) a j

/-- The entries of the Jacobian matrix are the coordinates of the derivative on `e_j`. -/
theorem totJacobian_apply {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hf : HasFDerivAt f T a)
    (i : Fin m) (j : Fin n) : totJacobian f a i j = T (EuclideanSpace.single j 1) i :=
  (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).hasFDerivAt.comp a hf).hasLineDerivAt
    _).lineDeriv

/-- Where `f` has a derivative, the coordinate `f_i` has the partial derivative `J_f(a)_{ij}`
along `e_j`. -/
theorem totHasPartial_coord {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hf : HasFDerivAt f T a)
    (i : Fin m) (j : Fin n) : TotHasPartial (fun x => f x i) a j (totJacobian f a i j) := by
  rw [totJacobian_apply hf, totHasPartial_iff]
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).hasFDerivAt.comp a hf).hasLineDerivAt _

/-- The Jacobian matrix represents the derivative: let `f : U → ℝ^m` be differentiable at `a`.
Then all the partial derivatives of `f` exist at `a`, and `Df(a) h = J_f(a) h` for each
`h ∈ ℝ^n`.

In Lean: the product `J_f(a) h` is written in coordinates, as `∑ j, J_f(a)_{ij} h_j`. -/
@[book "thm:jacobian-represents-derivative"]
theorem jacobian_represents_derivative
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {a : EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)} (hT : TotHasDeriv f a T) :
    (∀ i j, TotHasPartial (fun x => f x i) a j (totJacobian f a i j)) ∧
      ∀ h i, T h i = ∑ j, totJacobian f a i j * h j := by
  have hf := (totHasDeriv_iff f a T).1 hT
  refine ⟨totHasPartial_coord hf, fun h i => ?_⟩
  rw [linearMap_apply_eq_sum T h i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [totJacobian_apply hf, LinearMap.coe_toContinuousLinearMap']

/-! ### Maps of class `C^1` -/

/-- Class `C^1`: a map `f : U → ℝ^m` is of class `C^1` on `U` if all the partial derivatives
`∂_j f_i` exist at each point of `U` and are continuous on `U`.

In Lean: the partial derivatives are the values `totPartial (fun x => f x i) a j`. By
`totC1_of_contDiffOn`, a map with `ContDiffOn ℝ 1 f U` of Mathlib on an open set `U` is of class
`C^1` in this sense. -/
@[book "def:class-c1-rn"]
def TotC1 (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i j, (∀ a ∈ U, TotHasPartial (fun x => f x i) a j (totPartial (fun x => f x i) a j)) ∧
    ContinuousOn (fun a => totPartial (fun x => f x i) a j) U

/-- A map of class `C^1` in the sense of Mathlib on an open set is of class `C^1` in the sense of
the book. -/
theorem totC1_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 1 f U) :
    TotC1 U f := by
  have hd : ∀ a ∈ U, HasFDerivAt f (fderiv ℝ f a) a := fun a ha =>
    ((hf.differentiableOn one_ne_zero a ha).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  intro i j
  refine ⟨fun a ha => totHasPartial_coord (hd a ha) i j, ?_⟩
  have h1 := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have h2 : Continuous fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) =>
      L (EuclideanSpace.single j 1) i :=
    (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp
      (continuous_eval_const (EuclideanSpace.single j (1 : ℝ)))
  exact (h2.comp_continuousOn h1).congr fun a ha => totJacobian_apply (hd a ha) i j

/-! ### The gradient -/

/-- Gradient: let `f : U → ℝ` have all its partial derivatives at `a ∈ U`. The gradient of `f` at
`a` is the vector `∇f(a) = (∂_1 f(a), ..., ∂_n f(a)) ∈ ℝ^n`.

In Lean: by `totGradient_eq`, where `f` is differentiable, the vector is `gradient f a` of
Mathlib. -/
@[book "def:gradient"]
noncomputable def totGradient (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => totPartial f a i

/-- Where `f` is differentiable, the gradient of the book is the gradient of Mathlib. -/
theorem totGradient_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f a) : totGradient f a = gradient f a := by
  ext i
  have h1 := inner_gradient_left (f := f) (x := a) (y := EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h1
  simp only [totGradient, totPartial, PiLp.toLp_apply, hf.lineDeriv_eq_fderiv]
  simpa using h1.symm

/-- Where `f` is differentiable, `D_u f(a) = ⟪∇f(a), u⟫`. -/
theorem lineDeriv_eq_inner_totGradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f a) (u : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ f a u = ⟪totGradient f a, u⟫_ℝ := by
  rw [totGradient_eq hf, hf.lineDeriv_eq_fderiv, inner_gradient_left]

/-- Directional derivatives from the gradient: let `f : U → ℝ` be differentiable at `a`. Then for
each `u ∈ ℝ^n`, `D_u f(a) = ∇f(a) · u = ∑ ∂_i f(a) u_i`.

In Lean: the directional derivative exists with the value `⟪∇f(a), u⟫`, and this number is the
sum. -/
@[book "prop:directional-from-gradient"]
theorem directional_from_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f a) (u : EuclideanSpace ℝ (Fin n)) :
    TotHasDirDeriv f a u ⟪totGradient f a, u⟫_ℝ ∧
      ⟪totGradient f a, u⟫_ℝ = ∑ i, totPartial f a i * u i := by
  refine ⟨?_, ?_⟩
  · rw [← lineDeriv_eq_inner_totGradient hf, hf.lineDeriv_eq_fderiv, totHasDirDeriv_iff]
    exact hf.hasFDerivAt.hasLineDerivAt u
  · simp [totGradient, PiLp.inner_apply, mul_comm]

/-- The gradient points uphill: let `f : U → ℝ` be differentiable at `a` with `∇f(a) ≠ 0`, and
put `w = ∇f(a) / ‖∇f(a)‖`. For each unit vector `u`, `-‖∇f(a)‖ ≤ D_u f(a) ≤ ‖∇f(a)‖`. The upper
bound holds with equality only for `u = w`, and the lower bound only for `u = -w`. Also
`D_u f(a) = 0` if and only if `u` is orthogonal to `∇f(a)`.

In Lean: the value `D_u f(a)` is `lineDeriv ℝ f a u`, and `w` is `‖∇f(a)‖⁻¹ • ∇f(a)`. -/
@[book "thm:gradient-steepest"]
theorem gradient_steepest {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f a) (hg : totGradient f a ≠ 0) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) :
    (-‖totGradient f a‖ ≤ lineDeriv ℝ f a u ∧ lineDeriv ℝ f a u ≤ ‖totGradient f a‖) ∧
      (lineDeriv ℝ f a u = ‖totGradient f a‖ ↔
        u = ‖totGradient f a‖⁻¹ • totGradient f a) ∧
      (lineDeriv ℝ f a u = -‖totGradient f a‖ ↔
        u = -(‖totGradient f a‖⁻¹ • totGradient f a)) ∧
      (lineDeriv ℝ f a u = 0 ↔ ⟪totGradient f a, u⟫_ℝ = 0) := by
  rw [lineDeriv_eq_inner_totGradient hf]
  set g := totGradient f a
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  have key : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      (⟪g, v⟫_ℝ = ‖g‖ ↔ v = ‖g‖⁻¹ • g) := fun v hv => by
    have h1 := inner_eq_norm_mul_iff_real (x := g) (y := v)
    rw [hv, mul_one, one_smul] at h1
    exact h1.trans (by rw [eq_inv_smul_iff₀ hn]; exact eq_comm)
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  refine ⟨abs_le.1 ?_, key u hu, ?_, Iff.rfl⟩
  · simpa [hu] using abs_real_inner_le_norm g u
  constructor
  · intro h
    have h' : ⟪g, -u⟫_ℝ = ‖g‖ := by rw [inner_neg_right, h, neg_neg]
    exact neg_eq_iff_eq_neg.1 ((key (-u) hnu).1 h')
  · intro h
    have h' : -u = ‖g‖⁻¹ • g := by rw [h, neg_neg]
    have h2 := (key (-u) hnu).2 h'
    rw [inner_neg_right] at h2
    linarith

/-- Tangent plane: let `f : U → ℝ`, with `U ⊆ ℝ^2`, be differentiable at `(a, b)`. The tangent
plane of the graph `z = f(x, y)` at the point `(a, b, f(a, b))` is the plane
`z = f(a, b) + f_x(a, b) (x - a) + f_y(a, b) (y - b)`.

In Lean: the point `(a, b)` is `p` with `p 0 = a` and `p 1 = b`, and the plane is a set of points
`q` of `ℝ^3` with the coordinates `x = q 0`, `y = q 1` and `z = q 2`. By `totTangentPlane_eq`,
where `f` is differentiable, it is the graph of `q ↦ f(p) + Df(p) (q - p)`. -/
@[book "def:tangent-plane"]
def totTangentPlane (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 = f p + totPartial f p 0 * (q 0 - p 0) + totPartial f p 1 * (q 1 - p 1)}

/-- Where `f` is differentiable, the tangent plane is the graph of the affine map
`f(p) + Df(p) (q - p)`. -/
theorem totTangentPlane_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) :
    totTangentPlane f p =
      {q | q 2 = f p + fderiv ℝ f p (WithLp.toLp 2 ![q 0 - p 0, q 1 - p 1])} := by
  ext q
  simp only [totTangentPlane, Set.mem_ofPred_eq]
  rw [clm_apply_eq_sum, Fin.sum_univ_two]
  simp [totPartial, hf.lineDeriv_eq_fderiv, add_assoc]

end Math3.N2
