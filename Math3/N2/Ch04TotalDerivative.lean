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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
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
* Maps of class `C^1` (`TotC1`), and the theorem that continuous partial derivatives give a
  derivative.
* The gradient `totGradient`, which agrees with `gradient` of Mathlib, directional derivatives
  from the gradient, the direction of steepest ascent, and the tangent plane `totTangentPlane`.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and `e_i` is `EuclideanSpace.single i 1`. The maps
are defined on all of `ℝ^n`; an open set `U` of the book is a hypothesis where it is needed.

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

/-- Continuous partial derivatives give a derivative, for a real function: if `g` has the partial
derivative `D_j(x)` along `e_j` at each point `x` of an open set `U`, and each `D_j` is
continuous at `a ∈ U`, then `g` is differentiable at `a` with the derivative `L`, where
`L e_j = D_j(a)`. The proof goes from `a` to `a + h` along the coordinate directions and uses the
mean value theorem on each step. -/
theorem hasFDerivAt_of_hasLineDerivAt_single {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hL : ∀ j, L (EuclideanSpace.single j 1) = D j a) (hU : IsOpen U) (ha : a ∈ U)
    (hD : ∀ j, ∀ x ∈ U, HasLineDerivAt ℝ g (D j x) x (EuclideanSpace.single j 1))
    (hc : ∀ j, ContinuousAt (D j) a) : HasFDerivAt g L a := by
  obtain ⟨e, he⟩ : ∃ e : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ j, e j = EuclideanSpace.single j 1 := ⟨_, fun _ => rfl⟩
  have hD' : ∀ j, ∀ x ∈ U, HasLineDerivAt ℝ g (D j x) x (e j) := fun j x hx => by
    rw [he]
    exact hD j x hx
  have hne : ∀ j, ‖e j‖ = 1 := fun j => by
    rw [he]
    exact (PiLp.norm_single (p := 2) (β := fun _ : Fin n => ℝ) j 1).trans norm_one
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  obtain ⟨ε, hε, hnε⟩ : ∃ ε : ℝ, 0 < ε ∧ n * ε ≤ c := by
    refine ⟨c / (n + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hS : U ∩ {x | ∀ j, D j x ∈ Metric.ball (D j a) ε} ∈ 𝓝 a :=
    Filter.inter_mem (hU.mem_nhds ha) (Filter.eventually_all.2 fun j =>
      (hc j).eventually_mem (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hδ' : 0 < δ / (n + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ'] with h hh
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hh
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    if hk : k < n then h ⟨k, hk⟩ • e ⟨k, hk⟩ else 0
  let q : ℕ → EuclideanSpace ℝ (Fin n) := fun k => a + ∑ j ∈ Finset.range k, v j
  let w : ℕ → ℝ := fun k => if hk : k < n then D ⟨k, hk⟩ a * h ⟨k, hk⟩ else 0
  have hv : ∀ j, ‖v j‖ ≤ ‖h‖ := fun j => by
    by_cases hj : j < n
    · simp only [v, hj, ↓reduceDIte, norm_smul, hne, mul_one]
      exact PiLp.norm_apply_le h _
    · simp [v, hj]
  have hqn : q n = a + h := by
    have h1 : ∑ j ∈ Finset.range n, v j = ∑ j : Fin n, h j • e j := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [v]
    have h2 : ∑ j : Fin n, h j • e j = h := by
      simp only [he]
      simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
    change a + ∑ j ∈ Finset.range n, v j = a + h
    rw [h1, h2]
  have hLh : L h = ∑ k ∈ Finset.range n, w k := by
    rw [clm_apply_eq_sum L h, ← Fin.sum_univ_eq_sum_range]
    simp [w, hL]
  have hsum : g (a + h) - g a - L h =
      ∑ k ∈ Finset.range n, (g (q (k + 1)) - g (q k) - w k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => g (q k)), hqn, hLh]
    simp [q]
  have hterm : ∀ k ∈ Finset.range n, ‖g (q (k + 1)) - g (q k) - w k‖ ≤ ε * ‖h‖ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.1 hk
    have hvk : v k = h ⟨k, hkn⟩ • e ⟨k, hkn⟩ := by simp [v, hkn]
    have hwk : w k = D ⟨k, hkn⟩ a * h ⟨k, hkn⟩ := by simp [w, hkn]
    have hqk : q (k + 1) = q k + h ⟨k, hkn⟩ • e ⟨k, hkn⟩ := by
      change a + ∑ j ∈ Finset.range (k + 1), v j = a + ∑ j ∈ Finset.range k, v j + _
      rw [Finset.sum_range_succ, hvk, add_assoc]
    have hx : ∀ s ∈ Set.uIcc 0 (h ⟨k, hkn⟩), q k + s • e ⟨k, hkn⟩ ∈ Metric.ball a δ := by
      intro s hs
      have hs' : ‖s‖ ≤ ‖h‖ := by
        have h1 := Set.abs_sub_left_of_mem_uIcc hs
        rw [sub_zero, sub_zero, ← Real.norm_eq_abs, ← Real.norm_eq_abs] at h1
        exact h1.trans (PiLp.norm_apply_le h _)
      have hsk : ‖∑ j ∈ Finset.range k, v j‖ ≤ k * ‖h‖ :=
        calc ‖∑ j ∈ Finset.range k, v j‖ ≤ ∑ j ∈ Finset.range k, ‖v j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range k, ‖h‖ := Finset.sum_le_sum fun j _ => hv j
          _ = k * ‖h‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
      have hmul := mul_le_mul_of_nonneg_right hkn' (norm_nonneg h)
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q k + s • e ⟨k, hkn⟩ - a‖ = ‖∑ j ∈ Finset.range k, v j + s • e ⟨k, hkn⟩‖ := by
            change ‖a + ∑ j ∈ Finset.range k, v j + s • e ⟨k, hkn⟩ - a‖ = _
            congr 1
            abel
        _ ≤ ‖∑ j ∈ Finset.range k, v j‖ + ‖s • e ⟨k, hkn⟩‖ := norm_add_le _ _
        _ ≤ k * ‖h‖ + ‖h‖ := by
            rw [norm_smul, hne, mul_one]
            exact add_le_add hsk hs'
        _ < δ := by nlinarith [norm_nonneg h]
    have hφ : ∀ s ∈ Set.uIcc 0 (h ⟨k, hkn⟩),
        HasDerivWithinAt (fun t => g (q k + t • e ⟨k, hkn⟩) - t * D ⟨k, hkn⟩ a)
          (D ⟨k, hkn⟩ (q k + s • e ⟨k, hkn⟩) - D ⟨k, hkn⟩ a) (Set.uIcc 0 (h ⟨k, hkn⟩)) s := by
      intro s hs
      have h1 : HasDerivAt (fun t : ℝ => g (q k + s • e ⟨k, hkn⟩ + t • e ⟨k, hkn⟩))
          (D ⟨k, hkn⟩ (q k + s • e ⟨k, hkn⟩)) 0 := hD' _ _ (hball (hx s hs)).1
      have h2 := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h1)
      have h3 : HasDerivAt (fun t : ℝ => g (q k + t • e ⟨k, hkn⟩))
          (D ⟨k, hkn⟩ (q k + s • e ⟨k, hkn⟩)) s := by
        convert h2 using 1
        funext t
        congr 1
        module
      exact (h3.sub (hasDerivAt_mul_const (D ⟨k, hkn⟩ a))).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.uIcc 0 (h ⟨k, hkn⟩),
        ‖D ⟨k, hkn⟩ (q k + s • e ⟨k, hkn⟩) - D ⟨k, hkn⟩ a‖ ≤ ε := fun s hs => by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 ((hball (hx s hs)).2 _)).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbd (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hval : g (q (k + 1)) - g (q k) - w k =
        (g (q k + h ⟨k, hkn⟩ • e ⟨k, hkn⟩) - h ⟨k, hkn⟩ * D ⟨k, hkn⟩ a) -
          (g (q k + (0 : ℝ) • e ⟨k, hkn⟩) - 0 * D ⟨k, hkn⟩ a) := by
      rw [hqk, hwk, zero_smul, add_zero]
      ring
    rw [hval]
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [sub_zero]
    exact PiLp.norm_apply_le h _
  calc ‖g (a + h) - g a - L h‖
      = ‖∑ k ∈ Finset.range n, (g (q (k + 1)) - g (q k) - w k)‖ := by rw [hsum]
    _ ≤ ∑ k ∈ Finset.range n, ‖g (q (k + 1)) - g (q k) - w k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε * ‖h‖ := Finset.sum_le_sum hterm
    _ = n * ε * ‖h‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hnε (norm_nonneg h)

/-- Continuous partial derivatives give a derivative: let `U ⊆ ℝ^n` be open and let
`f : U → ℝ^m` be of class `C^1` on `U`. Then `f` is differentiable at each point `a ∈ U`, and
`Df(a)` is given by the Jacobian matrix `J_f(a)`.

In Lean: differentiability is `DifferentiableAt` of Mathlib, `Df(a)` is `fderiv ℝ f a`, and the
product `J_f(a) h` is written in coordinates. -/
@[book "thm:c1-implies-differentiable"]
theorem c1_implies_differentiable {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : TotC1 U f)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) :
    DifferentiableAt ℝ f a ∧ ∀ h i, fderiv ℝ f a h i = ∑ j, totJacobian f a i j * h j := by
  have hi : ∀ i, HasFDerivAt (fun x => f x i)
      (∑ j, totJacobian f a i j •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) a := by
    intro i
    refine hasFDerivAt_of_hasLineDerivAt_single (D := fun j x => totJacobian f x i j) _
      (fun j => ?_) hU ha (fun j x hx => ?_) (fun j => ?_)
    · simp [EuclideanSpace.single_apply]
    · exact (totHasPartial_iff _ _ _ _).1 ((hf i j).1 x hx)
    · exact (hf i j).2.continuousAt (hU.mem_nhds ha)
  have hd : DifferentiableAt ℝ f a := (tot_coordinates f a).1.2 fun i => (hi i).differentiableAt
  refine ⟨hd, fun h i => ?_⟩
  rw [(tot_coordinates f a).2 hd h i, (hi i).fderiv]
  simp [mul_comm]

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
