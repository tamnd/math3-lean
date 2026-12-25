/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Math3.G3.Ch01SpaceCurves

/-!
# G3 Chapter 3: regular surfaces

This module states and proves the results of Chapter 3 of the volume G3.

* Charts `RsfChart` and regular surfaces `RsfRegularSurface`, the continuous inverse of a chart,
  the stereographic chart of the sphere, and graphs of smooth functions as regular surfaces.
* Smooth functions and smooth maps on surfaces.
* The tangent plane `rsfTangentPlane`, the inclusion `dx_q(ℝ^2) ⊆ T_pS`, the tangent plane of a
  level set, and the differential of a map.
* Unit normal fields, orientable surfaces, and the normal `∇F/‖∇F‖` of a level set.
* Ruled and doubly ruled surfaces, the two lines on the hyperboloid, and tubes.
* The algorithms of the normal and the area element of a chart, and of the area of a mesh.

A point of `ℝ^3` is a vector `Fin 3 → ℝ` as in Chapter 1, and the plane of the parameters is
`ℝ × ℝ`. Smooth means `C^∞`. A chart `x : U → ℝ^3` is a map `ℝ × ℝ → Fin 3 → ℝ` with the open set
`U` as a separate argument.

Not stated here: surfaces as local graphs (`prop:rsf-local-graph`), the cone (`prop:rsf-cone`),
level sets as regular surfaces (`thm:rsf-level-set`), the smooth inverse of a chart
(`lem:rsf-smooth-inverse`), the change of parameters (`thm:rsf-change-of-parameters`), one to one
regular maps into a surface (`prop:rsf-injective-regular`), the stereographic charts
(`prop:rsf-stereographic`), the inclusion `T_pS ⊆ dx_q(ℝ^2)` and the independence of the chart in
`thm:rsf-tangent-plane`, the linearity of the differential (`prop:rsf-differential`), the inverse
function theorem on surfaces (`thm:rsf-inverse-function`), orientations and atlases
(`thm:rsf-orientable-atlas`), surfaces of revolution (`prop:rsf-revolution`), and the uniqueness of
the two lines in `prop:rsf-hyperboloid-ruled`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Filter Matrix
open scoped ContDiff Topology

/-! ### Charts and regular surfaces -/

/-- Parametrization and coordinates: a map `x` as in `def:rsf-regular-surface` is a surface
parametrization of `S`, also called a coordinate chart. The open set `x(U) = V ∩ S` is a
coordinate neighbourhood, and `(u, v) = x⁻¹(p)` are the coordinates of `p`.

In Lean: `RsfChart S U x` says that `U` is open, `x` is smooth on `U`, `x(U) = V ∩ S` for an open
set `V`, `x` is one to one on `U` with a continuous inverse on `x(U)`, and each differential
`dx_q` is one to one. The coordinate curves are `rsfCoordU` and `rsfCoordV`. -/
@[book "def:rsf-parametrization"]
def RsfChart (S : Set (Fin 3 → ℝ)) (U : Set (ℝ × ℝ)) (x : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ x U ∧ (∃ V : Set (Fin 3 → ℝ), IsOpen V ∧ x '' U = V ∩ S) ∧
    InjOn x U ∧ ContinuousOn (Function.invFunOn x U) (x '' U) ∧
    ∀ q ∈ U, Function.Injective (fderiv ℝ x q)

/-- The coordinate curve `u ↦ x(u, v₀)`. -/
def rsfCoordU (x : ℝ × ℝ → Fin 3 → ℝ) (v₀ : ℝ) (u : ℝ) : Fin 3 → ℝ := x (u, v₀)

/-- The coordinate curve `v ↦ x(u₀, v)`. -/
def rsfCoordV (x : ℝ × ℝ → Fin 3 → ℝ) (u₀ : ℝ) (v : ℝ) : Fin 3 → ℝ := x (u₀, v)

/-- Regular surface: a set `S ⊆ ℝ^3` is a regular surface when for each `p ∈ S` there are an open
set `V` of `ℝ^3` with `p ∈ V`, an open set `U` of `ℝ^2` and a map `x : U → V ∩ S` onto `V ∩ S`
such that `x` is smooth, `x` is a homeomorphism of `U` onto `V ∩ S`, and each differential `dx_q`
is one to one.

In Lean: each point of `S` lies in the image of a chart `RsfChart`. -/
@[book "def:rsf-regular-surface"]
def RsfRegularSurface (S : Set (Fin 3 → ℝ)) : Prop :=
  ∀ p ∈ S, ∃ U x, RsfChart S U x ∧ p ∈ x '' U

/-- A continuous inverse from a continuous map: let `U ⊆ ℝ^2` be open and let `x : U → ℝ^3` be
continuous and one to one. Suppose that there are an open set `W` of `ℝ^3` with `x(U) ⊆ W` and a
continuous map `g : W → ℝ^2` with `g(x(q)) = q` for all `q ∈ U`. Then `x⁻¹ : x(U) → U` is
continuous.

In Lean: the inverse is `Function.invFunOn x U`. The proof uses neither that `U` and `W` are
open nor that `x` is continuous. -/
@[book "lem:rsf-continuous-inverse"]
theorem rsf_continuous_inverse {U : Set (ℝ × ℝ)} {x : ℝ × ℝ → Fin 3 → ℝ} (hinj : InjOn x U)
    {W : Set (Fin 3 → ℝ)} (hW : x '' U ⊆ W) {g : (Fin 3 → ℝ) → ℝ × ℝ} (hg : ContinuousOn g W)
    (hgx : ∀ q ∈ U, g (x q) = q) : ContinuousOn (Function.invFunOn x U) (x '' U) := by
  refine (hg.mono hW).congr ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [hgx q hq]
  exact hinj.leftInvOn_invFunOn hq

/-- If a continuous linear map `g` is a left inverse of `x` on an open set `U`, then each
differential `dx_q` with `q ∈ U` is one to one. -/
theorem rsf_fderiv_injective {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x : ℝ × ℝ → Fin 3 → ℝ}
    {q : ℝ × ℝ} (hq : q ∈ U) (hx : DifferentiableAt ℝ x q) {g : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ}
    (hg : ∀ r ∈ U, g (x r) = r) : Function.Injective (fderiv ℝ x q) := by
  have h1 : HasFDerivAt (fun r => g (x r)) (g.comp (fderiv ℝ x q)) q :=
    g.hasFDerivAt.comp q hx.hasFDerivAt
  have h2 : HasFDerivAt (fun r => g (x r)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (hasFDerivAt_id q).congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hq) hg)
  have h3 := h1.unique h2
  intro a b hab
  have ea : g (fderiv ℝ x q a) = a := by simpa using congrArg (fun L => L a) h3
  have eb : g (fderiv ℝ x q b) = b := by simpa using congrArg (fun L => L b) h3
  rw [← ea, ← eb, hab]

/-! ### The sphere and graphs -/

/-- The stereographic chart `x(u, v) = (2u, 2v, u^2 + v^2 - 1)/(u^2 + v^2 + 1)` of the sphere. -/
noncomputable def rsfStereo (q : ℝ × ℝ) : Fin 3 → ℝ :=
  (q.1 ^ 2 + q.2 ^ 2 + 1)⁻¹ • ![2 * q.1, 2 * q.2, q.1 ^ 2 + q.2 ^ 2 - 1]

/-- The stereographic projection `π_n(x, y, z) = (x/(1 - z), y/(1 - z))` from the north pole. -/
noncomputable def rsfStereoProj (p : Fin 3 → ℝ) : ℝ × ℝ := (p 0 / (1 - p 2), p 1 / (1 - p 2))

/-- The stereographic map is a bijection: the map
`x(u, v) = (2u, 2v, u^2 + v^2 - 1)/(u^2 + v^2 + 1)` sends `ℝ^2` onto `S^2 ∖ {n}`, and `π_n` is its
inverse on both sides.

This is not the statement of `prop:rsf-stereographic`: Lean shows only that the map is a bijection
from the plane onto the sphere without the north pole, with the projection as its inverse, not that
it is a parametrization, nor the formulas for `x_u` and `x_v`, nor the second chart and the cover.
-/
theorem rsf_stereographic :
    (∀ q, rsfStereo q ⬝ᵥ rsfStereo q = 1 ∧ rsfStereo q 2 ≠ 1 ∧
      rsfStereoProj (rsfStereo q) = q) ∧
    ∀ p : Fin 3 → ℝ, p ⬝ᵥ p = 1 → p 2 ≠ 1 → rsfStereo (rsfStereoProj p) = p := by
  refine ⟨fun q => ?_, fun p hp h2 => ?_⟩
  · obtain ⟨u, v⟩ := q
    have hD : 0 < u ^ 2 + v ^ 2 + 1 := by positivity
    have e0 : rsfStereo (u, v) 0 = 2 * u / (u ^ 2 + v ^ 2 + 1) := by
      simp [rsfStereo]
      ring
    have e1 : rsfStereo (u, v) 1 = 2 * v / (u ^ 2 + v ^ 2 + 1) := by
      simp [rsfStereo]
      ring
    have e2 : rsfStereo (u, v) 2 = (u ^ 2 + v ^ 2 - 1) / (u ^ 2 + v ^ 2 + 1) := by
      simp [rsfStereo]
      ring
    have e3 : 1 - rsfStereo (u, v) 2 = 2 / (u ^ 2 + v ^ 2 + 1) := by
      rw [e2]
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three]
      rw [e0, e1, e2]
      field_simp
      ring
    · rw [e2]
      intro h
      field_simp at h
      linarith
    · rw [rsfStereoProj, e3, e0, e1]
      ext <;> field_simp
  · have hk : 1 - p 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
    have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, ← sq] using hp
    have hD : (p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 + 1 = 2 / (1 - p 2) := by
      field_simp
      linear_combination hp'
    ext i
    fin_cases i <;> simp [rsfStereo, rsfStereoProj, hD] <;> field_simp
    linear_combination hp'

/-- The chart `x(u, v) = (u, v, f(u, v))` of the graph of `f`. -/
def rsfGraphChart (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ := ![q.1, q.2, f q]

/-- The projection `(x, y, z) ↦ (x, y)` as a continuous linear map. -/
def rsfProj12 : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

theorem rsfProj12_graph (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : rsfProj12 (rsfGraphChart f q) = q := by
  simp [rsfProj12, rsfGraphChart]

/-- Graphs are regular surfaces: let `U ⊆ ℝ^2` be open and let `f : U → ℝ` be smooth. Then the
graph `{(x, y, f(x, y)) : (x, y) ∈ U}` is a regular surface, with the single parametrization
`x(u, v) = (u, v, f(u, v))`. -/
@[book "thm:rsf-graph"]
theorem rsf_graph {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    RsfChart (rsfGraphChart f '' U) U (rsfGraphChart f) ∧
      RsfRegularSurface (rsfGraphChart f '' U) := by
  have hx : ContDiffOn ℝ ∞ (rsfGraphChart f) U := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · simpa [rsfGraphChart] using contDiffOn_fst
    · simpa [rsfGraphChart] using contDiffOn_snd
    · simpa [rsfGraphChart] using hf
  have hinj : InjOn (rsfGraphChart f) U := fun a _ b _ h => by
    rw [← rsfProj12_graph f a, ← rsfProj12_graph f b, h]
  have hc : RsfChart (rsfGraphChart f '' U) U (rsfGraphChart f) := by
    refine ⟨hU, hx, ⟨rsfProj12 ⁻¹' U, hU.preimage rsfProj12.continuous, ?_⟩, hinj,
      rsf_continuous_inverse hinj (subset_univ _) rsfProj12.continuous.continuousOn
        fun q _ => rsfProj12_graph f q, fun q hq => ?_⟩
    · refine (inter_eq_right.2 ?_).symm
      rintro _ ⟨q, hq, rfl⟩
      simpa [rsfProj12_graph] using hq
    · exact rsf_fderiv_injective hU hq
        ((hx.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
        fun r _ => rsfProj12_graph f r
  exact ⟨hc, fun p hp => ⟨U, rsfGraphChart f, hc, hp⟩⟩

/-! ### Smooth functions and maps -/

/-- Smooth function on a surface: let `A` be an open set of a regular surface `S`. A function
`f : A → ℝ` is a smooth function on the surface when for each chart `x : U → S` the function
`f ∘ x` is smooth on the open set `x⁻¹(A)`. -/
@[book "def:rsf-smooth-function"]
def RsfSmoothFunction (S A : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ U x, RsfChart S U x → ContDiffOn ℝ ∞ (f ∘ x) (U ∩ x ⁻¹' A)

/-- Smooth map between surfaces: let `S₁` and `S₂` be regular surfaces and `A` open in `S₁`. A
continuous map `φ : A → S₂` is a smooth map of surfaces when for each chart `x` of `S₁` and each
chart `y` of `S₂` the map `y⁻¹ ∘ φ ∘ x` is smooth where it is defined. It is a surface
diffeomorphism when it is a bijection of `A` onto an open set of `S₂` and its inverse is smooth
too.

In Lean: the smooth map. The surface diffeomorphism is `RsfDiffeo`. -/
@[book "def:rsf-smooth-map"]
def RsfSmoothMap (S₁ S₂ A : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ContinuousOn φ A ∧ MapsTo φ A S₂ ∧ ∀ U x V y, RsfChart S₁ U x → RsfChart S₂ V y →
    ContDiffOn ℝ ∞ (Function.invFunOn y V ∘ φ ∘ x) (U ∩ x ⁻¹' (A ∩ φ ⁻¹' (y '' V)))

/-- A surface diffeomorphism of the open set `A` of `S₁` onto an open set of `S₂`. -/
def RsfDiffeo (S₁ S₂ A : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  RsfSmoothMap S₁ S₂ A φ ∧ InjOn φ A ∧ (∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ φ '' A = O ∩ S₂) ∧
    RsfSmoothMap S₂ S₁ (φ '' A) (Function.invFunOn φ A)

/-! ### The tangent plane -/

/-- Tangent plane: let `S` be a regular surface and `p ∈ S`. A vector `w ∈ ℝ^3` is a tangent
vector of `S` at `p` when `w = α'(0)` for a curve `α` on `S` with `α(0) = p`. The set of tangent
vectors at `p` is the tangent plane `T_pS`.

In Lean: a curve on `S` is a map `α : ℝ → ℝ^3` with values in `S` near `0` that is
differentiable at `0`. -/
@[book "def:rsf-tangent-plane"]
def rsfTangentPlane (S : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {w | ∃ α : ℝ → Fin 3 → ℝ, ∃ ε > 0, (∀ t ∈ Ioo (-ε) ε, α t ∈ S) ∧ α 0 = p ∧ HasDerivAt α w 0}

/-- The tangent plane in a chart: let `x : U → S` be a parametrization with `x(q) = p`. Then
`T_pS = dx_q(ℝ^2)`, the plane through `0` spanned by `x_u(q)` and `x_v(q)`. It does not depend
on the chart.

In Lean: the inclusion `dx_q(ℝ^2) ⊆ T_pS`.

Partial: The other inclusion, `T_pS ⊆ dx_q(ℝ^2)`, is left out. -/
theorem rsf_tangent_plane {S : Set (Fin 3 → ℝ)} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ → Fin 3 → ℝ}
    (hx : RsfChart S U x) {q : ℝ × ℝ} (hq : q ∈ U) :
    range (fderiv ℝ x q) ⊆ rsfTangentPlane S (x q) := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hx.1 q hq
  obtain ⟨V, -, hV⟩ := hx.2.2.1
  have hd : DifferentiableAt ℝ x q :=
    (hx.2.1.contDiffAt (hx.1.mem_nhds hq)).differentiableAt (by simp)
  have ha : 0 < ‖a‖ + 1 := by positivity
  refine ⟨fun t => x (q + t • a), r / (‖a‖ + 1), div_pos hr ha, fun t ht => ?_, by simp, ?_⟩
  · have ht' : |t| < r / (‖a‖ + 1) := abs_lt.2 ht
    have hmem : q + t • a ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖a‖ ≤ |t| * (‖a‖ + 1) := by nlinarith [abs_nonneg t]
        _ < r / (‖a‖ + 1) * (‖a‖ + 1) := by gcongr
        _ = r := div_mul_cancel₀ _ ha.ne')
    have : x (q + t • a) ∈ V ∩ S := hV ▸ mem_image_of_mem x hmem
    exact this.2
  · have hl : HasDerivAt (fun t : ℝ => q + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- The gradient `∇F(p)` of `F : ℝ^3 → ℝ`, with the components `dF_p(eᵢ)`. -/
noncomputable def rsfGrad (F : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ F p fun j => if i = j then 1 else 0

theorem rsf_grad_dot (F : (Fin 3 → ℝ) → ℝ) (p w : Fin 3 → ℝ) :
    rsfGrad F p ⬝ᵥ w = fderiv ℝ F p w := by
  have h := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ F p : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) w
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
  rw [h, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The inclusion `T_pS ⊆ ∇F(p)^⊥` for the level set `S = W ∩ F⁻¹(c)`, where `F` is differentiable
at `p`. -/
theorem rsf_level_tangent {W : Set (Fin 3 → ℝ)} {F : (Fin 3 → ℝ) → ℝ} {c : ℝ}
    {p : Fin 3 → ℝ} (hF : DifferentiableAt ℝ F p) :
    rsfTangentPlane (W ∩ F ⁻¹' {c}) p ⊆ {w | rsfGrad F p ⬝ᵥ w = 0} := by
  rintro w ⟨α, ε, hε, hS, h0, hα⟩
  rw [mem_ofPred_eq, rsf_grad_dot]
  have h1 : HasDerivAt (fun t => F (α t)) (fderiv ℝ F p w) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hα h0.symm
  have h2 : HasDerivAt (fun t => F (α t)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_neg_iff_pos.2 hε) hε] with t ht
    exact (hS t ht).2
  exact h1.unique h2

/-- The tangent plane of a level set: let `S = F⁻¹(c)` as in `thm:rsf-level-set`. Then
`T_pS = ∇F(p)^⊥` for each `p ∈ S`.

In Lean: `S = W ∩ F⁻¹(c)`, `F` is differentiable at `p` with `∇F(p) ≠ 0`, and `x` is a chart of
`S` with `x(q) = p`.

Partial: The chart at `p` is a hypothesis here, since `thm:rsf-level-set` is not stated. -/
@[book "cor:rsf-level-tangent"]
theorem rsf_level_tangent_eq {S W : Set (Fin 3 → ℝ)} {U : Set (ℝ × ℝ)}
    {x : ℝ × ℝ → Fin 3 → ℝ} {F : (Fin 3 → ℝ) → ℝ} {c : ℝ} {p : Fin 3 → ℝ} {q : ℝ × ℝ}
    (hx : RsfChart S U x) (hq : q ∈ U) (hp : x q = p) (hS : S = W ∩ F ⁻¹' {c})
    (hF : DifferentiableAt ℝ F p) (hg : rsfGrad F p ≠ 0) :
    rsfTangentPlane S p = {w | rsfGrad F p ⬝ᵥ w = 0} := by
  subst hS hp
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ w, L w = fderiv ℝ F (x q) w :=
    ⟨fderiv ℝ F (x q), fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ), ∀ a, D a = fderiv ℝ x q a :=
    ⟨fderiv ℝ x q, fun _ => rfl⟩
  have hDinj : Function.Injective D := fun a b h =>
    hx.2.2.2.2.2 q hq (by rw [← hD, ← hD]; exact h)
  have hmem : ∀ w, w ∈ LinearMap.ker L ↔ rsfGrad F (x q) ⬝ᵥ w = 0 := fun w => by
    rw [LinearMap.mem_ker, hL, rsf_grad_dot]
  have hle : LinearMap.range D ≤ LinearMap.ker L := by
    intro w hw
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hw
    rw [hmem, hD]
    exact rsf_level_tangent hF (rsf_tangent_plane hx hq (mem_range_self a))
  have hD2 : Module.finrank ℝ (LinearMap.range D) = 2 := by
    rw [LinearMap.finrank_range_of_inj hDinj]
    simp [Module.finrank_prod]
  have hL1 : Module.finrank ℝ (LinearMap.range L) = 1 := by
    have h1 : Module.finrank ℝ (LinearMap.range L) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    have h0 : Module.finrank ℝ (LinearMap.range L) ≠ 0 := by
      intro h
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
      refine hg (funext fun i => ?_)
      change fderiv ℝ F (x q) _ = 0
      rw [← hL, h, LinearMap.zero_apply]
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrk
  have heq : LinearMap.range D = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine Subset.antisymm (rsf_level_tangent hF) fun w hw => ?_
  have hw' : w ∈ LinearMap.range D := heq ▸ (hmem w).2 hw
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hw'
  rw [hD]
  exact rsf_tangent_plane hx hq (mem_range_self a)

/-- Differential: let `φ : A → S₂` be a smooth map on an open set `A` of a regular surface `S₁`,
and let `p ∈ A`. The differential of the map at `p` is the map `dφ_p : T_pS₁ → T_φ(p)S₂` with
`dφ_p(α'(0)) = (φ ∘ α)'(0)` for each curve `α` on `S₁` with `α(0) = p`.

In Lean: the relation `dφ_p(w) = w'`, that is, `w = α'(0)` and `w' = (φ ∘ α)'(0)` for a curve
`α` on `S₁` with `α(0) = p`. -/
@[book "def:rsf-differential"]
def RsfDifferential (S₁ : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (p w w' : Fin 3 → ℝ) :
    Prop :=
  ∃ α : ℝ → Fin 3 → ℝ, ∃ ε > 0, (∀ t ∈ Ioo (-ε) ε, α t ∈ S₁) ∧ α 0 = p ∧ HasDerivAt α w 0 ∧
    HasDerivAt (fun t => φ (α t)) w' 0

/-! ### Orientation -/

/-- Unit normal field: let `S` be a regular surface and `A` an open set of `S`. A unit normal
field on `A` is a continuous map `N : A → ℝ^3` such that `N(p)` is a unit vector orthogonal to
`T_pS` for each `p ∈ A`. -/
@[book "def:rsf-unit-normal-field"]
def RsfUnitNormalField (S A : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ContinuousOn N A ∧ ∀ p ∈ A, N p ⬝ᵥ N p = 1 ∧ ∀ w ∈ rsfTangentPlane S p, N p ⬝ᵥ w = 0

/-- Orientable surface: a regular surface `S` is orientable when there is a unit normal field on
all of `S`. A choice of such a field is an orientation of `S`, and a surface with an orientation
is an oriented surface. -/
@[book "def:rsf-orientable"]
def RsfOrientable (S : Set (Fin 3 → ℝ)) : Prop :=
  ∃ N, RsfUnitNormalField S S N

/-- The unit normal `∇F/‖∇F‖` of a level set. -/
noncomputable def rsfLevelNormal (F : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (scvLen (rsfGrad F p))⁻¹ • rsfGrad F p

/-- Level sets are orientable: let `S = F⁻¹(c)` with `c` a regular value of a smooth function `F`
on an open set of `ℝ^3`. Then `N = ∇F/‖∇F‖` is a unit normal field on `S`, so `S` is
orientable.

In Lean: `F` is of class `C^1` on the open set `W`, and `c` is a regular value: `∇F(p) ≠ 0` on
`S = W ∩ F⁻¹(c)`. -/
@[book "prop:rsf-level-orientable"]
theorem rsf_level_orientable {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) {F : (Fin 3 → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 1 F W) {c : ℝ} (hreg : ∀ p ∈ W ∩ F ⁻¹' {c}, rsfGrad F p ≠ 0) :
    RsfUnitNormalField (W ∩ F ⁻¹' {c}) (W ∩ F ⁻¹' {c}) (rsfLevelNormal F) ∧
      RsfOrientable (W ∩ F ⁻¹' {c}) := by
  have hg : ∀ i, ContinuousOn (fun p => rsfGrad F p i) (W ∩ F ⁻¹' {c}) := fun i =>
    ((hF.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).mono
      inter_subset_left
  have hG : ContinuousOn (rsfGrad F) (W ∩ F ⁻¹' {c}) := continuousOn_pi.2 hg
  have hL : ContinuousOn (fun p => scvLen (rsfGrad F p)) (W ∩ F ⁻¹' {c}) := by
    simp only [scvLen, dotProduct, Fin.sum_univ_three]
    exact ((((hg 0).mul (hg 0)).add ((hg 1).mul (hg 1))).add ((hg 2).mul (hg 2))).sqrt
  have hN : RsfUnitNormalField (W ∩ F ⁻¹' {c}) (W ∩ F ⁻¹' {c}) (rsfLevelNormal F) := by
    refine ⟨(hL.inv₀ fun p hp => ((scvLen_pos_iff _).2 (hreg p hp)).ne').smul hG,
      fun p hp => ⟨scv_unit_dot _ (hreg p hp), fun w hw => ?_⟩⟩
    have hd : DifferentiableAt ℝ F p :=
      (hF.contDiffAt (hW.mem_nhds hp.1)).differentiableAt (by simp)
    rw [rsfLevelNormal, smul_dotProduct, show rsfGrad F p ⬝ᵥ w = 0 from rsf_level_tangent hd hw,
      smul_zero]
  exact ⟨hN, _, hN⟩

/-! ### Ruled surfaces and tubes -/

/-- The chart `x(t, v) = α(t) + v w(t)` of a ruled surface. -/
def rsfRuledChart (α w : ℝ → Fin 3 → ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ := α q.1 + q.2 • w q.1

/-- Ruled surface: let `α` and `w` be smooth maps of an open interval `J` into `ℝ^3` with
`w(t) ≠ 0`. A ruled surface is a regular surface given near each point by a chart of the form
`x(t, v) = α(t) + v w(t)`. The lines `v ↦ α(t) + v w(t)` are the rulings, and `α` is a directrix.

In Lean: `J` is an open set of `ℝ`. -/
@[book "def:rsf-ruled-surface"]
def RsfRuled (S : Set (Fin 3 → ℝ)) : Prop :=
  RsfRegularSurface S ∧ ∀ p ∈ S, ∃ (J : Set ℝ) (α w : ℝ → Fin 3 → ℝ) (U : Set (ℝ × ℝ)),
    IsOpen J ∧ ContDiffOn ℝ ∞ α J ∧ ContDiffOn ℝ ∞ w J ∧ (∀ t ∈ J, w t ≠ 0) ∧
    U ⊆ J ×ˢ univ ∧ RsfChart S U (rsfRuledChart α w) ∧ p ∈ rsfRuledChart α w '' U

/-- Doubly ruled surface: a regular surface is a doubly ruled surface when through each of its
points there are two different lines whose open segments near the point lie in the surface.

In Lean: two lines through `p` are different when their directions are linearly independent. -/
@[book "def:rsf-doubly-ruled"]
def RsfDoublyRuled (S : Set (Fin 3 → ℝ)) : Prop :=
  RsfRegularSurface S ∧ ∀ p ∈ S, ∃ d₁ d₂ : Fin 3 → ℝ, LinearIndependent ℝ ![d₁, d₂] ∧
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, p + t • d₁ ∈ S ∧ p + t • d₂ ∈ S

/-- The hyperboloid `x^2 + y^2 - z^2 = 1`. -/
def rsfHyperboloid : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 = 1}

/-- The point `α(t) + v (α'(t) + σ e₃)` with `α(t) = (cos t, sin t, 0)`. -/
noncomputable def rsfHyperboloidLine (σ t v : ℝ) : Fin 3 → ℝ :=
  ![cos t - v * sin t, sin t + v * cos t, σ * v]

/-- Each point `(a, b)` of the unit circle is `(cos t, sin t)` for some `t`. -/
theorem rsf_exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ t, cos t = a ∧ sin t = b := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have hs : √(1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · exact ⟨arccos a, cos_arccos ha2 ha1, by rw [sin_arccos, hs, abs_of_nonneg hb]⟩
  · exact ⟨-arccos a, by rw [cos_neg, cos_arccos ha2 ha1],
      by rw [sin_neg, sin_arccos, hs, abs_of_neg hb, neg_neg]⟩

/-- The hyperboloid is doubly ruled: through each point `p` of the hyperboloid
`S : x^2 + y^2 - z^2 = 1` there are exactly two lines that lie in `S`. With
`α(t) = (cos t, sin t, 0)` they are the lines `α(t) + v (α'(t) ± e₃)`.

In Lean: the two lines `α(t) + v (α'(t) ± e₃)` lie in `S`, and each point `p` of `S` lies on a
line `α(t) + v (α'(t) + e₃)` and on a line `α(t) + v (α'(t) - e₃)`, with `v = ±p_3`.

Partial: That no third line through `p` lies in `S` is left out, and so is the claim that the
two lines through `p` are different. -/
@[book "prop:rsf-hyperboloid-ruled"]
theorem rsf_hyperboloid_ruled {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t v : ℝ) :
    rsfHyperboloidLine σ t v ∈ rsfHyperboloid ∧
      ∀ p ∈ rsfHyperboloid, ∃ t v, rsfHyperboloidLine σ t v = p := by
  have h : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨?_, fun p hp => ?_⟩
  · simp only [rsfHyperboloid, rsfHyperboloidLine, mem_ofPred_eq]
    simp
    linear_combination (1 + v ^ 2) * sin_sq_add_cos_sq t - v ^ 2 * h
  have hp0 : p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 = 1 := hp
  have hD : 0 < 1 + (σ * p 2) ^ 2 := by positivity
  have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 + (σ * p 2) ^ 2 := by linear_combination hp0 - p 2 ^ 2 * h
  obtain ⟨s, hc, hs⟩ := rsf_exists_angle (a := (p 0 + σ * p 2 * p 1) / (1 + (σ * p 2) ^ 2))
    (b := (p 1 - σ * p 2 * p 0) / (1 + (σ * p 2) ^ 2)) (by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      linear_combination (1 + (σ * p 2) ^ 2) * hp')
  have hc' : cos s * (1 + (σ * p 2) ^ 2) = p 0 + σ * p 2 * p 1 := (eq_div_iff hD.ne').1 hc
  have hs' : sin s * (1 + (σ * p 2) ^ 2) = p 1 - σ * p 2 * p 0 := (eq_div_iff hD.ne').1 hs
  have e0 : cos s - σ * p 2 * sin s = p 0 :=
    mul_right_cancel₀ hD.ne' (by linear_combination hc' - σ * p 2 * hs')
  have e1 : sin s + σ * p 2 * cos s = p 1 :=
    mul_right_cancel₀ hD.ne' (by linear_combination hs' + σ * p 2 * hc')
  have e2 : σ * (σ * p 2) = p 2 := by linear_combination p 2 * h
  refine ⟨s, σ * p 2, ?_⟩
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- Tube: the tube of radius `r` about `β` is the image of
`x(s, θ) = β(s) + r (cos θ N(s) + sin θ B(s))`.

In Lean: the map `x`, with the normal `scvNormal` and the binormal `scvBinormal` of Chapter 1. -/
@[book "def:rsf-tube"]
noncomputable def rsfTube (β : ℝ → Fin 3 → ℝ) (r : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  β q.1 + r • (cos q.2 • scvNormal β q.1 + sin q.2 • scvBinormal β q.1)

/-! ### Algorithms -/

/-- Normal, area element and regularity of a chart: the input is a chart `x`, a point `(u, v)`, a
step `h` and a tolerance `ε`. Compute `x_u ≈ (x(u + h, v) - x(u - h, v))/2h` and `x_v` in the
same way. Compute `c = x_u × x_v` and the area element `a = ‖c‖`. If `a ≤ ε`, report that the
chart is not regular at `(u, v)` to this tolerance. Otherwise return `c/a` and `a`. To test a
rectangle, run steps 1 and 2 on a grid of points and return the least `a` and the point where it
occurs.

In Lean: steps 1 to 3, with `none` for the report. Step 4 is `rsfSurfaceGridMin`. -/
@[book "alg:rsf-surface"]
noncomputable def rsfSurfaceAlg (x : ℝ × ℝ → Fin 3 → ℝ) (u v h ε : ℝ) :
    Option ((Fin 3 → ℝ) × ℝ) :=
  let xu := (2 * h)⁻¹ • (x (u + h, v) - x (u - h, v))
  let xv := (2 * h)⁻¹ • (x (u, v + h) - x (u, v - h))
  let c := xu ⨯₃ xv
  if scvLen c ≤ ε then none else some ((scvLen c)⁻¹ • c, scvLen c)

/-- The area element `a = ‖x_u × x_v‖` of steps 1 and 2 of `alg:rsf-surface`, with the
difference quotients of step `h`. -/
noncomputable def rsfAreaElem (x : ℝ × ℝ → Fin 3 → ℝ) (u v h : ℝ) : ℝ :=
  scvLen (((2 * h)⁻¹ • (x (u + h, v) - x (u - h, v))) ⨯₃
    ((2 * h)⁻¹ • (x (u, v + h) - x (u, v - h))))

/-- Step 4 of the normal, area element and regularity of a chart: to test a rectangle, run steps
1 and 2 on a grid of points and return the least `a` and the point where it occurs.

In Lean: the rectangle is `[u₀, u₁] × [v₀, v₁]` with the grid of `(n_u + 1)(n_v + 1)` equally
spaced points. The result is the least area element `rsfAreaElem` on the grid, with the first
point of the grid where it occurs. -/
@[book "alg:rsf-surface"]
noncomputable def rsfSurfaceGridMin (x : ℝ × ℝ → Fin 3 → ℝ) (u₀ u₁ v₀ v₁ h : ℝ) (nu nv : ℕ) :
    ℝ × (ℝ × ℝ) :=
  let pts : List (ℝ × ℝ) := (List.range (nu + 1)).flatMap fun i =>
    (List.range (nv + 1)).map fun j =>
      (u₀ + (i : ℝ) * (u₁ - u₀) / nu, v₀ + (j : ℝ) * (v₁ - v₀) / nv)
  pts.foldl (fun best q =>
      if rsfAreaElem x q.1 q.2 h < best.1 then (rsfAreaElem x q.1 q.2 h, q) else best)
    (rsfAreaElem x u₀ v₀ h, (u₀, v₀))

/-- Triangle mesh and its area: the input is a chart `x`, a rectangle `[u₀, u₁] × [v₀, v₁]` and
numbers `n_u`, `n_v`. Let `p_ij = x(u_i, v_j)` on the grid of `(n_u + 1)(n_v + 1)` equally spaced
points. Cut each cell into the triangles `p_ij p_{i+1,j} p_{i+1,j+1}` and
`p_ij p_{i+1,j+1} p_{i,j+1}`. Return the sum of the triangle areas `½ ‖(b - a) × (c - a)‖`. -/
@[book "alg:rsf-mesh"]
noncomputable def rsfMeshArea (x : ℝ × ℝ → Fin 3 → ℝ) (u₀ u₁ v₀ v₁ : ℝ) (nu nv : ℕ) : ℝ :=
  let p : ℕ → ℕ → Fin 3 → ℝ := fun i j =>
    x (u₀ + i * ((u₁ - u₀) / nu), v₀ + j * ((v₁ - v₀) / nv))
  let tri : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b c =>
    scvLen ((b - a) ⨯₃ (c - a)) / 2
  ∑ i ∈ Finset.range nu, ∑ j ∈ Finset.range nv,
    (tri (p i j) (p (i + 1) j) (p (i + 1) (j + 1)) + tri (p i j) (p (i + 1) (j + 1)) (p i (j + 1)))

end Math3.G3
