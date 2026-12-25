/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Math3.Core
import Math3.C8.Ch02LagrangianMechanics
import Math3.C8.Flow
import Math3.C8.Rotations
import Math3.C8.Stability

/-!
# C8 Chapter 7: Hamiltonian mechanics

The statements of Chapter 7 of C8 Classical Mechanics. The chapter treats the Legendre transform and
the Legendre map of a Lagrangian, Hamilton's equations, the symplectic form of the phase space, the
theorem of Liouville and the return of Poincaré, the motion of a charge in a field, and a phase
space that is not a cotangent bundle, the sphere of a spin.

In Lean a phase space is an open set `P` of a normed space `Z` with a smooth family `σ` of bilinear
forms (`SymplecticForm`), that is, the image of a chart. The cotangent bundle over a chart of `Q` is
a set of pairs `(q, p)` of a vector of `E` and a covector (`Cot E`). A flow is a solution of the
equations for each start in an open set (`IsFlowOn`).

The book makes some of these statements for every phase space. Where Lean has only the case of an
open set of a vector space, the docstring says so, and the declaration has no `book` attribute.
-/

namespace Math3.C8

section

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff Gradient

/-! ### The Legendre transform of a convex function -/

section Legendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre transform of a function `f` on `ℝⁿ` is `g(p) = sup_v (p · v - f(v))`.

In Lean: `E` is a real inner product space in place of `ℝⁿ`. -/
@[book "def:hmec-legendre-transform"]
noncomputable def legendre (f : E → ℝ) (p : E) : ℝ := ⨆ v, (⟪p, v⟫ - f v)

/-- The properties of the function `f` in the section on the Legendre transform: it is of class
`C¹`, strictly convex, and it grows faster than every linear function. -/
structure IsLegendre (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  convex : StrictConvexOn ℝ univ f
  growth : Tendsto (fun v => f v / ‖v‖) (Bornology.cobounded E) atTop

variable [FiniteDimensional ℝ E] {f : E → ℝ}

/-- A vector as a covector, by the inner product. -/
noncomputable def dualE : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv

theorem dualE_apply (x y : E) : dualE x y = ⟪x, y⟫ := rfl

theorem gradient_eq (f : E → ℝ) (v : E) : ∇ f v = dualE.symm (fderiv ℝ f v) := rfl

theorem fderiv_eq_dualE (f : E → ℝ) (v : E) : fderiv ℝ f v = dualE (∇ f v) := by
  rw [gradient_eq, ContinuousLinearEquiv.apply_symm_apply]

theorem fderiv_apply_gradient (f : E → ℝ) (v w : E) : fderiv ℝ f v w = ⟪∇ f v, w⟫ := by
  rw [fderiv_eq_dualE, dualE_apply]

theorem gradient_eq_of_fderiv {f : E → ℝ} {v p : E} (h : fderiv ℝ f v = dualE p) : ∇ f v = p := by
  rw [gradient_eq, h, ContinuousLinearEquiv.symm_apply_apply]

namespace IsLegendre

omit [FiniteDimensional ℝ E] in
theorem differentiable (h : IsLegendre f) : Differentiable ℝ f :=
  h.smooth.differentiable one_ne_zero

/-- A convex function lies above its tangent. -/
theorem tangent_le (h : IsLegendre f) (v w : E) : f v + ⟪∇ f v, w - v⟫ ≤ f w := by
  have h1 : HasDerivAt (fun s : ℝ => f (v + s • (w - v))) (⟪∇ f v, w - v⟫) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => v + s • (w - v)) (w - v) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (w - v)).const_add v
      rwa [one_smul] at h3
    have h4 : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • (w - v)) := by
      rw [zero_smul, add_zero]
      exact (h.differentiable v).hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h2
    rwa [fderiv_apply_gradient] at h5
  have h6 := h1.tendsto_slope_zero_right
  have h7 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s⁻¹ • (f (v + (0 + s) • (w - v)) - f (v + (0 : ℝ) • (w - v))) ≤ f w - f v := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have h8 := h.convex.convexOn.2 (mem_univ v) (mem_univ w) (sub_nonneg.mpr hs.2.le) hs.1.le
      (sub_add_cancel 1 s)
    have h9 : (1 - s) • v + s • w = v + s • (w - v) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [h9, smul_eq_mul, smul_eq_mul] at h8
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_le_iff₀ hs.1]
    linarith
  linarith [le_of_tendsto h6 h7]

/-- The number `p · v - f(v)` is the maximum exactly when the gradient of `f` at `v` is `p`. -/
theorem isMax_iff (h : IsLegendre f) (p v : E) :
    (∀ w, ⟪p, w⟫ - f w ≤ ⟪p, v⟫ - f v) ↔ ∇ f v = p := by
  constructor
  · intro hmax
    have h1 : IsLocalMax (fun w => dualE p w - f w) v := Eventually.of_forall hmax
    have h2 : HasFDerivAt (fun w => dualE p w - f w) (dualE p - fderiv ℝ f v) v :=
      (dualE p).hasFDerivAt.sub (h.differentiable v).hasFDerivAt
    exact gradient_eq_of_fderiv (sub_eq_zero.mp (h1.hasFDerivAt_eq_zero h2)).symm
  · intro hv w
    have h1 := h.tangent_le v w
    rw [hv, inner_sub_right] at h1
    linarith

theorem gradient_injective (h : IsLegendre f) : Function.Injective (∇ f) := by
  intro v w hvw
  by_contra hne
  have h1 := h.convex.2 (mem_univ v) (mem_univ w) hne (half_pos one_pos) (half_pos one_pos)
    (add_halves (1 : ℝ))
  have h2 := (h.isMax_iff (∇ f v) v).mpr rfl ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w)
  have h3 := (h.isMax_iff (∇ f v) w).mpr hvw.symm ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w)
  rw [inner_add_right, inner_smul_right, inner_smul_right] at h2 h3
  rw [smul_eq_mul, smul_eq_mul] at h1
  linarith

theorem exists_max (h : IsLegendre f) (p : E) : ∃ v, ∀ w, ⟪p, w⟫ - f w ≤ ⟪p, v⟫ - f v := by
  have hc : Continuous fun v => f v - ⟪p, v⟫ :=
    h.smooth.continuous.sub (continuous_const.inner continuous_id)
  have ht : Tendsto (fun v => f v - ⟪p, v⟫) (cocompact E) atTop := by
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_atTop_mono' _ ?_ (tendsto_norm_cobounded_atTop (E := E))
    filter_upwards [h.growth.eventually_ge_atTop (‖p‖ + 1),
      (tendsto_norm_cobounded_atTop (E := E)).eventually_gt_atTop 0] with v h1 h2
    rw [le_div_iff₀ h2] at h1
    linarith [real_inner_le_norm p v]
  obtain ⟨v, hv⟩ := hc.exists_forall_le ht
  exact ⟨v, fun w => by linarith [hv w]⟩

theorem gradient_bijective (h : IsLegendre f) : Function.Bijective (∇ f) :=
  ⟨h.gradient_injective, fun p => (h.exists_max p).imp fun v hv => (h.isMax_iff p v).mp hv⟩

/-- The value of the transform at `p = ∇f(v)`. -/
theorem legendre_eq (h : IsLegendre f) {p v : E} (hv : ∇ f v = p) :
    legendre f p = ⟪p, v⟫ - f v := by
  have h1 := (h.isMax_iff p v).mpr hv
  refine le_antisymm (ciSup_le h1) ?_
  exact le_ciSup (f := fun v => ⟪p, v⟫ - f v) ⟨_, forall_mem_range.mpr h1⟩ v

theorem le_legendre (h : IsLegendre f) (p v : E) : ⟪p, v⟫ - f v ≤ legendre f p := by
  obtain ⟨w, hw⟩ := h.exists_max p
  exact le_ciSup (f := fun v => ⟪p, v⟫ - f v) ⟨_, forall_mem_range.mpr hw⟩ v

theorem legendre_eq_iff (h : IsLegendre f) (p v : E) :
    ⟪p, v⟫ - f v = legendre f p ↔ ∇ f v = p := by
  refine ⟨fun h1 => (h.isMax_iff p v).mp fun w => ?_, fun h1 => (h.legendre_eq h1).symm⟩
  rw [h1]
  exact h.le_legendre p w

theorem continuous_gradient (h : IsLegendre f) : Continuous (∇ f) :=
  dualE.symm.continuous.comp (h.smooth.continuous_fderiv one_ne_zero)

/-- The gradient leaves every bounded set. -/
theorem tendsto_gradient (h : IsLegendre f) :
    Tendsto (∇ f) (Bornology.cobounded E) (Bornology.cobounded E) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-|f 0|) h.growth)
  filter_upwards [(tendsto_norm_cobounded_atTop (E := E)).eventually_ge_atTop 1] with v hv
  have h0 : 0 < ‖v‖ := by linarith
  have h1 := h.tangent_le v 0
  rw [zero_sub, inner_neg_right] at h1
  have h2 : f v ≤ (‖∇ f v‖ + |f 0|) * ‖v‖ := by
    have h3 : |f 0| ≤ |f 0| * ‖v‖ := le_mul_of_one_le_right (abs_nonneg _) hv
    rw [add_mul]
    linarith [real_inner_le_norm (∇ f v) v, le_abs_self (f 0)]
  have h4 : f v / ‖v‖ ≤ ‖∇ f v‖ + |f 0| := (div_le_iff₀ h0).mpr h2
  linarith

/-- The gradient of `f` as a homeomorphism. -/
noncomputable def homeo (h : IsLegendre f) : E ≃ₜ E :=
  (Equiv.ofBijective _ h.gradient_bijective).toHomeomorphOfContinuousClosed
    h.continuous_gradient (by
      have h1 : IsProperMap (∇ f) := by
        rw [isProperMap_iff_tendsto_cocompact]
        refine ⟨h.continuous_gradient, ?_⟩
        rw [← Metric.cobounded_eq_cocompact]
        exact h.tendsto_gradient
      exact h1.isClosedMap)

theorem homeo_apply (h : IsLegendre f) (v : E) : h.homeo v = ∇ f v := rfl

theorem gradient_homeo_symm (h : IsLegendre f) (p : E) : ∇ f (h.homeo.symm p) = p :=
  h.homeo.apply_symm_apply p

theorem hasFDerivAt_legendre (h : IsLegendre f) (p : E) :
    HasFDerivAt (legendre f) (dualE (h.homeo.symm p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ q in 𝓝 p, ‖h.homeo.symm q - h.homeo.symm p‖ < c := by
    have h2 := (h.homeo.symm.continuous.tendsto p).eventually (Metric.ball_mem_nhds _ hc)
    filter_upwards [h2] with q hq
    rw [← dist_eq_norm]
    exact hq
  filter_upwards [h1] with q hq
  have e1 := h.legendre_eq (h.gradient_homeo_symm p)
  have e2 := h.legendre_eq (h.gradient_homeo_symm q)
  have b1 := h.le_legendre q (h.homeo.symm p)
  have b2 := h.le_legendre p (h.homeo.symm q)
  have b3 : ⟪q - p, h.homeo.symm q - h.homeo.symm p⟫ ≤ c * ‖q - p‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)
  rw [dualE_apply, real_inner_comm, Real.norm_eq_abs, abs_le]
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at b3
  rw [inner_sub_left]
  constructor
  · have h3 : 0 ≤ c * ‖q - p‖ := by positivity
    linarith
  · linarith

theorem gradient_legendre (h : IsLegendre f) (p : E) : ∇ (legendre f) p = h.homeo.symm p :=
  gradient_eq_of_fderiv (h.hasFDerivAt_legendre p).fderiv

theorem fderiv_legendre (h : IsLegendre f) :
    fderiv ℝ (legendre f) = fun p => dualE (h.homeo.symm p) :=
  funext fun p => (h.hasFDerivAt_legendre p).fderiv

/-- The transform has the properties of `f`. -/
theorem transform (h : IsLegendre f) : IsLegendre (legendre f) where
  smooth := by
    rw [contDiff_one_iff_fderiv, h.fderiv_legendre]
    exact ⟨fun p => (h.hasFDerivAt_legendre p).differentiableAt,
      dualE.continuous.comp h.homeo.symm.continuous⟩
  convex := by
    refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab => ?_⟩
    have e1 := h.legendre_eq (h.gradient_homeo_symm (a • p + b • q))
    have b1 := h.le_legendre p (h.homeo.symm (a • p + b • q))
    have b2 := h.le_legendre q (h.homeo.symm (a • p + b • q))
    rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    have hne : ⟪p, h.homeo.symm (a • p + b • q)⟫ - f (h.homeo.symm (a • p + b • q)) ≠
        legendre f p ∨
        ⟪q, h.homeo.symm (a • p + b • q)⟫ - f (h.homeo.symm (a • p + b • q)) ≠
        legendre f q := by
      by_contra hno
      push Not at hno
      exact hpq (((h.legendre_eq_iff _ _).mp hno.1).symm.trans ((h.legendre_eq_iff _ _).mp hno.2))
    have e2 : f (h.homeo.symm (a • p + b • q)) =
        a * f (h.homeo.symm (a • p + b • q)) + b * f (h.homeo.symm (a • p + b • q)) := by
      rw [← add_mul, hab, one_mul]
    rcases hne with hne | hne
    · have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_ne b1 hne) ha
      have h4 := mul_le_mul_of_nonneg_left b2 hb.le
      rw [mul_sub] at h3 h4
      linarith
    · have h3 := mul_le_mul_of_nonneg_left b1 ha.le
      have h4 := mul_lt_mul_of_pos_left (lt_of_le_of_ne b2 hne) hb
      rw [mul_sub] at h3 h4
      linarith
  growth := by
    refine tendsto_atTop.mpr fun R => ?_
    obtain ⟨r, hr0, hrR⟩ : ∃ r : ℝ, 0 ≤ r ∧ R + 1 ≤ r :=
      ⟨max (R + 1) 0, le_max_right _ _, le_max_left _ _⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    filter_upwards [(tendsto_norm_cobounded_atTop (E := E)).eventually_ge_atTop (max C 1)]
      with p hp
    have hp1 : 1 ≤ ‖p‖ := (le_max_right _ _).trans hp
    have hp0 : 0 < ‖p‖ := by linarith
    have h1 := h.le_legendre p ((r / ‖p‖) • p)
    have h2 : ‖(r / ‖p‖) • p‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hp0.le), div_mul_cancel₀ _ hp0.ne']
    have h3 := hC ((r / ‖p‖) • p) (by rw [mem_closedBall_zero_iff, h2])
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h4 : r / ‖p‖ * ‖p‖ ^ 2 = r * ‖p‖ := by field_simp
    rw [h4] at h1
    rw [le_div_iff₀ hp0]
    have h5 : (R + 1) * ‖p‖ ≤ r * ‖p‖ := mul_le_mul_of_nonneg_right hrR hp0.le
    have h6 := (le_abs_self (f ((r / ‖p‖) • p))).trans h3
    have h7 := (le_max_left C 1).trans hp
    linarith

end IsLegendre

/-- Let `f` be of class `C¹`, strictly convex, and grow faster than every linear function. Then for
each `p` the supremum is attained at exactly one point `v`, and this is the only solution of
`∇f(v) = p`. So `∇f` is a bijection, and `g(p) = p · v - f(v)` for `p = ∇f(v)`. -/
@[book "prop:hmec-legendre-involution"]
theorem legendre_involution_one (h : IsLegendre f) :
    (∀ p, ∃! v, ∀ w, ⟪p, w⟫ - f w ≤ ⟪p, v⟫ - f v) ∧
    (∀ p v, (∀ w, ⟪p, w⟫ - f w ≤ ⟪p, v⟫ - f v) ↔ ∇ f v = p) ∧
    Function.Bijective (∇ f) ∧ ∀ v, legendre f (∇ f v) = ⟪∇ f v, v⟫ - f v := by
  refine ⟨fun p => ?_, h.isMax_iff, h.gradient_bijective, fun v => h.legendre_eq rfl⟩
  obtain ⟨v, hv⟩ := h.exists_max p
  exact ⟨v, hv, fun w hw => h.gradient_injective
    (((h.isMax_iff p w).mp hw).trans ((h.isMax_iff p v).mp hv).symm)⟩

/-- The transform `g` is of class `C¹`, and `∇g` is the inverse map of `∇f`. Both maps are
continuous. -/
@[book "prop:hmec-legendre-involution"]
theorem legendre_involution_two (h : IsLegendre f) :
    ContDiff ℝ 1 (legendre f) ∧ (∀ v, ∇ (legendre f) (∇ f v) = v) ∧
    (∀ p, ∇ f (∇ (legendre f) p) = p) ∧ Continuous (∇ f) ∧ Continuous (∇ (legendre f)) := by
  refine ⟨h.transform.smooth, fun v => ?_, fun p => ?_, h.continuous_gradient,
    h.transform.continuous_gradient⟩
  · rw [h.gradient_legendre, ← h.homeo_apply, h.homeo.symm_apply_apply]
  · rw [h.gradient_legendre, h.gradient_homeo_symm]

/-- The transform `g` is strictly convex and grows faster than every linear function, and its
Legendre transform is `f`. -/
@[book "prop:hmec-legendre-involution"]
theorem legendre_involution_three (h : IsLegendre f) :
    StrictConvexOn ℝ univ (legendre f) ∧
    Tendsto (fun p => legendre f p / ‖p‖) (Bornology.cobounded E) atTop ∧
    legendre (legendre f) = f := by
  refine ⟨h.transform.convex, h.transform.growth, funext fun v => ?_⟩
  rw [h.transform.legendre_eq ((legendre_involution_two h).2.1 v), h.legendre_eq rfl,
    real_inner_comm]
  ring

/-- If `f` is smooth and its Hessian is positive definite at every point, then the transform `g` is
smooth, and the Hessians of `f` at `v` and of `g` at `p = ∇f(v)` are inverse to each other.

In Lean: the Hessian at `v` is the derivative of the gradient at `v`. -/
@[book "prop:hmec-legendre-involution"]
theorem legendre_involution_four (h : IsLegendre f) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ v w, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) v w, w⟫) :
    ContDiff ℝ ∞ (legendre f) ∧ ∀ v,
      (fderiv ℝ (∇ (legendre f)) (∇ f v)).comp (fderiv ℝ (∇ f) v) =
        ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (∇ f) v).comp (fderiv ℝ (∇ (legendre f)) (∇ f v)) =
        ContinuousLinearMap.id ℝ E := by
  have hG : ContDiff ℝ ∞ (∇ f) :=
    dualE.symm.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have hGd : Differentiable ℝ (∇ f) := hG.differentiable (by simp)
  have hinj : ∀ v, Function.Injective (fderiv ℝ (∇ f) v) := fun v => by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    by_contra hne
    have h1 := hpos v w hne
    rw [hw, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have hequiv : ∀ v, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ (∇ f) v := fun v => by
    refine ⟨(LinearEquiv.ofInjectiveEndo _ (hinj v)).toContinuousLinearEquiv, ?_⟩
    ext w
    rfl
  choose e he using hequiv
  have hS : ContDiff ℝ ∞ h.homeo.symm := by
    refine h.homeo.contDiff_symm (f₀' := e) (fun v => ?_) hG
    rw [he]
    exact (hGd v).hasFDerivAt
  have hg : ∇ (legendre f) = h.homeo.symm := funext h.gradient_legendre
  refine ⟨?_, fun v => ?_⟩
  · rw [contDiff_infty_iff_fderiv, h.fderiv_legendre]
    exact ⟨fun p => (h.hasFDerivAt_legendre p).differentiableAt, dualE.contDiff.comp hS⟩
  · rw [hg]
    have h1 : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) v) v := (hGd v).hasFDerivAt
    have h2 : HasFDerivAt h.homeo.symm (fderiv ℝ h.homeo.symm (∇ f v)) (∇ f v) :=
      ((hS.differentiable (by simp)) _).hasFDerivAt
    have e0 : h.homeo.symm (∇ f v) = v := h.homeo.symm_apply_apply v
    constructor
    · have h3 := HasFDerivAt.comp (g := h.homeo.symm) (f := ∇ f) v h2 h1
      have h4 : (h.homeo.symm ∘ ∇ f : E → E) = id :=
        funext fun w => h.homeo.symm_apply_apply w
      rw [h4] at h3
      exact h3.unique (hasFDerivAt_id v)
    · have h1' : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) v) (h.homeo.symm (∇ f v)) := by
        rw [e0]
        exact h1
      have h3 := HasFDerivAt.comp (g := ∇ f) (f := h.homeo.symm) (∇ f v) h1' h2
      have h4 : (∇ f ∘ h.homeo.symm : E → E) = id :=
        funext fun w => h.homeo.apply_symm_apply w
      rw [h4] at h3
      exact h3.unique (hasFDerivAt_id _)

/-- **Young's inequality.** For all `v` and `p`, `p · v ≤ f(v) + g(p)`, with equality exactly when
`p = ∇f(v)`. -/
@[book "cor:hmec-young"]
theorem young (h : IsLegendre f) (p v : E) :
    ⟪p, v⟫ ≤ f v + legendre f p ∧ (⟪p, v⟫ = f v + legendre f p ↔ p = ∇ f v) := by
  refine ⟨by linarith [h.le_legendre p v], ?_⟩
  rw [eq_comm (a := p), ← h.legendre_eq_iff p v]
  constructor <;> intro h1 <;> linarith

end Legendre

end

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal

/-! ### Phase spaces -/

section Symplectic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A **phase space** is a manifold `P` with a symplectic form `σ`, that is, a closed `2`-form that
is not degenerate.

In Lean: `P` is an open set in a real normed space `Z`, the image of a chart. The form is a smooth
family of bilinear maps. The field `closed` is `dσ = 0`, written out on three constant vectors.

This is the case of a phase space that is an open set of a vector space. -/
structure SymplecticForm (P : Set Z) where
  /-- the bilinear map at each point -/
  form : Z → Z →L[ℝ] Z →L[ℝ] ℝ
  isOpen : IsOpen P
  smooth : ContDiffOn ℝ ∞ form P
  skew : ∀ z ∈ P, ∀ a b, form z a b = -form z b a
  closed : ∀ z ∈ P, ∀ a b c,
    fderiv ℝ form z a b c + fderiv ℝ form z b c a + fderiv ℝ form z c a b = 0
  nondeg : ∀ z ∈ P, ∀ a, (∀ b, form z a b = 0) → a = 0

namespace SymplecticForm

variable {P : Set Z} (σ : SymplecticForm P)

/-- The Hamiltonian vector field `X_H` of a function `H`, the field with `i_X σ = dH`. -/
noncomputable def field (H : Z → ℝ) (z : Z) : Z := (σ.form z).inverse (fderiv ℝ H z)

/-- The motions of a Hamiltonian function `H(t, z)` on a phase space are the solutions of
`z' = X_H(z)`, where `X_H` is taken at each time.

In Lean: the solution is given on a set `I` of times and stays in `P`.

This is the case of a phase space that is an open set of a vector space. -/
def IsMotion (H : ℝ × Z → ℝ) (I : Set ℝ) (z : ℝ → Z) : Prop :=
  ∀ t ∈ I, z t ∈ P ∧ HasDerivAt z (σ.field (fun w => H (t, w)) (z t)) t

theorem differentiableAt_form {z : Z} (hz : z ∈ P) : DifferentiableAt ℝ σ.form z :=
  (σ.smooth.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hz)

variable [FiniteDimensional ℝ Z]

/-- A form that is not degenerate identifies vectors and covectors. -/
theorem exists_equiv {z : Z} (hz : z ∈ P) :
    ∃ e : Z ≃L[ℝ] (Z →L[ℝ] ℝ), (e : Z →L[ℝ] Z →L[ℝ] ℝ) = σ.form z := by
  have hinj : Function.Injective (σ.form z : Z →ₗ[ℝ] Z →L[ℝ] ℝ) :=
    (injective_iff_map_eq_zero _).mpr fun a ha => σ.nondeg z hz a fun b => by
      have h1 : σ.form z a = 0 := ha
      rw [h1]
      rfl
  have hdim : Module.finrank ℝ Z = Module.finrank ℝ (Z →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Z) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := Z)).symm
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext a b
  rfl

theorem form_field {z : Z} (hz : z ∈ P) (H : Z → ℝ) (b : Z) :
    σ.form z (σ.field H z) b = fderiv ℝ H z b := by
  obtain ⟨e, he⟩ := σ.exists_equiv hz
  rw [field, ← he, ContinuousLinearMap.inverse_equiv]
  exact congrArg (fun l : Z →L[ℝ] ℝ => l b) (e.apply_symm_apply _)

/-- The Hamiltonian field is the only field with `i_X σ = dH`. -/
theorem eq_field {z : Z} (hz : z ∈ P) {H : Z → ℝ} {x : Z}
    (h : ∀ b, σ.form z x b = fderiv ℝ H z b) : x = σ.field H z := by
  refine sub_eq_zero.mp (σ.nondeg z hz _ fun b => ?_)
  rw [map_sub, sub_apply, h, σ.form_field hz, sub_self]

/-- The Hamiltonian field of a smooth function that may depend on the time is smooth. -/
theorem contDiffOn_field {H : ℝ × Z → ℝ} (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Z => σ.field (fun w => H (p.1, w)) p.2) (univ ×ˢ P) := by
  have hO : IsOpen (univ ×ˢ P : Set (ℝ × Z)) := isOpen_univ.prod σ.isOpen
  have hslice : ∀ p ∈ (univ ×ˢ P : Set (ℝ × Z)), fderiv ℝ (fun w => H (p.1, w)) p.2 =
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ Z) := fun p hp => by
    have h1 : HasFDerivAt H (fderiv ℝ H p) (p.1, p.2) :=
      ((hH.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    exact (HasFDerivAt.comp (g := H) (f := fun w => (p.1, w)) p.2 h1
      (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Z =>
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ Z)) (univ ×ˢ P) :=
    (hH.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × Z => (σ.form p.2).inverse) (univ ×ˢ P) := by
    intro p hp
    obtain ⟨e, he⟩ := σ.exists_equiv hp.2
    have h3 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (σ.form p.2) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × Z => σ.form p.2) p :=
      ContDiffAt.comp (g := σ.form) p
        (σ.smooth.contDiffAt (σ.isOpen.mem_nhds hp.2)) contDiffAt_snd
    exact (ContDiffAt.comp (g := ContinuousLinearMap.inverse) p h3 h4).contDiffWithinAt
  refine (h2.clm_apply h1).congr fun p hp => ?_
  rw [field, hslice p hp]

theorem contDiffOn_field_slice {h : Z → ℝ} (hh : ContDiffOn ℝ ∞ h P) :
    ContDiffOn ℝ ∞ (σ.field h) P := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Z => σ.field (fun w => h w) p.2) (univ ×ˢ P) :=
    σ.contDiffOn_field (H := fun p => h p.2) (hh.comp contDiffOn_snd fun p hp => hp.2)
  exact h1.comp (g := fun p : ℝ × Z => σ.field (fun w => h w) p.2) (f := fun w => ((0 : ℝ), w))
    (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨mem_univ _, hw⟩

theorem differentiableAt_field {h : Z → ℝ} (hh : ContDiffOn ℝ ∞ h P) {z : Z} (hz : z ∈ P) :
    DifferentiableAt ℝ (σ.field h) z :=
  ((σ.contDiffOn_field_slice hh).differentiableOn (by simp)).differentiableAt
    (σ.isOpen.mem_nhds hz)

/-- The relation `i_X σ = dh`, differentiated in the direction `c`. -/
theorem deriv_form_field {h : Z → ℝ} (hh : ContDiffOn ℝ ∞ h P) {z : Z} (hz : z ∈ P) (c d : Z) :
    fderiv ℝ σ.form z c (σ.field h z) d + σ.form z (fderiv ℝ (σ.field h) z c) d =
      fderiv ℝ (fderiv ℝ h) z c d := by
  have hPz := σ.isOpen.mem_nhds hz
  have hX := σ.differentiableAt_field hh hz
  have hσ := σ.differentiableAt_form hz
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) z :=
    ((hh.contDiffAt hPz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 := (hσ.hasFDerivAt.clm_apply hX.hasFDerivAt).clm_apply (hasFDerivAt_const d z)
  have h2 := hdh.hasFDerivAt.clm_apply (hasFDerivAt_const d z)
  have h3 : (fun w => σ.form w (σ.field h w) d) =ᶠ[𝓝 z] fun w => fderiv ℝ h w d := by
    filter_upwards [hPz] with w hw using σ.form_field hw h d
  have h4 := congrArg (fun l : Z →L[ℝ] ℝ => l c) ((h1.congr_of_eventuallyEq h3.symm).unique h2)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at h4
  linarith

/-- The rate of change of the form along its own Hamiltonian field is `0`: this is Cartan's formula
for `L_X σ`, written in a chart. -/
theorem infinitesimal {h : Z → ℝ} (hh : ContDiffOn ℝ ∞ h P) {z : Z} (hz : z ∈ P) (a b : Z) :
    fderiv ℝ σ.form z (σ.field h z) a b + σ.form z (fderiv ℝ (σ.field h) z a) b +
      σ.form z a (fderiv ℝ (σ.field h) z b) = 0 := by
  have hPz := σ.isOpen.mem_nhds hz
  have hσ := σ.differentiableAt_form hz
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ h) z u v = fderiv ℝ (fderiv ℝ h) z v u :=
    (hh.contDiffAt hPz).isSymmSndFDerivAt (by simp)
  have key := σ.deriv_form_field hh hz
  -- the relation `σ(a, b) = -σ(b, a)`, differentiated
  have hskew : ∀ c u v, fderiv ℝ σ.form z c u v = -fderiv ℝ σ.form z c v u := by
    intro c u v
    have h1 := (hσ.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
    have h2 := ((hσ.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
      (hasFDerivAt_const u z)).neg
    have h3 : (fun w => σ.form w u v) =ᶠ[𝓝 z] fun w => -σ.form w v u := by
      filter_upwards [hPz] with w hw using σ.skew w hw u v
    have h4 := congrArg (fun l : Z →L[ℝ] ℝ => l c) ((h1.congr_of_eventuallyEq h3.symm).unique h2)
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at h4
    linarith
  have k1 := key a b
  have k2 := key b a
  have k3 := σ.skew z hz a (fderiv ℝ (σ.field h) z b)
  have k4 := σ.closed z hz (σ.field h z) a b
  have k5 := hskew a (σ.field h z) b
  have k6 := hsymm a b
  linarith

end SymplecticForm

/-! ### The canonical form -/

/-- The cotangent bundle of an open set of `E` in a natural chart: pairs of a point and a
covector. -/
abbrev Cot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tautological one-form `λ = ∑ pᵢ dqⁱ`, that is, `λ(b, β) = p(b)` at `(q, p)`. -/
noncomputable def tautological (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Cot E →L[ℝ] Cot E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Cot E) E ℝ).flip (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))).comp
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))

theorem tautological_apply (z b : Cot E) : tautological E z b = z.2 b.1 := rfl

/-- The canonical form `σ = ∑ dqⁱ ∧ dpᵢ` on two vectors: `σ((a, α), (b, β)) = β(a) - α(b)`. -/
noncomputable def canonicalForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Cot E →L[ℝ] Cot E →L[ℝ] ℝ :=
  (tautological E).flip - tautological E

theorem canonicalForm_apply (a b : Cot E) : canonicalForm E a b = b.2 a.1 - a.2 b.1 := rfl

/-- The canonical form is `-dλ`, where `dλ(a, b)` is the derivative of `λ(b)` in the direction `a`
minus the derivative of `λ(a)` in the direction `b`. -/
theorem canonicalForm_eq (z a b : Cot E) : canonicalForm E a b =
    -(fderiv ℝ (tautological E) z a b - fderiv ℝ (tautological E) z b a) := by
  rw [ContinuousLinearMap.fderiv, canonicalForm_apply, tautological_apply, tautological_apply]
  ring

theorem canonicalForm_nondeg {a : Cot E} (h : ∀ b, canonicalForm E a b = 0) : a = 0 := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun b => ?_)
  · by_contra hne
    obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
    have h1 := h (0, β)
    rw [canonicalForm_apply, map_zero, sub_zero] at h1
    exact hβ h1
  · have h1 := h (b, 0)
    rw [canonicalForm_apply, zero_apply, zero_sub, neg_eq_zero] at h1
    exact h1

/-- The phase space of a system with the configuration space `Q` is the cotangent bundle `T*Q` with
the form `σ = -dλ = ∑ dqⁱ ∧ dpᵢ`.

In Lean: `P` is an open set of pairs `(q, p)` in a natural chart, for example all pairs with `q` in
an open set `W`. The equation `σ = -dλ` is `canonicalForm_eq`.

This is the case of a phase space that is an open set of a vector space. -/
noncomputable def canonical (P : Set (Cot E)) (hP : IsOpen P) : SymplecticForm P where
  form := fun _ => canonicalForm E
  isOpen := hP
  smooth := contDiffOn_const
  skew := fun z _ a b => by
    rw [canonicalForm_apply, canonicalForm_apply]
    ring
  closed := fun z _ a b c => by
    rw [fderiv_fun_const]
    simp
  nondeg := fun z _ a h => canonicalForm_nondeg h

theorem canonical_form (P : Set (Cot E)) (hP : IsOpen P) (z : Cot E) :
    (canonical P hP).form z = canonicalForm E := rfl

/-- The equations of the Hamiltonian field of the canonical form: `v = ∂H/∂p` and `f = -∂H/∂q`. -/
theorem canonical_field_iff [FiniteDimensional ℝ E] {P : Set (Cot E)} (hP : IsOpen P)
    {H : Cot E → ℝ} {z : Cot E} (hz : z ∈ P) (v : E) (f : E →L[ℝ] ℝ) :
    (canonical P hP).field H z = (v, f) ↔
      (∀ β, fderiv ℝ H z (0, β) = β v) ∧ ∀ b, fderiv ℝ H z (b, 0) = -f b := by
  constructor
  · intro h
    have h1 := (canonical P hP).form_field hz H
    rw [h, canonical_form] at h1
    refine ⟨fun β => ?_, fun b => ?_⟩
    · rw [← h1, canonicalForm_apply, map_zero, sub_zero]
    · rw [← h1, canonicalForm_apply, zero_apply, zero_sub]
  · rintro ⟨h1, h2⟩
    refine ((canonical P hP).eq_field hz fun b => ?_).symm
    have h3 : b = (b.1, 0) + (0, b.2) := by rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [canonical_form, canonicalForm_apply]
    conv_rhs => rw [h3, map_add, h1, h2]
    ring

/-- In each natural chart of `T*Q`, the solutions of `z' = X_H(z)` are the solutions of Hamilton's
equations `dqⁱ/dt = ∂H/∂pᵢ` and `dpᵢ/dt = -∂H/∂qⁱ`.

In Lean: `∂H/∂p` acts on covectors `β`, and `dq/dt = v` is the vector with `∂H/∂p(β) = β(v)` for all
`β`. For the members of a dual basis these are the `n` equations of the book.

This is the case of a phase space that is an open set of a vector space. -/
theorem isMotion_canonical_iff [FiniteDimensional ℝ E] {P : Set (Cot E)} (hP : IsOpen P)
    {H : ℝ × Cot E → ℝ} {I : Set ℝ} {q : ℝ → E} {p : ℝ → E →L[ℝ] ℝ}
    (hz : ∀ t ∈ I, (q t, p t) ∈ P) :
    (canonical P hP).IsMotion H I (fun t => (q t, p t)) ↔
      ∀ t ∈ I, ∃ (v : E) (f : E →L[ℝ] ℝ), HasDerivAt q v t ∧ HasDerivAt p f t ∧
        (∀ β, fderiv ℝ (fun w => H (t, w)) (q t, p t) (0, β) = β v) ∧
        ∀ b, fderiv ℝ (fun w => H (t, w)) (q t, p t) (b, 0) = -f b := by
  refine forall₂_congr fun t ht => ?_
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨v, f, hvf⟩ : ∃ v f, (canonical P hP).field (fun w => H (t, w)) (q t, p t) = (v, f) :=
      ⟨_, _, rfl⟩
    rw [hvf] at h
    have h1 := (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t h
    have h2 := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨v, f, h1, h2, (canonical_field_iff hP (hz t ht) v f).mp hvf⟩
  · rintro ⟨v, f, h1, h2, h3⟩
    refine ⟨hz t ht, ?_⟩
    rw [(canonical_field_iff hP (hz t ht) v f).mpr h3]
    exact h1.prodMk h2

/-! ### Maps that keep the form -/

section Maps

variable {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z]
  [FiniteDimensional ℝ Z'] {P : Set Z} {P' : Set Z'}

/-- A map with `F*σ' = σ` and a derivative that is onto carries the field of `H' ∘ F` to the field
of `H'`. -/
theorem field_map (σ : SymplecticForm P) (σ' : SymplecticForm P') {F : Z → Z'} {F' : Z →L[ℝ] Z'}
    {z : Z} (hz : z ∈ P) (hz' : F z ∈ P') (hF : HasFDerivAt F F' z) (hsurj : Function.Surjective F')
    (hpull : ∀ a b, σ'.form (F z) (F' a) (F' b) = σ.form z a b) {H : Z' → ℝ}
    (hH : DifferentiableAt ℝ H (F z)) :
    F' (σ.field (fun w => H (F w)) z) = σ'.field H (F z) := by
  refine σ'.eq_field hz' fun b' => ?_
  obtain ⟨b, rfl⟩ := hsurj b'
  have h1 : HasFDerivAt (fun w => H (F w)) ((fderiv ℝ H (F z)).comp F') z :=
    HasFDerivAt.comp (g := H) z hH.hasFDerivAt hF
  rw [hpull, σ.form_field hz, h1.fderiv]
  rfl

/-- Let `F` be a diffeomorphism of phase spaces with `F*σ' = σ`, and let `H'` be a function on the
second one. Then `F` carries the motions of `H' ∘ F` to the motions of `H'`.

In Lean: `G` is the inverse map of `F`, `H'` may depend on the time, and `I` is an open set of
times.

This is the case of a phase space that is an open set of a vector space. -/
theorem isMotion_map_iff (σ : SymplecticForm P) (σ' : SymplecticForm P') {F : Z → Z'} {G : Z' → Z}
    (hF : ContDiffOn ℝ ∞ F P) (hG : ContDiffOn ℝ ∞ G P') (hFm : MapsTo F P P')
    (hGF : LeftInvOn G F P) (hFG : RightInvOn G F P')
    (hpull : ∀ z ∈ P, ∀ a b, σ'.form (F z) (fderiv ℝ F z a) (fderiv ℝ F z b) = σ.form z a b)
    {H : ℝ × Z' → ℝ} (hH : ∀ t, DifferentiableOn ℝ (fun w => H (t, w)) P') {I : Set ℝ}
    (hI : IsOpen I) {z : ℝ → Z} (hz : ∀ t ∈ I, z t ∈ P) :
    σ.IsMotion (fun p => H (p.1, F p.2)) I z ↔ σ'.IsMotion H I (fun t => F (z t)) := by
  have hFd : ∀ x ∈ P, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hx)).hasFDerivAt
  have hGd : ∀ x ∈ P', HasFDerivAt G (fderiv ℝ G x) x := fun x hx =>
    ((hG.differentiableOn (by simp)).differentiableAt (σ'.isOpen.mem_nhds hx)).hasFDerivAt
  have e1 : ∀ x ∈ P, (fderiv ℝ G (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ Z :=
    fun x hx => by
      have h1 := HasFDerivAt.comp (g := G) x (hGd _ (hFm hx)) (hFd x hx)
      refine (h1.congr_of_eventuallyEq ?_).unique (hasFDerivAt_id x)
      filter_upwards [σ.isOpen.mem_nhds hx] with w hw using (hGF hw).symm
  have e2 : ∀ x ∈ P, (fderiv ℝ F x).comp (fderiv ℝ G (F x)) = ContinuousLinearMap.id ℝ Z' :=
    fun x hx => by
      have h0 : HasFDerivAt F (fderiv ℝ F x) (G (F x)) := by
        rw [hGF hx]
        exact hFd x hx
      have h1 := HasFDerivAt.comp (g := F) (F x) h0 (hGd _ (hFm hx))
      refine (h1.congr_of_eventuallyEq ?_).unique (hasFDerivAt_id (F x))
      filter_upwards [σ'.isOpen.mem_nhds (hFm hx)] with w hw using (hFG hw).symm
  have hfield : ∀ t ∈ I, fderiv ℝ F (z t) (σ.field (fun w => H (t, F w)) (z t)) =
      σ'.field (fun w => H (t, w)) (F (z t)) := fun t ht =>
    field_map σ σ' (hz t ht) (hFm (hz t ht)) (hFd _ (hz t ht))
      (fun b => ⟨fderiv ℝ G (F (z t)) b,
        congrArg (fun l : Z' →L[ℝ] Z' => l b) (e2 _ (hz t ht))⟩)
      (hpull _ (hz t ht)) ((hH t).differentiableAt (σ'.isOpen.mem_nhds (hFm (hz t ht))))
  constructor
  · intro h t ht
    refine ⟨hFm (hz t ht), ?_⟩
    rw [← hfield t ht]
    exact (hFd _ (hz t ht)).comp_hasDerivAt t (h t ht).2
  · intro h t ht
    refine ⟨hz t ht, ?_⟩
    have h1 := (hGd _ (hFm (hz t ht))).comp_hasDerivAt t (h t ht).2
    rw [← hfield t ht] at h1
    have h2 : fderiv ℝ G (F (z t)) (fderiv ℝ F (z t) (σ.field (fun w => H (t, F w)) (z t))) =
        σ.field (fun w => H (t, F w)) (z t) :=
      congrArg (fun l : Z →L[ℝ] Z => l _) (e1 _ (hz t ht))
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht] with s hs using (hGF (hz s hs)).symm

end Maps

/-! ### Flows -/

/-- `Φ(τ, z)` is, for each `z` in the open set `W`, a solution of `x' = X(τ, x)` in `P` between the
times `s` and `t`, with the value `z` at the time `s`. The map `Φ(t, ·)` is the map `Φ_{t,s}` of the
book, and `W` is an open part of the set `P_{t,s}` on which it is defined. -/
structure IsFlowOn (X : ℝ × Z → Z) (P : Set Z) (s t : ℝ) (W : Set Z) (Φ : ℝ → Z → Z) : Prop where
  isOpen : IsOpen W
  start : ∀ z ∈ W, Φ s z = z
  mem : ∀ z ∈ W, ∀ τ ∈ uIcc s t, Φ τ z ∈ P
  deriv : ∀ z ∈ W, ∀ τ ∈ uIcc s t,
    HasDerivWithinAt (fun r => Φ r z) (X (τ, Φ τ z)) (uIcc s t) τ

section FlowOn

variable {X : ℝ × Z → Z} {P W : Set Z} {s t : ℝ} {Φ : ℝ → Z → Z}

theorem IsFlowOn.injOn (h : IsFlowOn X P s t W Φ) (hP : IsOpen P)
    (hX : ContDiffOn ℝ 1 X (univ ×ˢ P)) : InjOn (Φ t) W := by
  intro z hz w hw hzw
  have h1 := solution_unique (isOpen_univ.prod hP) hX (h.deriv w hw)
    (fun τ hτ => ⟨mem_univ _, h.mem w hw τ hτ⟩) (h.deriv z hz) hzw
  change Φ s z = Φ s w at h1
  rwa [h.start z hz, h.start w hw] at h1

/-- If the rate of change of a form along the field `X` is `-c` times the form, then the flow
multiplies the form by `exp(-c(t - s))`. -/
theorem SymplecticForm.form_flow [CompleteSpace Z] (σ : SymplecticForm P)
    (hX : ContDiffOn ℝ 1 X (univ ×ˢ P)) {c : ℝ}
    (key : ∀ τ, ∀ z ∈ P, ∀ a b, fderiv ℝ σ.form z (X (τ, z)) a b +
      σ.form z (fderiv ℝ X (τ, z) (0, a)) b + σ.form z a (fderiv ℝ X (τ, z) (0, b)) =
      -c * σ.form z a b)
    (h : IsFlowOn X P s t W Φ) {z : Z} (hz : z ∈ W) :
    DifferentiableAt ℝ (Φ t) z ∧ ∀ a b,
      σ.form (Φ t z) (fderiv ℝ (Φ t) z a) (fderiv ℝ (Φ t) z b) =
        Real.exp (-c * (t - s)) * σ.form z a b := by
  obtain ⟨Y, hY0, hY, hYΦ⟩ := hasFDerivAt_flow (isOpen_univ.prod σ.isOpen) hX
    (h.isOpen.mem_nhds hz) h.start (fun τ hτ => ⟨mem_univ _, h.mem z hz τ hτ⟩) h.deriv
  have hYt := hYΦ t right_mem_uIcc
  refine ⟨hYt.differentiableAt, fun a b => ?_⟩
  rw [hYt.fderiv]
  have hd : ∀ τ ∈ uIcc s t, HasDerivWithinAt
      (fun τ => Real.exp (c * (τ - s)) * σ.form (Φ τ z) (Y τ a) (Y τ b)) 0 (uIcc s t) τ := by
    intro τ hτ
    have h1 := (σ.differentiableAt_form (h.mem z hz τ hτ)).hasFDerivAt.comp_hasDerivWithinAt τ
      (h.deriv z hz τ hτ)
    have hYa := (hY τ hτ).clm_apply (hasDerivWithinAt_const τ (uIcc s t) a)
    have hYb := (hY τ hτ).clm_apply (hasDerivWithinAt_const τ (uIcc s t) b)
    have h2 := ((h1.clm_apply hYa).clm_apply hYb)
    have h3 : HasDerivAt (fun τ => Real.exp (c * (τ - s))) (c * Real.exp (c * (τ - s))) τ := by
      have h4 := hasDerivAt_exp_bound 1 c s τ
      simpa only [one_mul] using h4
    refine (h3.hasDerivWithinAt.mul h2).congr_deriv ?_
    have k := key τ (Φ τ z) (h.mem z hz τ hτ) (Y τ a) (Y τ b)
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero, add_apply, linPart_apply,
      Function.comp_apply]
    linear_combination Real.exp (c * (τ - s)) * k
  have hconst := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun τ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hYs : Y s = ContinuousLinearMap.id ℝ Z := hY0
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, hYs, ContinuousLinearMap.id_apply,
    h.start z hz] at hconst
  rw [← hconst, ← mul_assoc, ← Real.exp_add]
  have e1 : -c * (t - s) + c * (t - s) = 0 := by ring
  rw [e1, Real.exp_zero, one_mul]

/-- **Liouville's theorem**, part 1. Let `H` be a smooth function on a phase space `P`, which may
depend on `t`. Then `Φ_{t,s}* σ = σ`.

In Lean: `Φ_{t,s}` is given on an open set `W` of starts, see `IsFlowOn`. That it is differentiable
is a part of the claim.

This is the case of a phase space that is an open set of a vector space. -/
theorem liouville_form [FiniteDimensional ℝ Z] (σ : SymplecticForm P) {H : ℝ × Z → ℝ}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P))
    (h : IsFlowOn (fun p => σ.field (fun w => H (p.1, w)) p.2) P s t W Φ) {z : Z} (hz : z ∈ W) :
    DifferentiableAt ℝ (Φ t) z ∧ ∀ a b,
      σ.form (Φ t z) (fderiv ℝ (Φ t) z a) (fderiv ℝ (Φ t) z b) = σ.form z a b := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hO : IsOpen (univ ×ˢ P : Set (ℝ × Z)) := isOpen_univ.prod σ.isOpen
  have hX := σ.contDiffOn_field hH
  have h1 := σ.form_flow (c := 0) (hX.of_le (by simp)) (fun τ w hw a b => ?_) h hz
  · refine ⟨h1.1, fun a b => ?_⟩
    rw [h1.2 a b, neg_zero, zero_mul, Real.exp_zero, one_mul]
  · have hslice : ContDiffOn ℝ ∞ (fun w => H (τ, w)) P :=
      hH.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨mem_univ _, hw⟩
    have h2 := σ.infinitesimal hslice hw a b
    have h3 : HasFDerivAt (fun p : ℝ × Z => σ.field (fun w => H (p.1, w)) p.2)
        (fderiv ℝ (fun p : ℝ × Z => σ.field (fun w => H (p.1, w)) p.2) (τ, w)) (τ, w) :=
      ((hX.differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds ⟨mem_univ _, hw⟩)).hasFDerivAt
    have h4 : fderiv ℝ (σ.field fun w => H (τ, w)) w = _ :=
      (HasFDerivAt.comp (g := fun p : ℝ × Z => σ.field (fun w => H (p.1, w)) p.2)
        (f := fun w => (τ, w)) w h3 (hasFDerivAt_prodMk_right τ w)).fderiv
    rw [h4] at h2
    rw [neg_zero, zero_mul]
    exact h2

end FlowOn

end Symplectic

end

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal

/-! ### The Liouville volume -/

section Volume

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `σ(bᵢ, bⱼ)` of a bilinear form in a basis. -/
noncomputable def gram (B : Z →L[ℝ] Z →L[ℝ] ℝ) (b : Module.Basis ι ℝ Z) : Matrix ι ι ℝ :=
  Matrix.of fun i j => B (b i) (b j)

omit [Fintype ι] [DecidableEq ι] in
theorem gram_apply (B : Z →L[ℝ] Z →L[ℝ] ℝ) (b : Module.Basis ι ℝ Z) (i j : ι) :
    gram B b i j = B (b i) (b j) := rfl

/-- If `A` carries the form `B` to `B'`, then `det B = (det A)² det B'` in each basis. -/
theorem det_gram {B B' : Z →L[ℝ] Z →L[ℝ] ℝ} {A : Z →L[ℝ] Z} (b : Module.Basis ι ℝ Z)
    (h : ∀ a c, B' (A a) (A c) = B a c) :
    (gram B b).det = A.det ^ 2 * (gram B' b).det := by
  have hA : ∀ i, A (b i) = ∑ k, LinearMap.toMatrix b b (A : Z →ₗ[ℝ] Z) k i • b k := fun i => by
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr (A (b i))).symm
  have h1 : ∀ (c : ι → ℝ) (y : Z), B' (∑ k, c k • b k) y = ∑ k, c k * B' (b k) y := fun c y => by
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_apply, smul_eq_mul]
  have h2 : ∀ (c : ι → ℝ) (x : Z), B' x (∑ k, c k • b k) = ∑ k, c k * B' x (b k) := fun c x => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have h3 : gram B b = (LinearMap.toMatrix b b (A : Z →ₗ[ℝ] Z)).transpose * gram B' b *
      LinearMap.toMatrix b b (A : Z →ₗ[ℝ] Z) := by
    ext i j
    rw [gram_apply, ← h, hA i, hA j, h2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1, Matrix.mul_apply, mul_comm]
    rfl
  rw [h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  change LinearMap.det (A : Z →ₗ[ℝ] Z) * _ * LinearMap.det (A : Z →ₗ[ℝ] Z) =
    LinearMap.det (A : Z →ₗ[ℝ] Z) ^ 2 * _
  ring

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {P W : Set Z}

/-- The **Liouville volume** `vol(D) = 1/n! ∫_D σⁿ` of a set `D` in a phase space of dimension `2n`.

In Lean: in the coordinates of a basis `b` one has `σⁿ/n! = Pf(σ(bᵢ, bⱼ)) dz¹ ⋯ dz²ⁿ`, where the
square of the Pfaffian `Pf` is the determinant. The orientation of the book is the one in which this
number is positive, so the density is the root of the determinant. The volume is a number in
`[0, ∞]`.

This is the case of a phase space that is an open set of a vector space. -/
noncomputable def liouvilleVolume (σ : SymplecticForm P) (b : Module.Basis ι ℝ Z) (D : Set Z) :
    ℝ≥0∞ :=
  ∫⁻ z in D, ENNReal.ofReal √|(gram (σ.form z) b).det| ∂b.addHaar

/-- **Liouville's theorem**, part 2. Let `H` be a smooth function on a phase space `P` of dimension
`2n`, which may depend on `t`. Then `vol(Φ_{t,s}(D)) = vol(D)` for each compact region `D` in
`P_{t,s}` with a volume.

In Lean: this holds for each Borel set `D` in the open set `W` of starts.

This is the case of a phase space that is an open set of a vector space. -/
theorem liouville_volume (σ : SymplecticForm P) (b : Module.Basis ι ℝ Z) {H : ℝ × Z → ℝ}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) {s t : ℝ} {Φ : ℝ → Z → Z}
    (h : IsFlowOn (fun p => σ.field (fun w => H (p.1, w)) p.2) P s t W Φ) {D : Set Z}
    (hD : MeasurableSet D) (hDW : D ⊆ W) :
    liouvilleVolume σ b (Φ t '' D) = liouvilleVolume σ b D := by
  have hinj : InjOn (Φ t) D :=
    (h.injOn σ.isOpen ((σ.contDiffOn_field hH).of_le (by simp))).mono hDW
  rw [liouvilleVolume, liouvilleVolume,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar hD
      (fun z hz => (liouville_form σ hH h (hDW hz)).1.hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hD fun z hz => ?_
  have h1 := det_gram b (liouville_form σ hH h (hDW hz)).2
  change ENNReal.ofReal |(fderiv ℝ (Φ t) z).det| *
    ENNReal.ofReal √|(gram (σ.form (Φ t z)) b).det| = ENNReal.ofReal √|(gram (σ.form z) b).det|
  rw [← ENNReal.ofReal_mul (abs_nonneg _), h1, abs_mul, abs_pow,
    Real.sqrt_mul (pow_nonneg (abs_nonneg _) 2), Real.sqrt_sq (abs_nonneg _)]

end Volume

theorem abs_det_J (ι : Type*) [Fintype ι] [DecidableEq ι] :
    |(Matrix.fromBlocks (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ) 0).det| = 1 := by
  have h1 : (Matrix.fromBlocks (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ) 0) =
      (Matrix.J ι ℝ).transpose := by
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_one]
  rw [h1, Matrix.det_transpose]
  rcases mul_self_eq_one_iff.mp (Matrix.J_det_mul_J_det ι ℝ) with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

section CanonicalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis of `(q, p)`-space that belongs to a basis `e` of the `q`-space: the vectors of `e` and
the covectors of the dual basis. -/
noncomputable def natBasis [FiniteDimensional ℝ E] (e : Module.Basis ι ℝ E) :
    Module.Basis (ι ⊕ ι) ℝ (Cot E) :=
  e.prod (e.dualBasis.map (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)))

theorem gram_canonical [FiniteDimensional ℝ E] (e : Module.Basis ι ℝ E) :
    gram (canonicalForm E) (natBasis e) = Matrix.fromBlocks 0 1 (-1) 0 := by
  have hd : ∀ i j, (e.dualBasis.map
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))) i (e j) =
      (1 : Matrix ι ι ℝ) j i := fun i j => by
    rw [Module.Basis.map_apply, Matrix.one_apply]
    exact e.dualBasis_apply_self i j
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [gram_apply, canonicalForm_apply, natBasis]
  · rw [gram_apply, canonicalForm_apply, natBasis, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd, zero_apply, sub_zero, hd,
      Matrix.fromBlocks_apply₁₂]
  · rw [gram_apply, canonicalForm_apply, natBasis, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd, zero_apply, zero_sub, hd,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [eq_comm]
  · simp [gram_apply, canonicalForm_apply, natBasis]

/-- In a natural chart of `T*Q` the Liouville volume is the volume `∫_D dq¹ ⋯ dqⁿ dp₁ ⋯ dpₙ`. -/
theorem liouvilleVolume_canonical [FiniteDimensional ℝ E] [MeasurableSpace (Cot E)]
    [BorelSpace (Cot E)] {P : Set (Cot E)} (hP : IsOpen P) (e : Module.Basis ι ℝ E)
    (D : Set (Cot E)) :
    liouvilleVolume (canonical P hP) (natBasis e) D = (natBasis e).addHaar D := by
  rw [liouvilleVolume]
  simp only [canonical_form, gram_canonical, abs_det_J, Real.sqrt_one, ENNReal.ofReal_one]
  rw [lintegral_one, Measure.restrict_apply_univ]

end CanonicalVolume

/-! ### Damping -/

section Damped

variable {n : ℕ}

/-- The form `∑ dqⁱ ∧ dpᵢ` on pairs of vectors of `ℝⁿ`. -/
noncomputable def euclidForm (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ((innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)) -
    ((innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.fst ℝ _ _))

theorem euclidForm_apply (a b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclidForm n a b = inner ℝ a.1 b.2 - inner ℝ a.2 b.1 := rfl

/-- The phase space `Q × ℝⁿ` with `σ = ∑ dqⁱ ∧ dpᵢ`, where covectors are written as vectors. -/
noncomputable def euclidSpace (P : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hP : IsOpen P) : SymplecticForm P where
  form := fun _ => euclidForm n
  isOpen := hP
  smooth := contDiffOn_const
  skew := fun z _ a b => by
    rw [euclidForm_apply, euclidForm_apply, real_inner_comm b.2, real_inner_comm b.1]
    ring
  closed := fun z _ a b c => by
    rw [fderiv_fun_const]
    simp
  nondeg := fun z _ a h => by
    have h1 := h (0, a.1)
    have h2 := h (a.2, 0)
    rw [euclidForm_apply, inner_zero_right, sub_zero] at h1
    rw [euclidForm_apply, inner_zero_right, zero_sub, neg_eq_zero] at h2
    exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

theorem gram_euclid (n : ℕ) : gram (euclidForm n)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = Matrix.fromBlocks 0 1 (-1) 0 := by
  have hd : ∀ i j, inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
    fun i j => by
      rw [OrthonormalBasis.coe_toBasis, Matrix.one_apply]
      exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [gram_apply, euclidForm_apply]
  · rw [gram_apply, euclidForm_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd, inner_zero_left, sub_zero,
      hd, Matrix.fromBlocks_apply₁₂]
  · rw [gram_apply, euclidForm_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, inner_zero_left, zero_sub,
      hd, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
  · simp [gram_apply, euclidForm_apply]

/-- The field of the damped system `dqⁱ/dt = pᵢ/m`, `dpᵢ/dt = -∂U/∂qⁱ - c pᵢ`. -/
noncomputable def dampedField (U : EuclideanSpace ℝ (Fin n) → ℝ) (m c : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (m⁻¹ • z.2.2, -gradient U z.2.1 - c • z.2.2)

theorem contDiffOn_gradient {U : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsOpen Q) (hU : ContDiffOn ℝ ∞ U Q) : ContDiffOn ℝ ∞ (gradient U) Q :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
    (hU.fderiv_of_isOpen hQ (m := ∞) (by simp))

theorem inner_fderiv_gradient {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsOpen Q) (hU : ContDiffOn ℝ ∞ U Q)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Q) (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (gradient U) q a) b = fderiv ℝ (fderiv ℝ U) q a b := by
  have h1 : HasFDerivAt (gradient U) (fderiv ℝ (gradient U) q) q :=
    (((contDiffOn_gradient hQ hU).differentiableOn (by simp)).differentiableAt
      (hQ.mem_nhds hq)).hasFDerivAt
  have h2 := h1.inner ℝ (hasFDerivAt_const b q)
  have h3 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) q) q :=
    (((hU.contDiffAt (hQ.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h4 := h3.clm_apply (hasFDerivAt_const b q)
  have h5 : (fun w => inner ℝ (gradient U w) b) = fun w => fderiv ℝ U w b := by
    funext w
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h6 : HasFDerivAt (fun w => fderiv ℝ U w b) _ q := h5 ▸ h2
  have h7 := congrArg (fun l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => l a) (h6.unique h4)
  simpa [fderivInnerCLM_apply] using h7

/-- Let `U` be a smooth function on an open set of `ℝⁿ`, `m > 0` and `c` constants, and
`dqⁱ/dt = pᵢ/m`, `dpᵢ/dt = -∂U/∂qⁱ - c pᵢ`. If the flow `Φ_t` is defined on a compact Jordan
measurable set `D`, then the volume in the variables `(q, p)` satisfies
`vol(Φ_t(D)) = e^{-nct} vol(D)`.

In Lean: `D` is a Borel set in an open set `W` on which the flow is defined up to the time `t`. The
time may be negative, and the sign of `m` is not used. -/
@[book "prop:hmec-damped"]
theorem damped_volume {U : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsOpen Q) (hU : ContDiffOn ℝ ∞ U Q) (m c : ℝ) {t : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h : IsFlowOn (dampedField U m c) (Q ×ˢ univ) 0 t W Φ)
    {D : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hD : MeasurableSet D)
    (hDW : D ⊆ W) :
    volume (Φ t '' D) = ENNReal.ofReal (Real.exp (-(n * c * t))) * volume D := by
  have hP : IsOpen (Q ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
    hQ.prod isOpen_univ
  have hg := contDiffOn_gradient hQ hU
  have hX : ContDiffOn ℝ 1 (dampedField U m c) (univ ×ˢ (Q ×ˢ univ)) := by
    have h1 : ContDiffOn ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        gradient U z.2.1) (univ ×ˢ (Q ×ˢ univ)) :=
      (hg.of_le (by simp)).comp (contDiff_fst.comp contDiff_snd).contDiffOn fun z hz => hz.2.1
    have h2 : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        z.2.2) := contDiff_snd.comp contDiff_snd
    exact (h2.const_smul m⁻¹).contDiffOn.prodMk (h1.neg.sub (h2.const_smul c).contDiffOn)
  have key : ∀ τ, ∀ z ∈ (Q ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      ∀ a b, fderiv ℝ (euclidSpace (Q ×ˢ univ) hP).form z (dampedField U m c (τ, z)) a b +
        (euclidSpace (Q ×ˢ univ) hP).form z (fderiv ℝ (dampedField U m c) (τ, z) (0, a)) b +
        (euclidSpace (Q ×ˢ univ) hP).form z a (fderiv ℝ (dampedField U m c) (τ, z) (0, b)) =
        -c * (euclidSpace (Q ×ˢ univ) hP).form z a b := by
    intro τ z hz a b
    have hq : z.1 ∈ Q := hz.1
    have e1 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => y.2.1)
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (τ, z) :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
    have e2 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => y.2.2)
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (τ, z) :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
    have e3 : HasFDerivAt (gradient U) (fderiv ℝ (gradient U) z.1) z.1 :=
      ((hg.differentiableOn (by simp)).differentiableAt (hQ.mem_nhds hq)).hasFDerivAt
    have e4 := HasFDerivAt.comp (g := gradient U) (τ, z) e3 e1
    have e5 := (e2.const_smul m⁻¹).prodMk (e4.neg.sub (e2.const_smul c))
    have e6 : ∀ u, fderiv ℝ (dampedField U m c) (τ, z) (0, u) =
        (m⁻¹ • u.2, -fderiv ℝ (gradient U) z.1 u.1 - c • u.2) := fun u => by
      have e7 : fderiv ℝ (dampedField U m c) (τ, z) = _ := e5.fderiv
      rw [e7]
      rfl
    have hsymm : fderiv ℝ (fderiv ℝ U) z.1 a.1 b.1 = fderiv ℝ (fderiv ℝ U) z.1 b.1 a.1 :=
      (hU.contDiffAt (hQ.mem_nhds hq)).isSymmSndFDerivAt (by simp) a.1 b.1
    rw [← inner_fderiv_gradient hQ hU hq, ← inner_fderiv_gradient hQ hU hq] at hsymm
    have e8 : fderiv ℝ (euclidSpace (Q ×ˢ univ) hP).form z = 0 := by
      change fderiv ℝ (fun _ => euclidForm n) z = 0
      rw [fderiv_fun_const]
      rfl
    rw [e8, e6, e6]
    change (0 : ℝ) + euclidForm n _ _ + euclidForm n _ _ = -c * euclidForm n a b
    simp only [euclidForm_apply, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (fderiv ℝ (gradient U) z.1 b.1) a.1]
    linarith
  have hdet : ∀ z ∈ D, |(fderiv ℝ (Φ t) z).det| = Real.exp (-(n * c * t)) := by
    intro z hz
    have h1 := ((euclidSpace (Q ×ˢ univ) hP).form_flow hX key h (hDW hz)).2
    have h2 := det_gram (B := Real.exp (-c * (t - 0)) • euclidForm n) (B' := euclidForm n)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) h1
    have h3 : gram (Real.exp (-c * (t - 0)) • euclidForm n)
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) =
        Real.exp (-c * (t - 0)) • gram (euclidForm n)
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := rfl
    have h4 := congrArg abs h2
    rw [h3, Matrix.det_smul, gram_euclid, abs_mul, abs_mul, abs_det_J, mul_one, mul_one,
      Fintype.card_sum, Fintype.card_fin, abs_pow, abs_pow, Real.abs_exp, ← two_mul, mul_comm 2,
      pow_mul] at h4
    have h5 := (pow_left_inj₀ (by positivity) (abs_nonneg _) two_ne_zero).mp h4
    rw [← h5, ← Real.exp_nat_mul]
    congr 1
    ring
  have hinj : InjOn (Φ t) D := (h.injOn hP hX).mono hDW
  have hvol : (volume : Measure
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h1 : ∫⁻ z in D, ENNReal.ofReal |(fderiv ℝ (Φ t) z).det| =
      ∫⁻ _ in D, ENNReal.ofReal (Real.exp (-(n * c * t))) :=
    setLIntegral_congr_fun hD fun z hz => congrArg ENNReal.ofReal (hdet z hz)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hD
    (fun z hz => ((euclidSpace (Q ×ˢ univ) hP).form_flow hX key h
      (hDW hz)).1.hasFDerivAt.hasFDerivWithinAt) hinj, h1, setLIntegral_const]

end Damped

/-! ### Recurrence -/

section Recurrence

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsAddHaarMeasure]
  {D : Set Z} {Φ : Z → Z}

open scoped Classical in
/-- A map of a set `D` of finite measure into itself that keeps the volume, continued by the
identity outside of `D`. -/
theorem measurePreserving_piecewise (hD : MeasurableSet D) (hfin : μ D ≠ ⊤) (hmap : MapsTo Φ D D)
    (hinj : InjOn Φ D) (hd : ∀ x ∈ D, DifferentiableAt ℝ Φ x)
    (hdet : ∀ x ∈ D, |(fderiv ℝ Φ x).det| = 1) :
    MeasurePreserving (D.piecewise Φ id) (μ.restrict D) (μ.restrict D) := by
  have hF : ∀ S ⊆ D, ∀ x ∈ S, HasFDerivWithinAt Φ (fderiv ℝ Φ x) S x := fun S hS x hx =>
    (hd x (hS hx)).hasFDerivAt.hasFDerivWithinAt
  have himg : ∀ S ⊆ D, MeasurableSet S → μ (Φ '' S) = μ S := fun S hS hSm => by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hSm (hF S hS) (hinj.mono hS),
      setLIntegral_congr_fun hSm fun x hx => by rw [hdet x (hS hx), ENNReal.ofReal_one],
      setLIntegral_one]
  have hm : Measurable (D.piecewise Φ id) :=
    ContinuousOn.measurable_piecewise (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      continuousOn_id hD
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  have h1 : D.piecewise Φ id ⁻¹' A ∩ D ⊆ D := inter_subset_right
  have h2 : Φ '' (D.piecewise Φ id ⁻¹' A ∩ D) = A ∩ Φ '' D := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ hxD] at hx
      exact ⟨hx, x, hxD, rfl⟩
    · rintro ⟨hy, x, hxD, rfl⟩
      refine ⟨x, ⟨?_, hxD⟩, rfl⟩
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ hxD]
      exact hy
  rw [← himg _ h1 ((hm hA).inter hD), h2]
  have h3 : MeasurableSet (Φ '' D) := measurable_image_of_fderivWithin hD (hF D Subset.rfl) hinj
  have h4 : Φ '' D =ᵐ[μ] D :=
    ae_eq_of_subset_of_measure_ge hmap.image_subset (himg D Subset.rfl hD).ge
      h3.nullMeasurableSet hfin
  exact measure_congr (EventuallyEqSet.inter (by rfl) h4)

open scoped Classical in
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] in
theorem iterate_piecewise (hmap : MapsTo Φ D D) {x : Z} (hx : x ∈ D) (k : ℕ) :
    (D.piecewise Φ id)^[k] x = Φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      piecewise_eq_of_mem _ _ _ (hmap.iterate k hx)]

/-- Recurrence for each additive Haar measure of a real vector space of finite dimension. -/
theorem exists_recurrent (hD : MeasurableSet D) (hfin : μ D ≠ ⊤) (hmap : MapsTo Φ D D)
    (hinj : InjOn Φ D) (hd : ∀ x ∈ D, DifferentiableAt ℝ Φ x)
    (hdet : ∀ x ∈ D, |(fderiv ℝ Φ x).det| = 1) {U : Set Z} (hU : IsOpen U) (hUD : U ⊆ D)
    (hne : U.Nonempty) :
    ∃ y ∈ U, (∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun i => Φ^[k i] y) atTop (𝓝 y)) ∧
      ∃ᶠ k in atTop, Φ^[k] y ∈ U := by
  classical
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin.lt_top⟩
  have h1 := (measurePreserving_piecewise μ hD hfin hmap hinj hd
    hdet).conservative.ae_frequently_mem_of_mem_nhds
  obtain ⟨y, hyU, hy⟩ : ∃ y ∈ U, ∀ s ∈ 𝓝 y, ∃ᶠ k in atTop, (D.piecewise Φ id)^[k] y ∈ s := by
    by_contra hno
    push Not at hno
    have h2 : (μ.restrict D) U = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h1)
      intro y hy h3
      obtain ⟨s, hs, hs'⟩ := hno y hy
      exact h3 s hs hs'
    rw [Measure.restrict_apply hU.measurableSet, inter_eq_self_of_subset_left hUD] at h2
    exact (hU.measure_pos μ hne).ne' h2
  have h4 : ∀ s ∈ 𝓝 y, ∃ᶠ k in atTop, Φ^[k] y ∈ s := fun s hs =>
    (hy s hs).mono fun k hk => by rwa [iterate_piecewise hmap (hUD hyU)] at hk
  have h5 : MapClusterPt y atTop fun k => Φ^[k] y := mapClusterPt_iff_frequently.mpr h4
  obtain ⟨k, hk, hk'⟩ := h5.tendsto_subseq
  exact ⟨y, hyU, ⟨k, hk, hk'⟩, h4 U (hU.mem_nhds hyU)⟩

end Recurrence

/-- **Poincaré's recurrence theorem**, part 1. Let `D ⊆ ℝᵈ` be open and bounded. Let `Φ : D → D` be
injective and of class `C¹` with `|det DΦ| = 1` on `D`. Let `V` be the volume of a box that contains
`D`, and let `K ⊆ D` be a closed cube of side `a > 0`. Then there are `x ∈ K` and `k` with
`1 ≤ k ≤ V/aᵈ` and `Φᵏ(x) ∈ K`.

In Lean: the edges of the cube are parallel to the axes. -/
@[book "thm:hmec-poincare-recurrence"]
theorem poincare_recurrence_cube {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} (hΦ : ContDiffOn ℝ 1 Φ D) (hmap : MapsTo Φ D D)
    (hinj : InjOn Φ D) (hdet : ∀ x ∈ D, |(fderiv ℝ Φ x).det| = 1) {l u : Fin d → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hbox : D ⊆ Icc l u) {x₀ : Fin d → ℝ} {a : ℝ} (ha : 0 < a)
    (hK : Icc x₀ (fun i => x₀ i + a) ⊆ D) :
    ∃ x ∈ Icc x₀ (fun i => x₀ i + a), ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ (∏ i, (u i - l i)) / a ^ d ∧
      Φ^[k] x ∈ Icc x₀ (fun i => x₀ i + a) := by
  classical
  have hV : 0 ≤ ∏ i, (u i - l i) := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hlu i)
  have had : 0 < a ^ d := pow_pos ha d
  have hvD : volume D ≤ ENNReal.ofReal (∏ i, (u i - l i)) := by
    refine (measure_mono hbox).trans_eq ?_
    rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hlu i)]
  have hvK : volume (Icc x₀ fun i => x₀ i + a) = ENNReal.ofReal (a ^ d) := by
    rw [Real.volume_Icc_pi]
    simp only [add_sub_cancel_left]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ha.le]
  have hfin : volume D ≠ ⊤ := (hvD.trans_lt ENNReal.ofReal_lt_top).ne
  have hmp := measurePreserving_piecewise volume hD.measurableSet hfin hmap hinj
    (fun x hx => (hΦ.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)) hdet
  have hmK : MeasurableSet (Icc x₀ fun i => x₀ i + a) := measurableSet_Icc
  have hvol : (volume.restrict D) univ <
      ((⌊(∏ i, (u i - l i)) / a ^ d⌋₊ + 1 : ℕ) : ℝ≥0∞) *
        (volume.restrict D) (Icc x₀ fun i => x₀ i + a) := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply hmK,
      inter_eq_self_of_subset_left hK, hvK, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine hvD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
    rw [← div_lt_iff₀ had, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨x, hx, k, hk, hk'⟩ :=
    hmp.exists_mem_iterate_mem_of_measure_univ_lt_mul_measure hmK.nullMeasurableSet hvol
  rw [iterate_piecewise hmap (hK hx)] at hk'
  exact ⟨x, hx, k, hk.1, (Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp hk.2), hk'⟩

/-- **Poincaré's recurrence theorem**, part 2. Let `D ⊆ ℝᵈ` be open and bounded. Let `Φ : D → D` be
injective and of class `C¹` with `|det DΦ| = 1` on `D`. Let `U ⊆ D` be open and not empty. There are
`y ∈ U` and numbers `k₁ < k₂ < ⋯` with `Φ^{kᵢ}(y) → y`. In particular, `Φᵏ(y) ∈ U` for infinitely
many `k`. -/
@[book "thm:hmec-poincare-recurrence"]
theorem poincare_recurrence {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {Φ : (Fin d → ℝ) → Fin d → ℝ} (hΦ : ContDiffOn ℝ 1 Φ D)
    (hmap : MapsTo Φ D D) (hinj : InjOn Φ D) (hdet : ∀ x ∈ D, |(fderiv ℝ Φ x).det| = 1)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUD : U ⊆ D) (hne : U.Nonempty) :
    ∃ y ∈ U, (∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun i => Φ^[k i] y) atTop (𝓝 y)) ∧
      ∃ᶠ k in atTop, Φ^[k] y ∈ U :=
  exists_recurrent volume hD.measurableSet hb.measure_lt_top.ne hmap hinj
    (fun x hx => (hΦ.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)) hdet hU hUD hne

/-! ### Recurrence at bounded energy -/

section Energy

/-- A Hamiltonian function without `t` is constant along each motion. -/
theorem SymplecticForm.energy_const {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {P : Set Z} (σ : SymplecticForm P) {H : Z → ℝ}
    (hH : DifferentiableOn ℝ H P) {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) {x : ℝ → Z}
    (hx : ∀ t ∈ I, x t ∈ P ∧ HasDerivAt x (σ.field H (x t)) t) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : H (x t) = H (x s) := by
  have hd : ∀ r ∈ I, HasDerivAt (fun r => H (x r)) 0 r := fun r hr => by
    have h1 := (hH.differentiableAt (σ.isOpen.mem_nhds (hx r hr).1)).hasFDerivAt.comp_hasDerivAt r
      (hx r hr).2
    have h2 := σ.skew _ (hx r hr).1 (σ.field H (x r)) (σ.field H (x r))
    rw [← σ.form_field (hx r hr).1, show σ.form (x r) (σ.field H (x r)) (σ.field H (x r)) = 0 by
      linarith] at h1
    exact h1
  exact eq_of_hasDerivAt_zero hI hc.isPreconnected hd ht hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem abs_det_eq_one {A : Cot E →L[ℝ] Cot E}
    (h : ∀ a b, canonicalForm E (A a) (A b) = canonicalForm E a b) : |A.det| = 1 := by
  have h1 := congrArg abs (det_gram (natBasis (Module.finBasis ℝ E)) h)
  rw [gram_canonical, abs_mul, abs_det_J, mul_one, abs_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h1.symm

/-- Let `H` be a smooth function on an open set `P ⊆ ℝ²ⁿ`, without `t`. Suppose that the set
`D = {z ∈ P : H(z) < c}` lies in a compact subset of `P`. Then each motion that starts in `D` is
defined for all times. For each `τ > 0` and each open set `U ⊆ D` that is not empty, there is a
state `y ∈ U` with `Φ_{kτ}(y) ∈ U` for infinitely many `k`.

In Lean: the space `ℝ²ⁿ` is the space of pairs of a vector and a covector, and `Φ` is the map that
gives for each start in `D` the motion for all times. -/
@[book "cor:hmec-recurrence-energy"]
theorem recurrence_energy {P : Set (Cot E)} (hP : IsOpen P) {H : Cot E → ℝ}
    (hH : ContDiffOn ℝ ∞ H P) {c : ℝ} {K : Set (Cot E)} (hK : IsCompact K) (hKP : K ⊆ P)
    (hD : {z | z ∈ P ∧ H z < c} ⊆ K) :
    (∀ z ∈ P, H z < c → ∃ x : ℝ → Cot E, x 0 = z ∧
      (canonical P hP).IsMotion (fun p => H p.2) univ x) ∧
    ∀ Φ : ℝ → Cot E → Cot E, (∀ z ∈ P, H z < c → Φ 0 z = z ∧
      (canonical P hP).IsMotion (fun p => H p.2) univ fun t => Φ t z) →
      ∀ τ > 0, ∀ U : Set (Cot E), IsOpen U → U.Nonempty → U ⊆ {z | z ∈ P ∧ H z < c} →
        ∃ y ∈ U, ∃ᶠ k : ℕ in atTop, Φ (k * τ) y ∈ U := by
  have : CompleteSpace (Cot E) := FiniteDimensional.completeSpace ℝ (Cot E)
  have hH' : ContDiffOn ℝ ∞ (fun p : ℝ × Cot E => H p.2) (univ ×ˢ P) :=
    hH.comp contDiffOn_snd fun p hp => hp.2
  have hX := (canonical P hP).contDiffOn_field hH'
  have hX1 : ∀ x ∈ P, ContDiffAt ℝ 1 ((canonical P hP).field H) x := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Cot E => (canonical P hP).field (fun w => H w) p.2)
        (0, x) := hX.contDiffAt ((isOpen_univ.prod hP).mem_nhds ⟨mem_univ _, hx⟩)
    have h2 := ContDiffAt.comp (g := fun p : ℝ × Cot E => (canonical P hP).field (fun w => H w) p.2)
      (f := fun w => ((0 : ℝ), w)) x h1 (contDiffAt_const.prodMk contDiffAt_id)
    exact h2.of_le (by simp)
  have hHd : DifferentiableOn ℝ H P := hH.differentiableOn (by simp)
  constructor
  · intro z hz hzc
    obtain ⟨x, h0, hx⟩ := exists_global_solution_on hP hX1 hK hKP hz
      fun I x hI hIc h0 hx0 hx t ht => hD ⟨(hx t ht).1, by
        rw [(canonical P hP).energy_const hHd hI hIc hx h0 ht, hx0]
        exact hzc⟩
    exact ⟨x, h0, fun t _ => hx t⟩
  · intro Φ hΦ τ hτ U hU hne hUD
    have hstay : ∀ z ∈ P, H z < c → ∀ t, Φ t z ∈ P ∧ H (Φ t z) < c := fun z hz hzc t => by
      refine ⟨((hΦ z hz hzc).2 t (mem_univ t)).1, ?_⟩
      have h1 := (canonical P hP).energy_const hHd isOpen_univ ordConnected_univ
        (hΦ z hz hzc).2 (mem_univ 0) (mem_univ t)
      rw [h1, (hΦ z hz hzc).1]
      exact hzc
    have hDo : IsOpen {z | z ∈ P ∧ H z < c} := hH.continuousOn.isOpen_inter_preimage hP isOpen_Iio
    have hflow : IsFlowOn (fun p : ℝ × Cot E => (canonical P hP).field (fun w => H w) p.2) P 0 τ
        {z | z ∈ P ∧ H z < c} Φ :=
      ⟨hDo, fun z hz => (hΦ z hz.1 hz.2).1, fun z hz t _ => (hstay z hz.1 hz.2 t).1,
        fun z hz t _ => ((hΦ z hz.1 hz.2).2 t (mem_univ t)).2.hasDerivWithinAt⟩
    have hform := fun z (hz : z ∈ {z | z ∈ P ∧ H z < c}) =>
      liouville_form (canonical P hP) hH' hflow hz
    -- `Φ_{kτ}` is the iterate of `Φ_τ`
    have hiter : ∀ z ∈ P, H z < c → ∀ k : ℕ, (Φ τ)^[k] z = Φ (k * τ) z := by
      intro z hz hzc k
      induction k with
      | zero => rw [Nat.cast_zero, zero_mul, (hΦ z hz hzc).1, Function.iterate_zero_apply]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hw := hstay z hz hzc (k * τ)
        have h1 : ∀ t ∈ (univ : Set ℝ), HasDerivAt (fun t => Φ (t + k * τ) z)
            ((canonical P hP).field H (Φ (t + k * τ) z)) t := fun t _ => by
          have h2 := ((hΦ z hz hzc).2 (t + k * τ) (mem_univ _)).2.scomp t
            ((hasDerivAt_id t).add_const (k * τ))
          rw [one_smul] at h2
          exact h2
        have h3 := ode_unique (x := fun t => Φ (t + k * τ) z) (y := fun t => Φ t (Φ (k * τ) z))
          isPreconnected_univ (fun t _ => hX1 _ (hstay z hz hzc _).1) isOpen_univ h1
          (fun t _ => ((hΦ _ hw.1 hw.2).2 t (mem_univ t)).2) (mem_univ 0)
          (by rw [zero_add, (hΦ _ hw.1 hw.2).1]) τ (mem_univ τ)
        rw [Nat.cast_add_one, add_one_mul, add_comm ((k : ℝ) * τ)]
        exact h3.symm
    borelize (Cot E)
    obtain ⟨y, hy, -, hy'⟩ := exists_recurrent (natBasis (Module.finBasis ℝ E)).addHaar
      (Φ := Φ τ) hDo.measurableSet ((measure_mono hD).trans_lt hK.measure_lt_top).ne
      (fun z hz => hstay z hz.1 hz.2 τ) (hflow.injOn hP (hX.of_le (by simp)))
      (fun z hz => (hform z hz).1) (fun z hz => abs_det_eq_one (hform z hz).2) hU hUD hne
    exact ⟨y, hy, hy'.mono fun k hk => by rwa [hiter y (hUD hy).1 (hUD hy).2] at hk⟩

end Energy

end

section

open Set Filter Metric
open scoped Topology ContDiff

/-! ### The Legendre map -/

section Legendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Legendre map** of a Lagrangian `L` on `Q` is the map `FL : TQ → T*Q` with
`FL(q, v)(w) = d/ds L(q, v + s w)` at `s = 0`. The covector `p = FL(q, v)` is the conjugate
momentum at `(q, v)`, and `pᵢ = ∂L/∂vⁱ(q, v)` in a natural chart. If `L` depends on `t`, there is
one such map for each time.

In Lean: `L` is a function of `(q, v, t)` in a natural chart, the covector is `dv L`, and the value
of the map is the pair of the point and the covector. The formula with `d/ds` is
`hasDerivAt_legendreMap`.

This is the case of a configuration space that is an open set of a vector space. -/
noncomputable def legendreMap (L : E × E × ℝ → ℝ) (t : ℝ) (z : E × E) : Cot E :=
  (z.1, dv L (z.1, z.2, t))

theorem hasDerivAt_legendreMap {L : E × E × ℝ → ℝ} {q v : E} {t : ℝ}
    (hL : DifferentiableAt ℝ L (q, v, t)) (w : E) :
    HasDerivAt (fun s : ℝ => L (q, v + s • w, t)) ((legendreMap L t (q, v)).2 w) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((q, v + s • w, t) : E × E × ℝ)) (0, w, 0) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
      rw [one_smul] at h3
      exact h3
    exact (hasDerivAt_const _ _).prodMk (h2.prodMk (hasDerivAt_const _ _))
  have h4 : HasFDerivAt L (fderiv ℝ L (q, v, t)) (q, v + (0 : ℝ) • w, t) := by
    rw [zero_smul, add_zero]
    exact hL.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := L) h4 h1

/-- A Lagrangian `L` on `Q` is called **regular** if `W = (∂²L/∂vⁱ∂vʲ)` is invertible at every point
of `TQ`.

In Lean: `Ω` is the image of a chart of `Q`, and this must hold at each time.

This is the case of a configuration space that is an open set of a vector space. -/
def IsRegular (Ω : Set E) (L : E × E × ℝ → ℝ) : Prop :=
  ∀ q ∈ Ω, ∀ (v : E) (t : ℝ), (hessV L (q, v, t)).IsInvertible

/-- A Lagrangian `L` on `Q` is a **hyperregular Lagrangian** if `FL : TQ → T*Q` is a
diffeomorphism. If `L` depends on `t`, this must hold at each time.

In Lean: `Ω` is the image of a chart of `Q`. The map `FL` keeps the point `q`, so it is a
diffeomorphism exactly when it is one over each chart. The inverse map is `G`.

This is the case of a configuration space that is an open set of a vector space. -/
structure IsHyperregular (Ω : Set E) (L : E × E × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ L (Ω ×ˢ univ)
  inverse : ∀ t, ∃ G : Cot E → E × E, ContDiffOn ℝ ∞ G (Ω ×ˢ univ) ∧
    MapsTo G (Ω ×ˢ univ) (Ω ×ˢ univ) ∧ LeftInvOn G (legendreMap L t) (Ω ×ˢ univ) ∧
    RightInvOn G (legendreMap L t) (Ω ×ˢ univ)

open scoped Classical in
/-- The velocity `v` that solves `p = ∂L/∂v(q, v, t)`. -/
noncomputable def invVel (L : E × E × ℝ → ℝ) (t : ℝ) (z : Cot E) : E :=
  Classical.epsilon fun v => dv L (z.1, v, t) = z.2

/-- Let `L` be a hyperregular Lagrangian on `Q` and `E` its energy function. The **Hamiltonian
function** of `L` is the function `H = E ∘ FL⁻¹` on `T*Q`. In a natural chart
`H(q, p) = ∑ pᵢ vⁱ - L(q, v)`, where `v` solves `p = ∂L/∂v(q, v)`. If `L` depends on `t`, so does
`H`.

In Lean: `H` is a function of `(t, (q, p))`. The formula of the chart is `hamiltonian_apply`.

This is the case of a configuration space that is an open set of a vector space. -/
noncomputable def hamiltonian (L : E × E × ℝ → ℝ) (x : ℝ × Cot E) : ℝ :=
  energy L (x.2.1, invVel L x.1 x.2, x.1)

variable {Ω : Set E} {L : E × E × ℝ → ℝ}

theorem IsHyperregular.dv_invVel (h : IsHyperregular Ω L) (t : ℝ) {q : E} (hq : q ∈ Ω)
    (p : E →L[ℝ] ℝ) : dv L (q, invVel L t (q, p), t) = p := by
  obtain ⟨G, -, -, -, hG⟩ := h.inverse t
  have h1 := hG (show ((q, p) : Cot E) ∈ Ω ×ˢ univ from ⟨hq, mem_univ _⟩)
  have h2 : (G (q, p)).1 = q := congrArg Prod.fst h1
  have h3 : dv L ((G (q, p)).1, (G (q, p)).2, t) = p := congrArg Prod.snd h1
  rw [h2] at h3
  exact Classical.epsilon_spec (p := fun v => dv L (q, v, t) = p) ⟨_, h3⟩

theorem IsHyperregular.eq_invVel (h : IsHyperregular Ω L) {t : ℝ} {q : E} (hq : q ∈ Ω)
    {v : E} {p : E →L[ℝ] ℝ} (hv : dv L (q, v, t) = p) : invVel L t (q, p) = v := by
  obtain ⟨G, -, -, hG, -⟩ := h.inverse t
  have h1 : legendreMap L t (q, invVel L t (q, p)) = legendreMap L t (q, v) :=
    Prod.ext rfl ((h.dv_invVel t hq p).trans hv.symm)
  have h2 := hG.injOn (show ((q, invVel L t (q, p)) : E × E) ∈ Ω ×ˢ univ from ⟨hq, mem_univ _⟩)
    (show ((q, v) : E × E) ∈ Ω ×ˢ univ from ⟨hq, mem_univ _⟩) h1
  exact congrArg Prod.snd h2

/-- The formula `H(q, p) = ∑ pᵢ vⁱ - L(q, v)`, where `v` solves `p = ∂L/∂v(q, v)`. -/
theorem IsHyperregular.hamiltonian_apply (h : IsHyperregular Ω L) {t : ℝ} {q : E} (hq : q ∈ Ω)
    {v : E} {p : E →L[ℝ] ℝ} (hv : dv L (q, v, t) = p) :
    hamiltonian L (t, (q, p)) = p v - L (q, v, t) := by
  change energy L (q, invVel L t (q, p), t) = _
  rw [h.eq_invVel hq hv, energy, hv]

theorem contDiffAt_dv {z : E × E × ℝ} (hL : ContDiffAt ℝ ∞ L z) : ContDiffAt ℝ ∞ (dv L) z :=
  (hL.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem IsHyperregular.contDiffAt (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) {q : E} (hq : q ∈ Ω)
    (v : E) (t : ℝ) : ContDiffAt ℝ ∞ L (q, v, t) :=
  h.smooth.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)

/-- A map between spaces of the same dimension with the kernel `0` is an isomorphism. -/
theorem exists_equiv_of_injective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →L[ℝ] Y) (hinj : ∀ a, A a = 0 → a = 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ Y) : ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = A := by
  have hinj' : Function.Injective (A : X →ₗ[ℝ] Y) := (injective_iff_map_eq_zero _).mpr hinj
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj' hdim).toContinuousLinearEquiv, ?_⟩
  ext a
  rfl

theorem finrank_dual' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
  exact Subspace.dual_finrank_eq (K := ℝ) (V := E)

/-- A hyperregular Lagrangian is regular: `W w = 0` only for `w = 0`. -/
theorem IsHyperregular.hessV_injective (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) {q : E}
    (hq : q ∈ Ω) (v : E) (t : ℝ) {w : E} (hw : fderiv ℝ (dv L) (q, v, t) (0, w, 0) = 0) :
    w = 0 := by
  obtain ⟨G, hG, -, hGL, -⟩ := h.inverse t
  have hO : (Ω ×ˢ univ : Set (E × E)) ∈ 𝓝 (q, v) :=
    (hΩ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩
  have h1 : HasFDerivAt (dv L) (fderiv ℝ (dv L) (q, v, t)) (q, v, t) :=
    ((contDiffAt_dv (h.contDiffAt hΩ hq v t)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : E × E => ((z.1, z.2, t) : E × E × ℝ))
      ((ContinuousLinearMap.fst ℝ E E).prod ((ContinuousLinearMap.snd ℝ E E).prod 0)) (q, v) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have h3 := HasFDerivAt.comp (g := dv L) (f := fun z : E × E => ((z.1, z.2, t) : E × E × ℝ))
    (q, v) h1 h2
  have h4 : HasFDerivAt (legendreMap L t) _ (q, v) := hasFDerivAt_fst.prodMk h3
  have hG' : ContDiffAt ℝ ∞ G (legendreMap L t (q, v)) :=
    hG.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)
  have h5 := HasFDerivAt.comp (g := G) (q, v) (hG'.differentiableAt (by simp)).hasFDerivAt h4
  have h6 : (fun z => z) =ᶠ[𝓝 (q, v)] G ∘ legendreMap L t := by
    filter_upwards [hO] with z hz using (hGL hz).symm
  have h7 := congrArg (fun l : E × E →L[ℝ] E × E => l (0, w))
    ((h5.congr_of_eventuallyEq h6).unique (hasFDerivAt_id (q, v)))
  have h8 : fderiv ℝ G (legendreMap L t (q, v)) (0, fderiv ℝ (dv L) (q, v, t) (0, w, 0)) =
      ((0, w) : E × E) := h7
  rw [hw] at h8
  have h9 : ((0 : E), (0 : E →L[ℝ] ℝ)) = 0 := rfl
  rw [h9, map_zero] at h8
  exact (congrArg Prod.snd h8).symm

variable [FiniteDimensional ℝ E]

/-- Each hyperregular Lagrangian is regular. -/
theorem IsHyperregular.isRegular (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) : IsRegular Ω L :=
  fun q hq v t => by
    obtain ⟨e, he⟩ := exists_equiv_of_injective (hessV L (q, v, t))
      (fun w hw => h.hessV_injective hΩ hq v t hw) (finrank_dual' E).symm
    exact ⟨e, he⟩

/-- The velocity is a smooth function of the time, the point and the momentum. -/
theorem IsHyperregular.contDiffAt_invVel (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) (t : ℝ) {q : E}
    (hq : q ∈ Ω) (p : E →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => invVel L x.1 x.2) (t, (q, p)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨v, hv⟩ : ∃ v, dv L (q, v, t) = p := ⟨_, h.dv_invVel t hq p⟩
  have hdv := contDiffAt_dv (h.contDiffAt hΩ hq v t)
  have hΘ : ContDiffAt ℝ ∞ (fun z : E × E × ℝ => ((z.1, dv L z, z.2.2) : E × (E →L[ℝ] ℝ) × ℝ))
      (q, v, t) :=
    contDiffAt_fst.prodMk (hdv.prodMk (contDiff_snd.comp contDiff_snd).contDiffAt)
  have hΘ' : HasFDerivAt (fun z : E × E × ℝ => ((z.1, dv L z, z.2.2) : E × (E →L[ℝ] ℝ) × ℝ))
      ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod ((fderiv ℝ (dv L) (q, v, t)).prod
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))))
      (q, v, t) :=
    hasFDerivAt_fst.prodMk ((hdv.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))).hasFDerivAt)
  obtain ⟨e, he⟩ := exists_equiv_of_injective
    ((ContinuousLinearMap.fst ℝ E (E × ℝ)).prod ((fderiv ℝ (dv L) (q, v, t)).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))))
    (fun a ha => by
      obtain ⟨a, w, r⟩ := a
      have h1 : a = 0 := congrArg Prod.fst ha
      have h2 : fderiv ℝ (dv L) (q, v, t) (a, w, r) = 0 := congrArg (fun x => x.2.1) ha
      have h3 : r = 0 := congrArg (fun x => x.2.2) ha
      rw [h1, h3] at h2
      rw [h1, h3, h.hessV_injective hΩ hq v t h2]
      rfl)
    (by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      finrank_dual'])
  rw [← he] at hΘ'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hr := (hΘ.hasStrictFDerivAt hΘ' hn).eventually_right_inverse
  have hΨ := hΘ.to_localInverse hΘ' hn
  set Ψ : E × (E →L[ℝ] ℝ) × ℝ → E × E × ℝ := hΘ.localInverse hΘ' hn with hΨdef
  have hσ : ContDiff ℝ ∞ (fun x : ℝ × Cot E => ((x.2.1, x.2.2, x.1) : E × (E →L[ℝ] ℝ) × ℝ)) :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)
  have hσ0 : ((q, dv L (q, v, t), t) : E × (E →L[ℝ] ℝ) × ℝ) = (q, p, t) := by rw [hv]
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => Ψ (x.2.1, x.2.2, x.1)) (t, (q, p)) := by
    refine ContDiffAt.comp (g := Ψ) (f := fun x : ℝ × Cot E =>
      ((x.2.1, x.2.2, x.1) : E × (E →L[ℝ] ℝ) × ℝ)) (t, (q, p)) ?_ hσ.contDiffAt
    change ContDiffAt ℝ ∞ Ψ (q, p, t)
    rw [← hσ0]
    exact hΨ
  have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => (Ψ (x.2.1, x.2.2, x.1)).2.1) (t, (q, p)) :=
    ContDiffAt.comp (g := fun z : E × E × ℝ => z.2.1) (t, (q, p))
      (contDiff_fst.comp contDiff_snd).contDiffAt h1
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ x : ℝ × Cot E in 𝓝 (t, (q, p)), ((Ψ (x.2.1, x.2.2, x.1)).1,
      dv L (Ψ (x.2.1, x.2.2, x.1)), (Ψ (x.2.1, x.2.2, x.1)).2.2) =
        ((x.2.1, x.2.2, x.1) : E × (E →L[ℝ] ℝ) × ℝ) := by
    have h4 : Tendsto (fun x : ℝ × Cot E => ((x.2.1, x.2.2, x.1) : E × (E →L[ℝ] ℝ) × ℝ))
        (𝓝 (t, (q, p))) (𝓝 (q, dv L (q, v, t), t)) := by
      rw [hσ0]
      exact hσ.continuous.tendsto (t, (q, p))
    exact h4.eventually hr
  have h5 : ∀ᶠ x : ℝ × Cot E in 𝓝 (t, (q, p)), x.2.1 ∈ Ω :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_mem (hΩ.mem_nhds hq)
  filter_upwards [h3, h5] with x hx hxΩ
  obtain ⟨y, hy⟩ : ∃ y, Ψ (x.2.1, x.2.2, x.1) = y := ⟨_, rfl⟩
  rw [hy] at hx ⊢
  obtain ⟨y₁, y₂, y₃⟩ := y
  obtain ⟨s, q', p'⟩ := x
  have e1 : y₁ = q' := congrArg Prod.fst hx
  have e2 : dv L (y₁, y₂, y₃) = p' := congrArg (fun x => x.2.1) hx
  have e3 : y₃ = s := congrArg (fun x => x.2.2) hx
  rw [e1, e3] at e2
  exact h.eq_invVel hxΩ e2

/-- The Hamiltonian function is smooth, and its derivative at `(t, q, p)` in the direction
`(r, a, α)` is `α(v) - ∂L/∂q(a) - r ∂L/∂t`. -/
theorem IsHyperregular.fderiv_hamiltonian (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) (t : ℝ) {q : E}
    (hq : q ∈ Ω) (p : E →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (hamiltonian L) (t, (q, p)) ∧ ∀ (r : ℝ) (a : E) (α : E →L[ℝ] ℝ),
      fderiv ℝ (hamiltonian L) (t, (q, p)) (r, (a, α)) = α (invVel L t (q, p)) -
        dq L (q, invVel L t (q, p), t) a - r * dt L (q, invVel L t (q, p), t) := by
  have hV := h.contDiffAt_invVel hΩ t hq p
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => x.2.2) (t, (q, p)) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => ((x.2.1, invVel L x.1 x.2, x.1) : E × E × ℝ))
      (t, (q, p)) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.prodMk (hV.prodMk contDiffAt_fst)
  have hL := h.contDiffAt hΩ hq (invVel L t (q, p)) t
  have hLs : ContDiffAt ℝ ∞ (fun x : ℝ × Cot E => L (x.2.1, invVel L x.1 x.2, x.1)) (t, (q, p)) :=
    ContDiffAt.comp (g := L) (f := fun x : ℝ × Cot E =>
      ((x.2.1, invVel L x.1 x.2, x.1) : E × E × ℝ)) (t, (q, p)) hL hs
  have heq : hamiltonian L =ᶠ[𝓝 (t, (q, p))]
      fun x => x.2.2 (invVel L x.1 x.2) - L (x.2.1, invVel L x.1 x.2, x.1) := by
    have h5 : ∀ᶠ x : ℝ × Cot E in 𝓝 (t, (q, p)), x.2.1 ∈ Ω :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually_mem (hΩ.mem_nhds hq)
    filter_upwards [h5] with x hx using h.hamiltonian_apply hx (h.dv_invVel x.1 hx x.2.2)
  refine ⟨((hp.clm_apply hV).sub hLs).congr_of_eventuallyEq heq, fun r a α => ?_⟩
  have hV' := (hV.differentiableAt (by simp)).hasFDerivAt
  have d1 : HasFDerivAt (fun x : ℝ × Cot E => x.2.2)
      ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (Cot E)))
      (t, (q, p)) :=
    ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Cot E))).hasFDerivAt
  have d2 : HasFDerivAt (fun x : ℝ × Cot E => x.2.1)
      ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (Cot E)))
      (t, (q, p)) :=
    ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Cot E))).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := L) (f := fun x : ℝ × Cot E =>
    ((x.2.1, invVel L x.1 x.2, x.1) : E × E × ℝ)) (t, (q, p))
    (hL.differentiableAt (by simp)).hasFDerivAt (d2.prodMk (hV'.prodMk hasFDerivAt_fst))
  have d4 := ((d1.clm_apply hV').sub d3).congr_of_eventuallyEq heq
  rw [d4.fderiv]
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (fun x : ℝ × Cot E => invVel L x.1 x.2) (t, (q, p)) (r, (a, α)) =
    u := ⟨_, rfl⟩
  have d5 := fderiv_split L (q, invVel L t (q, p), t) a u r
  rw [h.dv_invVel t hq p] at d5
  change p (fderiv ℝ (fun x : ℝ × Cot E => invVel L x.1 x.2) (t, (q, p)) (r, (a, α))) +
    α (invVel L t (q, p)) - fderiv ℝ L (q, invVel L t (q, p), t)
      (a, fderiv ℝ (fun x : ℝ × Cot E => invVel L x.1 x.2) (t, (q, p)) (r, (a, α)), r) = _
  rw [hu, d5]
  ring

theorem IsHyperregular.fderiv_slice (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) (t : ℝ) {q : E}
    (hq : q ∈ Ω) (p : E →L[ℝ] ℝ) (a : E) (α : E →L[ℝ] ℝ) :
    fderiv ℝ (fun w => hamiltonian L (t, w)) (q, p) (a, α) =
      α (invVel L t (q, p)) - dq L (q, invVel L t (q, p), t) a := by
  obtain ⟨h1, h2⟩ := h.fderiv_hamiltonian hΩ t hq p
  have h3 := HasFDerivAt.comp (g := hamiltonian L) (f := fun w : Cot E => (t, w)) (q, p)
    (h1.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right t (q, p))
  have h4 : fderiv ℝ (fun w => hamiltonian L (t, w)) (q, p) = _ := h3.fderiv
  rw [h4]
  have h5 := h2 0 a α
  rw [zero_mul, sub_zero] at h5
  exact h5

/-- **Hamilton's equations**, part 1. Let `L` be a hyperregular Lagrangian on `Q`, which may depend
on `t`, and let `H` be its Hamiltonian function. A curve `q(t)` in `Q` is a motion of `L` exactly
when the curve `(q, p)(t) = FL(q(t), q'(t))` in `T*Q` satisfies Hamilton's equations in natural
charts.

In Lean: the curve is given in one chart with the image `Ω`, and `I` is an open set of times.
Hamilton's equations are the equation of the Hamiltonian field of the canonical form, see
`isMotion_canonical_iff`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem hamilton_equations (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {q v : ℝ → E} (hqΩ : ∀ t ∈ I, q t ∈ Ω) (hq : ∀ t ∈ I, HasDerivAt q (v t) t) :
    IsMotion L I q v ↔ (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I
      (fun t => legendreMap L t (q t, v t)) := by
  have hz : ∀ t ∈ I, (q t, dv L (q t, v t, t)) ∈ (Ω ×ˢ univ : Set (Cot E)) :=
    fun t ht => ⟨hqΩ t ht, mem_univ _⟩
  change _ ↔ (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I
      (fun t => (q t, dv L (q t, v t, t)))
  rw [isMotion_canonical_iff (hΩ.prod isOpen_univ) hz]
  have hv : ∀ t ∈ I, invVel L t (q t, dv L (q t, v t, t)) = v t := fun t ht =>
    h.eq_invVel (hqΩ t ht) rfl
  constructor
  · intro hm t ht
    refine ⟨v t, dq L (q t, v t, t), hq t ht, (hm t ht).2.2, fun β => ?_, fun b => ?_⟩
    · rw [h.fderiv_slice hΩ t (hqΩ t ht), hv t ht, map_zero, sub_zero]
    · rw [h.fderiv_slice hΩ t (hqΩ t ht), hv t ht, zero_apply, zero_sub]
  · intro hm t ht
    obtain ⟨w, f, h1, h2, -, h4⟩ := hm t ht
    have h5 : dq L (q t, v t, t) = f := by
      ext b
      have h6 := h4 b
      rw [h.fderiv_slice hΩ t (hqΩ t ht), hv t ht, zero_apply, zero_sub, neg_inj] at h6
      exact h6
    refine ⟨hq t ht, ?_, h5 ▸ h2⟩
    have h7 : HasDerivAt (fun s => (s, (q s, dv L (q s, v s, s)))) (1, (w, f)) t :=
      (hasDerivAt_id t).prodMk (h1.prodMk h2)
    have h8 := HasFDerivAt.comp_hasDerivAt t (l := fun x : ℝ × Cot E => invVel L x.1 x.2)
      (f := fun s => (s, (q s, dv L (q s, v s, s))))
      ((h.contDiffAt_invVel hΩ t (hqΩ t ht) _).differentiableAt (by simp)).hasFDerivAt h7
    refine (h8.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [hI.mem_nhds ht] with s hs using (hv s hs).symm

/-- **Hamilton's equations**, part 2. Each solution `(q, p)(t)` of Hamilton's equations has the form
of part 1. So `q(t)` is a motion, and `p = FL(q, q')`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem hamilton_equations_form (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) {I : Set ℝ}
    (hI : IsOpen I) {z : ℝ → Cot E}
    (hz : (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I z) :
    ∃ v : ℝ → E, IsMotion L I (fun t => (z t).1) v ∧
      ∀ t ∈ I, z t = legendreMap L t ((z t).1, v t) := by
  have hmem : ∀ t ∈ I, (z t).1 ∈ Ω := fun t ht => (hz t ht).1.1
  have hform : ∀ t ∈ I, z t = legendreMap L t ((z t).1, invVel L t (z t)) := fun t ht =>
    Prod.ext rfl (h.dv_invVel t (hmem t ht) (z t).2).symm
  have hq : ∀ t ∈ I, HasDerivAt (fun t => (z t).1) (invVel L t (z t)) t := fun t ht => by
    obtain ⟨w, f, h1, -, h3, -⟩ := (isMotion_canonical_iff (hΩ.prod isOpen_univ)
      (q := fun t => (z t).1) (p := fun t => (z t).2) (fun t ht => (hz t ht).1)).mp hz t ht
    have h4 : invVel L t (z t) = w := by
      refine sub_eq_zero.mp (by_contra fun hne => ?_)
      obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
      have h5 := h3 β
      rw [h.fderiv_slice hΩ t (hmem t ht), map_zero, sub_zero] at h5
      rw [map_sub] at hβ
      exact hβ (sub_eq_zero.mpr h5)
    rw [h4]
    exact h1
  refine ⟨fun t => invVel L t (z t), ?_, hform⟩
  rw [hamilton_equations h hΩ hI hmem hq]
  intro t ht
  obtain ⟨h1, h2⟩ := hz t ht
  have h3 : (fun t => legendreMap L t ((z t).1, invVel L t (z t))) =ᶠ[𝓝 t] z := by
    filter_upwards [hI.mem_nhds ht] with s hs using (hform s hs).symm
  beta_reduce
  rw [← hform t ht]
  exact ⟨h1, h2.congr_of_eventuallyEq h3⟩

/-- **Hamilton's equations**, part 3. Along each solution `dH/dt = ∂H/∂t`, and at corresponding
points `∂H/∂t = -∂L/∂t`. In particular, `H` is constant along each solution if `L` does not depend
on `t`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem hamilton_equations_energy (h : IsHyperregular Ω L) (hΩ : IsOpen Ω) :
    (∀ (I : Set ℝ) (z : ℝ → Cot E),
      (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I z →
      ∀ t ∈ I, HasDerivAt (fun s => hamiltonian L (s, z s))
        (deriv (fun s => hamiltonian L (s, z t)) t) t) ∧
    (∀ q ∈ Ω, ∀ v t, HasDerivAt (fun s => hamiltonian L (s, legendreMap L t (q, v)))
      (-dt L (q, v, t)) t) ∧
    ((∀ q v s t, L (q, v, s) = L (q, v, t)) → ∀ (I : Set ℝ) (z : ℝ → Cot E), IsOpen I →
      I.OrdConnected → (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I z →
      ∀ s ∈ I, ∀ t ∈ I, hamiltonian L (t, z t) = hamiltonian L (s, z s)) := by
  have key : ∀ q ∈ Ω, ∀ p t, HasDerivAt (fun s => hamiltonian L (s, (q, p)))
      (-dt L (q, invVel L t (q, p), t)) t := fun q hq p t => by
    obtain ⟨h1, h2⟩ := h.fderiv_hamiltonian hΩ t hq p
    have h3 := HasFDerivAt.comp_hasDerivAt t (l := hamiltonian L) (f := fun s => (s, (q, p)))
      (h1.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q, p)))
    refine h3.congr_deriv ?_
    have h4 : ((1 : ℝ), (0 : Cot E)) = (1, ((0 : E), (0 : E →L[ℝ] ℝ))) := rfl
    rw [h4, h2, zero_apply, map_zero]
    ring
  have part1 : ∀ (I : Set ℝ) (z : ℝ → Cot E),
      (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian L) I z →
      ∀ t ∈ I, HasDerivAt (fun s => hamiltonian L (s, z s))
        (deriv (fun s => hamiltonian L (s, z t)) t) t := fun I z hz t ht => by
    obtain ⟨h1, h2⟩ := hz t ht
    obtain ⟨h3, h4⟩ := h.fderiv_hamiltonian hΩ t h1.1 (z t).2
    have h5 := HasFDerivAt.comp_hasDerivAt t (l := hamiltonian L) (f := fun s => (s, z s))
      (h3.differentiableAt (by simp)).hasFDerivAt ((hasDerivAt_id t).prodMk h2)
    refine h5.congr_deriv ?_
    have h6 : deriv (fun s => hamiltonian L (s, z t)) t = _ := (key _ h1.1 (z t).2 t).deriv
    rw [h6]
    -- the part of the derivative that belongs to the motion is `ω(X, X) = 0`
    have h7 := (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).form_field h1
      (fun w => hamiltonian L (t, w))
      ((canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).field (fun w => hamiltonian L (t, w)) (z t))
    obtain ⟨X, hX⟩ : ∃ X, (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).field
      (fun w => hamiltonian L (t, w)) (z t) = X := ⟨_, rfl⟩
    rw [hX] at h7 ⊢
    have h8 := h.fderiv_slice hΩ t h1.1 (z t).2 X.1 X.2
    have h9 := h4 1 X.1 X.2
    have h10 : fderiv ℝ (fun w => hamiltonian L (t, w)) (z t) X = 0 := by
      rw [← h7, canonical_form, canonicalForm_apply, sub_self]
    have h11 : fderiv ℝ (hamiltonian L) (t, z t) (1, X) = _ := h9
    have h12 : fderiv ℝ (fun w => hamiltonian L (t, w)) (z t) X = _ := h8
    rw [h11, ← h12, h10]
    ring
  refine ⟨part1, fun q hq v t => ?_, fun haut I z hI hc hz s hs t ht => ?_⟩
  · have h1 := key q hq (dv L (q, v, t)) t
    rw [h.eq_invVel hq rfl] at h1
    exact h1
  · refine eq_of_hasDerivAt_zero hI hc.isPreconnected (f := fun s => hamiltonian L (s, z s))
      (fun r hr => ?_) ht hs
    have h1 := part1 I z hz r hr
    have h2 : deriv (fun s => hamiltonian L (s, z r)) r = _ :=
      (key _ (hz r hr).1.1 (z r).2 r).deriv
    rw [h2] at h1
    have h3 : dt L ((z r).1, invVel L r ((z r).1, (z r).2), r) = 0 := by
      have h4 := HasFDerivAt.comp_hasDerivAt r (l := L)
        (f := fun s => ((z r).1, invVel L r ((z r).1, (z r).2), s))
        ((h.contDiffAt hΩ (hz r hr).1.1 _ r).differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const r _).prodMk ((hasDerivAt_const r _).prodMk (hasDerivAt_id r)))
      have h5 : L ∘ (fun s => ((z r).1, invVel L r ((z r).1, (z r).2), s)) =
          fun _ => L ((z r).1, invVel L r ((z r).1, (z r).2), r) := by
        funext s
        exact haut _ _ _ _
      rw [h5] at h4
      exact h4.unique (hasDerivAt_const r _)
    rw [h3, neg_zero] at h1
    exact h1

/-! ### Natural systems -/

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {b : E × ℝ → E →L[ℝ] ℝ} {U : E × ℝ → ℝ}

/-- The Lagrangian `½ G(q)(v, v) + b(q, t)(v) - U(q, t)` is hyperregular if each `G(q)` is
invertible and the derivative in `v` is `G(q)(v, ·) + b(q, t)`, as for a symmetric `G(q)`. -/
theorem isHyperregular_mechL (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (hinv : ∀ q ∈ Ω, (G q).IsInvertible)
    (hb : ContDiffOn ℝ ∞ b (Ω ×ˢ univ)) (hU : ContDiffOn ℝ ∞ U (Ω ×ˢ univ))
    (hdv : ∀ q ∈ Ω, ∀ v t, dv (mechL G b U) (q, v, t) = G q v + b (q, t)) :
    IsHyperregular Ω (mechL G b U) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hv : ContDiffOn ℝ ∞ (fun z : E × E × ℝ => z.2.1) (Ω ×ˢ univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hqt : ContDiffOn ℝ ∞ (fun z : E × E × ℝ => (z.1, z.2.2)) (Ω ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hm : MapsTo (fun z : E × E × ℝ => (z.1, z.2.2)) (Ω ×ˢ univ) (Ω ×ˢ univ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  constructor
  · have h1 : ContDiffOn ℝ ∞ (fun z : E × E × ℝ => G z.1) (Ω ×ˢ univ) :=
      hG.comp contDiffOn_fst fun z hz => hz.1
    exact ((contDiffOn_const.mul ((h1.clm_apply hv).clm_apply hv)).add
      ((hb.comp hqt hm).clm_apply hv)).sub (hU.comp hqt hm)
  · intro t
    refine ⟨fun z => (z.1, (G z.1).inverse (z.2 - b (z.1, t))), ?_, fun z hz => ⟨hz.1, mem_univ _⟩,
      ?_, ?_⟩
    · refine contDiffOn_fst.prodMk ?_
      have h1 : ContDiffOn ℝ ∞ (fun z : Cot E => (G z.1).inverse) (Ω ×ˢ univ) := fun z hz => by
        obtain ⟨e, he⟩ := hinv z.1 hz.1
        have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G z.1) := by
          rw [← he]
          exact contDiffAt_map_inverse e
        have h3 : ContDiffAt ℝ ∞ (fun z : Cot E => G z.1) z :=
          ContDiffAt.comp (g := G) z (hG.contDiffAt (hΩ.mem_nhds hz.1)) contDiffAt_fst
        exact (ContDiffAt.comp (g := ContinuousLinearMap.inverse) z h2 h3).contDiffWithinAt
      have h4 : ContDiffOn ℝ ∞ (fun z : Cot E => b (z.1, t)) (Ω ×ˢ univ) :=
        hb.comp (contDiffOn_fst.prodMk contDiffOn_const) fun z hz => ⟨hz.1, mem_univ _⟩
      exact h1.clm_apply (contDiffOn_snd.sub h4)
    · intro z hz
      obtain ⟨e, he⟩ := hinv z.1 hz.1
      refine Prod.ext rfl ?_
      change (G z.1).inverse (dv (mechL G b U) (z.1, z.2, t) - b (z.1, t)) = z.2
      rw [hdv z.1 hz.1, add_sub_cancel_right, ← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply z.2
    · intro z hz
      obtain ⟨e, he⟩ := hinv z.1 hz.1
      refine Prod.ext rfl ?_
      change dv (mechL G b U) (z.1, (G z.1).inverse (z.2 - b (z.1, t)), t) = z.2
      rw [hdv z.1 hz.1, ← he, ContinuousLinearMap.inverse_equiv]
      change e (e.symm (z.2 - b (z.1, t))) + b (z.1, t) = z.2
      rw [e.apply_symm_apply, sub_add_cancel]

/-- Let `L = ½⟨v, v⟩_q - U(q)` be the Lagrangian of a natural mechanical system. Then `L` is
hyperregular, and `FL(q, v) = ⟨v, ·⟩_q`. In a natural chart `p = W(q) v`, where `W(q) = (gᵢⱼ(q))` is
the matrix of the metric.

In Lean: `G(q)` is the metric in a chart with the image `Ω`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem natural_legendre (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (hsym : ∀ q u w, G q u w = G q w u)
    (hpos : ∀ q ∈ Ω, ∀ v ≠ 0, 0 < G q v v) {U : E → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) :
    IsHyperregular Ω (naturalL G U) ∧
      ∀ q ∈ Ω, ∀ v t, legendreMap (naturalL G U) t (q, v) = (q, G q v) := by
  have hU' : ContDiffOn ℝ ∞ (fun p : E × ℝ => U p.1) (Ω ×ˢ univ) :=
    hU.comp contDiffOn_fst fun p hp => hp.1
  have hdv : ∀ q ∈ Ω, ∀ v t, dv (mechL G (fun _ => 0) (fun p => U p.1)) (q, v, t) =
      G q v + (fun _ : E × ℝ => (0 : E →L[ℝ] ℝ)) (q, t) := fun q hq v t =>
    dv_mechL hsym v ((hG.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hq))
      (differentiableAt_const _) ((hU'.differentiableOn (by simp)).differentiableAt
        ((hΩ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩))
  rw [naturalL_eq]
  refine ⟨isHyperregular_mechL hΩ hG (fun q hq => ?_) contDiffOn_const hU' hdv,
    fun q hq v t => Prod.ext rfl ((hdv q hq v t).trans (add_zero _))⟩
  obtain ⟨e, he⟩ := exists_equiv_of_injective (G q) (fun v hv => by
    by_contra hne
    have h1 := hpos q hq v hne
    rw [hv, zero_apply] at h1
    exact lt_irrefl _ h1) (finrank_dual' E).symm
  exact ⟨e, he⟩

end Legendre

/-! ### A charge in a magnetic field -/

section Magnetic

variable {m e : ℝ} {A : E3 × ℝ → E3} {φ χ : E3 × ℝ → ℝ} {Ω : Set E3}

theorem dv_chargeL (m e : ℝ) {x : E3} (v : E3) {t : ℝ} (hA : DifferentiableAt ℝ A (x, t))
    (hφ : DifferentiableAt ℝ φ (x, t)) :
    dv (chargeL m e A φ) (x, v, t) = ip (m • v + e • A (x, t)) := by
  have h1 : DifferentiableAt ℝ (fun p => (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A p)) (x, t) :=
    (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ).differentiableAt.comp (x, t) hA
  rw [chargeL_eq, dv_mechL (fun _ u w => ?_) v (differentiableAt_const _) h1 (hφ.const_mul e)]
  · rw [map_add, map_smul, map_smul]
    rfl
  · change m * inner ℝ u w = m * inner ℝ w u
    rw [real_inner_comm]

/-- Let a point of mass `m` and charge `e` move in the fields with the potentials `φ` and `A`,
which may depend on `t`. The Lagrangian of the charge is hyperregular, with `p = m v + e A` and
`H(t, x, p) = |p - e A(t, x)|²/(2m) + e φ(t, x)`.

In Lean: the potentials are smooth on an open set `Ω` of points, at all times. The covector of a
vector `y` is `ip y`, and the norm of a covector is the norm of its vector. -/
@[book "prop:hmec-magnetic"]
theorem magnetic_hamiltonian (hm : 0 < m) (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A (Ω ×ˢ univ))
    (hφ : ContDiffOn ℝ ∞ φ (Ω ×ˢ univ)) :
    IsHyperregular Ω (chargeL m e A φ) ∧
    (∀ x ∈ Ω, ∀ v t, legendreMap (chargeL m e A φ) t (x, v) = (x, ip (m • v + e • A (x, t)))) ∧
    ∀ x ∈ Ω, ∀ (p : E3 →L[ℝ] ℝ) (t : ℝ), hamiltonian (chargeL m e A φ) (t, (x, p)) =
      ‖p - e • ip (A (x, t))‖ ^ 2 / (2 * m) + e * φ (x, t) := by
  have hO : IsOpen (Ω ×ˢ univ : Set (E3 × ℝ)) := hΩ.prod isOpen_univ
  have hA' : ∀ x ∈ Ω, ∀ t, DifferentiableAt ℝ A (x, t) := fun x hx t =>
    (hA.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have hφ' : ∀ x ∈ Ω, ∀ t, DifferentiableAt ℝ φ (x, t) := fun x hx t =>
    (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have hreg : IsHyperregular Ω (chargeL m e A φ) := by
    rw [chargeL_eq]
    refine isHyperregular_mechL hΩ contDiffOn_const (fun _ _ => ?_)
      ((e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hA) (contDiffOn_const.mul hφ)
      fun x hx v t => ?_
    · obtain ⟨f, hf⟩ := exists_equiv_of_injective (m • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ) (fun v hv => by
        have h1 : m * inner ℝ v v = 0 := congrArg (fun l : E3 →L[ℝ] ℝ => l v) hv
        exact inner_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hm.ne'))
        (finrank_dual' E3).symm
      exact ⟨f, hf⟩
    · rw [← chargeL_eq, dv_chargeL m e v (hA' x hx t) (hφ' x hx t), map_add, map_smul, map_smul]
      rfl
  refine ⟨hreg, fun x hx v t => Prod.ext rfl (dv_chargeL m e v (hA' x hx t) (hφ' x hx t)),
    fun x hx p t => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, dv (chargeL m e A φ) (x, v, t) = p := ⟨_, hreg.dv_invVel t hx p⟩
  have h1 : hamiltonian (chargeL m e A φ) (t, (x, p)) = energy (chargeL m e A φ) (x, v, t) := by
    change energy _ (x, invVel _ t (x, p), t) = _
    rw [hreg.eq_invVel hx hv]
  have h2 := (lorentz_force (m := m) (e := e) (A := A) (φ := φ) (I := ∅) (x := fun _ => 0)
    (v := fun _ => 0) (a := fun _ => 0) (fun t ht => absurd ht (notMem_empty t))
    (fun t ht => absurd ht (notMem_empty t)) (fun t ht => absurd ht (notMem_empty t))
    (fun t ht => absurd ht (notMem_empty t))).2 x v t (hA' x hx t) (hφ' x hx t)
  have h3 : p - e • ip (A (x, t)) = m • ip v := by
    rw [← hv, dv_chargeL m e v (hA' x hx t) (hφ' x hx t), map_add, map_smul, map_smul,
      add_sub_cancel_right]
  have h4 : ‖ip v‖ = ‖v‖ := innerSL_apply_norm ℝ v
  rw [h1, h2, h3, norm_smul, h4, Real.norm_of_nonneg hm.le]
  field_simp

/-- The vector potential `A + ∇χ`. -/
noncomputable def gaugeA (A : E3 × ℝ → E3) (χ : E3 × ℝ → ℝ) (p : E3 × ℝ) : E3 :=
  A p + gradient (fun y => χ (y, p.2)) p.1

/-- The scalar potential `φ - ∂χ/∂t`. -/
noncomputable def gaugePhi (φ χ : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ := φ p - fderiv ℝ χ p (0, 1)

/-- The map `(x, p) ↦ (x, p + e ∇χ)` at the time `t`. -/
noncomputable def gaugeMap (e : ℝ) (χ : E3 × ℝ → ℝ) (t : ℝ) (z : Cot E3) : Cot E3 :=
  (z.1, z.2 + e • ip (gradient (fun y => χ (y, t)) z.1))

theorem ip_gradient {x : E3} {t : ℝ} (hχ : DifferentiableAt ℝ χ (x, t)) :
    ip (gradient (fun y => χ (y, t)) x) =
      (fderiv ℝ χ (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) := by
  ext w
  exact fderiv_time_slice hχ w

/-- The derivative of `∇χ` is the matrix of the second derivatives. -/
theorem hasFDerivAt_gradient_slice {x : E3} {t : ℝ} (hχ : ContDiffAt ℝ 2 χ (x, t)) :
    ∃ N : E3 × ℝ →L[ℝ] E3, HasFDerivAt (fun p : E3 × ℝ => gradient (fun y => χ (y, p.2)) p.1) N
      (x, t) ∧ ∀ u w, inner ℝ (N u) w = fderiv ℝ (fderiv ℝ χ) (x, t) u (w, 0) := by
  have h1 : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) (x, t)) (x, t) :=
    ((hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E3 ℝ) (x, t))
  have h3 := ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv :
    (E3 →L[ℝ] ℝ) ≃L[ℝ] E3).hasFDerivAt.comp (x, t) h2
  refine ⟨_, h3.congr_of_eventuallyEq ?_, fun u w => ?_⟩
  · have h4 : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 χ p := hχ.eventually (by simp)
    filter_upwards [h4] with p hp
    refine ext_inner_right ℝ fun w => ?_
    have h5 := fderiv_time_slice (x := p.1) (t := p.2) (hp.differentiableAt (by simp)) w
    refine h5.trans ?_
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w)
      (y := (fderiv ℝ χ p).comp (ContinuousLinearMap.inl ℝ E3 ℝ))).symm
  · refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E3)).trans ?_
    simp [ContinuousLinearMap.compL_apply]

/-- Let `χ(t, x)` be smooth. The potentials `A + ∇χ` and `φ - ∂χ/∂t` give the same fields as `A` and
`φ`. For each `t` the map `(x, p) ↦ (x, p + e∇χ)` keeps `ω`, and it carries the motions for the
first potentials to the motions for the second.

In Lean: the functions are smooth on an open set `Ω` of points, at all times. The third part says
that `z(t)` is a motion exactly when the image curve is one. -/
@[book "prop:hmec-magnetic"]
theorem magnetic_gauge (hm : 0 < m) (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A (Ω ×ˢ univ))
    (hφ : ContDiffOn ℝ ∞ φ (Ω ×ˢ univ)) (hχ : ContDiffOn ℝ ∞ χ (Ω ×ˢ univ)) :
    (∀ x ∈ Ω, ∀ t, electricField (gaugeA A χ) (gaugePhi φ χ) x t = electricField A φ x t ∧
      magneticField (gaugeA A χ) x t = magneticField A x t) ∧
    (∀ t, ∀ z : Cot E3, z.1 ∈ Ω → DifferentiableAt ℝ (gaugeMap e χ t) z ∧ ∀ a b,
      canonicalForm E3 (fderiv ℝ (gaugeMap e χ t) z a) (fderiv ℝ (gaugeMap e χ t) z b) =
        canonicalForm E3 a b) ∧
    ∀ (I : Set ℝ) (z : ℝ → Cot E3), IsOpen I →
      (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion (hamiltonian (chargeL m e A φ)) I z →
      (canonical (Ω ×ˢ univ) (hΩ.prod isOpen_univ)).IsMotion
        (hamiltonian (chargeL m e (gaugeA A χ) (gaugePhi φ χ))) I
        fun t => gaugeMap e χ t (z t) := by
  have hO : IsOpen (Ω ×ˢ univ : Set (E3 × ℝ)) := hΩ.prod isOpen_univ
  have hA' : ∀ x ∈ Ω, ∀ t, DifferentiableAt ℝ A (x, t) := fun x hx t =>
    (hA.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have hφ' : ∀ x ∈ Ω, ∀ t, DifferentiableAt ℝ φ (x, t) := fun x hx t =>
    (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have hχ' : ∀ x ∈ Ω, ∀ t, ContDiffAt ℝ ∞ χ (x, t) := fun x hx t =>
    hχ.contDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have hsymm : ∀ x ∈ Ω, ∀ t u w, fderiv ℝ (fderiv ℝ χ) (x, t) u w =
      fderiv ℝ (fderiv ℝ χ) (x, t) w u := fun x hx t u w =>
    (hχ' x hx t).isSymmSndFDerivAt (by simp) u w
  have hdχ : ∀ x ∈ Ω, ∀ t, HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) (x, t)) (x, t) :=
    fun x hx t => (((hχ' x hx t).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  refine ⟨fun x hx t => ?_, fun t z hz => ?_, fun I z hI hz => ?_⟩
  · obtain ⟨N, hN, hN'⟩ := hasFDerivAt_gradient_slice ((hχ' x hx t).of_le (by simp))
    have h1 : fderiv ℝ (gaugeA A χ) (x, t) = fderiv ℝ A (x, t) + N :=
      ((hA' x hx t).hasFDerivAt.add hN).fderiv
    constructor
    · refine ext_inner_right ℝ fun w => ?_
      have h2 := (hdχ x hx t).clm_apply (hasFDerivAt_const ((0 : E3), (1 : ℝ)) (x, t))
      have h3 : HasFDerivAt (gaugePhi φ χ) _ (x, t) := (hφ' x hx t).hasFDerivAt.sub h2
      have h4 : fderiv ℝ (gaugePhi φ χ) (x, t) (w, 0) = fderiv ℝ φ (x, t) (w, 0) -
          fderiv ℝ (fderiv ℝ χ) (x, t) (w, 0) (0, 1) := by
        rw [h3.fderiv]
        simp
      rw [electricField, electricField, inner_sub_left, inner_sub_left, inner_neg_left,
        inner_neg_left, fderiv_time_slice h3.differentiableAt, fderiv_time_slice (hφ' x hx t), h4,
        h1, add_apply, inner_add_left, hN', hsymm x hx t (w, 0) (0, 1)]
      ring
    · have h5 : ∀ i j : Fin 3, N (EuclideanSpace.single i 1, 0) j =
          N (EuclideanSpace.single j 1, 0) i := fun i j => by
        have h6 : ∀ i j : Fin 3, N (EuclideanSpace.single i 1, 0) j = fderiv ℝ (fderiv ℝ χ) (x, t)
            (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0) := fun i j => by
          rw [← hN', real_inner_comm, EuclideanSpace.inner_single_left]
          simp
        rw [h6, h6, hsymm x hx t]
      rw [magneticField, magneticField, h1]
      have h7 : ∀ i j : Fin 3, ((fderiv ℝ A (x, t) + N).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
          (EuclideanSpace.single i 1) j = (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)
            (EuclideanSpace.single i 1) j + N (EuclideanSpace.single i 1, 0) j := fun i j => rfl
      refine ext3 ?_ ?_ ?_
      · change ((fderiv ℝ A (x, t) + N).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
          (EuclideanSpace.single 1 1) 2 - ((fderiv ℝ A (x, t) + N).comp
            (ContinuousLinearMap.inl ℝ E3 ℝ)) (EuclideanSpace.single 2 1) 1 =
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 1 1) 2 -
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 2 1) 1
        rw [h7, h7, h5 1 2]
        ring
      · change ((fderiv ℝ A (x, t) + N).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
          (EuclideanSpace.single 2 1) 0 - ((fderiv ℝ A (x, t) + N).comp
            (ContinuousLinearMap.inl ℝ E3 ℝ)) (EuclideanSpace.single 0 1) 2 =
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 2 1) 0 -
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 0 1) 2
        rw [h7, h7, h5 2 0]
        ring
      · change ((fderiv ℝ A (x, t) + N).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
          (EuclideanSpace.single 0 1) 1 - ((fderiv ℝ A (x, t) + N).comp
            (ContinuousLinearMap.inl ℝ E3 ℝ)) (EuclideanSpace.single 1 1) 0 =
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 0 1) 1 -
          (fderiv ℝ A (x, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ) (EuclideanSpace.single 1 1) 0
        rw [h7, h7, h5 0 1]
        ring
  · obtain ⟨N, hN, hN'⟩ := hasFDerivAt_gradient_slice ((hχ' z.1 hz t).of_le (by simp))
    have h1 : HasFDerivAt (fun w : Cot E3 => ((w.1, t) : E3 × ℝ))
        ((ContinuousLinearMap.fst ℝ E3 (E3 →L[ℝ] ℝ)).prod 0) z :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
    have h2 := HasFDerivAt.comp (g := fun p : E3 × ℝ => gradient (fun y => χ (y, p.2)) p.1)
      (f := fun w : Cot E3 => ((w.1, t) : E3 × ℝ)) z hN h1
    have h3 := (e • ip : E3 →L[ℝ] E3 →L[ℝ] ℝ).hasFDerivAt.comp z h2
    have h4 : HasFDerivAt (gaugeMap e χ t) _ z := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h3)
    have h5 : ∀ a, fderiv ℝ (gaugeMap e χ t) z a = (a.1, a.2 + e • ip (N (a.1, 0))) := fun a => by
      rw [h4.fderiv]
      rfl
    refine ⟨h4.differentiableAt, fun a b => ?_⟩
    rw [h5, h5, canonicalForm_apply, canonicalForm_apply]
    change b.2 a.1 + e * inner ℝ (N (b.1, 0)) a.1 - (a.2 b.1 + e * inner ℝ (N (a.1, 0)) b.1) = _
    rw [hN', hN', hsymm z.1 hz t (b.1, 0)]
    ring
  · have h1 := (magnetic_hamiltonian (e := e) hm hΩ hA hφ).1
    have hgr : ContDiffOn ℝ ∞ (fun p : E3 × ℝ => gradient (fun y => χ (y, p.2)) p.1)
        (Ω ×ˢ univ) := by
      have h2 : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ χ p).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
          (Ω ×ˢ univ) := (hχ.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const
      refine ((InnerProductSpace.toDual ℝ E3).symm.contDiff.comp_contDiffOn h2).congr
        fun p hp => ?_
      refine ext_inner_right ℝ fun w => ?_
      refine (fderiv_time_slice (x := p.1) (t := p.2)
        ((hχ' p.1 hp.1 p.2).differentiableAt (by simp)) w).trans ?_
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w)
        (y := (fderiv ℝ χ p).comp (ContinuousLinearMap.inl ℝ E3 ℝ))).symm
    have hA2 : ContDiffOn ℝ ∞ (gaugeA A χ) (Ω ×ˢ univ) := hA.add hgr
    have hφ2 : ContDiffOn ℝ ∞ (gaugePhi φ χ) (Ω ×ˢ univ) :=
      hφ.sub ((hχ.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const)
    have h2 := (magnetic_hamiltonian (e := e) hm hΩ hA2 hφ2).1
    obtain ⟨v, hv, hform⟩ := hamilton_equations_form h1 hΩ hI hz
    have hmem : ∀ t ∈ I, (z t).1 ∈ Ω := fun t ht => (hz t ht).1.1
    -- the two Lagrangians differ by the time derivative of `e χ`
    have hL : ∀ y : E3 × E3 × ℝ, y.1 ∈ Ω → chargeL m e (gaugeA A χ) (gaugePhi φ χ) y =
        chargeL m e A φ y + fderiv ℝ (fun p => e * χ p) (y.1, y.2.2) (y.2.1, 1) := fun y hy => by
      have k1 := fderiv_time_slice ((hχ' y.1 hy y.2.2).differentiableAt (by simp)) y.2.1
      have k2 : fderiv ℝ χ (y.1, y.2.2) (y.2.1, 1) =
          fderiv ℝ χ (y.1, y.2.2) (y.2.1, 0) + fderiv ℝ χ (y.1, y.2.2) (0, 1) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      have k3 : fderiv ℝ (fun p => e * χ p) (y.1, y.2.2) (y.2.1, 1) =
          e * fderiv ℝ χ (y.1, y.2.2) (y.2.1, 1) := by
        rw [fderiv_const_mul ((hχ' y.1 hy y.2.2).differentiableAt (by simp))]
        rfl
      rw [k3, k2, ← k1, chargeL, chargeL, gaugeA, gaugePhi, inner_add_left]
      ring
    have hvd : ∀ t ∈ I, HasDerivAt v (deriv v t) t := fun t ht => (hv t ht).2.1.hasDerivAt
    have hv2 := (gauge (f := fun p => e * χ p)
      (fun t ht => (h1.contDiffAt hΩ (hmem t ht) (v t) t).of_le (by simp))
      (fun t ht => (contDiffAt_const.mul (hχ' _ (hmem t ht) t)).of_le (by simp))
      (fun t ht => (hv t ht).1) hvd).2.mpr hv
    have hfd : ∀ y : E3 × E3 × ℝ, y.1 ∈ Ω →
        fderiv ℝ (chargeL m e (gaugeA A χ) (gaugePhi φ χ)) y = fderiv ℝ (fun y =>
          chargeL m e A φ y + fderiv ℝ (fun p => e * χ p) (y.1, y.2.2) (y.2.1, 1)) y :=
      fun y hy => Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [(hΩ.preimage continuous_fst).mem_nhds hy] with w hw using hL w hw)
    have hv3 : IsMotion (chargeL m e (gaugeA A χ) (gaugePhi φ χ)) I (fun t => (z t).1) v := by
      intro t ht
      obtain ⟨k1, k2, k3⟩ := hv2 t ht
      refine ⟨k1, k2, ?_⟩
      have k4 : dq (chargeL m e (gaugeA A χ) (gaugePhi φ χ)) ((z t).1, v t, t) = _ :=
        congrArg (fun l : E3 × E3 × ℝ →L[ℝ] ℝ => l.comp (ContinuousLinearMap.inl ℝ E3 (E3 × ℝ)))
          (hfd ((z t).1, v t, t) (hmem t ht))
      rw [k4]
      refine k3.congr_of_eventuallyEq ?_
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [dv, dv, hfd ((z s).1, v s, s) (hmem s hs)]
    have h5 := (hamilton_equations h2 hΩ hI hmem fun t ht => (hv t ht).1).mp hv3
    have h6 : ∀ t ∈ I, legendreMap (chargeL m e (gaugeA A χ) (gaugePhi φ χ)) t ((z t).1, v t) =
        gaugeMap e χ t (z t) := fun t ht => by
      have k1 := congrArg Prod.snd (hform t ht)
      have k2 : (z t).2 = ip (m • v t + e • A ((z t).1, t)) :=
        k1.trans (dv_chargeL m e (v t) (hA' _ (hmem t ht) t) (hφ' _ (hmem t ht) t))
      refine Prod.ext rfl ?_
      refine (dv_chargeL m e (v t)
        ((hA2.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hmem t ht, mem_univ _⟩))
        ((hφ2.differentiableOn (by simp)).differentiableAt
          (hO.mem_nhds ⟨hmem t ht, mem_univ _⟩))).trans ?_
      change _ = (z t).2 + e • ip (gradient (fun y => χ (y, t)) (z t).1)
      rw [k2, gaugeA, smul_add, ← add_assoc, map_add ip (m • v t + e • A ((z t).1, t)),
        map_smul ip e]
    intro t ht
    obtain ⟨k1, k2⟩ := h5 t ht
    beta_reduce at k1 k2
    rw [h6 t ht] at k1 k2
    refine ⟨k1, k2.congr_of_eventuallyEq ?_⟩
    filter_upwards [hI.mem_nhds ht] with s hs using (h6 s hs).symm

end Magnetic

end

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace

/-! ### The sphere with its area form -/

/-- The area form `ω_u(a, b) = det(u, a, b)` of the unit sphere, for `a` and `b` normal to `u`. -/
noncomputable def sphereForm (u a b : E3) : ℝ := ⟪u, cross a b⟫_ℝ

theorem sphereForm_cross {u : E3} (hu : ‖u‖ = 1) (g : E3) {b : E3} (hb : ⟪u, b⟫_ℝ = 0) :
    sphereForm u (cross g u) b = ⟪g, b⟫_ℝ := by
  have h1 : sphereForm u (cross g u) b = ‖u‖ ^ 2 * ⟪g, b⟫_ℝ - ⟪u, g⟫_ℝ * ⟪u, b⟫_ℝ := by
    rw [sphereForm, norm_sq3]
    simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  rw [h1, hu, hb]
  ring

theorem sphereForm_self_cross {u : E3} (hu : ‖u‖ = 1) {a : E3} (ha : ⟪u, a⟫_ℝ = 0) :
    sphereForm u a (cross u a) = ‖a‖ ^ 2 := by
  have h1 : sphereForm u a (cross u a) = ‖u‖ ^ 2 * ‖a‖ ^ 2 - ⟪u, a⟫_ℝ ^ 2 := by
    rw [sphereForm, norm_sq3, norm_sq3]
    simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  rw [h1, hu, ha]
  ring

/-- If `F` is a smooth function near `S²`, the Hamiltonian field of its restriction for the form
`ω_u(a, b) = det(u, a, b)` is `X_F(u) = ∇F(u) × u`.

In Lean: `S²` is the set of the unit vectors `u` of `ℝ³`, and its tangent vectors at `u` are the
vectors normal to `u`. The field is the only tangent vector `a` with `ω_u(a, b) = dF(b)` for all
tangent vectors `b`. -/
@[book "prop:hmec-sphere"]
theorem sphere_field {F : E3 → ℝ} {u : E3} (hu : ‖u‖ = 1) (hF : DifferentiableAt ℝ F u) (a : E3) :
    (⟪u, a⟫_ℝ = 0 ∧ ∀ b, ⟪u, b⟫_ℝ = 0 → sphereForm u a b = fderiv ℝ F u b) ↔
      a = cross (gradient F u) u := by
  have h0 : ⟪u, cross (gradient F u) u⟫_ℝ = 0 := inner_cross_right _ _
  have h1 : ∀ b, ⟪u, b⟫_ℝ = 0 → sphereForm u (cross (gradient F u) u) b = fderiv ℝ F u b := by
    intro b hb
    rw [sphereForm_cross hu _ hb, hF.hasGradientAt.hasFDerivAt.fderiv]
    exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)).symm
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : ⟪u, a - cross (gradient F u) u⟫_ℝ = 0 := by rw [inner_sub_right, h2, h0, sub_zero]
    have h5 := sphereForm_self_cross hu h4
    have h6 : ⟪u, cross u (a - cross (gradient F u) u)⟫_ℝ = 0 := inner_cross_left _ _
    have h7 : sphereForm u (a - cross (gradient F u) u)
        (cross u (a - cross (gradient F u) u)) = 0 := by
      have h8 : ∀ x y z : E3, sphereForm u (x - y) z = sphereForm u x z - sphereForm u y z := by
        intro x y z
        simp only [sphereForm, inner3, cross_zero_apply, cross_one_apply, cross_two_apply,
          PiLp.sub_apply]
        ring
      rw [h8, h3 _ h6, h1 _ h6, sub_self]
    rw [h7] at h5
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5.symm))
  · rintro rfl
    exact ⟨h0, h1⟩

theorem gradient_height (n u : E3) :
    DifferentiableAt ℝ (fun x : E3 => ⟪n, x⟫_ℝ) u ∧ gradient (fun x : E3 => ⟪n, x⟫_ℝ) u = n := by
  have h1 : HasGradientAt (fun x : E3 => ⟪n, x⟫_ℝ) n u := (innerSL ℝ n).hasFDerivAt
  exact ⟨h1.differentiableAt, h1.gradient⟩

/-- Let `n` be a unit vector and `H(u) = n · u`. On `S²` the field is `X_H(u) = n × u`. Its flow
over the time `t` is the rotation about `n` by the angle `t`, counterclockwise as seen from the tip
of `n`.

In Lean: `turn n t` is this rotation. The last part gives its formula, and it says that each
solution `y` with `y(0) = u` on an open interval is the curve `t ↦ turn n t u`. -/
@[book "prop:hmec-sphere"]
theorem sphere_height {n : E3} (hn : ‖n‖ = 1) {u : E3} (hu : ‖u‖ = 1) :
    (∀ a : E3, (⟪u, a⟫_ℝ = 0 ∧ ∀ b, ⟪u, b⟫_ℝ = 0 →
      sphereForm u a b = fderiv ℝ (fun x : E3 => ⟪n, x⟫_ℝ) u b) ↔ a = cross n u) ∧
    (∀ t, ‖turn n t u‖ = 1 ∧ HasDerivAt (fun s => turn n s u) (cross n (turn n t u)) t ∧
      turn n t u = ⟪n, u⟫_ℝ • n + Real.cos t • (u - ⟪n, u⟫_ℝ • n) + Real.sin t • cross n u) ∧
    ∀ (I : Set ℝ) (y : ℝ → E3), IsOpen I → IsPreconnected I → 0 ∈ I → y 0 = u →
      (∀ t ∈ I, HasDerivAt y (cross n (y t)) t) → ∀ t ∈ I, y t = turn n t u := by
  have huniq : ∀ (I : Set ℝ) (y : ℝ → E3), IsOpen I → IsPreconnected I → 0 ∈ I → y 0 = u →
      (∀ t ∈ I, HasDerivAt y (cross n (y t)) t) → ∀ t ∈ I, y t = turn n t u := by
    intro I y hI hc h0 hy0 hy
    exact ode_unique hc (V := fun x => crossL n x) (y := fun t => turn n t u)
      (fun t _ => (crossL n).contDiff.contDiffAt) hI hy (fun t _ => hasDerivAt_turn n u t) h0
      (by rw [hy0, turn_zero])
  refine ⟨fun a => ?_, fun t => ⟨((turn n t).norm_map u).trans hu, hasDerivAt_turn n u t, ?_⟩,
    huniq⟩
  · obtain ⟨h1, h2⟩ := gradient_height n u
    have h3 := sphere_field hu h1 a
    rw [h2] at h3
    exact h3
  · refine (huniq univ (fun t => ⟪n, u⟫_ℝ • n + Real.cos t • (u - ⟪n, u⟫_ℝ • n) +
      Real.sin t • cross n u) isOpen_univ isPreconnected_univ (mem_univ 0) ?_ (fun s _ => ?_) t
      (mem_univ t)).symm
    · rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
    · refine ((((Real.hasDerivAt_cos s).smul_const (u - ⟪n, u⟫_ℝ • n)).const_add
        (⟪n, u⟫_ℝ • n)).add ((Real.hasDerivAt_sin s).smul_const (cross n u))).congr_deriv ?_
      have h1 := cross_cross_self n u
      rw [hn, one_pow, one_smul] at h1
      have h2 : ∀ c : ℝ, cross n (u - c • n) = cross n u := fun c => by vec3
      change _ = cross n (⟪n, u⟫_ℝ • n + Real.cos s • (u - ⟪n, u⟫_ℝ • n) + Real.sin s • cross n u)
      rw [cross_add, cross_add, cross_smul, cross_smul, cross_smul, h1, h2, cross_self, smul_zero,
        zero_add]
      module

/-! ### The area form is not exact -/

/-- The vector with the coordinates `a`, `b`, `c`. -/
noncomputable def vec (a b c : ℝ) : E3 := a • e3 0 + b • e3 1 + c • e3 2

theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := by simp [vec]

theorem vec_one (a b c : ℝ) : vec a b c 1 = b := by simp [vec]

theorem vec_two (a b c : ℝ) : vec a b c 2 = c := by simp [vec]

theorem hasFDerivAt_vec {a b c : ℝ × ℝ → ℝ} {a' b' c' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (ha : HasFDerivAt a a' p) (hb : HasFDerivAt b b' p) (hc : HasFDerivAt c c' p) :
    ∃ D : ℝ × ℝ →L[ℝ] E3, HasFDerivAt (fun q => vec (a q) (b q) (c q)) D p ∧
      ∀ w, D w = vec (a' w) (b' w) (c' w) :=
  ⟨_, ((ha.smul_const (e3 0)).add (hb.smul_const (e3 1))).add (hc.smul_const (e3 2)),
    fun _ => rfl⟩

/-- The point of the unit sphere with the polar angle `p.1` and the longitude `p.2`. -/
noncomputable def sph (p : ℝ × ℝ) : E3 :=
  vec (Real.sin p.1 * Real.cos p.2) (Real.sin p.1 * Real.sin p.2) (Real.cos p.1)

/-- The derivative of `sph` in the polar angle. -/
noncomputable def sph₁ (p : ℝ × ℝ) : E3 :=
  vec (Real.cos p.1 * Real.cos p.2) (Real.cos p.1 * Real.sin p.2) (-Real.sin p.1)

/-- The derivative of `sph` in the longitude. -/
noncomputable def sph₂ (p : ℝ × ℝ) : E3 :=
  vec (-(Real.sin p.1 * Real.sin p.2)) (Real.sin p.1 * Real.cos p.2) 0

/-- The mixed second derivative of `sph`. -/
noncomputable def sph₁₂ (p : ℝ × ℝ) : E3 :=
  vec (-(Real.cos p.1 * Real.sin p.2)) (Real.cos p.1 * Real.cos p.2) 0

theorem norm_sph (p : ℝ × ℝ) : ‖sph p‖ = 1 := by
  have h1 : ‖sph p‖ ^ 2 = 1 := by
    rw [norm_sq3, sph, vec_zero, vec_one, vec_two]
    linear_combination Real.sin p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2 + Real.sin_sq_add_cos_sq p.1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

theorem sphereForm_sph (p : ℝ × ℝ) : sphereForm (sph p) (sph₁ p) (sph₂ p) = Real.sin p.1 := by
  rw [sphereForm, inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  simp only [sph, sph₁, sph₂, vec_zero, vec_one, vec_two]
  linear_combination (Real.sin p.1 ^ 3 + Real.sin p.1 * Real.cos p.1 ^ 2) *
    Real.sin_sq_add_cos_sq p.2 + Real.sin p.1 * Real.sin_sq_add_cos_sq p.1

theorem inner_sph₁ (p : ℝ × ℝ) : ⟪sph p, sph₁ p⟫_ℝ = 0 := by
  rw [inner3]
  simp only [sph, sph₁, vec_zero, vec_one, vec_two]
  linear_combination Real.sin p.1 * Real.cos p.1 * Real.sin_sq_add_cos_sq p.2

theorem inner_sph₂ (p : ℝ × ℝ) : ⟪sph p, sph₂ p⟫_ℝ = 0 := by
  rw [inner3]
  simp only [sph, sph₂, vec_zero, vec_one, vec_two]
  ring

section Angles

variable (p : ℝ × ℝ)

theorem hasFDerivAt_sin₁ :
    HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.1) (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst

theorem hasFDerivAt_cos₁ :
    HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.1) (-Real.sin p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst

theorem hasFDerivAt_sin₂ :
    HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2) (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd

theorem hasFDerivAt_cos₂ :
    HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2) (-Real.sin p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd

theorem hasFDerivAt_sph :
    ∃ D : ℝ × ℝ →L[ℝ] E3, HasFDerivAt sph D p ∧ D (1, 0) = sph₁ p ∧ D (0, 1) = sph₂ p := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_vec ((hasFDerivAt_sin₁ p).mul (hasFDerivAt_cos₂ p))
    ((hasFDerivAt_sin₁ p).mul (hasFDerivAt_sin₂ p)) (hasFDerivAt_cos₁ p)
  refine ⟨D, hD, ?_, ?_⟩
  · rw [h, sph₁]
    congr 1 <;> simp [mul_comm]
  · rw [h, sph₂]
    congr 1 <;> simp

theorem hasFDerivAt_sph₁ :
    ∃ D : ℝ × ℝ →L[ℝ] E3, HasFDerivAt sph₁ D p ∧ D (0, 1) = sph₁₂ p := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_vec ((hasFDerivAt_cos₁ p).mul (hasFDerivAt_cos₂ p))
    ((hasFDerivAt_cos₁ p).mul (hasFDerivAt_sin₂ p)) (hasFDerivAt_sin₁ p).neg
  refine ⟨D, hD, ?_⟩
  rw [h, sph₁₂]
  congr 1 <;> simp

theorem hasFDerivAt_sph₂ :
    ∃ D : ℝ × ℝ →L[ℝ] E3, HasFDerivAt sph₂ D p ∧ D (1, 0) = sph₁₂ p := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_vec ((hasFDerivAt_sin₁ p).mul (hasFDerivAt_sin₂ p)).neg
    ((hasFDerivAt_sin₁ p).mul (hasFDerivAt_cos₂ p)) (hasFDerivAt_const (0 : ℝ) p)
  refine ⟨D, hD, ?_⟩
  rw [h, sph₁₂]
  congr 1 <;> simp [mul_comm]

end Angles

/-- The area form `ω` is not `dα` for any `1`-form `α` on `S²`.

In Lean: `α` is a differentiable `1`-form on an open set `O` that contains the sphere, and
`dα(a, b) = Dα(a)(b) - Dα(b)(a)`. Each `1`-form on `S²` is the restriction of such a form: take the
composition with `u ↦ u/|u|`. The proof is the theorem of Stokes in the two angles of the sphere:
the integral of `dα` is `0`, and the area is `4π`. -/
@[book "prop:hmec-sphere"]
theorem sphere_not_exact {O : Set E3} (hO : IsOpen O) (hS : ∀ u : E3, ‖u‖ = 1 → u ∈ O)
    {α : E3 → E3 →L[ℝ] ℝ} (hα : DifferentiableOn ℝ α O) :
    ¬ ∀ u : E3, ‖u‖ = 1 → ∀ a b, ⟪u, a⟫_ℝ = 0 → ⟪u, b⟫_ℝ = 0 →
      sphereForm u a b = fderiv ℝ α u a b - fderiv ℝ α u b a := by
  intro h
  have hαd : ∀ p, HasFDerivAt α (fderiv ℝ α (sph p)) (sph p) := fun p =>
    (hα.differentiableAt (hO.mem_nhds (hS _ (norm_sph p)))).hasFDerivAt
  -- the two coefficients of the pullback of `α`
  have hQ : ∀ p, ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p => α (sph p) (sph₂ p)) D p ∧
      D (1, 0) = α (sph p) (sph₁₂ p) + fderiv ℝ α (sph p) (sph₁ p) (sph₂ p) := fun p => by
    obtain ⟨D, hD, h1, -⟩ := hasFDerivAt_sph p
    obtain ⟨D₂, hD₂, h2⟩ := hasFDerivAt_sph₂ p
    refine ⟨_, (HasFDerivAt.comp (g := α) p (hαd p) hD).clm_apply hD₂, ?_⟩
    change α (sph p) (D₂ (1, 0)) + fderiv ℝ α (sph p) (D (1, 0)) (sph₂ p) = _
    rw [h1, h2]
  have hP : ∀ p, ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p => -α (sph p) (sph₁ p)) D p ∧
      D (0, 1) = -(α (sph p) (sph₁₂ p) + fderiv ℝ α (sph p) (sph₂ p) (sph₁ p)) := fun p => by
    obtain ⟨D, hD, -, h1⟩ := hasFDerivAt_sph p
    obtain ⟨D₂, hD₂, h2⟩ := hasFDerivAt_sph₁ p
    refine ⟨_, ((HasFDerivAt.comp (g := α) p (hαd p) hD).clm_apply hD₂).neg, ?_⟩
    change -(α (sph p) (D₂ (0, 1)) + fderiv ℝ α (sph p) (D (0, 1)) (sph₁ p)) = _
    rw [h1, h2]
  choose f' hf hf1 using hQ
  choose g' hg hg1 using hP
  have hsum : ∀ p : ℝ × ℝ, f' p (1, 0) + g' p (0, 1) = Real.sin p.1 := fun p => by
    rw [hf1, hg1, ← sphereForm_sph p, h _ (norm_sph p) _ _ (inner_sph₁ p) (inner_sph₂ p)]
    ring
  have key := integral2_divergence_prod_of_hasFDerivAt
    (fun p => α (sph p) (sph₂ p)) (fun p => -α (sph p) (sph₁ p)) f' g' 0 0 Real.pi (2 * Real.pi)
    (fun p _ => (hf p).continuousAt.continuousWithinAt)
    (fun p _ => (hg p).continuousAt.continuousWithinAt) (fun p _ => hf p) (fun p _ => hg p) (by
      simp only [hsum]
      exact ((Real.continuous_sin.comp continuous_fst).continuousOn).integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  simp only [hsum] at key
  have e1 : ∀ x, sph₁ (x, 2 * Real.pi) = sph₁ (x, 0) := fun x => by
    simp only [sph₁, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have e2 : ∀ x, sph (x, 2 * Real.pi) = sph (x, 0) := fun x => by
    simp only [sph, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have e3 : vec 0 0 0 = 0 := by simp [vec]
  have e4 : ∀ y, sph₂ (Real.pi, y) = 0 := fun y => by
    simp only [sph₂, Real.sin_pi, zero_mul, neg_zero, e3]
  have e5 : ∀ y, sph₂ (0, y) = 0 := fun y => by
    simp only [sph₂, Real.sin_zero, zero_mul, neg_zero, e3]
  simp only [e1, e2, e4, e5, map_zero, intervalIntegral.integral_zero, sub_self, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    integral_sin, Real.cos_zero, Real.cos_pi] at key
  have hpi := Real.pi_pos
  linarith

end

end Math3.C8
