/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Determinant
import Math3.C8.Ch02LagrangianMechanics

/-!
# C8: Rotations of the space

This file has no statement of the book. It holds the tools on `SO(3)` that Chapters 5 and 6 use.

* `IsRotation R`: the linear isometry `R` of `ℝ³` has the determinant `1`.
* `det_triple`: the determinant is the triple product of the images of the basis vectors.
* `IsRotation.map_cross`: a rotation keeps the cross product.
* `turn w s`: the rotation `exp(s ŵ)`, where `ŵ y = w × y`.
-/

namespace Math3.C8

open Filter Set Topology
open scoped InnerProductSpace

/-- The basis vector `e_{i+1}` of `ℝ³`. -/
noncomputable abbrev e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The determinant of a linear map of `ℝ³` is the triple product of the images of the basis
vectors. -/
theorem det_triple (D : E3 →L[ℝ] E3) :
    LinearMap.det (D : E3 →ₗ[ℝ] E3) = ⟪D (e3 0), cross (D (e3 1)) (D (e3 2))⟫_ℝ := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have h : ∀ i j, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (D : E3 →ₗ[ℝ] E3) i j = D (e3 j) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  simp only [h]
  rw [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

/-- A linear map of `ℝ³` multiplies each triple product by its determinant. -/
theorem triple_map (D : E3 →L[ℝ] E3) (x y z : E3) :
    ⟪D x, cross (D y) (D z)⟫_ℝ = LinearMap.det (D : E3 →ₗ[ℝ] E3) * ⟪x, cross y z⟫_ℝ := by
  rw [det_triple]
  simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  rw [apply3 D x 0, apply3 D x 1, apply3 D x 2, apply3 D y 0, apply3 D y 1, apply3 D y 2,
    apply3 D z 0, apply3 D z 1, apply3 D z 2]
  ring

/-- A linear isometry of `ℝ³` is a rotation, an element of `SO(3)`, if its determinant is `1`. -/
def IsRotation (R : E3 ≃ₗᵢ[ℝ] E3) : Prop :=
  LinearMap.det ((R.toContinuousLinearEquiv : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = 1

/-- A rotation keeps the cross product. -/
theorem IsRotation.map_cross {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRotation R) (x y : E3) :
    R (cross x y) = cross (R x) (R y) := by
  refine ext_inner_left ℝ fun z => ?_
  obtain ⟨u, rfl⟩ := R.surjective z
  have h := triple_map (R.toContinuousLinearEquiv : E3 →L[ℝ] E3) u x y
  rw [IsRotation] at hR
  rw [hR, one_mul] at h
  rw [R.inner_map_map]
  exact h.symm

theorem norm_exp_cross (w : E3) (s : ℝ) (x : E3) : ‖NormedSpace.exp (s • crossL w) x‖ = ‖x‖ := by
  have h1 : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • crossL w) x)
      (cross w (NormedSpace.exp (r • crossL w) x)) r := fun r =>
    HasFDerivAt.comp_hasDerivAt r (l := fun B : E3 →L[ℝ] E3 => B x)
      (ContinuousLinearMap.apply ℝ E3 x).hasFDerivAt (hasDerivAt_exp_smul_const' (crossL w) r)
  have h2 := eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ
    (f := fun r => ‖NormedSpace.exp (r • crossL w) x‖ ^ 2) (fun r _ => by
      refine (h1 r).norm_sq.congr_deriv ?_
      rw [inner_cross_right, mul_zero]) (mem_univ s) (mem_univ 0)
  simp only [zero_smul, NormedSpace.exp_zero] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The rotation `exp(s ŵ)` about the axis `w`, where `ŵ y = w × y`. -/
noncomputable def turn (w : E3) (s : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨(NormedSpace.exp (s • crossL w) : E3 →L[ℝ] E3).toLinearMap, norm_exp_cross w s⟩ rfl

theorem turn_apply (w : E3) (s : ℝ) (x : E3) : turn w s x = NormedSpace.exp (s • crossL w) x :=
  rfl

theorem turn_zero (w x : E3) : turn w 0 x = x := by
  rw [turn_apply, zero_smul, NormedSpace.exp_zero]
  rfl

/-- The curve `s ↦ exp(s ŵ) x` turns with the angular velocity `w`. -/
theorem hasDerivAt_turn (w x : E3) (s : ℝ) :
    HasDerivAt (fun r => turn w r x) (cross w (turn w s x)) s :=
  HasFDerivAt.comp_hasDerivAt s (l := fun B : E3 →L[ℝ] E3 => B x)
    (ContinuousLinearMap.apply ℝ E3 x).hasFDerivAt (hasDerivAt_exp_smul_const' (crossL w) s)

theorem isRotation_turn (w : E3) (s : ℝ) : IsRotation (turn w s) := by
  have h1 : ∀ r, HasDerivAt (fun r => ⟪turn w r (e3 0), cross (turn w r (e3 1))
      (turn w r (e3 2))⟫_ℝ) 0 r := fun r => by
    refine ((hasDerivAt_turn w _ r).inner ℝ
      (hasDerivAt_cross (hasDerivAt_turn w _ r) (hasDerivAt_turn w _ r))).congr_deriv ?_
    simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply, PiLp.add_apply]
    ring
  have h2 := eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ (fun r _ => h1 r) (mem_univ s)
    (mem_univ 0)
  rw [IsRotation, det_triple]
  refine h2.trans ?_
  rw [turn_zero, turn_zero, turn_zero, inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  simp

end Math3.C8
