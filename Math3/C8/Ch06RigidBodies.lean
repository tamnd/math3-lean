/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Math3.Core
import Math3.C8.Ch01NewtonTwoBody
import Math3.C8.Ch02LagrangianMechanics
import Math3.C8.Rotations
import Math3.C8.Stability

/-!
# C8 Chapter 6: Rigid bodies

The statements of Chapter 6 of C8 Classical Mechanics. The chapter describes the position of a body
with a fixed point by a rotation, with Euler angles and the angular velocity. It defines the inertia
tensor, derives Euler's equations, and studies the motion of the free body: the stable and unstable
axes, the rolling ellipsoid of Poinsot and the quadrature of the middle component. The last part is
about the heavy top, with the integrals of the Lagrange top and the sleeping top.

In Lean the space is `EuclideanSpace ℝ (Fin 3)`, and a rotation is a linear isometry of it with the
determinant `1`. The angular velocity `Ω` of a curve `R(t)` of rotations is given by the derivatives
of the curves `R(t) x`. The indices of the principal moments `I_1`, `I_2`, `I_3` are `0`, `1`, `2`.
-/

namespace Math3.C8

open Filter Set Topology Metric
open scoped ContDiff Manifold InnerProductSpace

/-! ### The positions of a rigid body -/

section Positions

/-- **Definition (rigid body with a fixed point).** A rigid body with the fixed point `0` is a
finite system of points with the masses `m_i > 0` and vectors `b_i ∈ ℝ³`, not all on one line
through `0`. Its positions are `x_i = R b_i` for all `i`, with one rotation `R ∈ SO(3)`. The vector
`b_i` does not depend on the time. In Lean the positions are in `RigidBody.position`. -/
@[book "def:rigb-rigid-body"]
structure RigidBody (ι : Type*) where
  mass : ι → ℝ
  pos : ι → E3
  mass_pos : ∀ i, 0 < mass i
  not_line : ¬ ∃ w : E3, ∀ i, ∃ c : ℝ, pos i = c • w

/-- The place `x_i = R b_i` of the point with the number `i`, when the body has the position `R`. -/
def RigidBody.position {ι : Type*} (B : RigidBody ι) (R : E3 ≃ₗᵢ[ℝ] E3) (i : ι) : E3 := R (B.pos i)

/-- **Definition (body frame and space frame).** The space frame is the fixed orthonormal basis
`e_1, e_2, e_3` of `ℝ³`. The body frame at the position `R` is the basis `R e_1, R e_2, R e_3`,
which turns with the body. If a vector has the components `v` in the space frame, then its
components in the body frame are `Rᵀ v`. The last statement is `bodyFrame_repr`. In Lean `Rᵀ` is the
inverse map `R.symm`. -/
@[book "def:rigb-frames"]
noncomputable def bodyFrame (R : E3 ≃ₗᵢ[ℝ] E3) : OrthonormalBasis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map R

theorem bodyFrame_repr (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : (bodyFrame R).repr v = R.symm v := rfl

/-- Linear isometries that respect the cross product are rotations. -/
theorem isRotation_of_map_cross {R : E3 ≃ₗᵢ[ℝ] E3}
    (h : ∀ x y, R (cross x y) = cross (R x) (R y)) : IsRotation R := by
  rw [IsRotation, det_triple]
  change ⟪R (e3 0), cross (R (e3 1)) (R (e3 2))⟫_ℝ = 1
  rw [← h, R.inner_map_map, inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  simp

theorem IsRotation.trans {R S : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRotation R) (hS : IsRotation S) :
    IsRotation (R.trans S) :=
  isRotation_of_map_cross fun x y => by
    change S (R (cross x y)) = cross (S (R x)) (S (R y))
    rw [hR.map_cross, hS.map_cross]

theorem IsRotation.symm {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRotation R) : IsRotation R.symm :=
  isRotation_of_map_cross fun x y => by
    apply R.injective
    rw [hR.map_cross, R.apply_symm_apply, R.apply_symm_apply, R.apply_symm_apply]

/-- The rule `x × (a × b) = ⟨x, b⟩ a - ⟨x, a⟩ b`. -/
theorem cross_cross_apply (x a b : E3) :
    cross x (cross a b) = ⟪x, b⟫_ℝ • a - ⟪x, a⟫_ℝ • b := by vec3

/-- A vector that is orthogonal to `a`, `b` and `a × b ≠ 0` is `0`. -/
theorem eq_zero_of_inner {a b y : E3} (hab : cross a b ≠ 0) (ha : ⟪y, a⟫_ℝ = 0)
    (hb : ⟪y, b⟫_ℝ = 0) (hc : ⟪y, cross a b⟫_ℝ = 0) : y = 0 := by
  have h1 : cross y (cross a b) = 0 := by
    rw [cross_cross_apply, ha, hb, zero_smul, zero_smul, sub_zero]
  have h2 := norm_sq_cross y (cross a b)
  rw [h1, hc, norm_zero] at h2
  have h3 : ‖y‖ ^ 2 * ‖cross a b‖ ^ 2 = 0 := by linear_combination -h2
  have h4 : ‖cross a b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h3).resolve_right h4))

/-- The images of two independent vectors determine a rotation. -/
theorem IsRotation.ext_two {R S : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRotation R) (hS : IsRotation S) {a b : E3}
    (hab : cross a b ≠ 0) (ha : R a = S a) (hb : R b = S b) : R = S := by
  have hc : R (cross a b) = S (cross a b) := by rw [hR.map_cross, hS.map_cross, ha, hb]
  have key : ∀ x y, R y = S y → ⟪S.symm (R x) - x, y⟫_ℝ = 0 := fun x y hy => by
    rw [inner_sub_left, sub_eq_zero, ← S.inner_map_map, S.apply_symm_apply, ← hy, R.inner_map_map]
  refine LinearIsometryEquiv.ext fun x => ?_
  have h := eq_zero_of_inner hab (key x a ha) (key x b hb) (key x _ hc)
  rw [sub_eq_zero] at h
  rw [← S.apply_symm_apply (R x), h]

end Positions

/-! ### Euler angles -/

section Euler

/-- A curve with `y' = w × y` is `exp(s ŵ) y(0)`. -/
theorem eq_turn {w : E3} {y : ℝ → E3} (hy : ∀ s, HasDerivAt y (cross w (y s)) s) (s : ℝ) :
    y s = turn w s (y 0) := by
  have h1 : ∀ r, HasDerivAt (fun r => ‖y r - turn w r (y 0)‖ ^ 2) 0 r := fun r => by
    refine ((hy r).sub (hasDerivAt_turn w (y 0) r)).norm_sq.congr_deriv ?_
    have h2 : cross w (y r) - cross w (turn w r (y 0)) = cross w (y r - turn w r (y 0)) := by
      vec3
    rw [h2]
    change 2 * ⟪y r - turn w r (y 0), cross w (y r - turn w r (y 0))⟫_ℝ = 0
    rw [inner_cross_right, mul_zero]
  have h2 := eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ (fun r _ => h1 r) (mem_univ s)
    (mem_univ 0)
  simp only [turn_zero, sub_self, norm_zero] at h2
  rw [zero_pow two_ne_zero] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

/-- The map `x ↦ x + s n × x + (1 - c) n × (n × x)`. For a unit vector `n` and `c = cos α`,
`s = sin α` it is the rotation about `n` by the angle `α`, by Rodrigues' formula. -/
noncomputable def rodrigues (n : E3) (p : ℝ × ℝ) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 + p.2 • crossL n + (1 - p.1) • (crossL n).comp (crossL n)

theorem rodrigues_apply (n : E3) (p : ℝ × ℝ) (x : E3) :
    rodrigues n p x = x + p.2 • cross n x + (1 - p.1) • cross n (cross n x) := rfl

theorem contDiff_rodrigues (n : E3) : ContDiff ℝ ∞ (rodrigues n) :=
  (contDiff_const.add (contDiff_snd.smul contDiff_const)).add
    ((contDiff_const.sub contDiff_fst).smul contDiff_const)

theorem turn_eq_rodrigues {n : E3} (hn : ‖n‖ = 1) (α : ℝ) (x : E3) :
    turn n α x = rodrigues n (Real.cos α, Real.sin α) x := by
  have h1 : ∀ s, HasDerivAt (fun s => rodrigues n (Real.cos s, Real.sin s) x)
      (cross n (rodrigues n (Real.cos s, Real.sin s) x)) s := fun s => by
    have h2 : HasDerivAt (fun s => x + Real.sin s • cross n x
        + (1 - Real.cos s) • cross n (cross n x)) (Real.cos s • cross n x
          + (- -Real.sin s) • cross n (cross n x)) s :=
      (((Real.hasDerivAt_sin s).smul_const (cross n x)).const_add x).add
        (((Real.hasDerivAt_cos s).const_sub 1).smul_const _)
    refine h2.congr_deriv ?_
    have h3 : cross n (cross n (cross n x)) = -cross n x := by
      rw [cross_cross_self n (cross n x), inner_cross_left, hn, zero_smul, one_pow, one_smul,
        zero_sub]
    have h4 : cross n (rodrigues n (Real.cos s, Real.sin s) x) = cross n x
        + Real.sin s • cross n (cross n x) + (1 - Real.cos s) • cross n (cross n (cross n x)) := by
      rw [rodrigues_apply, cross_add, cross_add, cross_smul, cross_smul]
    rw [h4, h3, neg_neg]
    module
  have h2 := eq_turn h1 α
  rw [h2]
  congr 1
  rw [rodrigues_apply, Real.cos_zero, Real.sin_zero, zero_smul, sub_self, zero_smul, add_zero,
    add_zero]

/-- The first axis `e_1`. -/
noncomputable def ax1 : E3 := !₂[1, 0, 0]

/-- The third axis `e_3`. -/
noncomputable def ax3 : E3 := !₂[0, 0, 1]

theorem norm_ax1 : ‖ax1‖ = 1 := by
  have h : ‖ax1‖ ^ 2 = 1 := by
    rw [norm_sq3]
    change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem norm_ax3 : ‖ax3‖ = 1 := by
  have h : ‖ax3‖ ^ 2 = 1 := by
    rw [norm_sq3]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem rodrigues_ax3 (p : ℝ × ℝ) (x : E3) :
    rodrigues ax3 p x = !₂[p.1 * x 0 - p.2 * x 1, p.2 * x 0 + p.1 * x 1, x 2] := by
  rw [rodrigues_apply]
  refine ext3 ?_ ?_ ?_
  · change x 0 + p.2 * (0 * x 2 - 1 * x 1) + (1 - p.1) * (0 * (0 * x 1 - 0 * x 0)
      - 1 * (1 * x 0 - 0 * x 2)) = p.1 * x 0 - p.2 * x 1
    ring
  · change x 1 + p.2 * (1 * x 0 - 0 * x 2) + (1 - p.1) * (1 * (0 * x 2 - 1 * x 1)
      - 0 * (0 * x 1 - 0 * x 0)) = p.2 * x 0 + p.1 * x 1
    ring
  · change x 2 + p.2 * (0 * x 1 - 0 * x 0) + (1 - p.1) * (0 * (1 * x 0 - 0 * x 2)
      - 0 * (0 * x 2 - 1 * x 1)) = x 2
    ring

theorem rodrigues_ax1 (p : ℝ × ℝ) (x : E3) :
    rodrigues ax1 p x = !₂[x 0, p.1 * x 1 - p.2 * x 2, p.2 * x 1 + p.1 * x 2] := by
  rw [rodrigues_apply]
  refine ext3 ?_ ?_ ?_
  · change x 0 + p.2 * (0 * x 2 - 0 * x 1) + (1 - p.1) * (0 * (1 * x 1 - 0 * x 0)
      - 0 * (0 * x 0 - 1 * x 2)) = x 0
    ring
  · change x 1 + p.2 * (0 * x 0 - 1 * x 2) + (1 - p.1) * (0 * (0 * x 2 - 0 * x 1)
      - 1 * (1 * x 1 - 0 * x 0)) = p.1 * x 1 - p.2 * x 2
    ring
  · change x 2 + p.2 * (1 * x 1 - 0 * x 0) + (1 - p.1) * (1 * (0 * x 0 - 1 * x 2)
      - 0 * (0 * x 2 - 0 * x 1)) = p.2 * x 1 + p.1 * x 2
    ring

/-- The rotation `R(e_3, φ) R(e_1, θ) R(e_3, ψ)`. -/
noncomputable def eulerRotation (φ θ ψ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  ((turn ax3 ψ).trans (turn ax1 θ)).trans (turn ax3 φ)

/-- **Definition (Euler angles).** The Euler angles `φ, θ, ψ` of a rotation are numbers with
`0 ≤ θ ≤ π` and `R = R(e_3, φ) R(e_1, θ) R(e_3, ψ)`. -/
@[book "def:rigb-euler-angles"]
def IsEulerAngles (R : E3 ≃ₗᵢ[ℝ] E3) (φ θ ψ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ Real.pi ∧ R = eulerRotation φ θ ψ

theorem isRotation_eulerRotation (φ θ ψ : ℝ) : IsRotation (eulerRotation φ θ ψ) :=
  ((isRotation_turn _ _).trans (isRotation_turn _ _)).trans (isRotation_turn _ _)

/-- The formula for Euler angles, with the points `(cos φ, sin φ)` and `(cos ψ, sin ψ)` of the
circle in place of the angles `φ` and `ψ`. -/
noncomputable def eulerMap (p : (ℝ × ℝ) × ℝ × (ℝ × ℝ)) : E3 →L[ℝ] E3 :=
  (rodrigues ax3 p.1).comp
    ((rodrigues ax1 (Real.cos p.2.1, Real.sin p.2.1)).comp (rodrigues ax3 p.2.2))

theorem contDiff_eulerMap : ContDiff ℝ ∞ eulerMap := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => (Real.cos p.2.1, Real.sin p.2.1) :=
    (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))
  exact ((contDiff_rodrigues ax3).comp contDiff_fst).clm_comp
    (((contDiff_rodrigues ax1).comp h1).clm_comp
      ((contDiff_rodrigues ax3).comp (contDiff_snd.comp contDiff_snd)))

theorem eulerMap_apply (a b : ℝ × ℝ) (θ : ℝ) (x : E3) : eulerMap (a, θ, b) x
    = !₂[a.1 * (b.1 * x 0 - b.2 * x 1)
          - a.2 * (Real.cos θ * (b.2 * x 0 + b.1 * x 1) - Real.sin θ * x 2),
        a.2 * (b.1 * x 0 - b.2 * x 1)
          + a.1 * (Real.cos θ * (b.2 * x 0 + b.1 * x 1) - Real.sin θ * x 2),
        Real.sin θ * (b.2 * x 0 + b.1 * x 1) + Real.cos θ * x 2] := by
  change rodrigues ax3 a (rodrigues ax1 (Real.cos θ, Real.sin θ) (rodrigues ax3 b x)) = _
  rw [rodrigues_ax3 b, rodrigues_ax1, rodrigues_ax3]
  rfl

theorem eulerRotation_eq (φ θ ψ : ℝ) (x : E3) : eulerRotation φ θ ψ x
    = eulerMap ((Real.cos φ, Real.sin φ), θ, (Real.cos ψ, Real.sin ψ)) x := by
  change turn ax3 φ (turn ax1 θ (turn ax3 ψ x)) = _
  rw [turn_eq_rodrigues norm_ax3, turn_eq_rodrigues norm_ax1, turn_eq_rodrigues norm_ax3]
  rfl

/-- The inverse of the formula for Euler angles, by the entries of the matrix. -/
noncomputable def eulerInv (A : E3 →L[ℝ] E3) : (ℝ × ℝ) × ℝ × (ℝ × ℝ) :=
  ((-(A ax3 1) / √(A ax3 0 ^ 2 + A ax3 1 ^ 2), A ax3 0 / √(A ax3 0 ^ 2 + A ax3 1 ^ 2)),
    Real.arccos (A ax3 2),
    (A !₂[0, 1, 0] 2 / √(A ax1 2 ^ 2 + A !₂[0, 1, 0] 2 ^ 2),
      A ax1 2 / √(A ax1 2 ^ 2 + A !₂[0, 1, 0] 2 ^ 2)))

/-- The linear maps on which `eulerInv` is smooth. -/
def eulerDomain : Set (E3 →L[ℝ] E3) :=
  {A | 0 < A ax3 0 ^ 2 + A ax3 1 ^ 2 ∧ 0 < A ax1 2 ^ 2 + A !₂[0, 1, 0] 2 ^ 2 ∧
    -1 < A ax3 2 ∧ A ax3 2 < 1}

theorem contDiff_entry (x : E3) (i : Fin 3) : ContDiff ℝ ∞ fun A : E3 →L[ℝ] E3 => A x i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp (ContinuousLinearMap.apply ℝ E3 x).contDiff

theorem isOpen_eulerDomain : IsOpen eulerDomain := by
  have h := fun (x : E3) (i : Fin 3) => (contDiff_entry x i).continuous
  have h1 : IsOpen {A : E3 →L[ℝ] E3 | 0 < A ax3 0 ^ 2 + A ax3 1 ^ 2} :=
    isOpen_lt continuous_const (((h ax3 0).pow 2).add ((h ax3 1).pow 2))
  have h2 : IsOpen {A : E3 →L[ℝ] E3 | 0 < A ax1 2 ^ 2 + A !₂[0, 1, 0] 2 ^ 2} :=
    isOpen_lt continuous_const (((h ax1 2).pow 2).add ((h !₂[0, 1, 0] 2).pow 2))
  have h3 : IsOpen {A : E3 →L[ℝ] E3 | -1 < A ax3 2} := isOpen_lt continuous_const (h ax3 2)
  have h4 : IsOpen {A : E3 →L[ℝ] E3 | A ax3 2 < 1} := isOpen_lt (h ax3 2) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem contDiffOn_eulerInv : ContDiffOn ℝ ∞ eulerInv eulerDomain := by
  rintro A ⟨h1, h2, h3, h4⟩
  have h := fun (x : E3) (i : Fin 3) => (contDiff_entry x i).contDiffAt (x := A)
  have s1 : ContDiffAt ℝ ∞ (fun A : E3 →L[ℝ] E3 => √(A ax3 0 ^ 2 + A ax3 1 ^ 2)) A :=
    (((h ax3 0).pow 2).add ((h ax3 1).pow 2)).sqrt h1.ne'
  have s2 : ContDiffAt ℝ ∞ (fun A : E3 →L[ℝ] E3 => √(A ax1 2 ^ 2 + A !₂[0, 1, 0] 2 ^ 2)) A :=
    (((h ax1 2).pow 2).add ((h !₂[0, 1, 0] 2).pow 2)).sqrt h2.ne'
  have n1 := (Real.sqrt_pos.mpr h1).ne'
  have n2 := (Real.sqrt_pos.mpr h2).ne'
  have s3 : ContDiffAt ℝ ∞ (fun A : E3 →L[ℝ] E3 => Real.arccos (A ax3 2)) A :=
    ContDiffAt.comp A (g := Real.arccos) (f := fun A : E3 →L[ℝ] E3 => A ax3 2)
      (Real.contDiffAt_arccos h3.ne' h4.ne) (h ax3 2)
  exact (((((h ax3 1).neg).div s1 n1).prodMk ((h ax3 0).div s1 n1)).prodMk
    (s3.prodMk (((h !₂[0, 1, 0] 2).div s2 n2).prodMk ((h ax1 2).div s2 n2)))).contDiffWithinAt

theorem eulerMap_ax3 (a b : ℝ × ℝ) (θ : ℝ) :
    eulerMap (a, θ, b) ax3 = !₂[Real.sin θ * a.2, -(Real.sin θ * a.1), Real.cos θ] := by
  rw [eulerMap_apply]
  refine ext3 ?_ ?_ ?_
  · change a.1 * (b.1 * 0 - b.2 * 0) - a.2 * (Real.cos θ * (b.2 * 0 + b.1 * 0) - Real.sin θ * 1)
      = Real.sin θ * a.2
    ring
  · change a.2 * (b.1 * 0 - b.2 * 0) + a.1 * (Real.cos θ * (b.2 * 0 + b.1 * 0) - Real.sin θ * 1)
      = -(Real.sin θ * a.1)
    ring
  · change Real.sin θ * (b.2 * 0 + b.1 * 0) + Real.cos θ * 1 = Real.cos θ
    ring

theorem eulerMap_row (a b : ℝ × ℝ) (θ : ℝ) : eulerMap (a, θ, b) ax1 2 = Real.sin θ * b.2 ∧
    eulerMap (a, θ, b) !₂[0, 1, 0] 2 = Real.sin θ * b.1 := by
  rw [eulerMap_apply, eulerMap_apply]
  constructor
  · change Real.sin θ * (b.2 * 1 + b.1 * 0) + Real.cos θ * 0 = Real.sin θ * b.2
    ring
  · change Real.sin θ * (b.2 * 0 + b.1 * 1) + Real.cos θ * 0 = Real.sin θ * b.1
    ring

/-- On the circle times `(0, π)` times the circle, `eulerInv` is a left inverse. -/
theorem eulerInv_eulerMap {a b : ℝ × ℝ} {θ : ℝ} (ha : a.1 ^ 2 + a.2 ^ 2 = 1)
    (hb : b.1 ^ 2 + b.2 ^ 2 = 1) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    eulerMap (a, θ, b) ∈ eulerDomain ∧ eulerInv (eulerMap (a, θ, b)) = (a, θ, b) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 : eulerMap (a, θ, b) ax3 0 = Real.sin θ * a.2 := by
    rw [eulerMap_ax3]
    rfl
  have h2 : eulerMap (a, θ, b) ax3 1 = -(Real.sin θ * a.1) := by
    rw [eulerMap_ax3]
    rfl
  have h3 : eulerMap (a, θ, b) ax3 2 = Real.cos θ := by
    rw [eulerMap_ax3]
    rfl
  obtain ⟨h4, h5⟩ := eulerMap_row a b θ
  have e1 : (Real.sin θ * a.2) ^ 2 + (-(Real.sin θ * a.1)) ^ 2 = Real.sin θ ^ 2 := by
    linear_combination Real.sin θ ^ 2 * ha
  have e2 : (Real.sin θ * b.2) ^ 2 + (Real.sin θ * b.1) ^ 2 = Real.sin θ ^ 2 := by
    linear_combination Real.sin θ ^ 2 * hb
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, h2, e1]
      positivity
    · rw [h4, h5, e2]
      positivity
    · rw [h3, ← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    · rw [h3, ← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
  · rw [eulerInv, h1, h2, h3, h4, h5, e1, e2, Real.sqrt_sq hs.le, Real.arccos_cos h0.le hπ.le,
      neg_neg, mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne',
      mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne']

theorem eulerRotation_ax3 (φ θ ψ : ℝ) : eulerRotation φ θ ψ ax3
    = !₂[Real.sin θ * Real.sin φ, -(Real.sin θ * Real.cos φ), Real.cos θ] := by
  rw [eulerRotation_eq, eulerMap_ax3]

/-- A rotation that does not map `e_3` to `±e_3` has Euler angles, and they come from
`eulerInv`. -/
theorem exists_eulerAngles {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRotation R) (h1 : R ax3 ≠ ax3)
    (h2 : R ax3 ≠ -ax3) : ∃ φ θ ψ : ℝ, 0 < θ ∧ θ < Real.pi ∧ R = eulerRotation φ θ ψ := by
  obtain ⟨n, hn⟩ : ∃ n, n = R.symm ax3 := ⟨_, rfl⟩
  have hRn : R n = ax3 := by rw [hn, R.apply_symm_apply]
  have hnorm : (R ax3 0) ^ 2 + (R ax3 1) ^ 2 + (R ax3 2) ^ 2 = 1 := by
    rw [← norm_sq3, R.norm_map, norm_ax3, one_pow]
  have hnn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← norm_sq3, hn, R.symm.norm_map, norm_ax3, one_pow]
  have hz : n 2 = R ax3 2 := by
    have h3 : ⟪n, ax3⟫_ℝ = ⟪ax3, R ax3⟫_ℝ := by rw [← R.inner_map_map, hRn]
    rw [inner3, inner3] at h3
    change n 0 * 0 + n 1 * 0 + n 2 * 1 = 0 * _ + 0 * _ + 1 * R ax3 2 at h3
    linarith
  have hpos : 0 < (R ax3 0) ^ 2 + (R ax3 1) ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    have a0 : R ax3 0 = 0 := by nlinarith [sq_nonneg (R ax3 0), sq_nonneg (R ax3 1)]
    have a1 : R ax3 1 = 0 := by nlinarith [sq_nonneg (R ax3 0), sq_nonneg (R ax3 1)]
    have a2 : (R ax3 2 - 1) * (R ax3 2 + 1) = 0 := by
      rw [a0, a1] at hnorm
      linear_combination hnorm
    rcases mul_eq_zero.mp a2 with h | h
    · exact h1 (ext3 a0 a1 (sub_eq_zero.mp h))
    · refine h2 (ext3 (a0.trans neg_zero.symm) (a1.trans neg_zero.symm) ?_)
      exact eq_neg_of_add_eq_zero_left h
  have hz1 : -1 ≤ R ax3 2 := by nlinarith
  have hz2 : R ax3 2 ≤ 1 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos (R ax3 2) := ⟨_, rfl⟩
  have hcos : Real.cos θ = R ax3 2 := by rw [hθ, Real.cos_arccos hz1 hz2]
  have hθ0 : 0 ≤ θ := hθ ▸ Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := hθ ▸ Real.arccos_le_pi _
  have hsin : Real.sin θ ^ 2 = (R ax3 0) ^ 2 + (R ax3 1) ^ 2 := by
    rw [Real.sin_sq, hcos]
    linear_combination -hnorm
  have hs0 : 0 < Real.sin θ := by
    refine lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ) fun h0 => ?_
    rw [← h0] at hsin
    exact hpos.ne (by linear_combination hsin)
  have hθ0' : 0 < θ := lt_of_le_of_ne hθ0 fun h0 => by
    rw [← h0, Real.sin_zero] at hs0
    exact lt_irrefl _ hs0
  have hθπ' : θ < Real.pi := lt_of_le_of_ne hθπ fun h0 => by
    rw [h0, Real.sin_pi] at hs0
    exact lt_irrefl _ hs0
  obtain ⟨φ, hφ1, hφ2⟩ := exists_cos_sin (c := -(R ax3 1) / Real.sin θ) (s := R ax3 0 / Real.sin θ)
    (by
      rw [div_pow, div_pow, ← add_div, hsin, neg_sq, add_comm, div_self hpos.ne'])
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_cos_sin (c := n 1 / Real.sin θ) (s := n 0 / Real.sin θ) (by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hsin]
    rw [hz] at hnn
    linear_combination hnn - hnorm)
  rw [div_eq_iff hs0.ne'] at hφ1 hφ2 hψ1 hψ2
  refine ⟨φ, θ, ψ, hθ0', hθπ', ?_⟩
  have e1 : R ax3 = eulerRotation φ θ ψ ax3 := by
    rw [eulerRotation_ax3]
    refine ext3 ?_ ?_ ?_
    · change R ax3 0 = Real.sin θ * Real.sin φ
      rw [hφ2, mul_comm]
    · change R ax3 1 = -(Real.sin θ * Real.cos φ)
      linear_combination -hφ1
    · exact hcos.symm
  have e2 : R n = eulerRotation φ θ ψ n := by
    rw [hRn, eulerRotation_eq, eulerMap_apply]
    have hc := Real.sin_sq_add_cos_sq ψ
    have hc' := Real.sin_sq_add_cos_sq θ
    have h5 : Real.cos ψ * n 0 - Real.sin ψ * n 1 = 0 := by rw [hψ1, hψ2]; ring
    have h6 : Real.sin ψ * n 0 + Real.cos ψ * n 1 = Real.sin θ := by
      rw [hψ1, hψ2]
      linear_combination Real.sin θ * hc
    refine ext3 ?_ ?_ ?_
    · change 0 = Real.cos φ * (Real.cos ψ * n 0 - Real.sin ψ * n 1) - Real.sin φ
        * (Real.cos θ * (Real.sin ψ * n 0 + Real.cos ψ * n 1) - Real.sin θ * n 2)
      rw [h5, h6, hz, hcos]
      ring
    · change 0 = Real.sin φ * (Real.cos ψ * n 0 - Real.sin ψ * n 1) + Real.cos φ
        * (Real.cos θ * (Real.sin ψ * n 0 + Real.cos ψ * n 1) - Real.sin θ * n 2)
      rw [h5, h6, hz, hcos]
      ring
    · change 1 = Real.sin θ * (Real.sin ψ * n 0 + Real.cos ψ * n 1) + Real.cos θ * n 2
      rw [h6, hz, ← hcos]
      linear_combination -hc'
  refine hR.ext_two (isRotation_eulerRotation φ θ ψ) (a := ax3) (b := n) (fun h0 => ?_) e1 e2
  have a0 : cross ax3 n 0 = 0 := by rw [h0]; rfl
  have a1 : cross ax3 n 1 = 0 := by rw [h0]; rfl
  change 0 * n 2 - 1 * n 1 = 0 at a0
  change 1 * n 0 - 0 * n 2 = 0 at a1
  have b0 : n 0 = 0 := by linarith
  have b1 : n 1 = 0 := by linarith
  rw [b0, b1, hz] at hnn
  exact hpos.ne' (by linear_combination hnorm - hnn)

/-- **Proposition (where Euler angles are coordinates).** Let `C_+` and `C_-` be the sets of all
`R ∈ SO(3)` with `R e_3 = e_3` and with `R e_3 = -e_3`. They are two circles. The formula for Euler
angles gives a diffeomorphism of `S¹ × (0, π) × S¹` onto `SO(3)` without `C_+` and `C_-`. In Lean:
1. `C_+` holds exactly the rotations about `e_3`, and `C_-` exactly these followed by the half turn
about `e_1`. Two angles give the same rotation exactly when they are the same point of the circle.
2. `S¹` is the unit circle of `ℝ²`. The formula is the restriction of a smooth map `eulerMap` with
values in the linear maps. The inverse is the restriction of a map `eulerInv` that is smooth on an
open set of linear maps, and this set holds all rotations outside `C_+` and `C_-`. -/
@[book "prop:rigb-euler-chart"]
theorem euler_chart :
    (∀ R : E3 ≃ₗᵢ[ℝ] E3, IsRotation R → (R ax3 = ax3 ↔ ∃ α, R = turn ax3 α)) ∧
    (∀ R : E3 ≃ₗᵢ[ℝ] E3, IsRotation R →
      (R ax3 = -ax3 ↔ ∃ α, R = (turn ax3 α).trans (turn ax1 Real.pi))) ∧
    (∀ α β, turn ax3 α = turn ax3 β ↔ Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β) ∧
    ContDiff ℝ ∞ eulerMap ∧ IsOpen eulerDomain ∧ ContDiffOn ℝ ∞ eulerInv eulerDomain ∧
    (∀ (φ θ ψ : ℝ) (x : E3), eulerRotation φ θ ψ x
      = eulerMap ((Real.cos φ, Real.sin φ), θ, (Real.cos ψ, Real.sin ψ)) x) ∧
    (∀ (a b : ℝ × ℝ) (θ : ℝ), a.1 ^ 2 + a.2 ^ 2 = 1 → b.1 ^ 2 + b.2 ^ 2 = 1 → 0 < θ → θ < Real.pi →
      eulerMap (a, θ, b) ∈ eulerDomain ∧ eulerInv (eulerMap (a, θ, b)) = (a, θ, b) ∧
      ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRotation R ∧ R ax3 ≠ ax3 ∧ R ax3 ≠ -ax3 ∧
        ∀ x, R x = eulerMap (a, θ, b) x) ∧
    ∀ R : E3 ≃ₗᵢ[ℝ] E3, IsRotation R → R ax3 ≠ ax3 → R ax3 ≠ -ax3 →
      ∃ (a b : ℝ × ℝ) (θ : ℝ), a.1 ^ 2 + a.2 ^ 2 = 1 ∧ b.1 ^ 2 + b.2 ^ 2 = 1 ∧ 0 < θ ∧
        θ < Real.pi ∧ eulerInv (R.toContinuousLinearEquiv : E3 →L[ℝ] E3) = (a, θ, b) ∧
        ∀ x, R x = eulerMap (a, θ, b) x := by
  have hfix : ∀ α, turn ax3 α ax3 = ax3 := fun α => by
    rw [turn_eq_rodrigues norm_ax3, rodrigues_ax3]
    refine ext3 ?_ ?_ rfl
    · change Real.cos α * 0 - Real.sin α * 0 = 0
      ring
    · change Real.sin α * 0 + Real.cos α * 0 = 0
      ring
  have hax1 : ∀ α, turn ax3 α ax1 = !₂[Real.cos α, Real.sin α, 0] := fun α => by
    rw [turn_eq_rodrigues norm_ax3, rodrigues_ax3]
    refine ext3 ?_ ?_ rfl
    · change Real.cos α * 1 - Real.sin α * 0 = Real.cos α
      ring
    · change Real.sin α * 1 + Real.cos α * 0 = Real.sin α
      ring
  have hπ : turn ax1 Real.pi ax3 = -ax3 := by
    rw [turn_eq_rodrigues norm_ax1, rodrigues_ax1, Real.cos_pi, Real.sin_pi]
    refine ext3 ?_ ?_ ?_
    · change (0 : ℝ) = -0
      ring
    · change (-1 : ℝ) * 0 - 0 * 1 = -0
      ring
    · change (0 : ℝ) * 0 + -1 * 1 = -1
      ring
  have hne : cross ax3 ax1 ≠ 0 := fun h0 => by
    have h1 : cross ax3 ax1 1 = 0 := by rw [h0]; rfl
    change (1 : ℝ) * 1 - 0 * 0 = 0 at h1
    norm_num at h1
  have hplus : ∀ R : E3 ≃ₗᵢ[ℝ] E3, IsRotation R → (R ax3 = ax3 ↔ ∃ α, R = turn ax3 α) := by
    intro R hR
    refine ⟨fun h => ?_, fun ⟨α, h⟩ => by rw [h, hfix]⟩
    have h2 : R ax1 2 = 0 := by
      have h3 : ⟪R ax1, R ax3⟫_ℝ = ⟪ax1, ax3⟫_ℝ := R.inner_map_map _ _
      rw [h, inner3, inner3] at h3
      change R ax1 0 * 0 + R ax1 1 * 0 + R ax1 2 * 1 = 1 * 0 + 0 * 0 + 0 * 1 at h3
      linarith
    have h3 : (R ax1 0) ^ 2 + (R ax1 1) ^ 2 = 1 := by
      have h4 : (R ax1 0) ^ 2 + (R ax1 1) ^ 2 + (R ax1 2) ^ 2 = 1 := by
        rw [← norm_sq3, R.norm_map, norm_ax1, one_pow]
      rw [h2] at h4
      linear_combination h4
    obtain ⟨α, h4, h5⟩ := exists_cos_sin h3
    refine ⟨α, hR.ext_two (isRotation_turn _ _) hne (h.trans (hfix α).symm) ?_⟩
    rw [hax1]
    exact ext3 h4 h5 h2
  refine ⟨hplus, fun R hR => ⟨fun h => ?_, fun ⟨α, h⟩ => ?_⟩, fun α β => ⟨fun h => ?_, fun h => ?_⟩,
    contDiff_eulerMap, isOpen_eulerDomain, contDiffOn_eulerInv, eulerRotation_eq,
    fun a b θ ha hb h0 h1 => ?_, fun R hR h1 h2 => ?_⟩
  · obtain ⟨α, hα⟩ := (hplus (R.trans (turn ax1 Real.pi).symm)
      (hR.trans (isRotation_turn _ _).symm)).mp (by
        change (turn ax1 Real.pi).symm (R ax3) = ax3
        rw [h, ← hπ, LinearIsometryEquiv.symm_apply_apply])
    refine ⟨α, LinearIsometryEquiv.ext fun x => ?_⟩
    rw [← hα]
    exact ((turn ax1 Real.pi).apply_symm_apply (R x)).symm
  · rw [h]
    change turn ax1 Real.pi (turn ax3 α ax3) = -ax3
    rw [hfix, hπ]
  · have h1 : turn ax3 α ax1 = turn ax3 β ax1 := by rw [h]
    rw [hax1, hax1] at h1
    exact ⟨congrArg (fun x : E3 => x 0) h1, congrArg (fun x : E3 => x 1) h1⟩
  · refine LinearIsometryEquiv.ext fun x => ?_
    rw [turn_eq_rodrigues norm_ax3, turn_eq_rodrigues norm_ax3, h.1, h.2]
  · obtain ⟨h2, h3⟩ := eulerInv_eulerMap ha hb h0 h1
    refine ⟨h2, h3, ?_⟩
    obtain ⟨φ, hφ1, hφ2⟩ := exists_cos_sin ha
    obtain ⟨ψ, hψ1, hψ2⟩ := exists_cos_sin hb
    have h4 : ∀ x, eulerRotation φ θ ψ x = eulerMap (a, θ, b) x := fun x => by
      rw [eulerRotation_eq, ← hφ1, ← hφ2, ← hψ1, ← hψ2]
    have h5 : eulerRotation φ θ ψ ax3 2 = Real.cos θ := by
      rw [eulerRotation_ax3]
      rfl
    refine ⟨_, isRotation_eulerRotation φ θ ψ, fun h6 => ?_, fun h6 => ?_, h4⟩
    · rw [h6] at h5
      have h7 : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
      exact h7.ne h5.symm
    · rw [h6] at h5
      have h7 : -1 < Real.cos θ := by
        rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
      exact h7.ne h5
  · obtain ⟨φ, θ, ψ, h3, h4, h5⟩ := exists_eulerAngles hR h1 h2
    have ha := Real.cos_sq_add_sin_sq φ
    have hb := Real.cos_sq_add_sin_sq ψ
    refine ⟨(Real.cos φ, Real.sin φ), (Real.cos ψ, Real.sin ψ), θ, ha, hb, h3, h4, ?_,
      fun x => by rw [h5, eulerRotation_eq]⟩
    have h6 : (R.toContinuousLinearEquiv : E3 →L[ℝ] E3)
        = eulerMap ((Real.cos φ, Real.sin φ), θ, (Real.cos ψ, Real.sin ψ)) :=
      ContinuousLinearMap.ext fun x => (congrArg (fun S : E3 ≃ₗᵢ[ℝ] E3 => S x) h5).trans
        (eulerRotation_eq φ θ ψ x)
    rw [h6]
    exact (eulerInv_eulerMap ha hb h3 h4).2

end Euler

/-! ### The angular velocity -/

section Velocity

/-- A linear map of `ℝ³` is determined by the images of the basis vectors. -/
theorem lin3 (D : E3 →L[ℝ] E3) (x : E3) :
    D x = x 0 • D (e3 0) + x 1 • D (e3 1) + x 2 • D (e3 2) := by
  have h : x = x 0 • e3 0 + x 1 • e3 1 + x 2 • e3 2 := by
    refine ext3 ?_ ?_ ?_ <;> simp
  calc D x = D (x 0 • e3 0 + x 1 • e3 1 + x 2 • e3 2) := congrArg D h
    _ = _ := by rw [map_add, map_add, map_smul, map_smul, map_smul]

theorem inner_e3 (i : Fin 3) (x : E3) : ⟪e3 i, x⟫_ℝ = x i := by
  rw [e3, EuclideanSpace.inner_single_left]
  simp

/-- The vector `w` of a skew map `D = ŵ`. -/
noncomputable def axisOf (D : E3 → E3) : E3 := !₂[D (e3 1) 2, D (e3 2) 0, D (e3 0) 1]

/-- A skew map is the cross product with a vector. -/
theorem skew_eq_cross {D : E3 → E3} (h : ∀ x y, ⟪x, D y⟫_ℝ = -⟪y, D x⟫_ℝ) (x : E3) :
    D x = cross (axisOf D) x := by
  have h1 : ∀ i x, D x i = -(x 0 * D (e3 i) 0 + x 1 * D (e3 i) 1 + x 2 * D (e3 i) 2) :=
    fun i x => by rw [← inner_e3 i, h, inner3]
  have h2 : ∀ i j, D (e3 j) i = -D (e3 i) j := fun i j => by
    rw [← inner_e3 i, h, inner_e3]
  have h3 : ∀ i, D (e3 i) i = 0 := fun i => by linarith [h2 i i]
  refine ext3 ?_ ?_ ?_
  · change _ = D (e3 2) 0 * x 2 - D (e3 0) 1 * x 1
    rw [h1, h3, h2 0 2]
    ring
  · change _ = D (e3 0) 1 * x 0 - D (e3 1) 2 * x 2
    rw [h1, h3, h2 1 0]
    ring
  · change _ = D (e3 1) 2 * x 1 - D (e3 2) 0 * x 0
    rw [h1, h3, h2 2 1]
    ring

/-- The vector `w` is determined by the map `x ↦ w × x`. -/
theorem cross_left_injective {w w' : E3} (h : ∀ x, cross w x = cross w' x) : w = w' := by
  have h1 := congrArg (fun y : E3 => y 1) (h !₂[1, 0, 0])
  have h2 := congrArg (fun y : E3 => y 2) (h !₂[1, 0, 0])
  have h3 := congrArg (fun y : E3 => y 2) (h !₂[0, 1, 0])
  change w 2 * 1 - w 0 * 0 = w' 2 * 1 - w' 0 * 0 at h1
  change w 0 * 0 - w 1 * 1 = w' 0 * 0 - w' 1 * 1 at h2
  change w 0 * 1 - w 1 * 0 = w' 0 * 1 - w' 1 * 0 at h3
  exact ext3 (by linarith) (by linarith) (by linarith)

/-- The derivative of a curve of rotations is skew after the turn back. -/
theorem skew_of_curve {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {D : E3 → E3} {t : ℝ}
    (h : ∀ x, HasDerivAt (fun s => R s x) (D x) t) (x y : E3) :
    ⟪x, (R t).symm (D y)⟫_ℝ = -⟪y, (R t).symm (D x)⟫_ℝ := by
  have h1 := (h x).inner ℝ (h y)
  have h2 : (fun s => ⟪R s x, R s y⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ :=
    funext fun s => (R s).inner_map_map x y
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const t _)
  rw [← (R t).inner_map_map x, ← (R t).inner_map_map y, (R t).apply_symm_apply,
    (R t).apply_symm_apply, real_inner_comm (D x) (R t y)]
  linarith

/-- **Definition (angular velocity).** The vector `Ω` with `R' = R Ω̂` is the angular velocity in
the body, and `Ω_s = R Ω` is the angular velocity in space. Here `Ω̂ x = Ω × x`. In Lean the
equation is the statement that `s ↦ R(s) x` has the derivative `R(t) (Ω × x)` at `t` for each vector
`x`. -/
@[book "def:rigb-angular-velocity"]
def IsAngularVelocity (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (Ω : E3) (t : ℝ) : Prop :=
  ∀ x, HasDerivAt (fun s => R s x) (R t (cross Ω x)) t

theorem exists_angularVelocity {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ}
    (h : ∀ x, DifferentiableAt ℝ (fun s => R s x) t) : ∃ Ω, IsAngularVelocity R Ω t := by
  refine ⟨axisOf fun y => (R t).symm (deriv (fun s => R s y) t), fun x => ?_⟩
  rw [← skew_eq_cross (skew_of_curve fun x => (h x).hasDerivAt) x, (R t).apply_symm_apply]
  exact (h x).hasDerivAt

theorem IsAngularVelocity.unique {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} {Ω Ω' : E3}
    (h : IsAngularVelocity R Ω t) (h' : IsAngularVelocity R Ω' t) : Ω = Ω' :=
  cross_left_injective fun x => (R t).injective ((h x).unique (h' x))

/-- **Proposition (the two angular velocities).** Let `R(t) ∈ SO(3)` be smooth. Then `Rᵀ R'` and `R'
Rᵀ` are skew. So there are exactly one `Ω(t)` and one `Ω_s(t)` in `ℝ³` with `R' = R Ω̂ = Ω̂_s R`,
and `Ω_s = R Ω`. In Lean a derivative at the one time `t` is enough. -/
@[book "prop:rigb-angular-velocity"]
theorem two_angularVelocities {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} (hR : IsRotation (R t))
    (h : ∀ x, DifferentiableAt ℝ (fun s => R s x) t) :
    (∀ x y, ⟪x, (R t).symm (deriv (fun s => R s y) t)⟫_ℝ
      = -⟪y, (R t).symm (deriv (fun s => R s x) t)⟫_ℝ) ∧
    (∀ x y, ⟪x, deriv (fun s => R s ((R t).symm y)) t⟫_ℝ
      = -⟪y, deriv (fun s => R s ((R t).symm x)) t⟫_ℝ) ∧
    ∃ Ω Ωs : E3, (∀ w, IsAngularVelocity R w t ↔ w = Ω) ∧
      (∀ w, (∀ x, HasDerivAt (fun s => R s x) (cross w (R t x)) t) ↔ w = Ωs) ∧ Ωs = R t Ω := by
  have h1 := skew_of_curve fun x => (h x).hasDerivAt
  obtain ⟨Ω, hΩ⟩ := exists_angularVelocity h
  have hs : ∀ x, HasDerivAt (fun s => R s x) (cross (R t Ω) (R t x)) t := fun x => by
    rw [← hR.map_cross]
    exact hΩ x
  refine ⟨h1, fun x y => ?_, Ω, R t Ω, fun w => ⟨fun hw => hw.unique hΩ, fun hw => hw ▸ hΩ⟩,
    fun w => ⟨fun hw => ?_, fun hw => hw ▸ hs⟩, rfl⟩
  · have h2 := h1 ((R t).symm x) ((R t).symm y)
    rwa [(R t).symm.inner_map_map, (R t).symm.inner_map_map] at h2
  · refine cross_left_injective fun x => ?_
    have h2 := (hw ((R t).symm x)).unique (hs ((R t).symm x))
    rwa [(R t).apply_symm_apply] at h2

/-- **Proposition (velocities in the body).** The point `x = R b` of the body has the velocity
`x' = Ω_s × x` in the space frame. The body components of this velocity are `Rᵀ x' = Ω × b`. -/
@[book "prop:rigb-velocities"]
theorem velocity_in_body {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} {Ω : E3} (hR : IsRotation (R t))
    (h : IsAngularVelocity R Ω t) (b : E3) :
    HasDerivAt (fun s => R s b) (cross (R t Ω) (R t b)) t ∧
      (R t).symm (deriv (fun s => R s b) t) = cross Ω b := by
  constructor
  · rw [← hR.map_cross]
    exact h b
  · rw [(h b).deriv, (R t).symm_apply_apply]

/-- The product rule for `R(t) b(t)`. -/
theorem IsAngularVelocity.hasDerivAt_apply {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} {Ω : E3}
    (h : IsAngularVelocity R Ω t) {b : ℝ → E3} {b' : E3} (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => R s (b s)) (R t (b' + cross Ω (b t))) t := by
  have h1 : (fun s => R s (b s)) = fun s => b s 0 • R s (e3 0) + b s 1 • R s (e3 1)
      + b s 2 • R s (e3 2) :=
    funext fun s => lin3 ((R s).toContinuousLinearEquiv : E3 →L[ℝ] E3) (b s)
  have h2 : R t b' = b' 0 • R t (e3 0) + b' 1 • R t (e3 1) + b' 2 • R t (e3 2) :=
    lin3 ((R t).toContinuousLinearEquiv : E3 →L[ℝ] E3) b'
  have h3 : R t (cross Ω (b t)) = b t 0 • R t (cross Ω (e3 0)) + b t 1 • R t (cross Ω (e3 1))
      + b t 2 • R t (cross Ω (e3 2)) :=
    lin3 (((R t).toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (crossL Ω)) (b t)
  have hb3 := hasDerivAt3.mp hb
  rw [h1]
  refine ((((hb3 0).smul (h (e3 0))).add ((hb3 1).smul (h (e3 1)))).add
    ((hb3 2).smul (h (e3 2)))).congr_deriv ?_
  rw [map_add, h2, h3]
  abel

/-- **Proposition (velocity and acceleration in a turning frame).** Let `x(t) = R(t) b(t)` with
smooth `R` and `b`. Then `x' = R (b' + Ω × b)` and
`x'' = R (b'' + 2 Ω × b' + Ω × (Ω × b) + Ω' × b)`. -/
@[book "prop:rigb-coriolis"]
theorem coriolis {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {Ω Ω' b b' b'' : ℝ → E3}
    (hR : ∀ t, IsAngularVelocity R (Ω t) t) (hΩ : ∀ t, HasDerivAt Ω (Ω' t) t)
    (hb : ∀ t, HasDerivAt b (b' t) t) (hb' : ∀ t, HasDerivAt b' (b'' t) t) (t : ℝ) :
    HasDerivAt (fun s => R s (b s)) (R t (b' t + cross (Ω t) (b t))) t ∧
      HasDerivAt (deriv fun s => R s (b s)) (R t (b'' t + (2 : ℝ) • cross (Ω t) (b' t)
        + cross (Ω t) (cross (Ω t) (b t)) + cross (Ω' t) (b t))) t := by
  have h1 := fun s => (hR s).hasDerivAt_apply (hb s)
  refine ⟨h1 t, ?_⟩
  rw [funext fun s => (h1 s).deriv]
  refine ((hR t).hasDerivAt_apply ((hb' t).add (hasDerivAt_cross (hΩ t) (hb t)))).congr_deriv ?_
  change R t (b'' t + (cross (Ω t) (b' t) + cross (Ω' t) (b t))
    + cross (Ω t) (b' t + cross (Ω t) (b t))) = _
  rw [cross_add]
  congr 1
  module

/-- A curve of linear maps with `A' = A Ω̂` that starts at a rotation stays in `SO(3)`. -/
theorem exists_rotation_of_ode {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {A : ℝ → E3 →L[ℝ] E3} {Ω : ℝ → E3}
    (h : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => A s x) (A t (cross (Ω t) x)) t) {t₀ : ℝ} (h₀ : t₀ ∈ I)
    {S : E3 ≃ₗᵢ[ℝ] E3} (hS : IsRotation S) (hA : ∀ x, A t₀ x = S x) :
    ∃ R : ℝ → E3 ≃ₗᵢ[ℝ] E3, ∀ t ∈ I, IsRotation (R t) ∧ IsAngularVelocity R (Ω t) t ∧
      ∀ x, R t x = A t x := by
  -- The transpose applied to `y`, by its coordinates.
  have hT : ∀ t ∈ I, ∀ y, ‖ContinuousLinearMap.adjoint (A t) y‖ = ‖y‖ := by
    intro t ht y
    have h1 : ∀ s i, ContinuousLinearMap.adjoint (A s) y i = ⟪A s (e3 i), y⟫_ℝ := fun s i => by
      rw [← inner_e3 i, ContinuousLinearMap.adjoint_inner_right]
    have h2 : ∀ s ∈ I, HasDerivAt (fun s => ContinuousLinearMap.adjoint (A s) y)
        (-cross (Ω s) (ContinuousLinearMap.adjoint (A s) y)) s := fun s hs => by
      refine hasDerivAt3.mpr fun i => ?_
      have h3 := (h s hs (e3 i)).inner ℝ (hasDerivAt_const s y)
      rw [inner_zero_right, zero_add, ← ContinuousLinearMap.adjoint_inner_right] at h3
      have h4 : ⟪cross (Ω s) (e3 i), ContinuousLinearMap.adjoint (A s) y⟫_ℝ
          = (-cross (Ω s) (ContinuousLinearMap.adjoint (A s) y)) i := by
        rw [← inner_e3 i, inner_neg_right, inner3, inner3]
        simp only [cross_zero_apply, cross_one_apply, cross_two_apply]
        ring
      rw [h4] at h3
      rwa [funext fun s => h1 s i]
    have h5 := eq_of_hasDerivAt_zero hI hc
      (f := fun s => ‖ContinuousLinearMap.adjoint (A s) y‖ ^ 2) (fun s hs => by
        refine (h2 s hs).norm_sq.congr_deriv ?_
        rw [inner_neg_right, inner_cross_right, neg_zero, mul_zero]) ht h₀
    have h6 : ContinuousLinearMap.adjoint (A t₀) y = S.symm y := by
      refine ext_inner_left ℝ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hA, ← S.inner_map_map x, S.apply_symm_apply]
    simp only [h6, S.symm.norm_map] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5
  have hN : ∀ t ∈ I, ∀ x, ‖A t x‖ = ‖x‖ := by
    intro t ht x
    let T : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometry.toLinearIsometryEquiv
      ⟨(ContinuousLinearMap.adjoint (A t)).toLinearMap, hT t ht⟩ rfl
    have h1 : A t x = T.symm x := by
      refine ext_inner_left ℝ fun y => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, ← T.inner_map_map y, T.apply_symm_apply]
      rfl
    rw [h1, T.symm.norm_map]
  classical
  refine ⟨fun t => if ht : t ∈ I then LinearIsometry.toLinearIsometryEquiv
    ⟨(A t).toLinearMap, hN t ht⟩ rfl else S, fun t ht => ?_⟩
  have hR : ∀ s ∈ I, ∀ x, (if hs : s ∈ I then LinearIsometry.toLinearIsometryEquiv
      ⟨(A s).toLinearMap, hN s hs⟩ rfl else S) x = A s x := fun s hs x => by
    rw [dite_eq_left hs]
    rfl
  refine ⟨?_, fun x => ?_, hR t ht⟩
  · have h1 : ∀ s ∈ I, HasDerivAt (fun s => ⟪A s (e3 0), cross (A s (e3 1)) (A s (e3 2))⟫_ℝ) 0 s :=
      fun s hs => by
        refine ((h s hs _).inner ℝ (hasDerivAt_cross (h s hs _) (h s hs _))).congr_deriv ?_
        rw [inner_add_right, triple_map, triple_map, triple_map, ← mul_add, ← mul_add]
        refine mul_eq_zero_of_right _ ?_
        simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
        ring
    have h2 := eq_of_hasDerivAt_zero hI hc h1 ht h₀
    simp only [hA] at h2
    rw [IsRotation, det_triple] at hS ⊢
    refine Eq.trans ?_ (h2.trans hS)
    change ⟪(_ : E3 ≃ₗᵢ[ℝ] E3) (e3 0), cross ((_ : E3 ≃ₗᵢ[ℝ] E3) (e3 1))
      ((_ : E3 ≃ₗᵢ[ℝ] E3) (e3 2))⟫_ℝ = _
    rw [hR t ht, hR t ht, hR t ht]
  · rw [hR t ht]
    exact (h t ht x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => hR s hs x)

end Velocity

/-! ### The inertia tensor -/

section Inertia

variable {ι : Type*} [Fintype ι]

/-- The symmetric map `|a|² I - a aᵀ`. -/
noncomputable def dyad (a : E3) : E3 →L[ℝ] E3 :=
  ‖a‖ ^ 2 • ContinuousLinearMap.id ℝ E3 - (innerSL ℝ a).smulRight a

theorem dyad_apply (a w : E3) : dyad a w = ‖a‖ ^ 2 • w - ⟪a, w⟫_ℝ • a := rfl

/-- **Definition (inertia tensor).** The inertia tensor of the body about `0` is the symmetric
matrix `𝕀 = ∑ m_i (|b_i|² I - b_i b_iᵀ)`. In Lean it is a linear map. The symmetry is
`inertia_symm`. -/
@[book "def:rigb-inertia-tensor"]
noncomputable def inertia (m : ι → ℝ) (b : ι → E3) : E3 →L[ℝ] E3 := ∑ i, m i • dyad (b i)

theorem inertia_apply (m : ι → ℝ) (b : ι → E3) (w : E3) :
    inertia m b w = ∑ i, m i • (‖b i‖ ^ 2 • w - ⟪b i, w⟫_ℝ • b i) := by
  rw [inertia, _root_.sum_apply]
  rfl

theorem inner_inertia (m : ι → ℝ) (b : ι → E3) (x y : E3) : ⟪inertia m b x, y⟫_ℝ
    = ∑ i, m i * (‖b i‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ) := by
  rw [inertia_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

theorem inertia_symm (m : ι → ℝ) (b : ι → E3) (x y : E3) :
    ⟪inertia m b x, y⟫_ℝ = ⟪x, inertia m b y⟫_ℝ := by
  rw [← real_inner_comm x, inner_inertia, inner_inertia]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x y]
  ring

/-- The kinetic energy `½ 𝕀Ω · Ω` is the sum of `½ m_i |Ω × b_i|²`. -/
theorem inner_inertia_self (m : ι → ℝ) (b : ι → E3) (w : E3) :
    ⟪inertia m b w, w⟫_ℝ = ∑ i, m i * ‖cross w (b i)‖ ^ 2 := by
  rw [inner_inertia]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_cross, real_inner_self_eq_norm_sq, real_inner_comm w (b i)]
  ring

/-- The inertia tensor of a rigid body is positive definite, since its points are not on one
line. -/
theorem RigidBody.inertia_pos (B : RigidBody ι) {w : E3} (hw : w ≠ 0) :
    0 < ⟪inertia B.mass B.pos w, w⟫_ℝ := by
  rw [inner_inertia_self]
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ B.mass i * ‖cross w (B.pos i)‖ ^ 2 := fun i _ =>
    mul_nonneg (B.mass_pos i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg h0) fun h => B.not_line ⟨w, fun i => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp h.symm i (Finset.mem_univ i)
  have h2 : cross w (B.pos i) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp h1).resolve_left (B.mass_pos i).ne'))
  have h3 := cross_cross_self w (B.pos i)
  have h4 : cross w (0 : E3) = 0 := by vec3
  rw [h2, h4] at h3
  have h5 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  refine ⟨(‖w‖ ^ 2)⁻¹ * ⟪w, B.pos i⟫_ℝ, ?_⟩
  rw [mul_smul, sub_eq_zero.mp h3.symm, smul_smul, inv_mul_cancel₀ h5, one_smul]

/-- **Definition (principal moments of inertia).** The eigenvalues `I_1, I_2, I_3` of `𝕀` are the
principal moments of inertia of the body about `0`. The lines of an orthonormal basis of
eigenvectors are its principal axes. In Lean `J` is the inertia tensor. -/
@[book "def:rigb-principal-moments"]
structure PrincipalAxes (J : E3 →L[ℝ] E3) where
  moment : Fin 3 → ℝ
  axis : OrthonormalBasis (Fin 3) ℝ E3
  apply_axis : ∀ i, J (axis i) = moment i • axis i

/-- **Proposition (parallel axes).** Let `m` be the mass of the body, `𝕀_c` the inertia tensor about
the center of mass, and `a` the vector from another point `P` to the center of mass. The inertia
tensor about `P`, with parallel axes, is `𝕀_P = 𝕀_c + m (|a|² I - a aᵀ)`. -/
@[book "prop:rigb-parallel-axis"]
theorem parallel_axis (m : ι → ℝ) (x : ι → E3) (P c : E3)
    (hc : (∑ i, m i) • c = ∑ i, m i • x i) :
    inertia m (fun i => x i - P) = inertia m (fun i => x i - c) + (∑ i, m i) • dyad (c - P) := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - P := ⟨_, rfl⟩
  let Λ : E3 →L[ℝ] E3 := (2 : ℝ) • (innerSL ℝ a).smulRight w - (innerSL ℝ w).smulRight a
    - ⟪a, w⟫_ℝ • ContinuousLinearMap.id ℝ E3
  have hΛ : ∀ y, Λ y = (2 : ℝ) • (⟪a, y⟫_ℝ • w) - ⟪w, y⟫_ℝ • a - ⟪a, w⟫_ℝ • y := fun y => rfl
  have h0 : ∑ i, m i • Λ (x i - c) = 0 := by
    have h1 : ∑ i, m i • (x i - c) = 0 := by
      simp only [smul_sub]
      rw [Finset.sum_sub_distrib, ← hc, Finset.sum_smul, sub_self]
    simp only [← map_smul]
    rw [← map_sum, h1, map_zero]
  change _ = inertia m (fun i => x i - c) w + (∑ i, m i) • dyad (c - P) w
  rw [inertia_apply, inertia_apply, dyad_apply, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (add_zero _)
  rw [← h0, ← Finset.sum_add_distrib, ← ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : x i - P = (x i - c) + a := by rw [ha]; abel
  rw [h2, hΛ, ← smul_add, ← smul_add]
  congr 1
  rw [norm_add_sq_real, inner_add_left, real_inner_comm a (x i - c), real_inner_comm w (x i - c)]
  module

/-- **Proposition (which moments are possible).** The principal moments satisfy `I_1 + I_2 ≥ I_3`,
`I_2 + I_3 ≥ I_1` and `I_3 + I_1 ≥ I_2`. The equality `I_1 + I_2 = I_3` holds exactly when all the
mass lies in the plane `b_3 = 0`. Here `b_3` is the coordinate along the third principal axis. -/
@[book "prop:rigb-triangle"]
theorem moments_triangle (B : RigidBody ι) (P : PrincipalAxes (inertia B.mass B.pos)) :
    P.moment 2 ≤ P.moment 0 + P.moment 1 ∧ P.moment 0 ≤ P.moment 1 + P.moment 2 ∧
      P.moment 1 ≤ P.moment 2 + P.moment 0 ∧
      (P.moment 0 + P.moment 1 = P.moment 2 ↔ ∀ i, ⟪B.pos i, P.axis 2⟫_ℝ = 0) := by
  have h1 : ∀ i, ‖B.pos i‖ ^ 2 = ⟪B.pos i, P.axis 0⟫_ℝ ^ 2 + ⟪B.pos i, P.axis 1⟫_ℝ ^ 2
      + ⟪B.pos i, P.axis 2⟫_ℝ ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq, ← P.axis.sum_inner_mul_inner, Fin.sum_univ_three,
      real_inner_comm (B.pos i) (P.axis 0), real_inner_comm (B.pos i) (P.axis 1),
      real_inner_comm (B.pos i) (P.axis 2)]
    ring
  have h2 : ∀ k, P.moment k = ∑ i, B.mass i * (‖B.pos i‖ ^ 2 - ⟪B.pos i, P.axis k⟫_ℝ ^ 2) :=
    fun k => by
      have h3 := inner_inertia B.mass B.pos (P.axis k) (P.axis k)
      rw [P.apply_axis, real_inner_smul_left, real_inner_self_eq_norm_sq, P.axis.norm_eq_one,
        one_pow, mul_one] at h3
      rw [h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have h4 : ∀ k, 0 ≤ ∑ i, B.mass i * ⟪B.pos i, P.axis k⟫_ℝ ^ 2 := fun k =>
    Finset.sum_nonneg fun i _ => mul_nonneg (B.mass_pos i).le (sq_nonneg _)
  have e0 : P.moment 0 + P.moment 1 - P.moment 2
      = 2 * ∑ i, B.mass i * ⟪B.pos i, P.axis 2⟫_ℝ ^ 2 := by
    rw [h2, h2, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1]
    ring
  have e1 : P.moment 1 + P.moment 2 - P.moment 0
      = 2 * ∑ i, B.mass i * ⟪B.pos i, P.axis 0⟫_ℝ ^ 2 := by
    rw [h2, h2, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1]
    ring
  have e2 : P.moment 2 + P.moment 0 - P.moment 1
      = 2 * ∑ i, B.mass i * ⟪B.pos i, P.axis 1⟫_ℝ ^ 2 := by
    rw [h2, h2, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1]
    ring
  refine ⟨by linarith [h4 2], by linarith [h4 0], by linarith [h4 1], fun h i => ?_, fun h => ?_⟩
  · have h5 : ∑ i, B.mass i * ⟪B.pos i, P.axis 2⟫_ℝ ^ 2 = 0 := by linarith
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (B.mass_pos i).le (sq_nonneg _)).mp h5 i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h6).resolve_left (B.mass_pos i).ne')
  · have h5 : ∑ i, B.mass i * ⟪B.pos i, P.axis 2⟫_ℝ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h i]; ring
    linarith

end Inertia

/-! ### Euler's equations -/

section EulerEquations

theorem cross_jacobi (x y z : E3) :
    cross x (cross y z) - cross y (cross x z) = cross (cross x y) z := by vec3

theorem inner_cross_rotate (x y z : E3) : ⟪x, cross y z⟫_ℝ = ⟪cross z x, y⟫_ℝ := by
  rw [inner3, inner3]
  simp only [cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

/-- A smooth parametrization of an open part of `SO(3)` by an open set `U ⊆ ℝ³`, whose derivative
is one to one at each point. -/
structure RotationChart where
  toFun : E3 → (E3 ≃ₗᵢ[ℝ] E3)
  source : Set E3
  isOpen_source : IsOpen source
  isRotation : ∀ q ∈ source, IsRotation (toFun q)
  smooth : ∀ x, ContDiffOn ℝ ∞ (fun q => toFun q x) source
  immersion : ∀ q ∈ source, ∀ v, (∀ x, fderiv ℝ (fun p => toFun p x) q v = 0) → v = 0

variable (X : RotationChart)

/-- The linear map that sends the velocity `q'` of the coordinates to the angular velocity `Ω`. -/
noncomputable def RotationChart.vel (q : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => axisOf fun y => (X.toFun q).symm (fderiv ℝ (fun p => X.toFun p y) q v)
      map_add' := fun v w => by
        refine ext3 ?_ ?_ ?_ <;>
          simp only [axisOf, map_add] <;> rfl
      map_smul' := fun c v => by
        refine ext3 ?_ ?_ ?_ <;>
          simp only [axisOf, map_smul] <;> rfl }

theorem RotationChart.vel_apply (q v : E3) : X.vel q v
    = axisOf fun y => (X.toFun q).symm (fderiv ℝ (fun p => X.toFun p y) q v) := rfl

variable {X}

theorem RotationChart.hasFDerivAt {q : E3} (hq : q ∈ X.source) (x : E3) :
    HasFDerivAt (fun p => X.toFun p x) (fderiv ℝ (fun p => X.toFun p x) q) q :=
  (((X.smooth x).contDiffAt (X.isOpen_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of the rotation along `v` is `X(q) (W v × x)`. -/
theorem RotationChart.fderiv_eq {q : E3} (hq : q ∈ X.source) (x v : E3) :
    fderiv ℝ (fun p => X.toFun p x) q v = X.toFun q (cross (X.vel q v) x) := by
  have h1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h2 : ∀ y, HasDerivAt (fun s : ℝ => X.toFun (q + s • v) y)
      (fderiv ℝ (fun p => X.toFun p y) q v) 0 := fun y => by
    have h3 : HasFDerivAt (fun p => X.toFun p y) (fderiv ℝ (fun p => X.toFun p y) q)
        (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact X.hasFDerivAt hq y
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun p => X.toFun p y)
      (f := fun s : ℝ => q + s • v) h3 h1
  have h4 : ∀ x y, ⟪x, (X.toFun q).symm (fderiv ℝ (fun p => X.toFun p y) q v)⟫_ℝ
      = -⟪y, (X.toFun q).symm (fderiv ℝ (fun p => X.toFun p x) q v)⟫_ℝ := fun x y => by
    have h5 := skew_of_curve h2 x y
    rwa [zero_smul, add_zero] at h5
  rw [X.vel_apply, ← skew_eq_cross h4 x, (X.toFun q).apply_symm_apply]

/-- A curve of coordinates with the velocity `v` has the angular velocity `W v`. -/
theorem RotationChart.isAngularVelocity {q : ℝ → E3} {v : E3} {t : ℝ} (hq : HasDerivAt q v t)
    (hU : q t ∈ X.source) :
    IsAngularVelocity (fun s => X.toFun (q s)) (X.vel (q t) v) t := fun x => by
  have h := HasFDerivAt.comp_hasDerivAt t (l := fun p => X.toFun p x) (f := q)
    (X.hasFDerivAt hU x) hq
  rwa [X.fderiv_eq hU] at h

theorem RotationChart.vel_injective {q : E3} (hq : q ∈ X.source) :
    Function.Injective (X.vel q) := by
  refine (injective_iff_map_eq_zero (X.vel q)).mpr fun v hv => X.immersion q hq v fun x => ?_
  have h : cross (0 : E3) x = 0 := by vec3
  rw [X.fderiv_eq hq, hv, h, map_zero]

theorem RotationChart.vel_surjective {q : E3} (hq : q ∈ X.source) :
    Function.Surjective (X.vel q) :=
  (LinearMap.injective_iff_surjective (f := (X.vel q : E3 →ₗ[ℝ] E3))).mp (X.vel_injective hq)

theorem RotationChart.contDiffOn_vel : ContDiffOn ℝ ∞ X.vel X.source := by
  refine contDiffOn_clm_apply.mpr fun v => ?_
  have h1 : ∀ y, ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun p => X.toFun p y) q v) X.source :=
    fun y => ((X.smooth y).fderiv_of_isOpen X.isOpen_source (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  have h2 : ∀ y i, ContDiffOn ℝ ∞
      (fun q => (X.toFun q).symm (fderiv ℝ (fun p => X.toFun p y) q v) i) X.source := fun y i => by
    refine ((X.smooth (e3 i)).inner ℝ (h1 y)).congr fun q _ => ?_
    rw [← inner_e3 i, ← (X.toFun q).inner_map_map, (X.toFun q).apply_symm_apply]
  refine contDiffOn_euclidean.mpr fun i => ?_
  fin_cases i
  · exact h2 (e3 1) 2
  · exact h2 (e3 2) 0
  · exact h2 (e3 0) 1

theorem RotationChart.hasFDerivAt_vel {q : E3} (hq : q ∈ X.source) :
    HasFDerivAt X.vel (fderiv ℝ X.vel q) q :=
  ((X.contDiffOn_vel.contDiffAt (X.isOpen_source.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt

/-- The rule for the derivatives of `W`, by the symmetry of the second derivative of the rotation:
`(D_v W) w - (D_w W) v = W w × W v`. -/
theorem RotationChart.fderiv_vel_swap {q : E3} (hq : q ∈ X.source) (v w : E3) :
    fderiv ℝ X.vel q v w - fderiv ℝ X.vel q w v = cross (X.vel q w) (X.vel q v) := by
  have hnhds := X.isOpen_source.mem_nhds hq
  have h1 : ∀ (x v w : E3), fderiv ℝ (fderiv ℝ fun p => X.toFun p x) q v w
      = X.toFun q (cross (fderiv ℝ X.vel q v w) x + cross (X.vel q v) (cross (X.vel q w) x)) := by
    intro x v w
    have a1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have a0 : q + (0 : ℝ) • v = q := by rw [zero_smul, add_zero]
    have a2 : DifferentiableAt ℝ (fderiv ℝ fun p => X.toFun p x) q :=
      ((((X.smooth x).contDiffAt hnhds).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have a3 : HasDerivAt (fun s : ℝ => fderiv ℝ (fun p => X.toFun p x) (q + s • v) w)
        (fderiv ℝ (fderiv ℝ fun p => X.toFun p x) q v w) 0 := by
      have b1 : HasFDerivAt (fderiv ℝ fun p => X.toFun p x)
          (fderiv ℝ (fderiv ℝ fun p => X.toFun p x) q) (q + (0 : ℝ) • v) := by
        rw [a0]
        exact a2.hasFDerivAt
      have b2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fderiv ℝ fun p => X.toFun p x)
        (f := fun s : ℝ => q + s • v) b1 a1
      have b3 := b2.clm_apply (hasDerivAt_const (0 : ℝ) w)
      rwa [map_zero, add_zero] at b3
    have a4 : HasDerivAt (fun s : ℝ => cross (X.vel (q + s • v) w) x)
        (cross (fderiv ℝ X.vel q v w) x) 0 := by
      have b1 : HasFDerivAt X.vel (fderiv ℝ X.vel q) (q + (0 : ℝ) • v) := by
        rw [a0]
        exact X.hasFDerivAt_vel hq
      have b2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := X.vel)
        (f := fun s : ℝ => q + s • v) b1 a1
      have b3 := b2.clm_apply (hasDerivAt_const (0 : ℝ) w)
      rw [map_zero, add_zero] at b3
      have b4 := hasDerivAt_cross b3 (hasDerivAt_const (0 : ℝ) x)
      have b5 : ∀ y : E3, cross y (0 : E3) = 0 := fun y => by vec3
      rwa [b5, zero_add] at b4
    have a5 := X.isAngularVelocity (q := fun s : ℝ => q + s • v) a1 (by rwa [a0])
    have a6 := a5.hasDerivAt_apply a4
    simp only [a0] at a6
    have a7 : (fun s : ℝ => fderiv ℝ (fun p => X.toFun p x) (q + s • v) w)
        =ᶠ[𝓝 0] fun s : ℝ => X.toFun (q + s • v) (cross (X.vel (q + s • v) w) x) := by
      have b1 : ∀ᶠ s in 𝓝 (0 : ℝ), q + s • v ∈ X.source := by
        refine a1.continuousAt.eventually_mem ?_
        rw [a0]
        exact hnhds
      filter_upwards [b1] with s hs using X.fderiv_eq hs x w
    exact a3.unique (a6.congr_of_eventuallyEq a7)
  have h2 : ∀ x, fderiv ℝ (fderiv ℝ fun p => X.toFun p x) q v w
      = fderiv ℝ (fderiv ℝ fun p => X.toFun p x) q w v := fun x =>
    ((X.smooth x).contDiffAt hnhds).isSymmSndFDerivAt (by simp) v w
  have h3 : ∀ x, cross (fderiv ℝ X.vel q v w - fderiv ℝ X.vel q w v) x
      = cross (cross (X.vel q w) (X.vel q v)) x := fun x => by
    have h4 := (X.toFun q).injective ((h1 x v w).symm.trans ((h2 x).trans (h1 x w v)))
    have h5 : cross (fderiv ℝ X.vel q v w - fderiv ℝ X.vel q w v) x
        = cross (fderiv ℝ X.vel q v w) x - cross (fderiv ℝ X.vel q w v) x := by vec3
    rw [h5, ← cross_jacobi, sub_eq_sub_iff_add_eq_add, h4, add_comm]
  exact cross_left_injective h3

/-- The Lagrangian `½ 𝕀Ω · Ω` of the free body in coordinates. -/
noncomputable def freeBodyL (X : RotationChart) (J : E3 →L[ℝ] E3) (z : E3 × E3 × ℝ) : ℝ :=
  1 / 2 * ⟪J (X.vel z.1 z.2.1), X.vel z.1 z.2.1⟫_ℝ

/-- The product rule for `½ 𝕀w · w` with a symmetric `𝕀`. -/
theorem hasDerivAt_half_inner {J : E3 →L[ℝ] E3} (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    {w : ℝ → E3} {w' : E3} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => 1 / 2 * ⟪J (w s), w s⟫_ℝ) ⟪J (w t), w'⟫_ℝ t := by
  have h1 : HasDerivAt (fun s => J (w s)) (J w') t := J.hasFDerivAt.comp_hasDerivAt t hw
  refine ((h1.inner ℝ hw).const_mul (1 / 2)).congr_deriv ?_
  rw [hJ w', real_inner_comm (J (w t)) w']
  ring

theorem contDiffAt_freeBodyL (J : E3 →L[ℝ] E3) {q v : E3} {t : ℝ} (hq : q ∈ X.source) :
    ContDiffAt ℝ 2 (freeBodyL X J) (q, v, t) := by
  have h1 : ContDiffAt ℝ 2 X.vel q :=
    (X.contDiffOn_vel.contDiffAt (X.isOpen_source.mem_nhds hq)).of_le ENat.LEInfty.out
  have h2 : ContDiffAt ℝ 2 (fun z : E3 × E3 × ℝ => X.vel z.1) (q, v, t) :=
    ContDiffAt.comp (q, v, t) (g := X.vel) (f := fun z : E3 × E3 × ℝ => z.1) h1 contDiffAt_fst
  have h3 : ContDiffAt ℝ 2 (fun z : E3 × E3 × ℝ => X.vel z.1 z.2.1) (q, v, t) :=
    h2.clm_apply (contDiff_fst.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.mul ((J.contDiff.contDiffAt.comp _ h3).inner ℝ h3)

theorem fderiv_freeBodyL {J : E3 →L[ℝ] E3} (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) {q v : E3} {t : ℝ}
    (hq : q ∈ X.source) (w : E3) :
    dv (freeBodyL X J) (q, v, t) w = ⟪J (X.vel q v), X.vel q w⟫_ℝ ∧
      dq (freeBodyL X J) (q, v, t) w = ⟪J (X.vel q v), fderiv ℝ X.vel q w v⟫_ℝ := by
  have hL := ((contDiffAt_freeBodyL J (v := v) (t := t) hq).differentiableAt
    (by simp)).hasFDerivAt
  have key : ∀ ζ : E3 × E3 × ℝ, HasDerivAt (fun s : ℝ => freeBodyL X J ((q, v, t) + s • ζ))
      (fderiv ℝ (freeBodyL X J) (q, v, t) ζ) 0 := fun ζ => by
    have h1 : HasDerivAt (fun s : ℝ => (q, v, t) + s • ζ) ζ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add (q, v, t)
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := freeBodyL X J)
      (f := fun s : ℝ => (q, v, t) + s • ζ) ?_ h1
    rw [zero_smul, add_zero]
    exact hL
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => X.vel q (v + s • w)) (X.vel q w) 0 := by
      have h2 : (fun s : ℝ => X.vel q (v + s • w)) = fun s => X.vel q v + s • X.vel q w :=
        funext fun s => by rw [map_add, map_smul]
      rw [h2]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X.vel q w)).const_add (X.vel q v)
    have h3 := hasDerivAt_half_inner hJ h1
    rw [zero_smul, add_zero] at h3
    refine (key (0, w, 0)).unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    change 1 / 2 * ⟪J (X.vel (q + s • 0) (v + s • w)), X.vel (q + s • 0) (v + s • w)⟫_ℝ = _
    rw [smul_zero, add_zero]
  · have a1 : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have b1 : HasFDerivAt X.vel (fderiv ℝ X.vel q) (q + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact X.hasFDerivAt_vel hq
    have b3 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := X.vel)
      (f := fun s : ℝ => q + s • w) b1 a1).clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [map_zero, add_zero] at b3
    have h3 := hasDerivAt_half_inner hJ b3
    simp only [Function.comp_apply] at h3
    rw [zero_smul, add_zero] at h3
    refine (key (w, 0, 0)).unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    change 1 / 2 * ⟪J (X.vel (q + s • w) (v + s • 0)), X.vel (q + s • w) (v + s • 0)⟫_ℝ = _
    rw [smul_zero, add_zero]

/-- Along a curve of class `C²` the expression of Lagrange is `(𝕀Ω' - 𝕀Ω × Ω) · W w`. -/
theorem lagrangeExpr_freeBodyL {J : E3 →L[ℝ] E3} (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    {I : Set ℝ} (hI : IsOpen I) {q v : ℝ → E3} (hq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (hU : ∀ t ∈ I, q t ∈ X.source) {t : ℝ} (ht : t ∈ I) (hv : DifferentiableAt ℝ v t) :
    ∃ Ω' : E3, HasDerivAt (fun s => X.vel (q s) (v s)) Ω' t ∧
      ∀ w, lagrangeExpr (freeBodyL X J) q v t w
        = ⟪J Ω' - cross (J (X.vel (q t) (v t))) (X.vel (q t) (v t)), X.vel (q t) w⟫_ℝ := by
  have hW : HasDerivAt (fun s => X.vel (q s)) (fderiv ℝ X.vel (q t) (v t)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := X.vel) (f := q) (X.hasFDerivAt_vel (hU t ht)) (hq t ht)
  have hΩ := hW.clm_apply hv.hasDerivAt
  refine ⟨_, hΩ, fun w => ?_⟩
  have h1 := (differentiableAt_dv_curve (contDiffAt_freeBodyL J (v := v t) (t := t) (hU t ht))
    (hq t ht).differentiableAt hv).hasDerivAt.clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at h1
  have hwt := hW.clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at hwt
  have h2 := (J.hasFDerivAt.comp_hasDerivAt t hΩ).inner ℝ hwt
  have h3 : (fun s => dv (freeBodyL X J) (q s, v s, s) w)
      =ᶠ[𝓝 t] fun s => ⟪J (X.vel (q s) (v s)), X.vel (q s) w⟫_ℝ := by
    filter_upwards [hI.mem_nhds ht] with s hs using (fderiv_freeBodyL hJ (hU s hs) w).1
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  change deriv (fun s => dv (freeBodyL X J) (q s, v s, s)) t w - dq (freeBodyL X J) (q t, v t, t) w
    = _
  rw [h4, (fderiv_freeBodyL hJ (hU t ht) w).2]
  have h5 := X.fderiv_vel_swap (hU t ht) (v t) w
  have h6 : fderiv ℝ X.vel (q t) (v t) w = cross (X.vel (q t) w) (X.vel (q t) (v t))
      + fderiv ℝ X.vel (q t) w (v t) := by rw [← h5, sub_add_cancel]
  have h7 : ⟪J (X.vel (q t) (v t)), cross (X.vel (q t) w) (X.vel (q t) (v t))⟫_ℝ
      = -⟪cross (J (X.vel (q t) (v t))) (X.vel (q t) (v t)), X.vel (q t) w⟫_ℝ := by
    rw [inner_cross_rotate, cross_comm, inner_neg_left]
  simp only [Function.comp_apply]
  rw [h6, inner_add_right, h7, inner_sub_left]
  ring

/-- In space the angular momentum is constant exactly when Euler's equations hold. -/
theorem hasDerivAt_space_momentum {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {Ω M : ℝ → E3} {M' : E3} {t : ℝ}
    (hR : IsAngularVelocity R (Ω t) t) (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s => R s (M s)) 0 t ↔ M' = cross (M t) (Ω t) := by
  have h1 := hR.hasDerivAt_apply hM
  have h2 : M' + cross (Ω t) (M t) = M' - cross (M t) (Ω t) := by
    rw [cross_comm (Ω t), sub_eq_add_neg]
  constructor
  · intro h
    have h3 := h1.unique h
    rw [← map_zero (R t), h2] at h3
    exact sub_eq_zero.mp ((R t).injective h3)
  · intro h
    rwa [h2, h, sub_self, map_zero] at h1

/-- The diagonal inertia tensor of a body whose body frame lies along the principal axes. -/
noncomputable def diagJ (a : Fin 3 → ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[a 0 * w 0, a 1 * w 1, a 2 * w 2]
      map_add' := fun _ _ => ext3 (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun _ _ => ext3 (mul_left_comm _ _ _) (mul_left_comm _ _ _)
        (mul_left_comm _ _ _) }

theorem diagJ_apply (a : Fin 3 → ℝ) (w : E3) :
    diagJ a w = !₂[a 0 * w 0, a 1 * w 1, a 2 * w 2] := rfl

/-- The field of Euler's equations in principal axes. -/
noncomputable def eulerField (a : Fin 3 → ℝ) (Ω : E3) : E3 :=
  !₂[(a 1 - a 2) / a 0 * (Ω 1 * Ω 2), (a 2 - a 0) / a 1 * (Ω 2 * Ω 0),
    (a 0 - a 1) / a 2 * (Ω 0 * Ω 1)]

theorem diagJ_eulerField {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (Ω Ω' : E3) :
    diagJ a Ω' = cross (diagJ a Ω) Ω ↔ Ω' = eulerField a Ω := by
  have h0 := (ha 0).ne'
  have h1 := (ha 1).ne'
  have h2 := (ha 2).ne'
  constructor
  · intro h
    have e0 : a 0 * Ω' 0 = a 1 * Ω 1 * Ω 2 - a 2 * Ω 2 * Ω 1 := congrArg (fun y : E3 => y 0) h
    have e1 : a 1 * Ω' 1 = a 2 * Ω 2 * Ω 0 - a 0 * Ω 0 * Ω 2 := congrArg (fun y : E3 => y 1) h
    have e2 : a 2 * Ω' 2 = a 0 * Ω 0 * Ω 1 - a 1 * Ω 1 * Ω 0 := congrArg (fun y : E3 => y 2) h
    refine ext3 ?_ ?_ ?_
    · change Ω' 0 = (a 1 - a 2) / a 0 * (Ω 1 * Ω 2)
      field_simp
      linear_combination e0
    · change Ω' 1 = (a 2 - a 0) / a 1 * (Ω 2 * Ω 0)
      field_simp
      linear_combination e1
    · change Ω' 2 = (a 0 - a 1) / a 2 * (Ω 0 * Ω 1)
      field_simp
      linear_combination e2
  · intro h
    rw [h]
    refine ext3 ?_ ?_ ?_
    · change a 0 * ((a 1 - a 2) / a 0 * (Ω 1 * Ω 2)) = a 1 * Ω 1 * Ω 2 - a 2 * Ω 2 * Ω 1
      field_simp
    · change a 1 * ((a 2 - a 0) / a 1 * (Ω 2 * Ω 0)) = a 2 * Ω 2 * Ω 0 - a 0 * Ω 0 * Ω 2
      field_simp
    · change a 2 * ((a 0 - a 1) / a 2 * (Ω 0 * Ω 1)) = a 0 * Ω 0 * Ω 1 - a 1 * Ω 1 * Ω 0
      field_simp

/-- **Theorem (Euler's equations).** Let `𝕀` be positive definite. Along each motion of the free
body with the Lagrangian `½ 𝕀Ω · Ω` the angular momentum `M_s = R 𝕀Ω` in space is constant, and in
the body `M = 𝕀Ω` satisfies `M' = M × Ω`. In principal axes, `I_1 Ω_1' = (I_2 - I_3) Ω_2 Ω_3`, `I_2
Ω_2' = (I_3 - I_1) Ω_3 Ω_1` and `I_3 Ω_3' = (I_1 - I_2) Ω_1 Ω_2`. Conversely, if `Ω` solves `M' = M
× Ω` and `R' = R Ω̂` with `R(0) ∈ SO(3)`, then `R` is a motion of the free body.

In Lean `𝕀` is only symmetric. A motion is a motion of the Lagrangian in the coordinates of a chart
of `SO(3)`, on an open interval on which the curve stays in the chart. The converse is the last
statement. It shows first that a curve of linear maps with `R' = R Ω̂` that starts in `SO(3)` stays
there. -/
@[book "thm:rigb-euler-equations"]
theorem euler_equations {J : E3 →L[ℝ] E3} (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) :
    (∀ (X : RotationChart) (q v : ℝ → E3), (∀ t ∈ I, q t ∈ X.source) →
      IsMotion (freeBodyL X J) I q v → ∃ Ω Ω' : ℝ → E3, ∀ t ∈ I,
        IsAngularVelocity (fun s => X.toFun (q s)) (Ω t) t ∧ HasDerivAt Ω (Ω' t) t ∧
        freeBodyL X J (q t, v t, t) = 1 / 2 * ⟪J (Ω t), Ω t⟫_ℝ ∧
        J (Ω' t) = cross (J (Ω t)) (Ω t) ∧
        (∀ s ∈ I, X.toFun (q s) (J (Ω s)) = X.toFun (q t) (J (Ω t))) ∧
        ∀ a : Fin 3 → ℝ, J = diagJ a → a 0 * Ω' t 0 = (a 1 - a 2) * (Ω t 1 * Ω t 2) ∧
          a 1 * Ω' t 1 = (a 2 - a 0) * (Ω t 2 * Ω t 0) ∧
          a 2 * Ω' t 2 = (a 0 - a 1) * (Ω t 0 * Ω t 1)) ∧
    ∀ (A : ℝ → E3 →L[ℝ] E3) (Ω Ω' : ℝ → E3) (t₀ : ℝ) (S : E3 ≃ₗᵢ[ℝ] E3), t₀ ∈ I → IsRotation S →
      (∀ x, A t₀ x = S x) →
      (∀ t ∈ I, ∀ x, HasDerivAt (fun s => A s x) (A t (cross (Ω t) x)) t) →
      (∀ t ∈ I, HasDerivAt Ω (Ω' t) t ∧ J (Ω' t) = cross (J (Ω t)) (Ω t)) →
      ∃ R : ℝ → E3 ≃ₗᵢ[ℝ] E3, (∀ t ∈ I, IsRotation (R t) ∧ ∀ x, R t x = A t x) ∧
        ∀ (X : RotationChart) (q : ℝ → E3) (I' : Set ℝ), I' ⊆ I → IsOpen I' →
          (∀ t ∈ I', q t ∈ X.source ∧ DifferentiableAt ℝ q t ∧ X.toFun (q t) = R t) →
          IsMotion (freeBodyL X J) I' q (deriv q) := by
  have hJ0 : ∀ w : E3, (∀ x, ⟪w, x⟫_ℝ = 0) → w = 0 := fun w h => inner_self_eq_zero.mp (h w)
  constructor
  · intro X q v hU hm
    have h1 : ∀ t ∈ I, ∃ Ω' : E3, HasDerivAt (fun s => X.vel (q s) (v s)) Ω' t ∧
        J Ω' = cross (J (X.vel (q t) (v t))) (X.vel (q t) (v t)) := fun t ht => by
      obtain ⟨Ω', h2, h3⟩ := lagrangeExpr_freeBodyL hJ hI (fun t ht => (hm t ht).1) hU ht
        (hm t ht).2.1
      refine ⟨Ω', h2, sub_eq_zero.mp (hJ0 _ fun x => ?_)⟩
      obtain ⟨w, rfl⟩ := X.vel_surjective (hU t ht) x
      rw [← h3, lagrangeExpr, (hm t ht).2.2.deriv, sub_self]
      rfl
    choose! Ω' h2 h3 using h1
    have hR := fun t ht => X.isAngularVelocity (hm t ht).1 (hU t ht)
    refine ⟨fun s => X.vel (q s) (v s), Ω', fun t ht => ⟨hR t ht, h2 t ht, rfl, h3 t ht,
      fun s hs => ?_, fun a ha => ?_⟩⟩
    · refine eq_of_hasDerivAt_zero hI hc (f := fun s => X.toFun (q s) (J (X.vel (q s) (v s))))
        (fun r hr => ?_) hs ht
      exact (hasDerivAt_space_momentum (R := fun s => X.toFun (q s))
        (Ω := fun s => X.vel (q s) (v s)) (M := fun s => J (X.vel (q s) (v s))) (hR r hr)
        (J.hasFDerivAt.comp_hasDerivAt r (h2 r hr))).mpr (h3 r hr)
    · have h4 := h3 t ht
      rw [ha] at h4
      have e0 := congrArg (fun y : E3 => y 0) h4
      have e1 := congrArg (fun y : E3 => y 1) h4
      have e2 := congrArg (fun y : E3 => y 2) h4
      obtain ⟨w, hw⟩ : ∃ w, w = X.vel (q t) (v t) := ⟨_, rfl⟩
      rw [← hw] at e0 e1 e2
      change a 0 * Ω' t 0 = a 1 * w 1 * w 2 - a 2 * w 2 * w 1 at e0
      change a 1 * Ω' t 1 = a 2 * w 2 * w 0 - a 0 * w 0 * w 2 at e1
      change a 2 * Ω' t 2 = a 0 * w 0 * w 1 - a 1 * w 1 * w 0 at e2
      simp only [← hw]
      exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩
  · intro A Ω Ω' t₀ S h₀ hS hA hode hE
    obtain ⟨R, hR⟩ := exists_rotation_of_ode hI hc hode h₀ hS hA
    refine ⟨R, fun t ht => ⟨(hR t ht).1, (hR t ht).2.2⟩, fun X q I' hsub hI' hq => ?_⟩
    have hd : ∀ t ∈ I', HasDerivAt q (deriv q t) t := fun t ht => (hq t ht).2.1.hasDerivAt
    have hU : ∀ t ∈ I', q t ∈ X.source := fun t ht => (hq t ht).1
    have hΩ : ∀ t ∈ I', X.vel (q t) (deriv q t) = Ω t := fun t ht => by
      refine (X.isAngularVelocity (hd t ht) (hU t ht)).unique fun x => ?_
      have h1 := (hR t (hsub ht)).2.1 x
      have h2 : (fun s => X.toFun (q s) x) =ᶠ[𝓝 t] fun s => R s x := by
        filter_upwards [hI'.mem_nhds ht] with s hs
        rw [(hq s hs).2.2]
      have h3 := h1.congr_of_eventuallyEq h2
      rwa [← (hq t ht).2.2] at h3
    have hv : ∀ t ∈ I', DifferentiableAt ℝ (deriv q) t := fun t ht => by
      let e : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective (X.vel (q t))
        (LinearMap.ker_eq_bot.mpr (X.vel_injective (hU t ht)))
        (LinearMap.range_eq_top.mpr (X.vel_surjective (hU t ht)))
      have h1 : DifferentiableAt ℝ (ContinuousLinearMap.inverse : (E3 →L[ℝ] E3) → E3 →L[ℝ] E3)
          (X.vel (q t)) :=
        (contDiffAt_map_inverse (n := 1) e).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun s => X.vel (q s)) t :=
        DifferentiableAt.comp t (g := X.vel) (f := q) (X.hasFDerivAt_vel (hU t ht)).differentiableAt
          (hd t ht).differentiableAt
      have h3 : DifferentiableAt ℝ (fun s => ContinuousLinearMap.inverse (X.vel (q s)) (Ω s)) t :=
        (DifferentiableAt.comp t (g := ContinuousLinearMap.inverse) (f := fun s => X.vel (q s))
          h1 h2).clm_apply (hE t (hsub ht)).1.differentiableAt
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hI'.mem_nhds ht] with s hs
      let e' : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective (X.vel (q s))
        (LinearMap.ker_eq_bot.mpr (X.vel_injective (hU s hs)))
        (LinearMap.range_eq_top.mpr (X.vel_surjective (hU s hs)))
      have h4 : ContinuousLinearMap.inverse (X.vel (q s)) = (e'.symm : E3 →L[ℝ] E3) :=
        ContinuousLinearMap.inverse_equiv e'
      rw [h4, ← hΩ s hs]
      exact (e'.symm_apply_apply (deriv q s)).symm
    refine (isMotion_iff (a := deriv (deriv q)) (fun t ht => contDiffAt_freeBodyL J (hU t ht)) hd
      fun t ht => (hv t ht).hasDerivAt).mpr fun t ht => ?_
    obtain ⟨w', h2, h3⟩ := lagrangeExpr_freeBodyL hJ hI' hd hU ht (hv t ht)
    have h4 : w' = Ω' t := by
      refine h2.unique ((hE t (hsub ht)).1.congr_of_eventuallyEq ?_)
      filter_upwards [hI'.mem_nhds ht] with s hs using hΩ s hs
    refine ContinuousLinearMap.ext fun w => ?_
    rw [h3, h4, hΩ t ht, (hE t (hsub ht)).2, sub_self, inner_zero_left]
    rfl

end EulerEquations

/-! ### The free body -/

section FreeBody

/-- Twice the energy, `I_1 Ω_1² + I_2 Ω_2² + I_3 Ω_3²`. -/
noncomputable def twoE (a : Fin 3 → ℝ) (Ω : E3) : ℝ :=
  a 0 * Ω 0 ^ 2 + a 1 * Ω 1 ^ 2 + a 2 * Ω 2 ^ 2

/-- The square of the length of the momentum, `I_1² Ω_1² + I_2² Ω_2² + I_3² Ω_3²`. -/
noncomputable def sqM (a : Fin 3 → ℝ) (Ω : E3) : ℝ :=
  a 0 ^ 2 * Ω 0 ^ 2 + a 1 ^ 2 * Ω 1 ^ 2 + a 2 ^ 2 * Ω 2 ^ 2

theorem twoE_eq (a : Fin 3 → ℝ) (Ω : E3) : twoE a Ω = ⟪diagJ a Ω, Ω⟫_ℝ := by
  rw [inner3]
  change _ = a 0 * Ω 0 * Ω 0 + a 1 * Ω 1 * Ω 1 + a 2 * Ω 2 * Ω 2
  rw [twoE]
  ring

theorem sqM_eq (a : Fin 3 → ℝ) (Ω : E3) : sqM a Ω = ‖diagJ a Ω‖ ^ 2 := by
  rw [norm_sq3]
  change _ = (a 0 * Ω 0) ^ 2 + (a 1 * Ω 1) ^ 2 + (a 2 * Ω 2) ^ 2
  rw [sqM]
  ring

/-- The coordinates of a solution of Euler's equations. -/
theorem euler_coord {a : Fin 3 → ℝ} {Ω : ℝ → E3} {t : ℝ}
    (h : HasDerivAt Ω (eulerField a (Ω t)) t) :
    HasDerivAt (fun s => Ω s 0) ((a 1 - a 2) / a 0 * (Ω t 1 * Ω t 2)) t ∧
    HasDerivAt (fun s => Ω s 1) ((a 2 - a 0) / a 1 * (Ω t 2 * Ω t 0)) t ∧
    HasDerivAt (fun s => Ω s 2) ((a 0 - a 1) / a 2 * (Ω t 0 * Ω t 1)) t :=
  ⟨hasDerivAt3.mp h 0, hasDerivAt3.mp h 1, hasDerivAt3.mp h 2⟩

theorem hasDerivAt_twoE {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) {Ω : ℝ → E3} {t : ℝ}
    (h : HasDerivAt Ω (eulerField a (Ω t)) t) : HasDerivAt (fun s => twoE a (Ω s)) 0 t := by
  obtain ⟨h0, h1, h2⟩ := euler_coord h
  have a0 := (ha 0).ne'
  have a1 := (ha 1).ne'
  have a2 := (ha 2).ne'
  refine ((((h0.pow 2).const_mul (a 0)).add ((h1.pow 2).const_mul (a 1))).add
    ((h2.pow 2).const_mul (a 2))).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_sqM {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) {Ω : ℝ → E3} {t : ℝ}
    (h : HasDerivAt Ω (eulerField a (Ω t)) t) : HasDerivAt (fun s => sqM a (Ω s)) 0 t := by
  obtain ⟨h0, h1, h2⟩ := euler_coord h
  have a0 := (ha 0).ne'
  have a1 := (ha 1).ne'
  have a2 := (ha 2).ne'
  refine ((((h0.pow 2).const_mul (a 0 ^ 2)).add ((h1.pow 2).const_mul (a 1 ^ 2))).add
    ((h2.pow 2).const_mul (a 2 ^ 2))).congr_deriv ?_
  field_simp
  ring

theorem contDiff_coord3 (i : Fin 3) : ContDiff ℝ ∞ fun x : E3 => x i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

theorem contDiff_eulerField (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (eulerField a) := by
  refine contDiff_euclidean.mpr fun i => ?_
  have h := contDiff_coord3
  fin_cases i
  · exact contDiff_const.mul ((h 1).mul (h 2))
  · exact contDiff_const.mul ((h 2).mul (h 0))
  · exact contDiff_const.mul ((h 0).mul (h 1))

theorem contDiffAt_eulerField (a : Fin 3 → ℝ) (x : E3) : ContDiffAt ℝ 1 (eulerField a) x :=
  ((contDiff_eulerField a).of_le (mod_cast le_top)).contDiffAt

/-- Euler's equations have a solution for all times with each start. -/
theorem exists_euler_solution {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (w : E3) :
    ∃ Ω : ℝ → E3, Ω 0 = w ∧ ∀ t, HasDerivAt Ω (eulerField a (Ω t)) t := by
  obtain ⟨k, hk, hk'⟩ : ∃ k > 0, ∀ i, k ≤ a i :=
    ⟨min (a 0) (min (a 1) (a 2)), lt_min (ha 0) (lt_min (ha 1) (ha 2)), fun i => by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)⟩
  refine exists_global_solution (contDiffAt_eulerField a)
    (isCompact_closedBall (0 : E3) √(twoE a w / k)) fun I Ω hI hIc h0 hw hΩ t ht => ?_
  have h1 := eq_of_hasDerivAt_zero hI hIc.isPreconnected
    (fun s hs => hasDerivAt_twoE ha (hΩ s hs)) ht h0
  simp only [hw] at h1
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hk, ← h1, norm_sq3, twoE]
  have b0 := mul_le_mul_of_nonneg_right (hk' 0) (sq_nonneg (Ω t 0))
  have b1 := mul_le_mul_of_nonneg_right (hk' 1) (sq_nonneg (Ω t 1))
  have b2 := mul_le_mul_of_nonneg_right (hk' 2) (sq_nonneg (Ω t 2))
  linarith

theorem euler_unique {a : Fin 3 → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {Ω Ω' : ℝ → E3} (h : ∀ t ∈ I, HasDerivAt Ω (eulerField a (Ω t)) t)
    (h' : ∀ t ∈ I, HasDerivAt Ω' (eulerField a (Ω' t)) t) {t₀ : ℝ} (h₀ : t₀ ∈ I)
    (h0 : Ω t₀ = Ω' t₀) : ∀ t ∈ I, Ω t = Ω' t :=
  ode_unique hc (fun _ _ => contDiffAt_eulerField a _) hI h h' h₀ h0

/-- **Proposition (energy and the length of the momentum).** Let `I_1, I_2, I_3 > 0`. The functions
`2E = I_1 Ω_1² + I_2 Ω_2² + I_3 Ω_3²` and `|M|² = I_1² Ω_1² + I_2² Ω_2² + I_3² Ω_3²` are first
integrals of Euler's equations. All solutions exist for all `t ∈ ℝ`. In Lean the last statement
says that each solution on an open interval is a part of a solution on `ℝ`, and that each start
belongs to a solution. -/
@[book "prop:rigb-integrals"]
theorem euler_integrals {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ (I : Set ℝ) (Ω : ℝ → E3), IsOpen I → IsPreconnected I →
      (∀ t ∈ I, HasDerivAt Ω (eulerField a (Ω t)) t) →
      (∀ s ∈ I, ∀ t ∈ I, twoE a (Ω s) = twoE a (Ω t) ∧ sqM a (Ω s) = sqM a (Ω t)) ∧
      ∃ Ω' : ℝ → E3, (∀ t, HasDerivAt Ω' (eulerField a (Ω' t)) t) ∧ ∀ t ∈ I, Ω t = Ω' t) ∧
    ∀ w, ∃ Ω : ℝ → E3, Ω 0 = w ∧ ∀ t, HasDerivAt Ω (eulerField a (Ω t)) t := by
  refine ⟨fun I Ω hI hc h => ⟨fun s hs t ht => ⟨?_, ?_⟩, ?_⟩, exists_euler_solution ha⟩
  · exact eq_of_hasDerivAt_zero hI hc (fun r hr => hasDerivAt_twoE ha (h r hr)) hs ht
  · exact eq_of_hasDerivAt_zero hI hc (fun r hr => hasDerivAt_sqM ha (h r hr)) hs ht
  · rcases I.eq_empty_or_nonempty with h0 | ⟨t₀, h₀⟩
    · obtain ⟨Ω', -, h1⟩ := exists_euler_solution ha 0
      exact ⟨Ω', h1, fun t ht => absurd (h0 ▸ ht) (notMem_empty t)⟩
    · obtain ⟨Ω', h1, h2⟩ := exists_euler_solution ha (Ω t₀)
      have h3 : ∀ t, HasDerivAt (fun s => Ω' (s - t₀)) (eulerField a (Ω' (t - t₀))) t := fun t => by
        have h4 := (h2 (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
        rwa [one_smul] at h4
      refine ⟨fun s => Ω' (s - t₀), h3, euler_unique hI hc h (fun t _ => h3 t) h₀ ?_⟩
      rw [sub_self, h1]

/-- **Definition (polhode).** A polhode is the curve in the body frame along which `M(t)` moves, for
a solution of Euler's equations that is not constant. -/
@[book "def:rigb-polhode"]
def IsPolhode (a : Fin 3 → ℝ) (C : Set E3) : Prop :=
  ∃ Ω : ℝ → E3, (∀ t, HasDerivAt Ω (eulerField a (Ω t)) t) ∧ (∃ t, Ω t ≠ Ω 0) ∧
    C = range fun t => diagJ a (Ω t)

/-- **Definition (polhode).** The curves of `Ω = 𝕀⁻¹ M` have the same name. -/
@[book "def:rigb-polhode"]
def IsVelocityPolhode (a : Fin 3 → ℝ) (C : Set E3) : Prop :=
  ∃ Ω : ℝ → E3, (∀ t, HasDerivAt Ω (eulerField a (Ω t)) t) ∧ (∃ t, Ω t ≠ Ω 0) ∧ C = range Ω

theorem eulerField_eq_zero {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (w : E3) :
    eulerField a w = 0 ↔ w = 0 ∨ ∃ μ : ℝ, diagJ a w = μ • w := by
  have h0 : eulerField a w = 0 ↔ cross (diagJ a w) w = 0 := by
    rw [eq_comm, ← diagJ_eulerField ha, map_zero, eq_comm]
  rw [h0]
  constructor
  · intro h
    rcases eq_or_ne w 0 with hw | hw
    · exact Or.inl hw
    · right
      have h1 := cross_cross_self w (diagJ a w)
      have h2 : cross w (0 : E3) = 0 := by vec3
      rw [cross_comm w (diagJ a w), h, neg_zero, h2] at h1
      have h3 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      refine ⟨(‖w‖ ^ 2)⁻¹ * ⟪w, diagJ a w⟫_ℝ, ?_⟩
      rw [mul_smul, sub_eq_zero.mp h1.symm, smul_smul, inv_mul_cancel₀ h3, one_smul]
  · rintro (h | ⟨μ, h⟩)
    · rw [h]
      vec3
    · rw [h, smul_cross, cross_self, smul_zero]

/-- **Proposition (rotations about a fixed axis).** A solution of Euler's equations is constant
exactly when `Ω = 0` or `Ω` lies on a principal axis. Then `R(t) = R(0) exp(t Ω̂)`: the body turns
with a constant rate about an axis that is fixed in space and in the body. In Lean a vector on a
principal axis is an eigenvector of `𝕀`. -/
@[book "prop:rigb-stationary"]
theorem stationary_rotations {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ Ω : ℝ → E3, (∀ t, HasDerivAt Ω (eulerField a (Ω t)) t) →
      ((∀ t, Ω t = Ω 0) ↔ Ω 0 = 0 ∨ ∃ μ : ℝ, diagJ a (Ω 0) = μ • Ω 0)) ∧
    ∀ (w : E3) (R : ℝ → E3 ≃ₗᵢ[ℝ] E3), (∀ t, IsRotation (R t)) → (∀ t, IsAngularVelocity R w t) →
      (∀ t x, R t x = R 0 (turn w t x)) ∧ ∀ t, R t w = R 0 w := by
  constructor
  · intro Ω h
    rw [← eulerField_eq_zero ha]
    constructor
    · intro hc
      have h1 : HasDerivAt Ω 0 0 := by
        rw [funext hc]
        exact hasDerivAt_const _ _
      exact (h 0).unique h1
    · intro h0 t
      refine euler_unique (Ω' := fun _ => Ω 0) isOpen_univ isPreconnected_univ (fun s _ => h s)
        (fun s _ => ?_) (mem_univ 0) rfl t (mem_univ t)
      rw [h0]
      exact hasDerivAt_const _ _
  · intro w R hR h
    have h1 : ∀ t, R t w = R 0 w := fun t => by
      refine eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ (f := fun s => R s w)
        (fun s _ => ?_) (mem_univ t) (mem_univ 0)
      have h2 := h s w
      rwa [cross_self, map_zero] at h2
    refine ⟨fun t x => ?_, h1⟩
    have h2 := eq_turn (w := R 0 w) (y := fun s => R s x) (fun s => by
      have h3 := h s x
      rwa [(hR s).map_cross, h1 s] at h3) t
    have h4 := eq_turn (w := R 0 w) (y := fun s => R 0 (turn w s x)) (fun s => by
      have h3 := ((R 0).toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_turn w x s)
      have h5 : R 0 (cross w (turn w s x)) = cross (R 0 w) (R 0 (turn w s x)) :=
        (hR 0).map_cross _ _
      rw [← h5]
      exact h3) t
    simp only [turn_zero] at h4
    exact h2.trans h4.symm

/-- A function with the derivative `0` along the solutions is constant along them. -/
theorem SolvesOn.const {V : E3 → E3} {T : ℝ} {x : ℝ → E3} {G : E3 → ℝ} (hx : SolvesOn V T x)
    (h : ∀ t, HasDerivAt x (V (x t)) t → HasDerivAt (fun s => G (x s)) 0 t) (hT : 0 ≤ T) :
    G (x T) = G (x 0) :=
  constant_of_has_deriv_right_zero (f := fun s => G (x s))
    (fun t ht => (h t (hx t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (h t (hx t (Ico_subset_Icc_self ht))).hasDerivWithinAt) T ⟨hT, le_rfl⟩

theorem norm_sq_sub3 (x y : E3) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [norm_sq3]
  rfl

theorem continuous_twoE (a : Fin 3 → ℝ) : Continuous (twoE a) := by
  have h := fun i => (contDiff_coord3 i).continuous
  exact ((continuous_const.mul ((h 0).pow 2)).add (continuous_const.mul ((h 1).pow 2))).add
    (continuous_const.mul ((h 2).pow 2))

theorem continuous_sqM (a : Fin 3 → ℝ) : Continuous (sqM a) := by
  have h := fun i => (contDiff_coord3 i).continuous
  exact ((continuous_const.mul ((h 0).pow 2)).add (continuous_const.mul ((h 1).pow 2))).add
    (continuous_const.mul ((h 2).pow 2))

/-- **Theorem (stable and unstable axes).** Let `I_1 < I_2 < I_3` and `c ≠ 0`. As equilibria of
Euler's equations, `(c, 0, 0)` and `(0, 0, c)` are stable, and `(0, c, 0)` is unstable. -/
@[book "thm:rigb-stability"]
theorem axes_stability {a : Fin 3 → ℝ} (h0 : 0 < a 0) (h01 : a 0 < a 1) (h12 : a 1 < a 2) {c : ℝ}
    (hc : c ≠ 0) : IsStable (eulerField a) !₂[c, 0, 0] ∧ IsStable (eulerField a) !₂[0, 0, c] ∧
      eulerField a !₂[0, c, 0] = 0 ∧ ¬IsStable (eulerField a) !₂[0, c, 0] := by
  have h1 : 0 < a 1 := h0.trans h01
  have h2 : 0 < a 2 := h1.trans h12
  have ha : ∀ i, 0 < a i := fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hc2 : 0 < c ^ 2 := by positivity
  have hball : ∀ (x p : E3) (r : ℝ), x ∈ closedBall p |r| →
      (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 + (x 2 - p 2) ^ 2 ≤ r ^ 2 := fun x p r hx => by
    rw [← norm_sq_sub3, ← sq_abs r]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hx) 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isStable_of_lyapunov (F := fun x => (sqM a x - a 0 * twoE a x)
      + (twoE a x - a 0 * c ^ 2) ^ 2) (r := |c|) ?_ (abs_pos.mpr hc) ?_ ?_ ?_
    · refine ext3 ?_ ?_ ?_
      · change (a 1 - a 2) / a 0 * (0 * 0) = 0
        ring
      · change (a 2 - a 0) / a 1 * (0 * c) = 0
        ring
      · change (a 0 - a 1) / a 2 * (c * 0) = 0
        ring
    · exact (((continuous_sqM a).sub (continuous_const.mul (continuous_twoE a))).add
        (((continuous_twoE a).sub continuous_const).pow 2)).continuousOn
    · intro x hx hne
      have h3 := hball x _ c hx
      change (x 0 - c) ^ 2 + (x 1 - 0) ^ 2 + (x 2 - 0) ^ 2 ≤ c ^ 2 at h3
      have h4 : (sqM a !₂[c, 0, 0] - a 0 * twoE a !₂[c, 0, 0])
          + (twoE a !₂[c, 0, 0] - a 0 * c ^ 2) ^ 2 = 0 := by
        change (a 0 ^ 2 * c ^ 2 + a 1 ^ 2 * 0 ^ 2 + a 2 ^ 2 * 0 ^ 2
          - a 0 * (a 0 * c ^ 2 + a 1 * 0 ^ 2 + a 2 * 0 ^ 2))
          + (a 0 * c ^ 2 + a 1 * 0 ^ 2 + a 2 * 0 ^ 2 - a 0 * c ^ 2) ^ 2 = 0
        ring
      have h5 : sqM a x - a 0 * twoE a x
          = a 1 * (a 1 - a 0) * x 1 ^ 2 + a 2 * (a 2 - a 0) * x 2 ^ 2 := by
        rw [sqM, twoE]
        ring
      have k1 : 0 < a 1 * (a 1 - a 0) := mul_pos h1 (sub_pos.mpr h01)
      have k2 : 0 < a 2 * (a 2 - a 0) := mul_pos h2 (sub_pos.mpr (h01.trans h12))
      change _ < (sqM a x - a 0 * twoE a x) + (twoE a x - a 0 * c ^ 2) ^ 2
      rw [h4, h5]
      have k3 := mul_nonneg k1.le (sq_nonneg (x 1))
      have k4 := mul_nonneg k2.le (sq_nonneg (x 2))
      have k5 := sq_nonneg (twoE a x - a 0 * c ^ 2)
      refine lt_of_le_of_ne (by linarith) fun h6 => hne ?_
      have e1 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp (by linarith : a 1 * (a 1 - a 0) * x 1 ^ 2 = 0)).resolve_left k1.ne')
      have e2 : x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp (by linarith : a 2 * (a 2 - a 0) * x 2 ^ 2 = 0)).resolve_left k2.ne')
      have e3 : twoE a x - a 0 * c ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
      rw [twoE, e1, e2] at e3
      have e4 : a 0 * ((x 0 - c) * (x 0 + c)) = 0 := by linear_combination e3
      rcases mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left h0.ne') with e5 | e5
      · exact ext3 (sub_eq_zero.mp e5) e1 e2
      · have e6 : x 0 = -c := eq_neg_of_add_eq_zero_left e5
        rw [e6, e1, e2] at h3
        nlinarith
    · intro T hT x hx _
      have e1 := hx.const (fun t ht => hasDerivAt_twoE ha ht) hT
      have e2 := hx.const (fun t ht => hasDerivAt_sqM ha ht) hT
      change (sqM a (x T) - a 0 * twoE a (x T)) + (twoE a (x T) - a 0 * c ^ 2) ^ 2 ≤ _
      rw [e1, e2]
  · refine isStable_of_lyapunov (F := fun x => (a 2 * twoE a x - sqM a x)
      + (twoE a x - a 2 * c ^ 2) ^ 2) (r := |c|) ?_ (abs_pos.mpr hc) ?_ ?_ ?_
    · refine ext3 ?_ ?_ ?_
      · change (a 1 - a 2) / a 0 * (0 * c) = 0
        ring
      · change (a 2 - a 0) / a 1 * (c * 0) = 0
        ring
      · change (a 0 - a 1) / a 2 * (0 * 0) = 0
        ring
    · exact (((continuous_const.mul (continuous_twoE a)).sub (continuous_sqM a)).add
        (((continuous_twoE a).sub continuous_const).pow 2)).continuousOn
    · intro x hx hne
      have h3 := hball x _ c hx
      change (x 0 - 0) ^ 2 + (x 1 - 0) ^ 2 + (x 2 - c) ^ 2 ≤ c ^ 2 at h3
      have h4 : (a 2 * twoE a !₂[0, 0, c] - sqM a !₂[0, 0, c])
          + (twoE a !₂[0, 0, c] - a 2 * c ^ 2) ^ 2 = 0 := by
        change (a 2 * (a 0 * 0 ^ 2 + a 1 * 0 ^ 2 + a 2 * c ^ 2)
          - (a 0 ^ 2 * 0 ^ 2 + a 1 ^ 2 * 0 ^ 2 + a 2 ^ 2 * c ^ 2))
          + (a 0 * 0 ^ 2 + a 1 * 0 ^ 2 + a 2 * c ^ 2 - a 2 * c ^ 2) ^ 2 = 0
        ring
      have h5 : a 2 * twoE a x - sqM a x
          = a 0 * (a 2 - a 0) * x 0 ^ 2 + a 1 * (a 2 - a 1) * x 1 ^ 2 := by
        rw [sqM, twoE]
        ring
      have k1 : 0 < a 0 * (a 2 - a 0) := mul_pos h0 (sub_pos.mpr (h01.trans h12))
      have k2 : 0 < a 1 * (a 2 - a 1) := mul_pos h1 (sub_pos.mpr h12)
      change _ < (a 2 * twoE a x - sqM a x) + (twoE a x - a 2 * c ^ 2) ^ 2
      rw [h4, h5]
      have k3 := mul_nonneg k1.le (sq_nonneg (x 0))
      have k4 := mul_nonneg k2.le (sq_nonneg (x 1))
      have k5 := sq_nonneg (twoE a x - a 2 * c ^ 2)
      refine lt_of_le_of_ne (by linarith) fun h6 => hne ?_
      have e1 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp (by linarith : a 0 * (a 2 - a 0) * x 0 ^ 2 = 0)).resolve_left k1.ne')
      have e2 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp (by linarith : a 1 * (a 2 - a 1) * x 1 ^ 2 = 0)).resolve_left k2.ne')
      have e3 : twoE a x - a 2 * c ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
      rw [twoE, e1, e2] at e3
      have e4 : a 2 * ((x 2 - c) * (x 2 + c)) = 0 := by linear_combination e3
      rcases mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left h2.ne') with e5 | e5
      · exact ext3 e1 e2 (sub_eq_zero.mp e5)
      · have e6 : x 2 = -c := eq_neg_of_add_eq_zero_left e5
        rw [e6, e1, e2] at h3
        nlinarith
    · intro T hT x hx _
      have e1 := hx.const (fun t ht => hasDerivAt_twoE ha ht) hT
      have e2 := hx.const (fun t ht => hasDerivAt_sqM ha ht) hT
      change (a 2 * twoE a (x T) - sqM a (x T)) + (twoE a (x T) - a 2 * c ^ 2) ^ 2 ≤ _
      rw [e1, e2]
  · refine ext3 ?_ ?_ ?_
    · change (a 1 - a 2) / a 0 * (c * 0) = 0
      ring
    · change (a 2 - a 0) / a 1 * (0 * 0) = 0
      ring
    · change (a 0 - a 1) / a 2 * (0 * c) = 0
      ring
  · obtain ⟨k, hk, hk1, hk2⟩ : ∃ k > 0, k ≤ (a 2 - a 1) / a 0 ∧ k ≤ (a 1 - a 0) / a 2 :=
      ⟨min ((a 2 - a 1) / a 0) ((a 1 - a 0) / a 2),
        lt_min (div_pos (sub_pos.mpr h12) h0) (div_pos (sub_pos.mpr h01) h2),
        min_le_left _ _, min_le_right _ _⟩
    let W : E3 → ℝ := fun x => -c * (x 0 * x 2)
    have hW : ContDiff ℝ ∞ W := contDiff_const.mul ((contDiff_coord3 0).mul (contDiff_coord3 2))
    have hWd : ∀ x, HasFDerivAt W (fderiv ℝ W x) x := fun x =>
      (hW.differentiable (by simp) x).hasFDerivAt
    -- The derivative of `W` along a solution, and its bound from below on the ball.
    have hval : ∀ x : E3, fderiv ℝ W x (eulerField a x)
        = c * x 1 * ((a 2 - a 1) / a 0 * x 2 ^ 2 + (a 1 - a 0) / a 2 * x 0 ^ 2) := fun x => by
      have d1 : HasDerivAt (fun s : ℝ => x + s • eulerField a x) (eulerField a x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eulerField a x)).const_add x
      have d2 : HasDerivAt (fun s : ℝ => W (x + s • eulerField a x))
          (fderiv ℝ W x (eulerField a x)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := W)
          (f := fun s : ℝ => x + s • eulerField a x) ?_ d1
        rw [zero_smul, add_zero]
        exact hWd x
      have d3 := hasDerivAt3.mp d1
      have d4 := ((d3 0).mul (d3 2)).const_mul (-c)
      refine (d2.unique d4).trans ?_
      simp only [zero_smul, add_zero]
      change -c * ((a 1 - a 2) / a 0 * (x 1 * x 2) * x 2
        + x 0 * ((a 0 - a 1) / a 2 * (x 0 * x 1))) = _
      ring
    have hlow : ∀ x ∈ closedBall (!₂[0, c, 0] : E3) (|c| / 2),
        c ^ 2 / 2 * (k * (x 0 ^ 2 + x 2 ^ 2)) ≤ fderiv ℝ W x (eulerField a x) := fun x hx => by
      have h3 := hball x _ (c / 2) (by rwa [abs_div, abs_two])
      change (x 0 - 0) ^ 2 + (x 1 - c) ^ 2 + (x 2 - 0) ^ 2 ≤ (c / 2) ^ 2 at h3
      have h4 : c ^ 2 / 2 ≤ c * x 1 := by
        have h5 : (x 1 - c) ^ 2 ≤ (c / 2) ^ 2 := by
          linarith [sq_nonneg (x 0 - 0), sq_nonneg (x 2 - 0)]
        nlinarith [sq_nonneg (x 1)]
      rw [hval]
      have h6 : k * (x 0 ^ 2 + x 2 ^ 2)
          ≤ (a 2 - a 1) / a 0 * x 2 ^ 2 + (a 1 - a 0) / a 2 * x 0 ^ 2 := by
        have b1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (x 2))
        have b2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (x 0))
        linarith
      exact mul_le_mul h4 h6 (by positivity) (by linarith)
    refine not_isStable_of_growth (ε := |c| / 2) (by positivity)
      (fun x _ => contDiffAt_eulerField a x) (W := W) (W' := fderiv ℝ W) (fun x _ => hWd x)
      fun δ hδ => ?_
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ^ 2 * (1 + c ^ 2) < δ ^ 2 := by
      have h3 : 0 < 1 + c ^ 2 := by positivity
      refine ⟨√(δ ^ 2 / (2 * (1 + c ^ 2))), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      have h4 : δ ^ 2 / (2 * (1 + c ^ 2)) * (1 + c ^ 2) = δ ^ 2 / 2 := by field_simp
      rw [h4]
      linarith [pow_pos hδ 2]
    refine ⟨!₂[η, c, -(c * η)], ?_, c ^ 2 / 2 * (k * (2 * (c * η) ^ 2 / (1 + c ^ 2))),
      by positivity, fun T hT x hx0 hx hin => ?_⟩
    · refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
      rw [norm_sq_sub3]
      change (η - 0) ^ 2 + (c - c) ^ 2 + (-(c * η) - 0) ^ 2 < δ ^ 2
      linarith
    · refine le_trans ?_ (hlow (x T) (hin T ⟨hT, le_rfl⟩))
      have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => W (x t))
          (fderiv ℝ W (x t) (eulerField a (x t))) t := fun t ht =>
        HasFDerivAt.comp_hasDerivAt t (l := W) (f := x) (hWd (x t)) (hx t ht)
      have hmono : MonotoneOn (fun t => W (x t)) (Icc 0 T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
          (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht => ?_
        have ht' := interior_subset ht
        rw [(hd t ht').deriv]
        exact le_trans (by positivity) (hlow (x t) (hin t ht'))
      have h3 := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
      simp only [hx0] at h3
      change -c * (η * -(c * η)) ≤ -c * (x T 0 * x T 2) at h3
      have h4 : (c * η) ^ 2 ≤ (1 + c ^ 2) / 2 * (x T 0 ^ 2 + x T 2 ^ 2) := by
        nlinarith [sq_nonneg (c * x T 0 + x T 2), sq_nonneg (c * x T 2), sq_nonneg (x T 0)]
      have h5 : 2 * (c * η) ^ 2 / (1 + c ^ 2) ≤ x T 0 ^ 2 + x T 2 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      gcongr

/-- **Proposition (the ellipsoid rolls on a plane).** Let the free body move with `E > 0`. The plane
`Π = {x : x · M_s = √(2E)}` is fixed in space, at the distance `√(2E)/|M|` from `0`. At each time
`R(t) ℰ` touches `Π` at exactly one point, `x = Ω_s/√(2E)`. The point of the body at `x` has the
velocity `0`. So the ellipsoid rolls on `Π` without slipping, with its center at rest. In Lean `P`
is the vector `M_s` and `e` is the number `2E`, both constant. The body touches the plane at `x`:
it lies on one side of `Π` and meets it only at `x`. -/
@[book "prop:rigb-poinsot"]
theorem poinsot {J : E3 →L[ℝ] E3} (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    (hpos : ∀ w, w ≠ 0 → 0 < ⟪J w, w⟫_ℝ) {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {Ω Ω' : ℝ → E3} (hR : ∀ t ∈ I, IsAngularVelocity R (Ω t) t)
    (hΩ : ∀ t ∈ I, HasDerivAt Ω (Ω' t) t) (hE : ∀ t ∈ I, J (Ω' t) = cross (J (Ω t)) (Ω t))
    {t₀ : ℝ} (h₀ : t₀ ∈ I) (hE0 : 0 < ⟪J (Ω t₀), Ω t₀⟫_ℝ) :
    ∃ (P : E3) (e : ℝ), 0 < e ∧
      IsLeast ((fun x : E3 => ‖x‖) '' {x | ⟪x, P⟫_ℝ = √e}) (√e / ‖P‖) ∧
      ∀ t ∈ I, R t (J (Ω t)) = P ∧ ⟪J (Ω t), Ω t⟫_ℝ = e ∧ ‖J (Ω t)‖ = ‖P‖ ∧
        (∀ x ∈ R t '' {w | ⟪J w, w⟫_ℝ = 1}, ⟪x, P⟫_ℝ ≤ √e) ∧
        (∀ x, (x ∈ R t '' {w | ⟪J w, w⟫_ℝ = 1} ∧ ⟪x, P⟫_ℝ = √e) ↔ x = (√e)⁻¹ • R t (Ω t)) ∧
        HasDerivAt (fun s => R s ((√e)⁻¹ • Ω t)) 0 t := by
  have hJΩ : ∀ t ∈ I, HasDerivAt (fun s => J (Ω s)) (J (Ω' t)) t := fun t ht =>
    J.hasFDerivAt.comp_hasDerivAt t (hΩ t ht)
  have hP : ∀ t ∈ I, R t (J (Ω t)) = R t₀ (J (Ω t₀)) := fun t ht =>
    eq_of_hasDerivAt_zero hI hc (f := fun s => R s (J (Ω s))) (fun s hs =>
      (hasDerivAt_space_momentum (M := fun s => J (Ω s)) (hR s hs) (hJΩ s hs)).mpr (hE s hs)) ht h₀
  have he : ∀ t ∈ I, ⟪J (Ω t), Ω t⟫_ℝ = ⟪J (Ω t₀), Ω t₀⟫_ℝ := fun t ht =>
    eq_of_hasDerivAt_zero hI hc (f := fun s => ⟪J (Ω s), Ω s⟫_ℝ) (fun s hs => by
      refine ((hJΩ s hs).inner ℝ (hΩ s hs)).congr_deriv ?_
      have h1 : ⟪cross (J (Ω s)) (Ω s), Ω s⟫_ℝ = 0 := by
        rw [real_inner_comm, inner_cross_right]
      rw [hJ (Ω s), hE s hs, real_inner_comm, h1, add_zero]) ht h₀
  obtain ⟨e, he0⟩ : ∃ e, e = ⟪J (Ω t₀), Ω t₀⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨P, hP0⟩ : ∃ P, P = R t₀ (J (Ω t₀)) := ⟨_, rfl⟩
  rw [← he0] at hE0 he
  rw [← hP0] at hP
  have hs : 0 < √e := Real.sqrt_pos.mpr hE0
  have hss : √e * √e = e := Real.mul_self_sqrt hE0.le
  have hPne : P ≠ 0 := fun h => by
    rw [hP0, ← map_zero (R t₀)] at h
    rw [(R t₀).injective h, inner_zero_left] at he0
    exact hE0.ne' he0
  have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  refine ⟨P, e, hE0, ⟨⟨(√e / ‖P‖ ^ 2) • P, ?_, ?_⟩, ?_⟩, fun t ht => ?_⟩
  · change ⟪(√e / ‖P‖ ^ 2) • P, P⟫_ℝ = √e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
  · change ‖(√e / ‖P‖ ^ 2) • P‖ = √e / ‖P‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  · rintro _ ⟨x, hx, rfl⟩
    change ⟪x, P⟫_ℝ = √e at hx
    change √e / ‖P‖ ≤ ‖x‖
    rw [div_le_iff₀ hPn, ← hx]
    exact real_inner_le_norm x P
  · have hin : ∀ w, ⟪R t w, P⟫_ℝ = ⟪J w, Ω t⟫_ℝ := fun w => by
      rw [← hP t ht, (R t).inner_map_map, hJ]
    have hpt : ⟪J ((√e)⁻¹ • Ω t), (√e)⁻¹ • Ω t⟫_ℝ = 1 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, he t ht,
        inv_mul_eq_iff_eq_mul₀ hs.ne', inv_mul_eq_iff_eq_mul₀ hs.ne', mul_one, hss]
    have hexp : ∀ w, ⟪J w, w⟫_ℝ = 1 →
        ⟪J (w - (√e)⁻¹ • Ω t), w - (√e)⁻¹ • Ω t⟫_ℝ = 2 - 2 * ((√e)⁻¹ * ⟪J w, Ω t⟫_ℝ) :=
      fun w hw => by
        have h1 : ⟪J ((√e)⁻¹ • Ω t), w⟫_ℝ = (√e)⁻¹ * ⟪J w, Ω t⟫_ℝ := by
          rw [hJ, real_inner_comm, real_inner_smul_right]
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hw, hpt, h1,
          real_inner_smul_right]
        ring
    have hle : ∀ w, ⟪J w, w⟫_ℝ = 1 → ⟪J w, Ω t⟫_ℝ ≤ √e ∧
        (⟪J w, Ω t⟫_ℝ = √e → w = (√e)⁻¹ • Ω t) := fun w hw => by
      have h1 := hexp w hw
      constructor
      · have h2 : 0 ≤ ⟪J (w - (√e)⁻¹ • Ω t), w - (√e)⁻¹ • Ω t⟫_ℝ := by
          rcases eq_or_ne (w - (√e)⁻¹ • Ω t) 0 with h | h
          · rw [h, inner_zero_right]
          · exact (hpos _ h).le
        rw [h1] at h2
        have h3 : (√e)⁻¹ * ⟪J w, Ω t⟫_ℝ ≤ 1 := by linarith
        rwa [inv_mul_le_iff₀ hs, mul_one] at h3
      · intro h2
        rw [h2, inv_mul_cancel₀ hs.ne'] at h1
        by_contra h3
        have h4 := hpos _ (sub_ne_zero.mpr h3)
        rw [h1] at h4
        norm_num at h4
    refine ⟨hP t ht, he t ht, ?_, ?_, fun x => ⟨?_, fun hx => ⟨⟨(√e)⁻¹ • Ω t, hpt, ?_⟩, ?_⟩⟩, ?_⟩
    · rw [← hP t ht, (R t).norm_map]
    · rintro _ ⟨w, hw, rfl⟩
      rw [hin]
      exact (hle w hw).1
    · rintro ⟨⟨w, hw, rfl⟩, h1⟩
      rw [hin] at h1
      rw [(hle w hw).2 h1, map_smul]
    · rw [map_smul, hx]
    · rw [hx, ← map_smul, hin, map_smul, real_inner_smul_left, he t ht,
        inv_mul_eq_iff_eq_mul₀ hs.ne', hss]
    · have h1 := hR t ht ((√e)⁻¹ • Ω t)
      rwa [cross_smul, cross_self, smul_zero, map_zero] at h1

end FreeBody

/-! ### The middle component -/

section Quadrature

/-- The system `x' = σ y z`, `y' = -σ x z`, `z' = -σ x y` with the two integrals `x² + y² = a²` and
`x² + z² = b²`. Euler's equations of the free body have this form after a change of scale. -/
structure JacobiMotion (σ a b : ℝ) (x y z : ℝ → ℝ) : Prop where
  hσ : 0 < σ
  ha : 0 < a
  hb : 0 < b
  dx : ∀ t, HasDerivAt x (σ * (y t * z t)) t
  dy : ∀ t, HasDerivAt y (-(σ * (x t * z t))) t
  dz : ∀ t, HasDerivAt z (-(σ * (x t * y t))) t
  hy : ∀ t, x t ^ 2 + y t ^ 2 = a ^ 2
  hz : ∀ t, x t ^ 2 + z t ^ 2 = b ^ 2

/-- The time between two turning points of the middle component. -/
noncomputable def flipTime (σ a b : ℝ) : ℝ :=
  ∫ x in (-a)..a, 1 / (σ * √((b ^ 2 - x ^ 2) * (a ^ 2 - x ^ 2)))

namespace JacobiMotion

variable {σ a b : ℝ} {x y z : ℝ → ℝ}

theorem swap (h : JacobiMotion σ a b x y z) : JacobiMotion σ b a x z y where
  hσ := h.hσ
  ha := h.hb
  hb := h.ha
  dx t := (h.dx t).congr_deriv (by ring)
  dy := h.dz
  dz := h.dy
  hy := h.hz
  hz := h.hy

/-- Two solutions that agree at one time agree at all times. -/
theorem ext {a' b' : ℝ} {x' y' z' : ℝ → ℝ} (h : JacobiMotion σ a b x y z)
    (h' : JacobiMotion σ a' b' x' y' z') {t₀ : ℝ} (h1 : x t₀ = x' t₀) (h2 : y t₀ = y' t₀)
    (h3 : z t₀ = z' t₀) (t : ℝ) : x t = x' t ∧ y t = y' t ∧ z t = z' t := by
  have hV : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ =>
      (σ * (q.2.1 * q.2.2), -(σ * (q.1 * q.2.2)), -(σ * (q.1 * q.2.1))) := by
    fun_prop
  have h4 := ode_unique (x := fun s => (x s, y s, z s)) (y := fun s => (x' s, y' s, z' s))
    isPreconnected_univ (fun s _ => hV.contDiffAt) isOpen_univ
    (fun s _ => (h.dx s).prodMk ((h.dy s).prodMk (h.dz s)))
    (fun s _ => (h'.dx s).prodMk ((h'.dy s).prodMk (h'.dz s))) (mem_univ t₀)
    (by simp only [h1, h2, h3]) t (mem_univ t)
  have h5 := Prod.mk.inj h4
  have h6 := Prod.mk.inj h5.2
  exact ⟨h5.1, h6.1, h6.2⟩

/-- Where `y` vanishes, the motion is symmetric in time. -/
theorem reflect (h : JacobiMotion σ a b x y z) {t₀ : ℝ} (h0 : y t₀ = 0) (t : ℝ) :
    x (2 * t₀ - t) = x t ∧ y (2 * t₀ - t) = -y t ∧ z (2 * t₀ - t) = z t := by
  have hsub : ∀ s, HasDerivAt (fun r : ℝ => 2 * t₀ - r) (-1) s := fun s =>
    (hasDerivAt_id s).const_sub (2 * t₀)
  have h1 : JacobiMotion σ a b (fun s => x (2 * t₀ - s)) (fun s => -y (2 * t₀ - s))
      (fun s => z (2 * t₀ - s)) :=
    { hσ := h.hσ
      ha := h.ha
      hb := h.hb
      dx := fun s => by
        refine ((h.dx (2 * t₀ - s)).comp s (hsub s)).congr_deriv ?_
        ring
      dy := fun s => by
        refine ((h.dy (2 * t₀ - s)).comp s (hsub s)).neg.congr_deriv ?_
        ring
      dz := fun s => by
        refine ((h.dz (2 * t₀ - s)).comp s (hsub s)).congr_deriv ?_
        ring
      hy := fun s => by
        rw [neg_sq]
        exact h.hy _
      hz := fun s => h.hz _ }
  have h2 : 2 * t₀ - t₀ = t₀ := by ring
  obtain ⟨e1, e2, e3⟩ := h1.ext h (t₀ := t₀) (by simp only [h2]) (by simp only [h2, h0, neg_zero])
    (by simp only [h2]) t
  exact ⟨e1, neg_eq_iff_eq_neg.mp e2, e3⟩

/-- The middle component moves in a potential well. -/
theorem wellMotion (h : JacobiMotion σ a b x y z) (hab : a < b) :
    WellMotion 1 univ (fun q => -(1 / 2 * σ ^ 2 * ((b ^ 2 - q ^ 2) * (a ^ 2 - q ^ 2))))
      (fun q => σ ^ 2 * (q * (a ^ 2 + b ^ 2 - 2 * q ^ 2))) (-a) a 0 x
      (fun t => σ * (y t * z t)) := by
  have hσ := h.hσ
  have ha := h.ha
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  exact
    { hm := one_pos
      hab := by linarith
      hJ := isOpen_univ
      sub := subset_univ _
      dU := fun q _ => by
        have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * q) q := by
          simpa using hasDerivAt_pow 2 q
        refine (((h1.const_sub (b ^ 2)).mul (h1.const_sub (a ^ 2))).const_mul
          (1 / 2 * σ ^ 2)).neg.congr_deriv ?_
        ring
      dU' := by
        have h1 : ContDiff ℝ 1 fun q : ℝ => σ ^ 2 * (q * (a ^ 2 + b ^ 2 - 2 * q ^ 2)) := by
          fun_prop
        exact h1.contDiffOn
      Ua := by ring
      Ub := by ring
      lt := fun q hq => by
        have h1 : 0 < a ^ 2 - q ^ 2 := by nlinarith [hq.1, hq.2]
        have h2 : 0 < b ^ 2 - q ^ 2 := by linarith
        have h3 : 0 < 1 / 2 * σ ^ 2 * ((b ^ 2 - q ^ 2) * (a ^ 2 - q ^ 2)) := by positivity
        linarith
      da := by
        have h1 : 0 < σ ^ 2 * (a * (b ^ 2 - a ^ 2)) := by positivity
        linear_combination h1
      db := by
        have h1 : 0 < σ ^ 2 * (a * (b ^ 2 - a ^ 2)) := by positivity
        linear_combination h1
      mem := fun _ => mem_univ _
      dx := h.dx
      dv := fun t => by
        simp only [one_mul]
        refine (((h.dy t).mul (h.dz t)).const_mul σ).congr_deriv ?_
        linear_combination (-σ ^ 2 * x t) * h.hy t + (-σ ^ 2 * x t) * h.hz t
      start := by
        have h1 := h.hy 0
        exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y 0)]) ha.le)
      energy := by
        have h1 : y 0 ^ 2 = a ^ 2 - x 0 ^ 2 := by linarith [h.hy 0]
        have h2 : z 0 ^ 2 = b ^ 2 - x 0 ^ 2 := by linarith [h.hz 0]
        linear_combination (1 / 2 * σ ^ 2 * z 0 ^ 2) * h1
          + (1 / 2 * σ ^ 2 * (a ^ 2 - x 0 ^ 2)) * h2 }

/-- The motion for `a < b`: turning points, monotone parts, and the period. -/
theorem period (h : JacobiMotion σ a b x y z) (hab : a < b) :
    0 < flipTime σ a b ∧
    (∀ t, x (t + 2 * flipTime σ a b) = x t ∧ y (t + 2 * flipTime σ a b) = y t ∧
      z (t + 2 * flipTime σ a b) = z t) ∧
    (∀ P, 0 < P → Function.Periodic x P → 2 * flipTime σ a b ≤ P) ∧
    ∃ t₀, ∀ n : ℤ,
      x (t₀ + n * (2 * flipTime σ a b)) = -a ∧
      x (t₀ + n * (2 * flipTime σ a b) + flipTime σ a b) = a ∧
      StrictMonoOn x (Icc (t₀ + n * (2 * flipTime σ a b))
        (t₀ + n * (2 * flipTime σ a b) + flipTime σ a b)) ∧
      StrictAntiOn x (Icc (t₀ + n * (2 * flipTime σ a b) + flipTime σ a b)
        (t₀ + n * (2 * flipTime σ a b) + 2 * flipTime σ a b)) := by
  have hσ := h.hσ
  have hw := h.wellMotion hab
  have hy0 : ∀ t, σ * (y t * z t) = 0 → y t = 0 := fun t ht => by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hσ.ne') with h1 | h1
    · exact h1
    · exfalso
      have h2 := h.hy t
      have h3 := h.hz t
      rw [h1] at h3
      nlinarith [sq_nonneg (y t), h.ha]
  obtain ⟨t₀, hv0, hx0⟩ := hw.exists_left_turn
  obtain ⟨t₁, h01, hv1, hx1, hpos⟩ := hw.next_turn hx0
  have hxc : ContinuousOn x (Icc t₀ t₁) := fun r _ => (h.dx r).continuousAt.continuousWithinAt
  obtain ⟨hmono, -, hint⟩ := image_of_deriv_pos h01 hxc (fun t _ => h.dx t) hpos
  have hT : flipTime σ a b = t₁ - t₀ := by
    have h1 := hint fun q => 1 / (σ * √((b ^ 2 - q ^ 2) * (a ^ 2 - q ^ 2)))
    rw [hx0, hx1] at h1
    rw [flipTime, h1, intervalIntegral.integral_of_le h01.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ioo
        fun t ht => ?_,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01.le,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have h2 := hpos t ht
    have h3 : 0 < y t * z t := (mul_pos_iff_of_pos_left hσ).mp h2
    have h4 : (b ^ 2 - x t ^ 2) * (a ^ 2 - x t ^ 2) = (y t * z t) ^ 2 := by
      rw [← h.hy t, ← h.hz t]
      ring
    change σ * (y t * z t) * (1 / (σ * √((b ^ 2 - x t ^ 2) * (a ^ 2 - x t ^ 2)))) = 1
    rw [h4, Real.sqrt_sq h3.le]
    exact mul_one_div_cancel h2.ne'
  obtain ⟨T, hTT⟩ : ∃ T, T = flipTime σ a b := ⟨_, rfl⟩
  have ht₁ : t₁ = t₀ + T := by rw [hTT, hT]; ring
  rw [← hTT]
  have hTp : 0 < T := by linarith
  have r0 := h.reflect (hy0 t₀ hv0)
  have r1 := h.reflect (hy0 t₁ hv1)
  have hper : ∀ t, x (t + 2 * T) = x t ∧ y (t + 2 * T) = y t ∧ z (t + 2 * T) = z t := fun t => by
    have h1 := r1 (2 * t₀ - t)
    have h2 := r0 t
    have h3 : 2 * t₁ - (2 * t₀ - t) = t + 2 * T := by rw [ht₁]; ring
    rw [h3, h2.1, h2.2.1, h2.2.2, neg_neg] at h1
    exact h1
  have hanti : StrictAntiOn x (Icc t₁ (t₀ + 2 * T)) := fun s hs r hr hsr => by
    rw [← (r1 s).1, ← (r1 r).1]
    exact hmono ⟨by linarith [hr.2], by linarith [hr.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (by linarith)
  refine ⟨hTp, hper, fun P hP hP' => ?_, t₀, fun n => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := hP' t₀
    rcases le_total (t₀ + P) t₁ with h2 | h2
    · exact (hmono (left_mem_Icc.mpr h01.le) ⟨by linarith, h2⟩ (by linarith : t₀ < t₀ + P)).ne' h1
    · have h3 := hanti ⟨h2, by linarith⟩ (right_mem_Icc.mpr (by linarith))
        (by linarith : t₀ + P < t₀ + 2 * T)
      rw [(hper t₀).1] at h3
      exact h3.ne' h1
  · have hP : Function.Periodic x (2 * T) := fun t => (hper t).1
    have hn : ∀ t, x (t + n * (2 * T)) = x t := fun t => hP.int_mul n t
    have hn' : ∀ t, x (t - n * (2 * T)) = x t := fun t => by
      rw [← hn (t - n * (2 * T)), sub_add_cancel]
    refine ⟨(hn t₀).trans hx0, ?_, fun s hs r hr hsr => ?_, fun s hs r hr hsr => ?_⟩
    · have h1 : t₀ + n * (2 * T) + T = t₁ + n * (2 * T) := by rw [ht₁]; ring
      rw [h1, hn, hx1]
    · rw [← hn' s, ← hn' r]
      exact hmono ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (by linarith)
    · rw [← hn' s, ← hn' r]
      exact hanti ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (by linarith)

/-- A solution of `x' = σ (a² - x²)` with `|x(0)| < a` is a `tanh`. -/
theorem _root_.Math3.C8.eq_tanh {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (σ * (a ^ 2 - x t ^ 2)) t) (h0 : x 0 ^ 2 < a ^ 2) :
    ∃ t₀, ∀ t, x t = a * Real.tanh (σ * a * (t - t₀)) := by
  have h1 := abs_lt.mp (abs_lt_of_sq_lt_sq h0 ha.le)
  have h2 : x 0 / a ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ ha]
      linarith [h1.1]
    · rw [div_lt_iff₀ ha]
      linarith [h1.2]
  obtain ⟨u, hu⟩ : ∃ u, u = Real.artanh (x 0 / a) := ⟨_, rfl⟩
  have hu' : a * Real.tanh u = x 0 := by
    rw [hu, Real.tanh_artanh h2, mul_div_cancel₀ _ ha.ne']
  have hc : σ * a ≠ 0 := (mul_pos hσ ha).ne'
  refine ⟨-(u / (σ * a)), fun t => ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => a * Real.tanh (σ * a * (s - -(u / (σ * a)))))
      (σ * (a ^ 2 - (a * Real.tanh (σ * a * (s - -(u / (σ * a))))) ^ 2)) s := fun s => by
    have h3 : HasDerivAt (fun s => σ * a * (s - -(u / (σ * a)))) (σ * a) s := by
      simpa using ((hasDerivAt_id s).sub_const (-(u / (σ * a)))).const_mul (σ * a)
    obtain ⟨w, hw⟩ : ∃ w, w = σ * a * (s - -(u / (σ * a))) := ⟨_, rfl⟩
    have hcw := (Real.cosh_pos w).ne'
    have h4 : HasDerivAt Real.tanh (1 - Real.tanh w ^ 2) w := by
      have h5 : Real.tanh = fun r => Real.sinh r / Real.cosh r :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [h5]
      refine ((Real.hasDerivAt_sinh w).div (Real.hasDerivAt_cosh w) hcw).congr_deriv ?_
      rw [div_pow, sub_div, ← sq, ← sq, div_self (pow_ne_zero 2 hcw)]
    rw [← hw]
    rw [hw] at h4
    have h6 := (HasDerivAt.comp (h₂ := Real.tanh) (h := fun s => σ * a * (s - -(u / (σ * a)))) s
      h4 h3).const_mul a
    rw [← hw] at h6
    exact h6.congr_deriv (by ring)
  have hV : ContDiff ℝ 1 fun q : ℝ => σ * (a ^ 2 - q ^ 2) := by fun_prop
  refine ode_unique isPreconnected_univ (fun s _ => hV.contDiffAt) isOpen_univ (fun s _ => hx s)
    (fun s _ => hd s) (mem_univ 0) ?_ t (mem_univ t)
  have h7 : σ * a * (0 - -(u / (σ * a))) = u := by
    rw [zero_sub, neg_neg, mul_div_cancel₀ _ hc]
  rw [h7, hu']

/-- The motion for `a = b` that is not constant. -/
theorem tanh_motion (h : JacobiMotion σ a a x y z) (hne : ∃ t, y t ≠ 0) :
    (∀ t, x t ^ 2 < a ^ 2 ∧ σ * (y t * z t) ≠ 0) ∧
    ((∃ t₀, ∀ t, x t = a * Real.tanh (σ * a * (t - t₀))) ∨
      ∃ t₀, ∀ t, x t = -(a * Real.tanh (σ * a * (t - t₀)))) := by
  have hσ := h.hσ
  have hyz : ∀ t, y t ^ 2 = z t ^ 2 := fun t => by linarith [h.hy t, h.hz t]
  have hz0 : ∀ t, y t = 0 → z t = 0 := fun t ht =>
    pow_eq_zero_iff two_ne_zero |>.mp (by rw [← hyz, ht]; ring)
  have hy0 : ∀ t, y t ≠ 0 := by
    intro t₀ ht₀
    obtain ⟨t, ht⟩ := hne
    have hc : JacobiMotion σ a a (fun _ => x t₀) (fun _ => 0) (fun _ => 0) :=
      { hσ := hσ
        ha := h.ha
        hb := h.hb
        dx := fun s => (hasDerivAt_const s _).congr_deriv (by ring)
        dy := fun s => (hasDerivAt_const s _).congr_deriv (by ring)
        dz := fun s => (hasDerivAt_const s _).congr_deriv (by ring)
        hy := fun _ => by rw [← h.hy t₀, ht₀]
        hz := fun _ => by rw [← h.hz t₀, hz0 t₀ ht₀] }
    exact ht (h.ext hc (t₀ := t₀) rfl ht₀ (hz0 t₀ ht₀) t).2.1
  have hlt : ∀ t, x t ^ 2 < a ^ 2 := fun t => by
    have h1 : 0 < y t ^ 2 := by
      have := hy0 t
      positivity
    linarith [h.hy t]
  have hz1 : ∀ t, z t ≠ 0 := fun t ht => hy0 t (pow_eq_zero_iff two_ne_zero |>.mp
    (by rw [hyz, ht]; ring))
  refine ⟨fun t => ⟨hlt t, mul_ne_zero hσ.ne' (mul_ne_zero (hy0 t) (hz1 t))⟩, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hyz 0) with h0 | h0
  · left
    have h1 : ∀ t, y t = z t := fun t => (h.ext h.swap (t₀ := 0) rfl h0 h0.symm t).2.1
    refine eq_tanh hσ h.ha (fun t => (h.dx t).congr_deriv ?_) (hlt 0)
    rw [← h1 t]
    linear_combination σ * h.hy t
  · right
    have hs : JacobiMotion σ a a x (fun t => -z t) (fun t => -y t) :=
      { hσ := hσ
        ha := h.ha
        hb := h.hb
        dx := fun t => (h.dx t).congr_deriv (by ring)
        dy := fun t => (h.dz t).neg.congr_deriv (by ring)
        dz := fun t => (h.dy t).neg.congr_deriv (by ring)
        hy := fun t => by
          rw [neg_sq]
          exact h.hz t
        hz := fun t => by
          rw [neg_sq]
          exact h.hy t }
    have h00 : z 0 = -y 0 := by rw [h0, neg_neg]
    have h1 : ∀ t, y t = -z t := fun t =>
      (h.ext hs (t₀ := 0) rfl h0 h00 t).2.1
    obtain ⟨t₀, h2⟩ := eq_tanh (x := fun t => -x t) hσ h.ha (fun t => by
      refine (h.dx t).neg.congr_deriv ?_
      have h3 := h.hy t
      have h4 : z t = -y t := by rw [h1 t, neg_neg]
      rw [h4]
      linear_combination σ * h3) (by
        rw [neg_sq]
        exact hlt 0)
    exact ⟨t₀, fun t => by rw [← h2 t, neg_neg]⟩

end JacobiMotion

/-- The time between two turning points as a complete elliptic integral. -/
theorem flipTime_eq {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) :
    flipTime σ a b = 2 / (σ * b) * ellipticK (a / b) := by
  have hb := ha.trans hab
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k, k = a / b := ⟨_, rfl⟩
  have hak : a = k * b := by rw [hk, div_mul_cancel₀ _ hb.ne']
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k < 1 := by rwa [hk, div_lt_one hb]
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hd : ∀ φ, HasDerivAt (fun φ => a * Real.sin φ) (a * Real.cos φ) φ := fun φ =>
    (Real.hasDerivAt_sin φ).const_mul a
  obtain ⟨-, -, hint⟩ := image_of_deriv_pos (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (by linarith) (fun φ _ => (hd φ).continuousAt.continuousWithinAt) (fun φ _ => hd φ)
    fun φ hφ => mul_pos ha (Real.cos_pos_of_mem_Ioo hφ)
  have hI := hint fun q => 1 / (σ * √((b ^ 2 - q ^ 2) * (a ^ 2 - q ^ 2)))
  simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hI
  rw [flipTime, hI, ← hk]
  have h0 : 2 / (σ * b) * ellipticK k = 1 / (σ * b) * (2 * ellipticK k) := by ring
  rw [h0, ← integral_ellipticK hk2, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have h1 := Real.cos_pos_of_mem_Ioo hφ
  have h2 := one_sub_sq_mul_pos hk2 φ
  have h3 := Real.sqrt_pos.mpr h2
  have h4 : (b ^ 2 - (a * Real.sin φ) ^ 2) * (a ^ 2 - (a * Real.sin φ) ^ 2)
      = (b * a * Real.cos φ) ^ 2 * (1 - k ^ 2 * Real.sin φ ^ 2) := by
    rw [hak]
    linear_combination (-(b ^ 4 * k ^ 2 * (1 - k ^ 2 * Real.sin φ ^ 2)))
      * Real.sin_sq_add_cos_sq φ
  change a * Real.cos φ * (1 / (σ * √((b ^ 2 - (a * Real.sin φ) ^ 2)
    * (a ^ 2 - (a * Real.sin φ) ^ 2)))) = 1 / (σ * b) * (1 / √(1 - k ^ 2 * Real.sin φ ^ 2))
  rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h5 := hσ.ne'
  have h6 := h1.ne'
  field_simp

/-- The rate `σ = √((I_3 - I_2)(I_2 - I_1) / (I_1 I_3))` of the free body. -/
noncomputable def flipRate (a : Fin 3 → ℝ) : ℝ := √((a 2 - a 1) * (a 1 - a 0) / (a 0 * a 2))

/-- The two integrals, solved for `Ω_1²` and `Ω_3²`. -/
theorem euler_eliminate (a : Fin 3 → ℝ) (w : E3) :
    a 0 * (a 2 - a 0) * w 0 ^ 2 = twoE a w * a 2 - sqM a w - a 1 * (a 2 - a 1) * w 1 ^ 2 ∧
    a 2 * (a 2 - a 0) * w 2 ^ 2 = sqM a w - twoE a w * a 0 - a 1 * (a 1 - a 0) * w 1 ^ 2 := by
  rw [twoE, sqM]
  constructor <;> ring

/-- After a change of scale of `Ω_1` and `Ω_3` the free body is a `JacobiMotion`. -/
theorem exists_jacobiMotion {a : Fin 3 → ℝ} (h0 : 0 < a 0) (h01 : a 0 < a 1) (h12 : a 1 < a 2)
    {Ω : ℝ → E3} (h : ∀ t, HasDerivAt Ω (eulerField a (Ω t)) t) {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hA2 : A ^ 2 = (twoE a (Ω 0) * a 2 - sqM a (Ω 0)) / (a 1 * (a 2 - a 1)))
    (hB2 : B ^ 2 = (sqM a (Ω 0) - twoE a (Ω 0) * a 0) / (a 1 * (a 1 - a 0))) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      JacobiMotion (flipRate a) A B (fun t => Ω t 1) (fun t => α * Ω t 0) fun t => β * Ω t 2 := by
  have h1 : 0 < a 1 := h0.trans h01
  have h2 : 0 < a 2 := h1.trans h12
  have ha : ∀ i, 0 < a i := fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have d1 : 0 < a 2 - a 1 := sub_pos.mpr h12
  have d2 : 0 < a 1 - a 0 := sub_pos.mpr h01
  have d3 : 0 < a 2 - a 0 := by linarith
  obtain ⟨α, hα, hα2⟩ : ∃ α : ℝ, 0 < α ∧ α ^ 2 = a 0 * (a 2 - a 0) / (a 1 * (a 2 - a 1)) :=
    ⟨_, Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨β, hβ, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ^ 2 = a 2 * (a 2 - a 0) / (a 1 * (a 1 - a 0)) :=
    ⟨_, Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hσ : 0 < flipRate a := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : flipRate a ^ 2 = (a 2 - a 1) * (a 1 - a 0) / (a 0 * a 2) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨σ, hs⟩ : ∃ σ, σ = flipRate a := ⟨_, rfl⟩
  rw [← hs] at hσ hσ2 ⊢
  -- two positive numbers with the same square are equal
  have key : ∀ p q : ℝ, 0 < p → 0 < q → p ^ 2 = q ^ 2 → p = q := fun p q hp hq hpq =>
    (sq_eq_sq₀ hp.le hq.le).mp hpq
  have e1 : σ * (α * β) = (a 2 - a 0) / a 1 := key _ _ (by positivity) (by positivity) (by
    rw [mul_pow, mul_pow, hσ2, hα2, hβ2]
    field_simp)
  have e2 : σ * β = α * ((a 2 - a 1) / a 0) := key _ _ (by positivity) (by positivity) (by
    rw [mul_pow, mul_pow, hσ2, hα2, hβ2]
    field_simp)
  have e3 : σ * α = β * ((a 1 - a 0) / a 2) := key _ _ (by positivity) (by positivity) (by
    rw [mul_pow, mul_pow, hσ2, hα2, hβ2]
    field_simp)
  have hE : ∀ t, twoE a (Ω t) = twoE a (Ω 0) ∧ sqM a (Ω t) = sqM a (Ω 0) := fun t =>
    ⟨eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ (fun r _ => hasDerivAt_twoE ha (h r))
      (mem_univ t) (mem_univ 0), eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ
        (fun r _ => hasDerivAt_sqM ha (h r)) (mem_univ t) (mem_univ 0)⟩
  refine ⟨α, β, hα, hβ, hσ, hA, hB, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · refine (euler_coord (h t)).2.1.congr_deriv ?_
    linear_combination (-(Ω t 2 * Ω t 0)) * e1
  · refine ((euler_coord (h t)).1.const_mul α).congr_deriv ?_
    linear_combination (Ω t 1 * Ω t 2) * e2
  · refine ((euler_coord (h t)).2.2.const_mul β).congr_deriv ?_
    linear_combination (Ω t 0 * Ω t 1) * e3
  · have h3 := (euler_eliminate a (Ω t)).1
    rw [(hE t).1, (hE t).2] at h3
    change Ω t 1 ^ 2 + (α * Ω t 0) ^ 2 = A ^ 2
    rw [mul_pow, hα2, hA2]
    field_simp
    linear_combination h3
  · have h3 := (euler_eliminate a (Ω t)).2
    rw [(hE t).1, (hE t).2] at h3
    change Ω t 1 ^ 2 + (β * Ω t 2) ^ 2 = B ^ 2
    rw [mul_pow, hβ2, hB2]
    field_simp
    linear_combination h3

/-- **Proposition (the middle component as an elliptic integral).** Let `I_1 < I_2 < I_3`, and let
`Ω` be a solution with `A, B > 0`.

If `A ≠ B`, let `a` be the smaller and `b` the larger of the two. Then `Ω_2` oscillates between `-a`
and `a`. It is monotone between two successive turning points, and the time between them is
`T_f = ∫_{-a}^a dx / (σ √((b² - x²)(a² - x²))) = 2/(σb) K(a/b)`. The solution has the period
`2T_f`.

If `A = B`, that is, `|M|² = 2E I_2`, and the solution is not constant, then
`Ω_2(t) = ± A tanh(σA (t - t_0))`. It has no turning point, and it needs an infinite time from `-A`
to `A`.

In Lean the integral is `flipTime`, and `2T_f` is also the least period of `Ω_2`. The last statement
of the book is that `|Ω_2(t)| < A` for all `t`. -/
@[book "prop:rigb-quadrature"]
theorem euler_quadrature {a : Fin 3 → ℝ} (h0 : 0 < a 0) (h01 : a 0 < a 1) (h12 : a 1 < a 2)
    {Ω : ℝ → E3} (h : ∀ t, HasDerivAt Ω (eulerField a (Ω t)) t) {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hA2 : A ^ 2 = (twoE a (Ω 0) * a 2 - sqM a (Ω 0)) / (a 1 * (a 2 - a 1)))
    (hB2 : B ^ 2 = (sqM a (Ω 0) - twoE a (Ω 0) * a 0) / (a 1 * (a 1 - a 0))) :
    (A ≠ B → ∃ Tf, Tf = flipTime (flipRate a) (min A B) (max A B) ∧
      Tf = 2 / (flipRate a * max A B) * ellipticK (min A B / max A B) ∧ 0 < Tf ∧
      Function.Periodic Ω (2 * Tf) ∧
      (∀ P, 0 < P → Function.Periodic (fun t => Ω t 1) P → 2 * Tf ≤ P) ∧
      ∃ t₀, ∀ n : ℤ, Ω (t₀ + n * (2 * Tf)) 1 = -min A B ∧
        Ω (t₀ + n * (2 * Tf) + Tf) 1 = min A B ∧
        StrictMonoOn (fun t => Ω t 1) (Icc (t₀ + n * (2 * Tf)) (t₀ + n * (2 * Tf) + Tf)) ∧
        StrictAntiOn (fun t => Ω t 1)
          (Icc (t₀ + n * (2 * Tf) + Tf) (t₀ + n * (2 * Tf) + 2 * Tf))) ∧
    (A = B ↔ sqM a (Ω 0) = twoE a (Ω 0) * a 1) ∧
    (A = B → (∃ t, Ω t ≠ Ω 0) →
      (∀ t, |Ω t 1| < A ∧ deriv (fun s => Ω s 1) t ≠ 0) ∧
      ((∃ t₀, ∀ t, Ω t 1 = A * Real.tanh (flipRate a * A * (t - t₀))) ∨
        ∃ t₀, ∀ t, Ω t 1 = -(A * Real.tanh (flipRate a * A * (t - t₀))))) := by
  obtain ⟨α, β, hα, hβ, hj⟩ := exists_jacobiMotion h0 h01 h12 h hA hB hA2 hB2
  have h1 : 0 < a 1 := h0.trans h01
  have d1 : 0 < a 2 - a 1 := sub_pos.mpr h12
  have d2 : 0 < a 1 - a 0 := sub_pos.mpr h01
  have d3 : 0 < a 2 - a 0 := by linarith
  refine ⟨fun hne => ?_, ?_, fun hAB hc => ?_⟩
  · have hfin : ∀ {p q : ℝ} {y z : ℝ → ℝ}, JacobiMotion (flipRate a) p q (fun t => Ω t 1) y z →
        p < q → (∀ s t, y s = y t → z s = z t → Ω s 0 = Ω t 0 ∧ Ω s 2 = Ω t 2) →
        ∃ Tf, Tf = flipTime (flipRate a) p q ∧
          Tf = 2 / (flipRate a * q) * ellipticK (p / q) ∧ 0 < Tf ∧
          Function.Periodic Ω (2 * Tf) ∧
          (∀ P, 0 < P → Function.Periodic (fun t => Ω t 1) P → 2 * Tf ≤ P) ∧
          ∃ t₀, ∀ n : ℤ, Ω (t₀ + n * (2 * Tf)) 1 = -p ∧ Ω (t₀ + n * (2 * Tf) + Tf) 1 = p ∧
            StrictMonoOn (fun t => Ω t 1) (Icc (t₀ + n * (2 * Tf)) (t₀ + n * (2 * Tf) + Tf)) ∧
            StrictAntiOn (fun t => Ω t 1)
              (Icc (t₀ + n * (2 * Tf) + Tf) (t₀ + n * (2 * Tf) + 2 * Tf)) := by
      intro p q y z hm hpq hyz
      obtain ⟨k1, k2, k3, k4⟩ := hm.period hpq
      refine ⟨_, rfl, flipTime_eq hm.hσ hm.ha hpq, k1, fun t => ?_, k3, k4⟩
      obtain ⟨l1, l2, l3⟩ := k2 t
      have l4 := hyz _ _ l2 l3
      exact ext3 l4.1 l1 l4.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact hfin hj hlt fun s t e1 e2 =>
        ⟨mul_left_cancel₀ hα.ne' e1, mul_left_cancel₀ hβ.ne' e2⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact hfin hj.swap hlt fun s t e1 e2 =>
        ⟨mul_left_cancel₀ hα.ne' e2, mul_left_cancel₀ hβ.ne' e1⟩
  · rw [← sq_eq_sq₀ hA.le hB.le, hA2, hB2, div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h3
      have h4 : a 1 * (a 2 - a 0) * (sqM a (Ω 0) - twoE a (Ω 0) * a 1) = 0 := by
        linear_combination -h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by positivity))
    · intro h3
      rw [h3]
      ring
  · subst hAB
    have hne : ∃ t, α * Ω t 0 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨t, ht⟩ := hc
      have e0 : ∀ s, Ω s 0 = 0 := fun s => (mul_eq_zero.mp (hno s)).resolve_left hα.ne'
      have e2 : ∀ s, Ω s 2 = 0 := fun s => by
        have h3 := hj.hy s
        have h4 := hj.hz s
        simp only [hno s] at h3
        have h5 : (β * Ω s 2) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)).resolve_left hβ.ne'
      refine ht (ext3 ((e0 t).trans (e0 0).symm) ?_ ((e2 t).trans (e2 0).symm))
      refine eq_of_hasDerivAt_zero isOpen_univ isPreconnected_univ (f := fun s => Ω s 1)
        (fun s _ => (hj.dx s).congr_deriv ?_) (mem_univ t) (mem_univ 0)
      rw [hno s]
      ring
    obtain ⟨k1, k2⟩ := hj.tanh_motion hne
    refine ⟨fun t => ⟨abs_lt_of_sq_lt_sq (k1 t).1 hA.le, ?_⟩, k2⟩
    rw [(hj.dx t).deriv]
    exact (k1 t).2

end Quadrature

/-! ### Euler angles and the angular velocity -/

section EulerVelocity

/-- A vector that is fixed in space, seen from the body: `γ' = γ × Ω` for `γ = Rᵀ v`. -/
theorem IsAngularVelocity.hasDerivAt_symm {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} {Ω : E3}
    (h : IsAngularVelocity R Ω t) (v : E3) :
    HasDerivAt (fun s => (R s).symm v) (cross ((R t).symm v) Ω) t := by
  refine hasDerivAt3.mpr fun i => ?_
  have h1 := (h (e3 i)).inner ℝ (hasDerivAt_const t v)
  rw [inner_zero_right, zero_add] at h1
  have h2 : ∀ s, (R s).symm v i = ⟪R s (e3 i), v⟫_ℝ := fun s => by
    rw [← inner_e3 i, ← (R s).inner_map_map, (R s).apply_symm_apply]
  have h3 : ⟪R t (cross Ω (e3 i)), v⟫_ℝ = cross ((R t).symm v) Ω i := by
    obtain ⟨γ, hγ⟩ : ∃ γ, v = R t γ := ⟨(R t).symm v, ((R t).apply_symm_apply v).symm⟩
    rw [hγ, (R t).inner_map_map, (R t).symm_apply_apply, ← inner_e3 i (cross γ Ω), inner3, inner3]
    simp only [cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  rw [← h3]
  exact h1.congr_of_eventuallyEq (Eventually.of_forall h2)

/-- The angular velocity of a composition of two curves of rotations. -/
theorem IsAngularVelocity.trans {S R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {t : ℝ} {w w' : E3}
    (hS : IsAngularVelocity S w t) (hrot : IsRotation (S t)) (hR : IsAngularVelocity R w' t) :
    IsAngularVelocity (fun s => (S s).trans (R s)) (w + (S t).symm w') t := fun x => by
  have h1 := hR.hasDerivAt_apply (hS x)
  have h2 : S t (cross w x) + cross w' (S t x) = S t (cross (w + (S t).symm w') x) := by
    rw [add_cross, map_add, hrot.map_cross ((S t).symm w'), (S t).apply_symm_apply]
  rw [h2] at h1
  exact h1

theorem turn_self (w : E3) (s : ℝ) : turn w s w = w :=
  (eq_turn (y := fun _ => w) (fun r => by
    rw [cross_self]
    exact hasDerivAt_const r w) s).symm

theorem isAngularVelocity_turn (n : E3) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    IsAngularVelocity (fun s => turn n (f s)) (f' • n) t := fun x => by
  have h1 := (hasDerivAt_turn n x (f t)).scomp t hf
  have h2 : f' • cross n (turn n (f t) x) = turn n (f t) (cross (f' • n) x) := by
    rw [(isRotation_turn n (f t)).map_cross, map_smul, turn_self, smul_cross]
  rw [h2] at h1
  exact h1

theorem turn_ax3_apply (α : ℝ) (x : E3) : turn ax3 α x
    = !₂[Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2] := by
  rw [turn_eq_rodrigues norm_ax3, rodrigues_ax3]

theorem turn_ax1_apply (α : ℝ) (x : E3) : turn ax1 α x
    = !₂[x 0, Real.cos α * x 1 - Real.sin α * x 2, Real.sin α * x 1 + Real.cos α * x 2] := by
  rw [turn_eq_rodrigues norm_ax1, rodrigues_ax1]

/-- The vertical direction in the body frame, by the Euler angles. -/
noncomputable def eulerUp (θ ψ : ℝ) : E3 :=
  !₂[Real.sin θ * Real.sin ψ, Real.sin θ * Real.cos ψ, Real.cos θ]

theorem symm_eulerUp (θ ψ : ℝ) :
    ((turn ax3 ψ).trans (turn ax1 θ)).symm ax3 = eulerUp θ ψ := by
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq θ
  have h : ((turn ax3 ψ).trans (turn ax1 θ)) (eulerUp θ ψ) = ax3 := by
    change turn ax1 θ (turn ax3 ψ (eulerUp θ ψ)) = ax3
    rw [turn_ax3_apply, turn_ax1_apply]
    refine ext3 ?_ ?_ ?_
    · change Real.cos ψ * (Real.sin θ * Real.sin ψ) - Real.sin ψ * (Real.sin θ * Real.cos ψ) = 0
      ring
    · change Real.cos θ * (Real.sin ψ * (Real.sin θ * Real.sin ψ)
        + Real.cos ψ * (Real.sin θ * Real.cos ψ)) - Real.sin θ * Real.cos θ = 0
      linear_combination Real.cos θ * Real.sin θ * h1
    · change Real.sin θ * (Real.sin ψ * (Real.sin θ * Real.sin ψ)
        + Real.cos ψ * (Real.sin θ * Real.cos ψ)) + Real.cos θ * Real.cos θ = 1
      linear_combination Real.sin θ ^ 2 * h1 + h2
  have h3 := congrArg ((turn ax3 ψ).trans (turn ax1 θ)).symm h
  rw [LinearIsometryEquiv.symm_apply_apply] at h3
  exact h3.symm

theorem eulerRotation_symm_ax3 (φ θ ψ : ℝ) : (eulerRotation φ θ ψ).symm ax3 = eulerUp θ ψ := by
  have h : eulerRotation φ θ ψ (eulerUp θ ψ) = ax3 := by
    change turn ax3 φ (((turn ax3 ψ).trans (turn ax1 θ)) (eulerUp θ ψ)) = ax3
    rw [← symm_eulerUp, LinearIsometryEquiv.apply_symm_apply, turn_self]
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

theorem symm_turn_ax1 (ψ : ℝ) : (turn ax3 ψ).symm ax1 = !₂[Real.cos ψ, -Real.sin ψ, 0] := by
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h : turn ax3 ψ !₂[Real.cos ψ, -Real.sin ψ, 0] = ax1 := by
    rw [turn_ax3_apply]
    refine ext3 ?_ ?_ ?_
    · change Real.cos ψ * Real.cos ψ - Real.sin ψ * -Real.sin ψ = 1
      linear_combination h1
    · change Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ = 0
      ring
    · rfl
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

/-- The angular velocity in the body, by the Euler angles and their derivatives. -/
noncomputable def eulerOmega (θ ψ φ' θ' ψ' : ℝ) : E3 :=
  !₂[φ' * (Real.sin θ * Real.sin ψ) + θ' * Real.cos ψ,
    φ' * (Real.sin θ * Real.cos ψ) - θ' * Real.sin ψ, φ' * Real.cos θ + ψ']

theorem isAngularVelocity_euler {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ} (hφ : HasDerivAt φ φ' t)
    (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    IsAngularVelocity (fun s => eulerRotation (φ s) (θ s) (ψ s))
      (eulerOmega (θ t) (ψ t) φ' θ' ψ') t := by
  have a1 := isAngularVelocity_turn ax3 hψ
  have a2 := isAngularVelocity_turn ax1 hθ
  have a3 := isAngularVelocity_turn ax3 hφ
  have a4 := (a1.trans (isRotation_turn _ _) a2).trans
    ((isRotation_turn _ _).trans (isRotation_turn _ _)) a3
  have e : ψ' • ax3 + (turn ax3 (ψ t)).symm (θ' • ax1)
      + ((turn ax3 (ψ t)).trans (turn ax1 (θ t))).symm (φ' • ax3)
      = eulerOmega (θ t) (ψ t) φ' θ' ψ' := by
    rw [map_smul, map_smul, symm_turn_ax1, symm_eulerUp]
    refine ext3 ?_ ?_ ?_
    · change ψ' * 0 + θ' * Real.cos (ψ t) + φ' * (Real.sin (θ t) * Real.sin (ψ t))
        = φ' * (Real.sin (θ t) * Real.sin (ψ t)) + θ' * Real.cos (ψ t)
      ring
    · change ψ' * 0 + θ' * -Real.sin (ψ t) + φ' * (Real.sin (θ t) * Real.cos (ψ t))
        = φ' * (Real.sin (θ t) * Real.cos (ψ t)) - θ' * Real.sin (ψ t)
      ring
    · change ψ' * 1 + θ' * 0 + φ' * Real.cos (θ t) = φ' * Real.cos (θ t) + ψ'
      ring
  rw [← e]
  exact a4

end EulerVelocity

/-! ### The heavy top -/

section Top

variable {ι : Type*} [Fintype ι]

/-- **Definition (heavy top).** A heavy top is a rigid body with a fixed point `0` in the constant
gravity `-g e_3` of space, whose center of mass `c ≠ 0` in the body is not the fixed point. -/
@[book "def:rigb-heavy-top"]
structure HeavyTop (ι : Type*) [Fintype ι] extends RigidBody ι where
  g : ℝ
  g_pos : 0 < g
  centre : E3
  centre_eq : (∑ i, mass i) • centre = ∑ i, mass i • pos i
  centre_ne : centre ≠ 0

/-- **Definition (Lagrange top).** A heavy top is a Lagrange top if `I_1 = I_2` and `c = l e_3` with
`l > 0`, for the principal moments about the fixed point. In Lean the body frame lies along the
principal axes. -/
@[book "def:rigb-heavy-top"]
structure HeavyTop.IsLagrange (T : HeavyTop ι) (I₁ I₃ l : ℝ) : Prop where
  inertia_eq : inertia T.mass T.pos = diagJ ![I₁, I₁, I₃]
  axis_eq : T.centre = l • ax3
  l_pos : 0 < l

/-- The torque of gravity about the fixed point, `∑ x_i × (-m_i g e_3)`. -/
noncomputable def HeavyTop.torque (T : HeavyTop ι) (R : E3 ≃ₗᵢ[ℝ] E3) : E3 :=
  ∑ i, cross (T.position R i) (-(T.mass i * T.g) • ax3)

/-- The potential energy of the body, the sum of `m_i g` times the height of `x_i`. -/
noncomputable def HeavyTop.potential (T : HeavyTop ι) (R : E3 ≃ₗᵢ[ℝ] E3) : ℝ :=
  ∑ i, T.mass i * T.g * ⟪T.position R i, ax3⟫_ℝ

/-- The energy `E = T + U` at the position `R` with the angular velocity `w` in the body. -/
noncomputable def HeavyTop.energy (T : HeavyTop ι) (R : E3 ≃ₗᵢ[ℝ] E3) (w : E3) : ℝ :=
  1 / 2 * ⟪inertia T.mass T.pos w, w⟫_ℝ + T.potential R

/-- The motions of the heavy top: `Ω` is the angular velocity of `R`, and the derivative of the
angular momentum `R 𝕀 Ω` in space is the torque of gravity. -/
structure HeavyTop.Moves (T : HeavyTop ι) (I : Set ℝ) (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (Ω : ℝ → E3) :
    Prop where
  rot : ∀ t ∈ I, IsRotation (R t)
  vel : ∀ t ∈ I, IsAngularVelocity R (Ω t) t
  diff : ∀ t ∈ I, DifferentiableAt ℝ Ω t
  law : ∀ t ∈ I, HasDerivAt (fun s => R s (inertia T.mass T.pos (Ω s))) (T.torque (R t)) t

/-- The number `m g l` of a Lagrange top. -/
noncomputable def HeavyTop.load (T : HeavyTop ι) (l : ℝ) : ℝ := T.g * (∑ i, T.mass i) * l

theorem HeavyTop.mass_sum_pos (T : HeavyTop ι) : 0 < ∑ i, T.mass i := by
  refine Finset.sum_pos (fun i _ => T.mass_pos i) ?_
  rw [Finset.univ_nonempty_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  exact T.not_line ⟨0, fun i => (h.false i).elim⟩

theorem HeavyTop.torque_eq (T : HeavyTop ι) (R : E3 ≃ₗᵢ[ℝ] E3) :
    T.torque R = (T.g * ∑ i, T.mass i) • cross ax3 (R T.centre) := by
  have h1 : ∀ i, cross (T.position R i) (-(T.mass i * T.g) • ax3)
      = T.g • cross ax3 (R (T.mass i • T.pos i)) := fun i => by
    rw [RigidBody.position, map_smul]
    vec3
  have h2 : ∑ i, cross ax3 (R (T.mass i • T.pos i)) = cross ax3 (R (∑ i, T.mass i • T.pos i)) :=
    (map_sum ((crossL ax3).comp (R.toContinuousLinearEquiv : E3 →L[ℝ] E3))
      (fun i => T.mass i • T.pos i) Finset.univ).symm
  rw [HeavyTop.torque, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, h2, ← T.centre_eq,
    map_smul, cross_smul, smul_smul]

namespace HeavyTop.IsLagrange

variable {T : HeavyTop ι} {I₁ I₃ l : ℝ} (h : T.IsLagrange I₁ I₃ l)
include h

theorem moments_pos : 0 < I₁ ∧ 0 < I₃ := by
  have h1 := T.toRigidBody.inertia_pos (w := ax1) fun h0 => by
    have h2 := congrArg (fun y : E3 => y 0) h0
    change (1 : ℝ) = 0 at h2
    exact one_ne_zero h2
  have h3 := T.toRigidBody.inertia_pos (w := ax3) fun h0 => by
    have h2 := congrArg (fun y : E3 => y 2) h0
    change (1 : ℝ) = 0 at h2
    exact one_ne_zero h2
  rw [h.inertia_eq, inner3] at h1 h3
  change 0 < I₁ * 1 * 1 + I₁ * 0 * 0 + I₃ * 0 * 0 at h1
  change 0 < I₁ * 0 * 0 + I₁ * 0 * 0 + I₃ * 1 * 1 at h3
  constructor <;> linarith

theorem load_pos : 0 < T.load l := mul_pos (mul_pos T.g_pos T.mass_sum_pos) h.l_pos

/-- The component of the angular momentum along the vertical is `M · γ`. -/
theorem vertical_eq (R : E3 ≃ₗᵢ[ℝ] E3) (w : E3) : ⟪R (inertia T.mass T.pos w), ax3⟫_ℝ
    = I₁ * (w 0 * R.symm ax3 0 + w 1 * R.symm ax3 1) + I₃ * w 2 * R.symm ax3 2 := by
  have h1 : ⟪R (inertia T.mass T.pos w), ax3⟫_ℝ = ⟪inertia T.mass T.pos w, R.symm ax3⟫_ℝ := by
    rw [← R.inner_map_map (inertia T.mass T.pos w), R.apply_symm_apply]
  rw [h1, h.inertia_eq, inner3]
  change I₁ * w 0 * R.symm ax3 0 + I₁ * w 1 * R.symm ax3 1 + I₃ * w 2 * R.symm ax3 2 = _
  ring

theorem kinetic_eq (w : E3) : 1 / 2 * ⟪inertia T.mass T.pos w, w⟫_ℝ
    = 1 / 2 * I₁ * (w 0 ^ 2 + w 1 ^ 2) + 1 / 2 * I₃ * w 2 ^ 2 := by
  rw [h.inertia_eq, inner3]
  change 1 / 2 * (I₁ * w 0 * w 0 + I₁ * w 1 * w 1 + I₃ * w 2 * w 2) = _
  ring

theorem potential_eq (R : E3 ≃ₗᵢ[ℝ] E3) : T.potential R = T.load l * R.symm ax3 2 := by
  have h1 : T.potential R = T.g * ⟪R (∑ i, T.mass i • T.pos i), ax3⟫_ℝ := by
    rw [HeavyTop.potential, map_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RigidBody.position, map_smul, real_inner_smul_left]
    ring
  have h2 : ⟪R ax3, ax3⟫_ℝ = R.symm ax3 2 := by
    have h3 : ⟪R ax3, ax3⟫_ℝ = ⟪ax3, R.symm ax3⟫_ℝ := by
      rw [← R.inner_map_map ax3 (R.symm ax3), R.apply_symm_apply]
    rw [h3, inner3]
    change 0 * R.symm ax3 0 + 0 * R.symm ax3 1 + 1 * R.symm ax3 2 = _
    ring
  rw [h1, ← T.centre_eq, h.axis_eq, map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
    h2, HeavyTop.load]
  ring

theorem energy_eq (R : E3 ≃ₗᵢ[ℝ] E3) (w : E3) : T.energy R w
    = 1 / 2 * I₁ * (w 0 ^ 2 + w 1 ^ 2) + 1 / 2 * I₃ * w 2 ^ 2 + T.load l * R.symm ax3 2 := by
  rw [HeavyTop.energy, h.kinetic_eq, h.potential_eq]

end HeavyTop.IsLagrange

/-- The field of the equations `M' = M × Ω + mgl γ × e_3`, `γ' = γ × Ω` of a Lagrange top, for the
pair `(Ω, γ)`. Here `k = mgl`. -/
noncomputable def topField (I₁ I₃ k : ℝ) (z : E3 × E3) : E3 × E3 :=
  (!₂[((I₁ - I₃) * (z.1 1 * z.1 2) + k * z.2 1) / I₁,
    ((I₃ - I₁) * (z.1 2 * z.1 0) - k * z.2 0) / I₁, 0], cross z.2 z.1)

/-- The motions of a Lagrange top solve the equations in the body. -/
theorem HeavyTop.IsLagrange.solves {T : HeavyTop ι} {I₁ I₃ l : ℝ} (h : T.IsLagrange I₁ I₃ l)
    {I : Set ℝ} {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {Ω : ℝ → E3} (hm : T.Moves I R Ω) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => (Ω s, (R s).symm ax3))
      (topField I₁ I₃ (T.load l) (Ω t, (R t).symm ax3)) t := by
  obtain ⟨p1, p3⟩ := h.moments_pos
  obtain ⟨Ω', hΩ⟩ : ∃ Ω', HasDerivAt Ω Ω' t := ⟨_, (hm.diff t ht).hasDerivAt⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (R t).symm ax3 := ⟨_, rfl⟩
  have hRγ : R t γ = ax3 := by rw [hγ, (R t).apply_symm_apply]
  have h1 : HasDerivAt (fun s => diagJ ![I₁, I₁, I₃] (Ω s)) (diagJ ![I₁, I₁, I₃] Ω') t :=
    (diagJ ![I₁, I₁, I₃]).hasFDerivAt.comp_hasDerivAt t hΩ
  have h2 := (hm.vel t ht).hasDerivAt_apply h1
  have h3 := hm.law t ht
  rw [h.inertia_eq, T.torque_eq, h.axis_eq, map_smul, cross_smul, smul_smul] at h3
  have h4 := h2.unique h3
  have h5 : cross ax3 (R t ax3) = R t (cross γ ax3) := by rw [(hm.rot t ht).map_cross, hRγ]
  rw [h5, ← map_smul] at h4
  have h6 := (R t).injective h4
  have e0 := congrArg (fun y : E3 => y 0) h6
  have e1 := congrArg (fun y : E3 => y 1) h6
  have e2 := congrArg (fun y : E3 => y 2) h6
  change I₁ * Ω' 0 + (Ω t 1 * (I₃ * Ω t 2) - Ω t 2 * (I₁ * Ω t 1))
    = T.load l * (γ 1 * 1 - γ 2 * 0) at e0
  change I₁ * Ω' 1 + (Ω t 2 * (I₁ * Ω t 0) - Ω t 0 * (I₃ * Ω t 2))
    = T.load l * (γ 2 * 0 - γ 0 * 1) at e1
  change I₃ * Ω' 2 + (Ω t 0 * (I₁ * Ω t 1) - Ω t 1 * (I₁ * Ω t 0))
    = T.load l * (γ 0 * 0 - γ 1 * 0) at e2
  have h7 : Ω' = (topField I₁ I₃ (T.load l) (Ω t, γ)).1 := by
    refine ext3 ?_ ?_ ?_
    · change Ω' 0 = ((I₁ - I₃) * (Ω t 1 * Ω t 2) + T.load l * γ 1) / I₁
      rw [eq_div_iff p1.ne']
      linear_combination e0
    · change Ω' 1 = ((I₃ - I₁) * (Ω t 2 * Ω t 0) - T.load l * γ 0) / I₁
      rw [eq_div_iff p1.ne']
      linear_combination e1
    · change Ω' 2 = 0
      have h8 : I₃ * Ω' 2 = 0 := by linear_combination e2
      exact (mul_eq_zero.mp h8).resolve_left p3.ne'
  have h8 := (hm.vel t ht).hasDerivAt_symm ax3
  rw [← hγ] at h8 ⊢
  exact (hΩ.congr_deriv h7).prodMk h8

/-- The equations of a Lagrange top in coordinates: `Ω = (x, y, w)` and `γ = (a, b, c)`. -/
structure TopCurve (I₁ I₃ k : ℝ) (I : Set ℝ) (x y w a b c : ℝ → ℝ) : Prop where
  hx : ∀ t ∈ I, HasDerivAt x (((I₁ - I₃) * (y t * w t) + k * b t) / I₁) t
  hy : ∀ t ∈ I, HasDerivAt y (((I₃ - I₁) * (w t * x t) - k * a t) / I₁) t
  hw : ∀ t ∈ I, HasDerivAt w 0 t
  ha : ∀ t ∈ I, HasDerivAt a (b t * w t - c t * y t) t
  hb : ∀ t ∈ I, HasDerivAt b (c t * x t - a t * w t) t
  hc : ∀ t ∈ I, HasDerivAt c (a t * y t - b t * x t) t

theorem TopCurve.of_solution {I₁ I₃ k : ℝ} {I : Set ℝ} {z : ℝ → E3 × E3}
    (h : ∀ t ∈ I, HasDerivAt z (topField I₁ I₃ k (z t)) t) :
    TopCurve I₁ I₃ k I (fun s => (z s).1 0) (fun s => (z s).1 1) (fun s => (z s).1 2)
      (fun s => (z s).2 0) (fun s => (z s).2 1) (fun s => (z s).2 2) := by
  have h1 : ∀ t ∈ I, HasDerivAt (fun s => (z s).1) (topField I₁ I₃ k (z t)).1 t := fun t ht =>
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (h t ht)
  have h2 : ∀ t ∈ I, HasDerivAt (fun s => (z s).2) (topField I₁ I₃ k (z t)).2 t := fun t ht =>
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (h t ht)
  exact ⟨fun t ht => hasDerivAt3.mp (h1 t ht) 0, fun t ht => hasDerivAt3.mp (h1 t ht) 1,
    fun t ht => hasDerivAt3.mp (h1 t ht) 2, fun t ht => hasDerivAt3.mp (h2 t ht) 0,
    fun t ht => hasDerivAt3.mp (h2 t ht) 1, fun t ht => hasDerivAt3.mp (h2 t ht) 2⟩

/-- The four integrals of the equations of a Lagrange top have the derivative `0`. -/
theorem TopCurve.derivs {I₁ I₃ k : ℝ} (h₁ : 0 < I₁) {I : Set ℝ} {x y w a b c : ℝ → ℝ}
    (h : TopCurve I₁ I₃ k I x y w a b c) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun r => 1 / 2 * I₁ * (x r ^ 2 + y r ^ 2) + k * c r) 0 r ∧
    HasDerivAt (fun r => I₁ * (x r * a r + y r * b r) + I₃ * w r * c r) 0 r ∧
    HasDerivAt (fun r => a r ^ 2 + b r ^ 2 + c r ^ 2) 0 r := by
  have h0 := h₁.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine ((((h.hx r hr).pow 2).add ((h.hy r hr).pow 2)).const_mul (1 / 2 * I₁)).add
      ((h.hc r hr).const_mul k) |>.congr_deriv ?_
    field_simp
    ring
  · refine ((((h.hx r hr).mul (h.ha r hr)).add ((h.hy r hr).mul (h.hb r hr))).const_mul I₁).add
      (((h.hw r hr).const_mul I₃).mul (h.hc r hr)) |>.congr_deriv ?_
    field_simp
    ring
  · refine ((((h.ha r hr).pow 2).add ((h.hb r hr).pow 2)).add ((h.hc r hr).pow 2)).congr_deriv ?_
    push_cast
    ring

/-- The four integrals of the equations of a Lagrange top. -/
theorem TopCurve.integrals {I₁ I₃ k : ℝ} (h₁ : 0 < I₁) {I : Set ℝ} (hI : IsOpen I)
    (hp : IsPreconnected I) {x y w a b c : ℝ → ℝ} (h : TopCurve I₁ I₃ k I x y w a b c)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    1 / 2 * I₁ * (x s ^ 2 + y s ^ 2) + k * c s = 1 / 2 * I₁ * (x t ^ 2 + y t ^ 2) + k * c t ∧
    w s = w t ∧
    I₁ * (x s * a s + y s * b s) + I₃ * w s * c s
      = I₁ * (x t * a t + y t * b t) + I₃ * w t * c t ∧
    a s ^ 2 + b s ^ 2 + c s ^ 2 = a t ^ 2 + b t ^ 2 + c t ^ 2 :=
  ⟨eq_of_hasDerivAt_zero hI hp (fun _ hr => (h.derivs h₁ hr).1) hs ht,
    eq_of_hasDerivAt_zero hI hp h.hw hs ht,
    eq_of_hasDerivAt_zero hI hp (fun _ hr => (h.derivs h₁ hr).2.1) hs ht,
    eq_of_hasDerivAt_zero hI hp (fun _ hr => (h.derivs h₁ hr).2.2) hs ht⟩

/-- The Lagrangian of a Lagrange top in the coordinates `q = (φ, θ, ψ)`:
`L = ½ I_1 (θ'² + φ'² sin² θ) + ½ I_3 (ψ' + φ' cos θ)² - mgl cos θ`. -/
noncomputable def topL (I₁ I₃ k : ℝ) (z : E3 × E3 × ℝ) : ℝ :=
  1 / 2 * I₁ * (z.2.1 1 ^ 2 + z.2.1 0 ^ 2 * Real.sin (z.1 1) ^ 2)
    + 1 / 2 * I₃ * (z.2.1 2 + z.2.1 0 * Real.cos (z.1 1)) ^ 2 - k * Real.cos (z.1 1)

theorem contDiff_topL (I₁ I₃ k : ℝ) : ContDiff ℝ ∞ (topL I₁ I₃ k) := by
  have hq : ContDiff ℝ ∞ fun z : E3 × E3 × ℝ => z.1 1 := (contDiff_coord3 1).comp contDiff_fst
  have hv : ∀ i, ContDiff ℝ ∞ fun z : E3 × E3 × ℝ => z.2.1 i := fun i =>
    (contDiff_coord3 i).comp (contDiff_fst.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ fun z : E3 × E3 × ℝ => Real.sin (z.1 1) := Real.contDiff_sin.comp hq
  have hc : ContDiff ℝ ∞ fun z : E3 × E3 × ℝ => Real.cos (z.1 1) := Real.contDiff_cos.comp hq
  exact ((contDiff_const.mul (((hv 1).pow 2).add (((hv 0).pow 2).mul (hs.pow 2)))).add
    (contDiff_const.mul (((hv 2).add ((hv 0).mul hc)).pow 2))).sub (contDiff_const.mul hc)

/-- The derivatives of the Lagrangian of a Lagrange top in the velocities. -/
theorem dv_topL (I₁ I₃ k : ℝ) (q v : E3) (t : ℝ) (u : E3) : dv (topL I₁ I₃ k) (q, v, t) u
    = I₁ * (v 1 * u 1 + v 0 * u 0 * Real.sin (q 1) ^ 2)
      + I₃ * ((v 2 + v 0 * Real.cos (q 1)) * (u 2 + u 0 * Real.cos (q 1))) := by
  have h1 : HasFDerivAt (topL I₁ I₃ k) (fderiv ℝ (topL I₁ I₃ k) (q, v, t)) (q, v, t) :=
    ((contDiff_topL I₁ I₃ k).differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => topL I₁ I₃ k ((q, v, t) + r • ((0 : E3), u, (0 : ℝ))))
      (dv (topL I₁ I₃ k) (q, v, t) u) 0 := by
    rw [dv_apply]
    exact h1.hasLineDerivAt ((0 : E3), u, (0 : ℝ))
  have h3 : (fun r : ℝ => topL I₁ I₃ k ((q, v, t) + r • ((0 : E3), u, (0 : ℝ))))
      = fun r : ℝ => 1 / 2 * I₁ * ((v 1 + r * u 1) ^ 2 + (v 0 + r * u 0) ^ 2 * Real.sin (q 1) ^ 2)
        + 1 / 2 * I₃ * (v 2 + r * u 2 + (v 0 + r * u 0) * Real.cos (q 1)) ^ 2
        - k * Real.cos (q 1) := by
    funext r
    change 1 / 2 * I₁ * ((v 1 + r * u 1) ^ 2 + (v 0 + r * u 0) ^ 2 * Real.sin (q 1 + r * 0) ^ 2)
        + 1 / 2 * I₃ * (v 2 + r * u 2 + (v 0 + r * u 0) * Real.cos (q 1 + r * 0)) ^ 2
        - k * Real.cos (q 1 + r * 0) = _
    rw [mul_zero, add_zero]
  rw [h3] at h2
  have h4 : ∀ i, HasDerivAt (fun r : ℝ => v i + r * u i) (1 * u i) 0 := fun i =>
    ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (v i)
  have h5 : HasDerivAt (fun r : ℝ => v 2 + r * u 2 + (v 0 + r * u 0) * Real.cos (q 1))
      (1 * u 2 + 1 * u 0 * Real.cos (q 1)) 0 := (h4 2).add ((h4 0).mul_const (Real.cos (q 1)))
  refine h2.unique ?_
  refine (((((h4 1).pow 2).add (((h4 0).pow 2).mul_const (Real.sin (q 1) ^ 2))).const_mul
    (1 / 2 * I₁)).add ((h5.pow 2).const_mul
    (1 / 2 * I₃))).sub_const (k * Real.cos (q 1)) |>.congr_deriv ?_
  push_cast
  ring

/-- **Proposition (three integrals of the Lagrange top).** Along each motion of a Lagrange top, the
energy `E = T + U`, the component `M_3 = I_3 Ω_3` of the angular momentum along the axis of the
body, and its component `M_z = M_s · e_3` along the vertical are constant. By the Euler angles,
`M_3 = ∂L/∂ψ' = I_3 (ψ' + φ' cos θ)` and `M_z = ∂L/∂φ' = I_1 φ' sin² θ + M_3 cos θ`. In Lean the
second part also says that `L = T - U` is the function `topL` of the Euler angles. -/
@[book "prop:rigb-top-integrals"]
theorem top_integrals {T : HeavyTop ι} {I₁ I₃ l : ℝ} (h : T.IsLagrange I₁ I₃ l) :
    (∀ (I : Set ℝ) (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (Ω : ℝ → E3), IsOpen I → IsPreconnected I →
      T.Moves I R Ω → ∀ s ∈ I, ∀ t ∈ I, T.energy (R s) (Ω s) = T.energy (R t) (Ω t) ∧
        I₃ * Ω s 2 = I₃ * Ω t 2 ∧
        ⟪R s (inertia T.mass T.pos (Ω s)), ax3⟫_ℝ = ⟪R t (inertia T.mass T.pos (Ω t)), ax3⟫_ℝ ∧
        ⟪R t (inertia T.mass T.pos (Ω t)), ax3⟫_ℝ
          = ⟪inertia T.mass T.pos (Ω t), (R t).symm ax3⟫_ℝ) ∧
    ∀ (φ θ ψ : ℝ → ℝ) (φ' θ' ψ' t : ℝ) (Ω : E3), HasDerivAt φ φ' t → HasDerivAt θ θ' t →
      HasDerivAt ψ ψ' t → IsAngularVelocity (fun s => eulerRotation (φ s) (θ s) (ψ s)) Ω t →
      ∀ z : E3 × E3 × ℝ, z = (!₂[φ t, θ t, ψ t], !₂[φ', θ', ψ'], t) →
        1 / 2 * ⟪inertia T.mass T.pos Ω, Ω⟫_ℝ - T.potential (eulerRotation (φ t) (θ t) (ψ t))
          = topL I₁ I₃ (T.load l) z ∧
        I₃ * Ω 2 = dv (topL I₁ I₃ (T.load l)) z (e3 2) ∧
        I₃ * Ω 2 = I₃ * (ψ' + φ' * Real.cos (θ t)) ∧
        ⟪eulerRotation (φ t) (θ t) (ψ t) (inertia T.mass T.pos Ω), ax3⟫_ℝ
          = dv (topL I₁ I₃ (T.load l)) z (e3 0) ∧
        ⟪eulerRotation (φ t) (θ t) (ψ t) (inertia T.mass T.pos Ω), ax3⟫_ℝ
          = I₁ * φ' * Real.sin (θ t) ^ 2 + I₃ * Ω 2 * Real.cos (θ t) := by
  constructor
  · intro I R Ω hI hc hm s hs t ht
    obtain ⟨h1, h2, h3, -⟩ := (TopCurve.of_solution
      (z := fun s => (Ω s, (R s).symm ax3)) fun t ht => h.solves hm ht).integrals
      h.moments_pos.1 hI hc hs ht
    simp only at h1 h2 h3
    refine ⟨?_, by rw [h2], ?_, ?_⟩
    · rw [h.energy_eq, h.energy_eq, h2]
      linear_combination h1
    · rw [h.vertical_eq, h.vertical_eq]
      exact h3
    · rw [← (R t).inner_map_map (inertia T.mass T.pos (Ω t)), (R t).apply_symm_apply]
  · rintro φ θ ψ φ' θ' ψ' t Ω hφ hθ hψ hΩ z rfl
    obtain rfl := hΩ.unique (isAngularVelocity_euler hφ hθ hψ)
    have h1 := Real.sin_sq_add_cos_sq (ψ t)
    obtain ⟨w, hw⟩ : ∃ w, w = eulerOmega (θ t) (ψ t) φ' θ' ψ' := ⟨_, rfl⟩
    have w0 : w 0 = φ' * (Real.sin (θ t) * Real.sin (ψ t)) + θ' * Real.cos (ψ t) := by
      rw [hw]
      rfl
    have w1 : w 1 = φ' * (Real.sin (θ t) * Real.cos (ψ t)) - θ' * Real.sin (ψ t) := by
      rw [hw]
      rfl
    have w2 : w 2 = φ' * Real.cos (θ t) + ψ' := by
      rw [hw]
      rfl
    have g0 : eulerUp (θ t) (ψ t) 0 = Real.sin (θ t) * Real.sin (ψ t) := rfl
    have g1 : eulerUp (θ t) (ψ t) 1 = Real.sin (θ t) * Real.cos (ψ t) := rfl
    have g2 : eulerUp (θ t) (ψ t) 2 = Real.cos (θ t) := rfl
    have hz : ⟪eulerRotation (φ t) (θ t) (ψ t) (inertia T.mass T.pos w), ax3⟫_ℝ
        = I₁ * φ' * Real.sin (θ t) ^ 2 + I₃ * w 2 * Real.cos (θ t) := by
      rw [h.vertical_eq, eulerRotation_symm_ax3, g0, g1, g2, w0, w1]
      linear_combination I₁ * φ' * Real.sin (θ t) ^ 2 * h1
    rw [← hw]
    refine ⟨?_, ?_, ?_, ?_, hz⟩
    · rw [h.kinetic_eq, h.potential_eq, eulerRotation_symm_ax3, g2, w0, w1, w2]
      change _ = 1 / 2 * I₁ * (θ' ^ 2 + φ' ^ 2 * Real.sin (θ t) ^ 2)
        + 1 / 2 * I₃ * (ψ' + φ' * Real.cos (θ t)) ^ 2 - T.load l * Real.cos (θ t)
      linear_combination 1 / 2 * I₁ * (φ' ^ 2 * Real.sin (θ t) ^ 2 + θ' ^ 2) * h1
    · rw [dv_topL, w2]
      have u0 : e3 2 0 = 0 := by simp [e3]
      have u1 : e3 2 1 = 0 := by simp [e3]
      have u2 : e3 2 2 = 1 := by simp [e3]
      rw [u0, u1, u2]
      change _ = I₁ * (θ' * 0 + φ' * 0 * Real.sin (θ t) ^ 2)
        + I₃ * ((ψ' + φ' * Real.cos (θ t)) * (1 + 0 * Real.cos (θ t)))
      ring
    · rw [w2]
      ring
    · rw [hz, dv_topL, w2]
      have u0 : e3 0 0 = 1 := by simp [e3]
      have u1 : e3 0 1 = 0 := by simp [e3]
      have u2 : e3 0 2 = 0 := by simp [e3]
      rw [u0, u1, u2]
      change _ = I₁ * (θ' * 0 + φ' * 1 * Real.sin (θ t) ^ 2)
        + I₃ * ((ψ' + φ' * Real.cos (θ t)) * (0 + 1 * Real.cos (θ t)))
      ring

end Top

/-! ### The effective potential of a Lagrange top -/

section Reduction

open Real

/-- The effective potential `U_eff(θ) = (M_z - M_3 cos θ)² / (2 I_1 sin² θ) + mgl cos θ` of a
Lagrange top, with `m = M_z`, `p = M_3` and `k = mgl`. -/
noncomputable def topU (I₁ k m p θ : ℝ) : ℝ :=
  (m - p * cos θ) ^ 2 / (2 * I₁ * sin θ ^ 2) + k * cos θ

/-- The derivative of the effective potential in the variable `u = cos θ`. -/
noncomputable def topG (A B k u : ℝ) : ℝ := A / (1 - u) ^ 2 - B / (1 + u) ^ 2 + k

theorem topG_lt {A B k u v : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : -1 < u) (huv : u < v)
    (hv : v < 1) : topG A B k u < topG A B k v := by
  have h1 : A / (1 - u) ^ 2 < A / (1 - v) ^ 2 :=
    div_lt_div_of_pos_left hA (pow_pos (by linarith) 2) (by nlinarith)
  have h2 : B / (1 + v) ^ 2 < B / (1 + u) ^ 2 :=
    div_lt_div_of_pos_left hB (pow_pos (by linarith) 2) (by nlinarith)
  rw [topG, topG]
  linarith

theorem exists_topG_zero {A B k : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ u, -1 < u ∧ u < 1 ∧ topG A B k u = 0 := by
  have hc : Continuous fun u : ℝ => A * (1 + u) ^ 2 - B * (1 - u) ^ 2 + k * (1 - u ^ 2) ^ 2 := by
    fun_prop
  obtain ⟨u, hu, h0⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  refine ⟨u, hu.1, hu.2, ?_⟩
  have h1 : (1 - u) ≠ 0 := by linarith [hu.2]
  have h2 : (1 + u) ≠ 0 := by linarith [hu.1]
  have h3 : topG A B k u = (A * (1 + u) ^ 2 - B * (1 - u) ^ 2 + k * (1 - u ^ 2) ^ 2)
      / ((1 - u) ^ 2 * (1 + u) ^ 2) := by
    rw [topG]
    field_simp
    ring
  simp only at h0
  rw [h3, h0, zero_div]

theorem hasDerivAt_topG (A B k : ℝ) {u : ℝ} (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    HasDerivAt (topG A B k) (2 * A / (1 - u) ^ 3 + 2 * B / (1 + u) ^ 3) u := by
  have a1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := (hasDerivAt_id u).const_sub 1
  have a2 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
  have b1 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (-(2 * (1 - u))) u :=
    (a1.pow 2).congr_deriv (by push_cast; ring)
  have b2 : HasDerivAt (fun u : ℝ => (1 + u) ^ 2) (2 * (1 + u)) u :=
    (a2.pow 2).congr_deriv (by push_cast; ring)
  have h := (((hasDerivAt_const u A).div b1 (pow_ne_zero 2 h1)).sub
    ((hasDerivAt_const u B).div b2 (pow_ne_zero 2 h2))).add_const k
  refine h.congr_deriv ?_
  field_simp
  ring

theorem cos_mem_of_angle {y : ℝ} (hy : y ∈ Ioo 0 π) : -1 < cos y ∧ cos y < 1 := by
  have h1 := sin_pos_of_mem_Ioo hy
  have h2 := sin_sq_add_cos_sq y
  constructor <;> nlinarith

theorem arccos_mem {u : ℝ} (h1 : -1 < u) (h2 : u < 1) : arccos u ∈ Ioo 0 π :=
  ⟨arccos_pos.mpr h2, lt_of_le_of_ne (arccos_le_pi u) fun h => absurd (arccos_eq_pi.mp h)
    (not_le.mpr h1)⟩

theorem cos_lt_iff {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) : cos x < cos y ↔ y < x :=
  strictAntiOn_cos.lt_iff_gt (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)

theorem topU_eq {I₁ : ℝ} (h₁ : 0 < I₁) (k m p : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 π) :
    topU I₁ k m p y = -(p ^ 2 / (2 * I₁)) + (m - p) ^ 2 / (4 * I₁) / (1 - cos y)
      + (m + p) ^ 2 / (4 * I₁) / (1 + cos y) + k * cos y := by
  obtain ⟨h1, h2⟩ := cos_mem_of_angle hy
  have h3 : 1 - cos y ≠ 0 := by linarith
  have h4 : 1 + cos y ≠ 0 := by linarith
  have h5 : sin y ^ 2 = (1 - cos y) * (1 + cos y) := by
    rw [sin_sq]
    ring
  have h6 := h₁.ne'
  rw [topU, h5]
  field_simp
  ring

theorem hasDerivAt_topU {I₁ : ℝ} (h₁ : 0 < I₁) (k m p : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 π) :
    HasDerivAt (topU I₁ k m p)
      (-(sin y * topG ((m - p) ^ 2 / (4 * I₁)) ((m + p) ^ 2 / (4 * I₁)) k (cos y))) y := by
  obtain ⟨h1, h2⟩ := cos_mem_of_angle hy
  have h3 : 1 - cos y ≠ 0 := by linarith
  have h4 : 1 + cos y ≠ 0 := by linarith
  have hc := hasDerivAt_cos y
  have h := ((((hasDerivAt_const y ((m - p) ^ 2 / (4 * I₁))).div (hc.const_sub 1) h3).const_add
    (-(p ^ 2 / (2 * I₁)))).add ((hasDerivAt_const y ((m + p) ^ 2 / (4 * I₁))).div
    (hc.const_add 1) h4)).add (hc.const_mul k)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using topU_eq h₁ k m p hz
  · rw [topG]
    ring

theorem hasDerivAt_topG_cos (A B k : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 π)
    (h0 : topG A B k (cos y) = 0) : HasDerivAt (fun y => -(sin y * topG A B k (cos y)))
      (sin y ^ 2 * (2 * A / (1 - cos y) ^ 3 + 2 * B / (1 + cos y) ^ 3)) y := by
  obtain ⟨h1, h2⟩ := cos_mem_of_angle hy
  have h3 : HasDerivAt (fun y => topG A B k (cos y))
      ((2 * A / (1 - cos y) ^ 3 + 2 * B / (1 + cos y) ^ 3) * -sin y) y :=
    HasDerivAt.comp y (hasDerivAt_topG A B k (by linarith) (by linarith)) (hasDerivAt_cos y)
  refine ((hasDerivAt_sin y).mul h3).neg.congr_deriv ?_
  rw [h0]
  ring

theorem contDiffOn_topG_cos (A B k : ℝ) :
    ContDiffOn ℝ 1 (fun y => -(sin y * topG A B k (cos y))) (Ioo 0 π) := by
  have hc : ContDiffOn ℝ 1 cos (Ioo 0 π) := contDiff_cos.contDiffOn
  have hs : ContDiffOn ℝ 1 sin (Ioo 0 π) := contDiff_sin.contDiffOn
  refine (hs.mul (((contDiffOn_const.div ((contDiffOn_const.sub hc).pow 2) fun y hy => ?_).sub
    (contDiffOn_const.div ((contDiffOn_const.add hc).pow 2) fun y hy => ?_)).add
    contDiffOn_const)).neg
  · exact pow_ne_zero 2 (by linarith [(cos_mem_of_angle hy).2])
  · exact pow_ne_zero 2 (by linarith [(cos_mem_of_angle hy).1])

/-- The shape of the effective potential: it falls to its only critical point `y₀`, and then it
grows. -/
structure TopWell (I₁ k m p A B y₀ : ℝ) : Prop where
  hA : 0 < A
  hB : 0 < B
  mem : y₀ ∈ Ioo 0 π
  zero : topG A B k (cos y₀) = 0
  dU : ∀ y ∈ Ioo 0 π, HasDerivAt (topU I₁ k m p) (-(sin y * topG A B k (cos y))) y
  poly : ∀ y ∈ Ioo 0 π, ∀ e, sin y ^ 2 * (topU I₁ k m p y - e) = -(p ^ 2 / (2 * I₁))
    * (1 - cos y ^ 2) + A * (1 + cos y) + B * (1 - cos y) + (k * cos y - e) * (1 - cos y ^ 2)

theorem exists_topWell {I₁ k m p : ℝ} (h₁ : 0 < I₁) (hne : |m| ≠ |p|) :
    ∃ y₀, TopWell I₁ k m p ((m - p) ^ 2 / (4 * I₁)) ((m + p) ^ 2 / (4 * I₁)) y₀ := by
  have e1 : m - p ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
  have e2 : m + p ≠ 0 := fun h => hne (by rw [eq_neg_of_add_eq_zero_left h, abs_neg])
  have hA : 0 < (m - p) ^ 2 / (4 * I₁) := by positivity
  have hB : 0 < (m + p) ^ 2 / (4 * I₁) := by positivity
  obtain ⟨u, h1, h2, h3⟩ := exists_topG_zero (k := k) hA hB
  refine ⟨arccos u, hA, hB, arccos_mem h1 h2, ?_, fun y hy => hasDerivAt_topU h₁ k m p hy,
    fun y hy e => ?_⟩
  · rw [cos_arccos h1.le h2.le, h3]
  · obtain ⟨c1, c2⟩ := cos_mem_of_angle hy
    have h4 : 1 - cos y ≠ 0 := by linarith
    have h5 : 1 + cos y ≠ 0 := by linarith
    have h6 := h₁.ne'
    rw [topU_eq h₁ k m p hy, sin_sq]
    field_simp
    ring

namespace TopWell

variable {I₁ k m p A B y₀ : ℝ} (h : TopWell I₁ k m p A B y₀)
include h

theorem deriv_neg {y : ℝ} (h0 : 0 < y) (h1 : y < y₀) :
    -(sin y * topG A B k (cos y)) < 0 := by
  have hy : y ∈ Ioo 0 π := ⟨h0, h1.trans h.mem.2⟩
  have h2 := topG_lt (k := k) h.hA h.hB (cos_mem_of_angle h.mem).1 ((cos_lt_iff h.mem hy).mpr h1)
    (cos_mem_of_angle hy).2
  rw [h.zero] at h2
  exact neg_lt_zero.mpr (mul_pos (sin_pos_of_mem_Ioo hy) h2)

theorem deriv_pos {y : ℝ} (h0 : y₀ < y) (h1 : y < π) :
    0 < -(sin y * topG A B k (cos y)) := by
  have hy : y ∈ Ioo 0 π := ⟨h.mem.1.trans h0, h1⟩
  have h2 := topG_lt (k := k) h.hA h.hB (cos_mem_of_angle hy).1 ((cos_lt_iff hy h.mem).mpr h0)
    (cos_mem_of_angle h.mem).2
  rw [h.zero] at h2
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (sin_pos_of_mem_Ioo hy) h2)

theorem anti : StrictAntiOn (topU I₁ k m p) (Ioc 0 y₀) := by
  have hs : Ioc 0 y₀ ⊆ Ioo 0 π := fun y hy => ⟨hy.1, hy.2.trans_lt h.mem.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 y₀)
    (fun y hy => (h.dU y (hs hy)).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioc] at hy
  rw [(h.dU y (hs (Ioo_subset_Ioc_self hy))).deriv]
  exact h.deriv_neg hy.1 hy.2

theorem mono : StrictMonoOn (topU I₁ k m p) (Ico y₀ π) := by
  have hs : Ico y₀ π ⊆ Ioo 0 π := fun y hy => ⟨h.mem.1.trans_le hy.1, hy.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico y₀ π)
    (fun y hy => (h.dU y (hs hy)).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ico] at hy
  rw [(h.dU y (hs (Ioo_subset_Ico_self hy))).deriv]
  exact h.deriv_pos hy.1 hy.2

theorem lt_of_ne {y : ℝ} (hy : y ∈ Ioo 0 π) (hne : y ≠ y₀) :
    topU I₁ k m p y₀ < topU I₁ k m p y := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h.anti ⟨hy.1, h1.le⟩ ⟨h.mem.1, le_rfl⟩ h1
  · exact h.mono ⟨le_rfl, h.mem.2⟩ ⟨h1.le, hy.2⟩ h1

theorem deriv_eq_zero_iff {y : ℝ} (hy : y ∈ Ioo 0 π) :
    deriv (topU I₁ k m p) y = 0 ↔ y = y₀ := by
  rw [(h.dU y hy).deriv]
  constructor
  · intro h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (h.deriv_neg hy.1 h1).ne h0
    · exact (h.deriv_pos h1 hy.2).ne' h0
  · rintro rfl
    rw [h.zero, mul_zero, neg_zero]

theorem deriv_deriv_pos : 0 < deriv (deriv (topU I₁ k m p)) y₀ := by
  have h1 : deriv (topU I₁ k m p) =ᶠ[𝓝 y₀] fun y => -(sin y * topG A B k (cos y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h.mem] with y hy using (h.dU y hy).deriv
  rw [h1.deriv_eq, (hasDerivAt_topG_cos A B k h.mem h.zero).deriv]
  obtain ⟨c1, c2⟩ := cos_mem_of_angle h.mem
  have h2 : 0 < 1 - cos y₀ := by linarith
  have h3 : 0 < 1 + cos y₀ := by linarith
  have h4 := sin_pos_of_mem_Ioo h.mem
  have h5 := h.hA
  have h6 := h.hB
  positivity

/-- Above the minimum, the potential takes each value once on each side. -/
theorem exists_turns {e : ℝ} (he : topU I₁ k m p y₀ < e) :
    ∃ a b, 0 < a ∧ a < y₀ ∧ y₀ < b ∧ b < π ∧ topU I₁ k m p a = e ∧ topU I₁ k m p b = e := by
  obtain ⟨c1, c2⟩ := cos_mem_of_angle h.mem
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun u => -(p ^ 2 / (2 * I₁)) * (1 - u ^ 2) + A * (1 + u)
    + B * (1 - u) + (k * u - e) * (1 - u ^ 2) := ⟨_, rfl⟩
  have hc : Continuous Q := by
    rw [hQ]
    fun_prop
  have q0 : Q (cos y₀) < 0 := by
    have h1 := h.poly y₀ h.mem e
    rw [hQ]
    simp only
    rw [← h1]
    exact mul_neg_of_pos_of_neg (pow_pos (sin_pos_of_mem_Ioo h.mem) 2) (sub_neg.mpr he)
  have q1 : 0 < Q 1 := by
    have h1 : Q 1 = 2 * A := by
      rw [hQ]
      ring
    rw [h1]
    linarith [h.hA]
  have q2 : 0 < Q (-1) := by
    have h1 : Q (-1) = 2 * B := by
      rw [hQ]
      ring
    rw [h1]
    linarith [h.hB]
  have back : ∀ u, -1 < u → u < 1 → Q u = 0 → topU I₁ k m p (arccos u) = e := by
    intro u h1 h2 h3
    have h4 := arccos_mem h1 h2
    have h5 := h.poly _ h4 e
    rw [cos_arccos h1.le h2.le] at h5
    have h6 : sin (arccos u) ^ 2 * (topU I₁ k m p (arccos u) - e) = 0 := by
      rw [h5, ← h3, hQ]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left
      (pow_pos (sin_pos_of_mem_Ioo h4) 2).ne')
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo c2.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨q0, q1⟩)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioo' c1.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨q0, q2⟩)
  have u1 : -1 < u := c1.trans hu.1
  have v1 : v < 1 := hv.2.trans c2
  have mu := arccos_mem u1 hu.2
  have mv := arccos_mem hv.1 v1
  refine ⟨arccos u, arccos v, mu.1, ?_, ?_, mv.2, back u u1 hu.2 hu0, back v hv.1 v1 hv0⟩
  · rw [← cos_lt_iff h.mem mu, cos_arccos u1.le hu.2.le]
    exact hu.1
  · rw [← cos_lt_iff mv h.mem, cos_arccos hv.1.le v1.le]
    exact hv.2

end TopWell

/-! ### The motion of the axis -/

/-- The algebra behind `I_1 θ'' = -U_eff'(θ)`. -/
theorem top_accel {I₁ k m p c S v q r : ℝ} (h₁ : I₁ ≠ 0) (hS : S ≠ 0) (hc1 : 1 - c ≠ 0)
    (hc2 : 1 + c ≠ 0) (hSc : S ^ 2 + c ^ 2 = 1) (hq : I₁ * q = m - p * c)
    (hr : r * S ^ 2 = (v * S) ^ 2 + q ^ 2) :
    I₁ * (((c * r - p / I₁ * q + k / I₁ * S ^ 2) * S - v * S * (c * v)) / S ^ 2)
      = -(-(S * topG ((m - p) ^ 2 / (4 * I₁)) ((m + p) ^ 2 / (4 * I₁)) k c)) := by
  have e1 : topG ((m - p) ^ 2 / (4 * I₁)) ((m + p) ^ 2 / (4 * I₁)) k c
      = -((p * S ^ 2 - c * (m - p * c)) * (m - p * c)) / (I₁ * S ^ 4) + k := by
    have a1 : p * S ^ 2 - c * (m - p * c) = p - m * c := by linear_combination p * hSc
    have a2 : S ^ 4 = ((1 - c) * (1 + c)) ^ 2 := by
      have a3 : S ^ 2 = (1 - c) * (1 + c) := by linear_combination hSc
      rw [← a3]
      ring
    rw [a1, a2, topG]
    field_simp
    ring
  have e2 : q = (m - p * c) / I₁ := by
    rw [eq_div_iff h₁]
    linear_combination hq
  have e3 : r = v ^ 2 + q ^ 2 / S ^ 2 := by
    field_simp
    linear_combination hr
  rw [e1, e3, e2]
  field_simp
  ring

/-- The angle `θ` of the axis moves as a point of mass `I_1` in the effective potential. -/
theorem TopCurve.angle {I₁ I₃ k m p e : ℝ} (h₁ : 0 < I₁) {x y w a b c : ℝ → ℝ}
    (h : TopCurve I₁ I₃ k univ x y w a b c) (hw : ∀ t, I₃ * w t = p)
    (hz : ∀ t, I₁ * (x t * a t + y t * b t) + p * c t = m)
    (hn : ∀ t, a t ^ 2 + b t ^ 2 + c t ^ 2 = 1)
    (he : ∀ t, 1 / 2 * I₁ * (x t ^ 2 + y t ^ 2) + k * c t = e) (hne : |m| ≠ |p|) :
    ∃ θ v : ℝ → ℝ, ∀ t, θ t ∈ Ioo 0 π ∧ cos (θ t) = c t ∧ HasDerivAt θ (v t) t ∧
      HasDerivAt (fun s => I₁ * v s) (-(-(sin (θ t) * topG ((m - p) ^ 2 / (4 * I₁))
        ((m + p) ^ 2 / (4 * I₁)) k (cos (θ t))))) t ∧
      1 / 2 * I₁ * v t ^ 2 + topU I₁ k m p (θ t) = e := by
  have h0 := h₁.ne'
  have hc : ∀ t, -1 < c t ∧ c t < 1 := by
    intro t
    have h1 : 0 < a t ^ 2 + b t ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun h2 => hne ?_
      have a0 : a t = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by linarith [sq_nonneg (a t), sq_nonneg (b t)])
      have b0 : b t = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by linarith [sq_nonneg (a t), sq_nonneg (b t)])
      have h3 := hz t
      have h4 := hn t
      rw [a0, b0] at h3 h4
      rw [← sq_eq_sq_iff_abs_eq_abs]
      linear_combination -(m + p * c t) * h3 + p ^ 2 * h4
    have h2 := hn t
    constructor <;> nlinarith
  refine ⟨fun t => arccos (c t), fun t => (b t * x t - a t * y t) / sin (arccos (c t)),
    fun t => ?_⟩
  obtain ⟨c1, c2⟩ := hc t
  have hm := arccos_mem c1 c2
  have hcos : cos (arccos (c t)) = c t := cos_arccos c1.le c2.le
  have hSp : 0 < sin (arccos (c t)) := sin_pos_of_mem_Ioo hm
  obtain ⟨S, hS⟩ : ∃ S, S = sin (arccos (c t)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (b t * x t - a t * y t) / S := ⟨_, rfl⟩
  have hSc : S ^ 2 + c t ^ 2 = 1 := by
    rw [hS, ← hcos, cos_arccos c1.le c2.le]
    linear_combination sin_sq_add_cos_sq (arccos (c t)) - (cos (arccos (c t)) + c t) * hcos
  have hS0 : S ≠ 0 := by
    rw [hS]
    exact hSp.ne'
  have hvS : v * S = b t * x t - a t * y t := by
    rw [hv]
    field_simp
  have hab : a t ^ 2 + b t ^ 2 = S ^ 2 := by linear_combination hn t - hSc
  have hq : I₁ * (x t * a t + y t * b t) = m - p * c t := by linear_combination hz t
  have hr : (x t ^ 2 + y t ^ 2) * S ^ 2 = (v * S) ^ 2 + (x t * a t + y t * b t) ^ 2 := by
    rw [hvS, ← hab]
    ring
  have d1 : HasDerivAt (fun t => arccos (c t)) v t := by
    have h1 : HasDerivAt (fun t => arccos (c t))
        (-(1 / √(1 - c t ^ 2)) * (a t * y t - b t * x t)) t :=
      HasDerivAt.comp (h₂ := arccos) (h := c) t (hasDerivAt_arccos c1.ne' c2.ne)
        (h.hc t (mem_univ t))
    refine h1.congr_deriv ?_
    rw [← sin_arccos, ← hS, hv]
    ring
  have d2 : HasDerivAt (fun t => b t * x t - a t * y t)
      (c t * (x t ^ 2 + y t ^ 2) - p / I₁ * (x t * a t + y t * b t) + k / I₁ * S ^ 2) t := by
    refine (((h.hb t (mem_univ t)).mul (h.hx t (mem_univ t))).sub
      ((h.ha t (mem_univ t)).mul (h.hy t (mem_univ t)))).congr_deriv ?_
    rw [← hab, ← hw t]
    field_simp
    ring
  have d3 : HasDerivAt (fun t => sin (arccos (c t))) (c t * v) t := by
    have h1 := d1.sin
    rwa [hcos] at h1
  refine ⟨hm, hcos, ?_, ?_, ?_⟩
  · refine d1.congr_deriv ?_
    change v = (b t * x t - a t * y t) / sin (arccos (c t))
    rw [← hS]
    exact hv
  · rw [hcos, ← hS]
    refine ((d2.div d3 hSp.ne').const_mul I₁).congr_deriv ?_
    rw [← hS, ← hvS]
    exact top_accel h0 hS0 (by linarith) (by linarith) hSc hq hr
  · change 1 / 2 * I₁ * ((b t * x t - a t * y t) / sin (arccos (c t))) ^ 2
      + topU I₁ k m p (arccos (c t)) = e
    rw [topU, hcos, ← hS, ← hv, ← hq, ← he t]
    have h1 : x t ^ 2 + y t ^ 2 = v ^ 2 + (x t * a t + y t * b t) ^ 2 / S ^ 2 := by
      field_simp
      linear_combination hr
    rw [h1]
    field_simp
    ring

variable {ι : Type*} [Fintype ι]

/-- **Proposition (the axis moves between two circles).** Consider the motions of a Lagrange top
with given `M_z = m` and `M_3 = p`, `|m| ≠ |p|`. 1. The axis is never vertical, and
`I_1 θ'' = -U_eff'(θ)`. 2. `U_eff` has exactly one critical point `θ_0` in `(0, π)`. It is the
minimum, and `U_eff''(θ_0) > 0`. 3. Either `θ = θ_0` is constant, or `θ` oscillates periodically
between two angles `θ_1 < θ_2`, the solutions of `U_eff(θ) = E_*`. In Lean `es` is the number
`E_* = E - M_3² / (2 I_3)`, and `θ` is the angle between the axis `R e_3` and `e_3`. -/
@[book "prop:rigb-top-reduction"]
theorem top_reduction {T : HeavyTop ι} {I₁ I₃ l : ℝ} (h : T.IsLagrange I₁ I₃ l)
    {R : ℝ → E3 ≃ₗᵢ[ℝ] E3} {Ω : ℝ → E3} (hm : T.Moves univ R Ω) {m p es : ℝ}
    (hp : ∀ t, I₃ * Ω t 2 = p) (hz : ∀ t, ⟪R t (inertia T.mass T.pos (Ω t)), ax3⟫_ℝ = m)
    (he : ∀ t, T.energy (R t) (Ω t) - p ^ 2 / (2 * I₃) = es) (hne : |m| ≠ |p|) :
    (∀ t, R t ax3 ≠ ax3 ∧ R t ax3 ≠ -ax3) ∧
    ∃ θ v : ℝ → ℝ, (∀ t, θ t ∈ Ioo 0 π ∧ cos (θ t) = ⟪R t ax3, ax3⟫_ℝ ∧ HasDerivAt θ (v t) t ∧
      HasDerivAt (fun s => I₁ * v s) (-deriv (topU I₁ (T.load l) m p) (θ t)) t) ∧
    ∃ θ₀ ∈ Ioo 0 π, (∀ y ∈ Ioo 0 π, deriv (topU I₁ (T.load l) m p) y = 0 ↔ y = θ₀) ∧
      (∀ y ∈ Ioo 0 π, y ≠ θ₀ → topU I₁ (T.load l) m p θ₀ < topU I₁ (T.load l) m p y) ∧
      0 < deriv (deriv (topU I₁ (T.load l) m p)) θ₀ ∧
      ((∀ t, θ t = θ₀) ∨ ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < π ∧
        (∀ y ∈ Ioo 0 π, topU I₁ (T.load l) m p y = es ↔ y = θ₁ ∨ y = θ₂) ∧
        range θ = Icc θ₁ θ₂ ∧ ∃ P > 0, Function.Periodic θ P) := by
  obtain ⟨p1, p3⟩ := h.moments_pos
  have hax : ⟪ax3, ax3⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_ax3, one_pow]
  have hsym : ∀ t, (R t).symm ax3 2 = ⟪R t ax3, ax3⟫_ℝ := fun t => by
    have h3 : ⟪R t ax3, ax3⟫_ℝ = ⟪ax3, (R t).symm ax3⟫_ℝ := by
      rw [← (R t).inner_map_map ax3 ((R t).symm ax3), (R t).apply_symm_apply]
    rw [h3, inner3]
    change _ = 0 * (R t).symm ax3 0 + 0 * (R t).symm ax3 1 + 1 * (R t).symm ax3 2
    ring
  have hcv := TopCurve.of_solution (z := fun s => (Ω s, (R s).symm ax3))
    fun t (ht : t ∈ univ) => h.solves hm ht
  obtain ⟨θ, v, hθ⟩ := hcv.angle (m := m) (p := p) (e := es) p1 hp
    (fun t => by
      have h1 := hz t
      rw [h.vertical_eq, hp t] at h1
      exact h1)
    (fun t => by
      have h1 := norm_sq3 ((R t).symm ax3)
      rw [LinearIsometryEquiv.norm_map, norm_ax3, one_pow] at h1
      exact h1.symm)
    (fun t => by
      have h1 := he t
      rw [h.energy_eq] at h1
      rw [← h1, ← hp t]
      field_simp
      ring) hne
  obtain ⟨θ₀, hw⟩ := exists_topWell (k := T.load l) p1 hne
  refine ⟨fun t => ?_, θ, v, fun t => ?_, θ₀, hw.mem, fun y hy => hw.deriv_eq_zero_iff hy,
    fun y hy => hw.lt_of_ne hy, hw.deriv_deriv_pos, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hθ t
    obtain ⟨c1, c2⟩ := cos_mem_of_angle h1
    have h3 : cos (θ t) = ⟪R t ax3, ax3⟫_ℝ := h2.trans (hsym t)
    rw [h3] at c1 c2
    constructor
    · intro h4
      rw [h4, hax] at c2
      exact lt_irrefl _ c2
    · intro h4
      rw [h4, inner_neg_left, hax] at c1
      exact lt_irrefl _ c1
  · obtain ⟨h1, h2, h3, h4, -⟩ := hθ t
    refine ⟨h1, h2.trans (hsym t), h3, ?_⟩
    rw [(hw.dU _ h1).deriv]
    exact h4
  · have hle : ∀ t, topU I₁ (T.load l) m p (θ t) ≤ es := fun t => by
      have h1 := (hθ t).2.2.2.2
      have h2 : 0 ≤ 1 / 2 * I₁ * v t ^ 2 := by positivity
      linarith
    by_cases hes : es ≤ topU I₁ (T.load l) m p θ₀
    · refine Or.inl fun t => ?_
      by_contra h1
      exact absurd (hw.lt_of_ne (hθ t).1 h1) (not_lt.mpr ((hle t).trans hes))
    · rw [not_le] at hes
      obtain ⟨a, b, ha0, ha1, hb1, hb2, hUa, hUb⟩ := hw.exists_turns hes
      have inl : ∀ y ∈ Ioo 0 π, topU I₁ (T.load l) m p y ≤ es → y ∈ Icc a b := by
        intro y hy hU
        constructor
        · by_contra h1
          rw [not_le] at h1
          have h2 := hw.anti ⟨hy.1, (h1.trans ha1).le⟩ ⟨ha0, ha1.le⟩ h1
          linarith
        · by_contra h1
          rw [not_le] at h1
          have h2 := hw.mono ⟨hb1.le, hb2⟩ ⟨(hb1.trans h1).le, hy.2⟩ h1
          linarith
      have inn : ∀ y ∈ Ioo a b, topU I₁ (T.load l) m p y < es := by
        intro y hy
        rcases le_total y θ₀ with h1 | h1
        · rw [← hUa]
          exact hw.anti ⟨ha0, ha1.le⟩ ⟨ha0.trans hy.1, h1⟩ hy.1
        · rw [← hUb]
          exact hw.mono ⟨h1, hy.2.trans hb2⟩ ⟨hb1.le, hb2⟩ hy.2
      have hab : a < b := ha1.trans hb1
      have hWM : WellMotion I₁ (Ioo 0 π) (topU I₁ (T.load l) m p)
          (fun y => -(sin y * topG ((m - p) ^ 2 / (4 * I₁)) ((m + p) ^ 2 / (4 * I₁)) (T.load l)
            (cos y))) a b es θ v :=
        { hm := p1
          hab := hab
          hJ := isOpen_Ioo
          sub := fun y hy => ⟨ha0.trans_le hy.1, hy.2.trans_lt hb2⟩
          dU := hw.dU
          dU' := contDiffOn_topG_cos _ _ _
          Ua := hUa
          Ub := hUb
          lt := inn
          da := hw.deriv_neg ha0 ha1
          db := hw.deriv_pos hb1 hb2
          mem := fun t => (hθ t).1
          dx := fun t => (hθ t).2.2.1
          dv := fun t => (hθ t).2.2.2.1
          start := inl _ (hθ 0).1 (hle 0)
          energy := (hθ 0).2.2.2.2 }
      refine Or.inr ⟨a, b, ha0, hab, hb2, fun y hy => ⟨fun hU => ?_, ?_⟩, ?_, ?_⟩
      · have h1 := inl y hy hU.le
        by_contra h2
        rw [not_or] at h2
        exact (inn y ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩).ne hU
      · rintro (rfl | rfl)
        · exact hUa
        · exact hUb
      · refine Subset.antisymm (range_subset_iff.mpr hWM.range_mem) ?_
        obtain ⟨t₀, -, h1⟩ := hWM.exists_left_turn
        obtain ⟨t₁, -, -, h2, -⟩ := hWM.next_turn h1
        have h3 : Continuous θ := continuous_iff_continuousAt.mpr fun s =>
          (hθ s).2.2.1.continuousAt
        exact (isPreconnected_range h3).ordConnected.out ⟨t₀, h1⟩ ⟨t₁, h2⟩
      · obtain ⟨h1, h2, -⟩ := period_closed_orbit hWM
        exact ⟨_, h1, h2⟩

end Reduction

/-! ### The sleeping top -/

section Sleeping

/-- The function `V` of the book for the pair `(Ω, γ)`. -/
noncomputable def topV (I₁ I₃ k : ℝ) (z : E3 × E3) : ℝ :=
  1 / 2 * I₁ * (z.1 0 ^ 2 + z.1 1 ^ 2) + k * z.2 2 - k - I₃ * z.1 2 / (2 * I₁)
    * (I₁ * (z.1 0 * z.2 0 + z.1 1 * z.2 1) + I₃ * z.1 2 * z.2 2 - I₃ * z.1 2)

/-- The number `|γ|²`. -/
def sqUp (z : E3 × E3) : ℝ := z.2 0 ^ 2 + z.2 1 ^ 2 + z.2 2 ^ 2

theorem contDiff_fst3 (i : Fin 3) : ContDiff ℝ ∞ fun z : E3 × E3 => z.1 i :=
  (contDiff_coord3 i).comp contDiff_fst

theorem contDiff_snd3 (i : Fin 3) : ContDiff ℝ ∞ fun z : E3 × E3 => z.2 i :=
  (contDiff_coord3 i).comp contDiff_snd

theorem continuous_topV (I₁ I₃ k : ℝ) : Continuous (topV I₁ I₃ k) := by
  have h1 := fun i => (contDiff_fst3 i).continuous
  have h2 := fun i => (contDiff_snd3 i).continuous
  exact (((continuous_const.mul (((h1 0).pow 2).add ((h1 1).pow 2))).add
    (continuous_const.mul (h2 2))).sub continuous_const).sub
    (((continuous_const.mul (h1 2)).div_const _).mul
      (((continuous_const.mul (((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1)))).add
        ((continuous_const.mul (h1 2)).mul (h2 2))).sub (continuous_const.mul (h1 2))))

theorem continuous_sqUp : Continuous sqUp := by
  have h2 := fun i => (contDiff_snd3 i).continuous
  exact (((h2 0).pow 2).add ((h2 1).pow 2)).add ((h2 2).pow 2)

theorem contDiff_topField (I₁ I₃ k : ℝ) : ContDiff ℝ ∞ (topField I₁ I₃ k) := by
  have h1 := contDiff_fst3
  have h2 := contDiff_snd3
  refine ContDiff.prodMk (contDiff_euclidean.mpr fun i => ?_) (contDiff_euclidean.mpr fun i => ?_)
  · fin_cases i
    · exact ((contDiff_const.mul ((h1 1).mul (h1 2))).add (contDiff_const.mul (h2 1))).div_const _
    · exact ((contDiff_const.mul ((h1 2).mul (h1 0))).sub (contDiff_const.mul (h2 0))).div_const _
    · exact contDiff_const
  · fin_cases i
    · exact ((h2 1).mul (h1 2)).sub ((h2 2).mul (h1 1))
    · exact ((h2 2).mul (h1 0)).sub ((h2 0).mul (h1 2))
    · exact ((h2 0).mul (h1 1)).sub ((h2 1).mul (h1 0))

theorem contDiffAt_topField (I₁ I₃ k : ℝ) (z : E3 × E3) :
    ContDiffAt ℝ 1 (topField I₁ I₃ k) z :=
  ((contDiff_topField I₁ I₃ k).of_le (mod_cast le_top)).contDiffAt

/-- The completed square of the book. -/
theorem topV_eq {I₁ I₃ k : ℝ} (h₁ : 0 < I₁) {z : E3 × E3} (hz : sqUp z = 1) :
    2 * I₁ * topV I₁ I₃ k z = (I₁ * z.1 0 - I₃ * z.1 2 / 2 * z.2 0) ^ 2
      + (I₁ * z.1 1 - I₃ * z.1 2 / 2 * z.2 1) ^ 2
      + ((I₃ * z.1 2) ^ 2 / 2 - 2 * I₁ * k) * (1 - z.2 2)
      + (I₃ * z.1 2) ^ 2 / 4 * (1 - z.2 2) ^ 2 := by
  rw [sqUp] at hz
  have h0 := h₁.ne'
  rw [topV]
  field_simp
  linear_combination -4 * (I₃ * z.1 2) ^ 2 * hz

theorem topField_upright (I₁ I₃ k ω₀ : ℝ) : topField I₁ I₃ k (ω₀ • ax3, ax3) = 0 := by
  refine Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)
  · change ((I₁ - I₃) * (ω₀ * 0 * (ω₀ * 1)) + k * 0) / I₁ = 0
    ring
  · change ((I₃ - I₁) * (ω₀ * 1 * (ω₀ * 0)) - k * 0) / I₁ = 0
    ring
  · rfl
  · change 0 * (ω₀ * 1) - 1 * (ω₀ * 0) = 0
    ring
  · change 1 * (ω₀ * 0) - 0 * (ω₀ * 1) = 0
    ring
  · change 0 * (ω₀ * 0) - 0 * (ω₀ * 0) = 0
    ring

theorem sleeping_stable {I₁ I₃ k ω₀ : ℝ} (h₁ : 0 < I₁) (h₃ : 0 < I₃) (hk : 0 < k)
    (h : 4 * I₁ * k ≤ (I₃ * ω₀) ^ 2) : IsStable (topField I₁ I₃ k) (ω₀ • ax3, ax3) := by
  have h0 := h₁.ne'
  have hω₀ : 0 < (I₃ * ω₀) ^ 2 := lt_of_lt_of_le (by positivity) h
  have hc2 := (contDiff_fst3 2).continuous
  refine isStable_of_lyapunov (F := fun z => topV I₁ I₃ k z ^ 2 + (I₃ * z.1 2 - I₃ * ω₀) ^ 2
    + (sqUp z - 1) ^ 2) (r := 1) (topField_upright I₁ I₃ k ω₀) one_pos ?_ ?_ ?_
  · exact ((((continuous_topV I₁ I₃ k).pow 2).add
      (((continuous_const.mul hc2).sub continuous_const).pow 2)).add
      ((continuous_sqUp.sub continuous_const).pow 2)).continuousOn
  · intro z _ hne
    have e0 : topV I₁ I₃ k (ω₀ • ax3, ax3) = 0 := by
      change 1 / 2 * I₁ * ((ω₀ * 0) ^ 2 + (ω₀ * 0) ^ 2) + k * 1 - k - I₃ * (ω₀ * 1) / (2 * I₁)
        * (I₁ * (ω₀ * 0 * 0 + ω₀ * 0 * 0) + I₃ * (ω₀ * 1) * 1 - I₃ * (ω₀ * 1)) = 0
      ring
    have e1 : topV I₁ I₃ k (ω₀ • ax3, ax3) ^ 2 + (I₃ * (ω₀ • ax3 : E3) 2 - I₃ * ω₀) ^ 2
        + (sqUp (ω₀ • ax3, ax3) - 1) ^ 2 = 0 := by
      rw [e0]
      change (0 : ℝ) ^ 2 + (I₃ * (ω₀ * 1) - I₃ * ω₀) ^ 2
        + ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 - 1) ^ 2 = 0
      ring
    change topV I₁ I₃ k (ω₀ • ax3, ax3) ^ 2 + (I₃ * (ω₀ • ax3 : E3) 2 - I₃ * ω₀) ^ 2
        + (sqUp (ω₀ • ax3, ax3) - 1) ^ 2
      < topV I₁ I₃ k z ^ 2 + (I₃ * z.1 2 - I₃ * ω₀) ^ 2 + (sqUp z - 1) ^ 2
    rw [e1]
    have q1 := sq_nonneg (topV I₁ I₃ k z)
    have q2 := sq_nonneg (I₃ * z.1 2 - I₃ * ω₀)
    have q3 := sq_nonneg (sqUp z - 1)
    refine lt_of_le_of_ne (by positivity) fun h6 => hne ?_
    have a1 : topV I₁ I₃ k z = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have a2 : I₃ * z.1 2 = I₃ * ω₀ := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (by linarith))
    have a3 : sqUp z = 1 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
    have h7 := topV_eq (I₃ := I₃) (k := k) h₁ a3
    rw [a1, mul_zero, a2] at h7
    have hz3 : z.2 2 ≤ 1 := by
      rw [sqUp] at a3
      nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
    have b1 := sq_nonneg (I₁ * z.1 0 - I₃ * ω₀ / 2 * z.2 0)
    have b2 := sq_nonneg (I₁ * z.1 1 - I₃ * ω₀ / 2 * z.2 1)
    have b3 : 0 ≤ ((I₃ * ω₀) ^ 2 / 2 - 2 * I₁ * k) * (1 - z.2 2) :=
      mul_nonneg (by linarith) (by linarith)
    have b4 : 0 ≤ (I₃ * ω₀) ^ 2 / 4 * (1 - z.2 2) ^ 2 := by positivity
    have c3 : z.2 2 = 1 := by
      have c1 : (I₃ * ω₀) ^ 2 / 4 * (1 - z.2 2) ^ 2 = 0 := by linarith
      have c2 := (mul_eq_zero.mp c1).resolve_left (by positivity)
      exact (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp c2)).symm
    have d0 : z.2 0 = 0 := by
      rw [sqUp, c3] at a3
      exact pow_eq_zero_iff two_ne_zero |>.mp
        (by linarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)])
    have d1 : z.2 1 = 0 := by
      rw [sqUp, c3] at a3
      exact pow_eq_zero_iff two_ne_zero |>.mp
        (by linarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)])
    rw [d0, mul_zero, sub_zero] at b1 h7
    rw [d1, mul_zero, sub_zero] at b2 h7
    have f0 : z.1 0 = 0 := (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (show (I₁ * z.1 0) ^ 2 = 0 by linarith))).resolve_left h0
    have f1 : z.1 1 = 0 := (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (show (I₁ * z.1 1) ^ 2 = 0 by linarith))).resolve_left h0
    have f2 : z.1 2 = ω₀ := mul_left_cancel₀ h₃.ne' a2
    refine Prod.ext (ext3 ?_ ?_ ?_) (ext3 d0 d1 c3)
    · change z.1 0 = ω₀ * 0
      rw [f0, mul_zero]
    · change z.1 1 = ω₀ * 0
      rw [f1, mul_zero]
    · change z.1 2 = ω₀ * 1
      rw [f2, mul_one]
  · intro T hT z hz _
    have hc := TopCurve.of_solution (I := Icc 0 T) (z := z) hz
    have key : ∀ f : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt f 0 t) → f T = f 0 := fun f hf =>
      constant_of_has_deriv_right_zero (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) T ⟨hT, le_rfl⟩
    have k1 := key _ fun t ht => (hc.derivs h₁ ht).1
    have k2 := key _ hc.hw
    have k3 := key _ fun t ht => (hc.derivs h₁ ht).2.1
    have k4 := key _ fun t ht => (hc.derivs h₁ ht).2.2
    simp only at k1 k2 k3 k4
    have m1 : topV I₁ I₃ k (z T) = topV I₁ I₃ k (z 0) := by
      rw [topV, topV, k2]
      rw [k2] at k3
      linear_combination k1 - I₃ * (z 0).1 2 / (2 * I₁) * k3
    have m2 : sqUp (z T) = sqUp (z 0) := k4
    simp only
    rw [m1, m2, k2]

theorem le_of_deriv_ge {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Icc a b, C ≤ f' t) :
    C * (b - a) ≤ f b - f a :=
  (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      exact hC t (interior_subset ht)) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- The start of the motions that leave the upright position. -/
noncomputable def topStart (q ω₀ τ : ℝ) : E3 × E3 :=
  (!₂[q * τ, 0, ω₀], !₂[2 * τ / (1 + τ ^ 2), 0, (1 - τ ^ 2) / (1 + τ ^ 2)])

theorem continuous_topStart (q ω₀ : ℝ) : Continuous (topStart q ω₀) := by
  have h : ∀ τ : ℝ, 1 + τ ^ 2 ≠ 0 := fun τ => by positivity
  have h1 : ContDiff ℝ 1 (topStart q ω₀) := by
    refine ContDiff.prodMk (contDiff_euclidean.mpr fun i => ?_)
      (contDiff_euclidean.mpr fun i => ?_)
    · fin_cases i
      · exact contDiff_const.mul contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    · fin_cases i
      · exact (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2)) h
      · exact contDiff_const
      · exact (contDiff_const.sub (contDiff_id.pow 2)).div
          (contDiff_const.add (contDiff_id.pow 2)) h
  exact h1.continuous

/-- The equations of a Lagrange top with a start with `|γ| = 1` have a solution for all times. -/
theorem exists_top_solution {I₁ I₃ k : ℝ} (h₁ : 0 < I₁) (hk : 0 < k) {z₀ : E3 × E3}
    (h0 : sqUp z₀ = 1) :
    ∃ z : ℝ → E3 × E3, z 0 = z₀ ∧ ∀ t, HasDerivAt z (topField I₁ I₃ k (z t)) t := by
  obtain ⟨e, he⟩ : ∃ e, e = 1 / 2 * I₁ * (z₀.1 0 ^ 2 + z₀.1 1 ^ 2) + k * z₀.2 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (e + k) / I₁ + z₀.1 2 ^ 2 + 1 := ⟨_, rfl⟩
  refine exists_global_solution (contDiffAt_topField I₁ I₃ k)
    (isCompact_closedBall (0 : E3 × E3) √B) fun I z hI hIc h00 hz0 hz t ht => ?_
  obtain ⟨k1, k2, -, k4⟩ := (TopCurve.of_solution hz).integrals h₁ hI hIc.isPreconnected ht h00
  simp only [hz0] at k1 k2 k4
  rw [← he] at k1
  have k5 : (z t).2 0 ^ 2 + (z t).2 1 ^ 2 + (z t).2 2 ^ 2 = 1 := k4.trans h0
  have h3 : -1 ≤ (z t).2 2 := by nlinarith [sq_nonneg ((z t).2 0), sq_nonneg ((z t).2 1)]
  have h4 : (z t).1 0 ^ 2 + (z t).1 1 ^ 2 ≤ 2 * (e + k) / I₁ := by
    rw [le_div_iff₀ h₁]
    nlinarith
  have h5 := add_nonneg (sq_nonneg ((z t).1 0)) (sq_nonneg ((z t).1 1))
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
  · rw [norm_sq3, k2, hB]
    linarith
  · rw [norm_sq3, k5, hB]
    linarith [sq_nonneg (z₀.1 2)]

/-- With a slow spin, a motion that starts beside the upright position cannot stay near it: the
number `s = 1 - γ_3` does not fall below its start `s₀`, so `s''` has a positive lower bound. -/
theorem TopCurve.false_of_close {I₁ I₃ k p D ε τ : ℝ} (h₁ : 0 < I₁) (hk : 0 < k)
    {x y w a b c : ℝ → ℝ} (h : TopCurve I₁ I₃ k univ x y w a b c) (hD : D = 4 * I₁ * k - p ^ 2)
    (hD0 : 0 < D) (hε1 : ε ≤ 1) (hε2 : 4 * I₁ * k * ε ≤ D / 2) (hτ0 : 0 < τ)
    (hτ : p ^ 2 * τ ^ 2 < D / 4) (w0 : p = I₃ * w 0) (x0 : x 0 = p / I₁ * τ) (y0 : y 0 = 0)
    (a0 : a 0 = 2 * τ / (1 + τ ^ 2)) (b0 : b 0 = 0) (c0 : c 0 = (1 - τ ^ 2) / (1 + τ ^ 2))
    (hin : ∀ t, 0 ≤ t → 1 - c t < ε) : False := by
  have h0 := h₁.ne'
  have hτ' : 1 + τ ^ 2 ≠ 0 := by positivity
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = 2 * τ ^ 2 / (1 + τ ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s₀ := by
    rw [hs₀]
    positivity
  have es : (1 + τ ^ 2) * s₀ = 2 * τ ^ 2 := by
    rw [hs₀]
    field_simp
  have cs : c 0 = 1 - s₀ := by
    rw [c0, hs₀]
    field_simp
    ring
  have int := fun t => h.integrals h₁ isOpen_univ isPreconnected_univ (mem_univ t) (mem_univ 0)
  have ew : ∀ t, I₃ * w t = p := fun t => by rw [(int t).2.1, w0]
  have x0' : I₁ * x 0 = p * τ := by
    rw [x0]
    field_simp
  have e1 : ∀ t, I₁ * (x t * a t + y t * b t) = p * (1 - c t) := fun t => by
    have h1 := (int t).2.2.1
    rw [ew, ew, y0, b0] at h1
    have h2 : I₁ * x 0 * a 0 = p * s₀ := by
      rw [x0', a0, hs₀]
      ring
    linear_combination h1 + h2 + p * cs
  have e2 : ∀ t, I₁ ^ 2 * (x t ^ 2 + y t ^ 2) = p ^ 2 * τ ^ 2 + 2 * I₁ * k * (1 - c t - s₀) :=
    fun t => by
      have h1 := (int t).1
      rw [y0] at h1
      linear_combination 2 * I₁ * h1 + (I₁ * x 0 + p * τ) * x0' + 2 * I₁ * k * cs
  have e3 : ∀ t, a t ^ 2 + b t ^ 2 = (1 - c t) * (1 + c t) := fun t => by
    have h1 := (int t).2.2.2
    have h2 : a 0 ^ 2 + b 0 ^ 2 + c 0 ^ 2 = 1 := by
      rw [a0, b0, c0]
      field_simp
      ring
    linear_combination h1 + h2
  have hs : ∀ t, 0 ≤ 1 - c t := fun t => by
    have h1 := e3 t
    nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  have hQ : ∀ t, 0 ≤ t → 4 * I₁ * k * (1 - c t) ≤ D / 2 := fun t ht =>
    (mul_le_mul_of_nonneg_left (hin t ht).le (by positivity)).trans hε2
  have hP : ∀ t, 0 ≤ (1 - c t) * ((1 - c t - s₀)
      * (D - 2 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2)) := fun t => by
    have h1 : I₁ ^ 2 * (a t * y t - b t * x t) ^ 2 = (1 - c t) * ((1 - c t - s₀)
        * (D - 2 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2)) := by
      rw [hD]
      linear_combination (a t ^ 2 + b t ^ 2) * e2 t
        + (p ^ 2 * τ ^ 2 + 2 * I₁ * k * (1 - c t - s₀)) * e3 t
        - (I₁ * (x t * a t + y t * b t) + p * (1 - c t)) * e1 t
        - p ^ 2 * (1 - c t) * es
    rw [← h1]
    positivity
  have hstep : ∀ t, 0 ≤ t → 0 < 1 - c t → s₀ ≤ 1 - c t := fun t ht h1 => by
    have h2 := hQ t ht
    have h3 : 0 < D - 2 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2 := by linarith
    have h4 := nonneg_of_mul_nonneg_right (hP t) h1
    have h5 := nonneg_of_mul_nonneg_left h4 h3
    linarith
  have hcont : Continuous fun t => 1 - c t := continuous_const.sub
    (continuous_iff_continuousAt.mpr fun t => (h.hc t (mem_univ t)).continuousAt)
  have hge : ∀ t, 0 ≤ t → s₀ ≤ 1 - c t := fun t ht => by
    by_contra hno
    have h1 : 1 - c t ≤ 0 := by
      by_contra h2
      exact hno (hstep t ht (not_le.mp h2))
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' ht hcont.continuousOn
      (show s₀ / 2 ∈ Icc (1 - c t) (1 - c 0) from ⟨by linarith, by rw [cs]; linarith⟩)
    simp only at hr'
    have h3 := hstep r hr.1 (by rw [hr']; linarith)
    rw [hr'] at h3
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = s₀ * D / (4 * I₁ ^ 2) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ → ℝ, N' = fun t => c t * (x t ^ 2 + y t ^ 2)
      - p / I₁ * (x t * a t + y t * b t) + k / I₁ * (a t ^ 2 + b t ^ 2) := ⟨_, rfl⟩
  have d2 : ∀ t, HasDerivAt (fun t => b t * x t - a t * y t) (N' t) t := fun t => by
    refine (((h.hb t (mem_univ t)).mul (h.hx t (mem_univ t))).sub
      ((h.ha t (mem_univ t)).mul (h.hy t (mem_univ t)))).congr_deriv ?_
    rw [hN', ← ew t]
    field_simp
    ring
  have d1 : ∀ t, HasDerivAt (fun t => 1 - c t) (b t * x t - a t * y t) t := fun t =>
    ((h.hc t (mem_univ t)).const_sub 1).congr_deriv (by ring)
  have hN : ∀ t, 0 ≤ t → C ≤ N' t := fun t ht => by
    have h1 : I₁ ^ 2 * N' t = 1 / 2 * ((1 - c t) * (D - 2 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2)
        + (1 - c t - s₀) * (D - 4 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2)) := by
      have h2 : I₁ ^ 2 * N' t = c t * (I₁ ^ 2 * (x t ^ 2 + y t ^ 2))
          - p * (I₁ * (x t * a t + y t * b t)) + k * I₁ * (a t ^ 2 + b t ^ 2) := by
        rw [hN']
        field_simp
      rw [h2, e1, e2, e3, hD]
      linear_combination -(p ^ 2 / 2) * es
    have h2 := hQ t ht
    have h3 := hge t ht
    have h4 : s₀ * (D / 2) ≤ (1 - c t) * (D - 2 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2) :=
      mul_le_mul h3 (by linarith) (by linarith) (hs t)
    have h5 : 0 ≤ (1 - c t - s₀) * (D - 4 * I₁ * k * (1 - c t) - p ^ 2 * τ ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hC, div_le_iff₀ (by positivity)]
    linarith
  have n1 : ∀ t, 0 ≤ t → C * t ≤ b t * x t - a t * y t := fun t ht => by
    have h1 := le_of_deriv_ge ht (fun s _ => d2 s) fun s hs => hN s hs.1
    rw [b0, y0] at h1
    linarith
  have h2 : (1 : ℝ) ≤ 1 + 2 / C := by
    have : 0 < 2 / C := by positivity
    linarith
  have h1 := le_of_deriv_ge h2 (fun s _ => d1 s) fun s hs => by
    have h3 := n1 s (zero_le_one.trans hs.1)
    have h4 : C * 1 ≤ C * s := mul_le_mul_of_nonneg_left hs.1 hC0.le
    rw [mul_one] at h4
    exact h4.trans h3
  have h3 : C * (1 + 2 / C - 1) = 2 := by
    field_simp
    ring
  rw [h3] at h1
  linarith [hin (1 + 2 / C) (zero_le_one.trans h2), hs 1]

theorem sleeping_unstable {I₁ I₃ k ω₀ : ℝ} (h₁ : 0 < I₁) (hk : 0 < k)
    (h : (I₃ * ω₀) ^ 2 < 4 * I₁ * k) :
    ∃ ε > 0, ∀ δ > 0, ∃ z : ℝ → E3 × E3, (∀ t, HasDerivAt z (topField I₁ I₃ k (z t)) t) ∧
      ‖(z 0).2‖ = 1 ∧ ‖z 0 - (ω₀ • ax3, ax3)‖ < δ ∧
      ∃ t, 0 ≤ t ∧ ε ≤ ‖z t - (ω₀ • ax3, ax3)‖ := by
  have h0 := h₁.ne'
  obtain ⟨p, hp⟩ : ∃ p, p = I₃ * ω₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * I₁ * k - p ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD, hp]
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (D / (8 * I₁ * k)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact min_le_left _ _
  have hε2 : 4 * I₁ * k * ε ≤ D / 2 := by
    have h2 : ε ≤ D / (8 * I₁ * k) := by
      rw [hε]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨ε, hε0, fun δ hδ => ?_⟩
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ0⟩ : ∃ τ : ℝ, (‖topStart (p / I₁) ω₀ τ - (ω₀ • ax3, ax3)‖ < δ ∧
      p ^ 2 * τ ^ 2 < D / 4) ∧ 0 < τ := by
    have c1 : Continuous fun τ : ℝ => ‖topStart (p / I₁) ω₀ τ - (ω₀ • ax3, ax3)‖ :=
      ((continuous_topStart (p / I₁) ω₀).sub continuous_const).norm
    have c2 : Continuous fun τ : ℝ => p ^ 2 * τ ^ 2 := by fun_prop
    have s0 : topStart (p / I₁) ω₀ 0 = (ω₀ • ax3, ax3) := by
      refine Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)
      · change p / I₁ * 0 = ω₀ * 0
        ring
      · change (0 : ℝ) = ω₀ * 0
        ring
      · change ω₀ = ω₀ * 1
        ring
      · change 2 * (0 : ℝ) / (1 + 0 ^ 2) = 0
        ring
      · rfl
      · change (1 - (0 : ℝ) ^ 2) / (1 + 0 ^ 2) = 1
        norm_num
    have e1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖topStart (p / I₁) ω₀ τ - (ω₀ • ax3, ax3)‖ < δ :=
      c1.continuousAt.eventually (gt_mem_nhds (by
        change ‖topStart (p / I₁) ω₀ 0 - (ω₀ • ax3, ax3)‖ < δ
        rw [s0, sub_self, norm_zero]
        exact hδ))
    have e2 : ∀ᶠ τ in 𝓝 (0 : ℝ), p ^ 2 * τ ^ 2 < D / 4 :=
      c2.continuousAt.eventually (gt_mem_nhds (by
        have : p ^ 2 * (0 : ℝ) ^ 2 = 0 := by ring
        change p ^ 2 * (0 : ℝ) ^ 2 < D / 4
        rw [this]
        positivity))
    obtain ⟨τ, h1, h2⟩ := (((e1.and e2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    exact ⟨τ, h1, h2⟩
  have hτ : 1 + τ ^ 2 ≠ 0 := by positivity
  have hup : sqUp (topStart (p / I₁) ω₀ τ) = 1 := by
    change (2 * τ / (1 + τ ^ 2)) ^ 2 + 0 ^ 2 + ((1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 = 1
    field_simp
    ring
  obtain ⟨z, hz0, hz⟩ := exists_top_solution (I₃ := I₃) h₁ hk hup
  refine ⟨z, hz, ?_, by rw [hz0]; exact hτ1, ?_⟩
  · have h2 : ‖(z 0).2‖ ^ 2 = 1 := by
      rw [norm_sq3, hz0]
      exact hup
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  by_contra hno
  push Not at hno
  have hcv := TopCurve.of_solution (I := univ) fun t _ => hz t
  obtain ⟨x, hx⟩ : ∃ x, x = fun s => (z s).1 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = fun s => (z s).1 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = fun s => (z s).1 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = fun s => (z s).2 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = fun s => (z s).2 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = fun s => (z s).2 2 := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hw, ← ha, ← hb, ← hc] at hcv
  have x0 : x 0 = p / I₁ * τ := by
    rw [hx]
    simp only [hz0]
    rfl
  have y0 : y 0 = 0 := by
    rw [hy]
    simp only [hz0]
    rfl
  have w0 : w 0 = ω₀ := by
    rw [hw]
    simp only [hz0]
    rfl
  have a0 : a 0 = 2 * τ / (1 + τ ^ 2) := by
    rw [ha]
    simp only [hz0]
    rfl
  have b0 : b 0 = 0 := by
    rw [hb]
    simp only [hz0]
    rfl
  have c0 : c 0 = (1 - τ ^ 2) / (1 + τ ^ 2) := by
    rw [hc]
    simp only [hz0]
    rfl
  have hin : ∀ t, 0 ≤ t → 1 - c t < ε := fun t ht => by
    have h2 := hno t ht
    have h3 : ‖(z t).2 - ax3‖ < ε := (norm_snd_le (z t - (ω₀ • ax3, ax3))).trans_lt h2
    have h4 : |((z t).2 - ax3) 2| ≤ ‖(z t).2 - ax3‖ := PiLp.norm_apply_le _ 2
    have h5 : ((z t).2 - ax3) 2 = c t - 1 := by
      rw [hc]
      rfl
    rw [h5] at h4
    linarith [neg_abs_le (c t - 1)]
  exact hcv.false_of_close h₁ hk hD hD0 hε1 hε2 hτ0 hτ2 (by rw [w0, hp]) x0 y0 a0 b0 c0 hin

end Sleeping

section SleepingTop

variable {ι : Type*} [Fintype ι]

/-- **Proposition (when a top can sleep).** The upright rotation of a Lagrange top with the rate
`Ω_3 = ω₀` is stable if `I_3² Ω_3² ≥ 4 I_1 mgl`, and it is unstable if `I_3² Ω_3² < 4 I_1 mgl`. In
Lean the state is the pair `(Ω, γ)` with `γ = Rᵀ e_3`, which solves the equations of the top in the
body (`HeavyTop.IsLagrange.solves`). The upright rotation is the equilibrium `(ω₀ e_3, e_3)`. The
stability holds for all solutions near it, and the instability is seen on solutions with
`|γ| = 1`. -/
@[book "prop:rigb-sleeping-top"]
theorem sleeping_top {T : HeavyTop ι} {I₁ I₃ l : ℝ} (h : T.IsLagrange I₁ I₃ l) (ω₀ : ℝ) :
    (4 * I₁ * (T.g * (∑ i, T.mass i) * l) ≤ I₃ ^ 2 * ω₀ ^ 2 →
      IsStable (topField I₁ I₃ (T.load l)) (ω₀ • ax3, ax3)) ∧
    (I₃ ^ 2 * ω₀ ^ 2 < 4 * I₁ * (T.g * (∑ i, T.mass i) * l) →
      ¬IsStable (topField I₁ I₃ (T.load l)) (ω₀ • ax3, ax3) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ z : ℝ → E3 × E3,
        (∀ t, HasDerivAt z (topField I₁ I₃ (T.load l) (z t)) t) ∧ ‖(z 0).2‖ = 1 ∧
        ‖z 0 - (ω₀ • ax3, ax3)‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖z t - (ω₀ • ax3, ax3)‖) := by
  obtain ⟨p1, p3⟩ := h.moments_pos
  rw [← mul_pow]
  refine ⟨fun hs => sleeping_stable p1 p3 h.load_pos hs, fun hs => ?_⟩
  have hu := sleeping_unstable p1 h.load_pos hs
  refine ⟨fun hst => ?_, hu⟩
  obtain ⟨ε, hε, h1⟩ := hu
  obtain ⟨δ, hδ, h2⟩ := hst.2 ε hε
  obtain ⟨z, hz, -, h3, t, ht, h4⟩ := h1 δ hδ
  exact absurd (h2 t z (fun s _ => hz s) h3 t ⟨ht, le_rfl⟩) (not_lt.mpr h4)

end SleepingTop

end Math3.C8
