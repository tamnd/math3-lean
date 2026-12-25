/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Math3.Core

/-!
# G3 Chapter 1: space curves

This module states and proves the results of Chapter 1 of the volume G3.

* The Frenet frame `scvTangent`, `scvNormal`, `scvBinormal`, the curvature `scvCurvature` and the
  torsion `scvTorsion` of a curve in any parameter, and the algorithm `scvFrameAlg`.
* The osculating plane, rigid motions and their form `x ↦ Q x + b`, proper rigid motions, the
  cross product under an orthogonal matrix, and the invariance of the curvature and the torsion.
* The theorem of Picard and Lindelöf, without the smooth dependence on the initial values.
* Spherical curves, generalized helices, Bertrand curves, involutes and evolutes, with the
  derivative `e' = ρ' N` of the evolute.

The space `ℝ^3` is `Fin 3 → ℝ` with the cross product `u ⨯₃ v` and the dot product `u ⬝ᵥ v` of
Mathlib. Its norm in Mathlib is the max norm, so the length of a vector is
`scvLen x = √(x ⬝ᵥ x)`. A curve is a map `ℝ → Fin 3 → ℝ`, and its derivatives are `deriv γ`,
`deriv (deriv γ)` and `deriv (deriv (deriv γ))`.

Not stated here: the agreement of the formulas for the frame, the curvature and the torsion with
those of the arc length parameter (`thm:scv-any-parameter`), the local canonical form
(`prop:scv-canonical-form`), the contact of the osculating plane (`prop:scv-osculating-contact`),
linear systems (`thm:scv-linear-ode`), the smooth dependence in `thm:scv-picard-lindelof`,
skew-symmetric systems (`lem:scv-skew-orthonormal`), the fundamental theorem (`thm:scv-fundamental`)
with its corollaries `cor:scv-helix-unique` and `cor:scv-periodic`, curves on a sphere
(`thm:scv-spherical`), the theorem of Lancret (`thm:scv-lancret`), the length of the evolute in
`prop:scv-evolute-centres`, and the algorithm `alg:scv-rebuild`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Matrix Metric
open scoped NNReal

/-! ### Lengths in `ℝ^3` -/

/-- The length `‖x‖ = √(x · x)` of a vector of `ℝ^3`. -/
noncomputable def scvLen (x : Fin 3 → ℝ) : ℝ := √(x ⬝ᵥ x)

theorem scv_dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem scvLen_nonneg (x : Fin 3 → ℝ) : 0 ≤ scvLen x := Real.sqrt_nonneg _

theorem scvLen_sq (x : Fin 3 → ℝ) : scvLen x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (scv_dot_self_nonneg x)

theorem scvLen_pos_iff (x : Fin 3 → ℝ) : 0 < scvLen x ↔ x ≠ 0 := by
  rw [scvLen, Real.sqrt_pos, (scv_dot_self_nonneg x).lt_iff_ne', Ne, dotProduct_self_eq_zero]

theorem scvLen_smul (a : ℝ) (x : Fin 3 → ℝ) : scvLen (a • x) = |a| * scvLen x := by
  rw [scvLen, scvLen, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]

/-- A unit vector times the inverse of a length. -/
theorem scv_unit_dot (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    ((scvLen x)⁻¹ • x) ⬝ᵥ ((scvLen x)⁻¹ • x) = 1 := by
  have h := (scvLen_pos_iff x).2 hx
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← scvLen_sq]
  field_simp

/-! ### Orthonormal frames -/

/-- If `T` and `B` are orthonormal, then `N = B × T` completes them to an orthonormal frame with
`B = T × N`. -/
theorem scv_frame_of_orthonormal {T B : Fin 3 → ℝ} (hT : T ⬝ᵥ T = 1) (hB : B ⬝ᵥ B = 1)
    (hTB : T ⬝ᵥ B = 0) :
    (B ⨯₃ T) ⬝ᵥ (B ⨯₃ T) = 1 ∧ T ⬝ᵥ (B ⨯₃ T) = 0 ∧ (B ⨯₃ T) ⬝ᵥ B = 0 ∧
      B = T ⨯₃ (B ⨯₃ T) := by
  refine ⟨?_, dot_cross_self B T, ?_, ?_⟩
  · rw [cross_dot_cross, hB, hT, dotProduct_comm B T, hTB]
    ring
  · rw [dotProduct_comm]
    exact dot_self_cross B T
  · rw [cross_cross_eq_smul_sub_smul', hT, dotProduct_comm B T, hTB, one_smul, zero_smul, sub_zero]

/-! ### The frame, the curvature and the torsion in any parameter -/

/-- The speed `v = ‖γ'‖` of a curve. -/
noncomputable def scvSpeed (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ := scvLen (deriv γ t)

/-- The unit tangent `T = γ'/v` of a curve. -/
noncomputable def scvTangent (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (scvLen (deriv γ t))⁻¹ • deriv γ t

/-- The binormal `B = (γ' × γ'')/‖γ' × γ''‖` of a curve. -/
noncomputable def scvBinormal (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (scvLen (deriv γ t ⨯₃ deriv (deriv γ) t))⁻¹ • (deriv γ t ⨯₃ deriv (deriv γ) t)

/-- The principal normal `N = B × T` of a curve. -/
noncomputable def scvNormal (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  scvBinormal γ t ⨯₃ scvTangent γ t

/-- The curvature `κ = ‖γ' × γ''‖/v^3` of a curve. -/
noncomputable def scvCurvature (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  scvLen (deriv γ t ⨯₃ deriv (deriv γ) t) / scvLen (deriv γ t) ^ 3

/-- The torsion `τ = det(γ', γ'', γ''')/‖γ' × γ''‖^2` of a curve. -/
noncomputable def scvTorsion (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  Matrix.det ![deriv γ t, deriv (deriv γ) t, deriv (deriv (deriv γ)) t] /
    scvLen (deriv γ t ⨯₃ deriv (deriv γ) t) ^ 2

/-- The frame of a regular curve in any parameter, with the frame, the curvature and the torsion
defined by the formulas `T = γ'/v`, `B = (γ' × γ'')/‖γ' × γ''‖`, `N = B × T`,
`κ = ‖γ' × γ''‖/v^3` and `τ = det(γ', γ'', γ''')/‖γ' × γ''‖^2` in `scvTangent`, `scvBinormal`,
`scvNormal`, `scvCurvature` and `scvTorsion`: `κ > 0` exactly when `γ' × γ'' ≠ 0`, and `T, N, B`
is then an orthonormal frame with `B = T × N`.

This is not the statement of `thm:scv-any-parameter`: Lean defines the frame, the curvature and
the torsion by these formulas, so it does not prove that they agree with the frame, the
curvature and the torsion of the arc length parameter. -/
theorem scv_any_parameter (γ : ℝ → Fin 3 → ℝ) (t : ℝ) (hreg : deriv γ t ≠ 0) :
    (0 < scvCurvature γ t ↔ deriv γ t ⨯₃ deriv (deriv γ) t ≠ 0) ∧
    (deriv γ t ⨯₃ deriv (deriv γ) t ≠ 0 →
      scvTangent γ t ⬝ᵥ scvTangent γ t = 1 ∧ scvNormal γ t ⬝ᵥ scvNormal γ t = 1 ∧
      scvBinormal γ t ⬝ᵥ scvBinormal γ t = 1 ∧ scvTangent γ t ⬝ᵥ scvNormal γ t = 0 ∧
      scvTangent γ t ⬝ᵥ scvBinormal γ t = 0 ∧ scvNormal γ t ⬝ᵥ scvBinormal γ t = 0 ∧
      scvBinormal γ t = scvTangent γ t ⨯₃ scvNormal γ t) := by
  have hv := (scvLen_pos_iff _).2 hreg
  refine ⟨?_, fun hc => ?_⟩
  · rw [scvCurvature, div_pos_iff_of_pos_right (pow_pos hv 3), scvLen_pos_iff]
  · have hT : scvTangent γ t ⬝ᵥ scvTangent γ t = 1 := scv_unit_dot _ hreg
    have hB : scvBinormal γ t ⬝ᵥ scvBinormal γ t = 1 := scv_unit_dot _ hc
    have hTB : scvTangent γ t ⬝ᵥ scvBinormal γ t = 0 := by
      rw [scvTangent, scvBinormal, smul_dotProduct, dotProduct_smul, dot_self_cross, smul_zero,
        smul_zero]
    obtain ⟨h1, h2, h3, h4⟩ := scv_frame_of_orthonormal hT hB hTB
    exact ⟨hT, h1, hB, h2, hTB, h3, h4⟩

/-- The Frenet frame from three derivatives: the input is `d₁ = γ'(t)`, `d₂ = γ''(t)`,
`d₃ = γ'''(t)` and a tolerance `ε > 0`. Set `v = ‖d₁‖` and `c = d₁ × d₂`. If `v ≤ ε` or
`‖c‖ ≤ ε v^2`, stop: the frame is not defined at `t`. Otherwise return `T = d₁/v`, `N = B × T`,
`B = c/‖c‖`, `κ = ‖c‖/v^3` and `τ = (c · d₃)/‖c‖^2`.

In Lean: the result `none` means that the algorithm stops. -/
@[book "alg:scv-frame"]
noncomputable def scvFrameAlg (d₁ d₂ d₃ : Fin 3 → ℝ) (ε : ℝ) :
    Option ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ) :=
  if scvLen d₁ ≤ ε ∨ scvLen (d₁ ⨯₃ d₂) ≤ ε * scvLen d₁ ^ 2 then none
  else
    some ((scvLen d₁)⁻¹ • d₁,
      ((scvLen (d₁ ⨯₃ d₂))⁻¹ • (d₁ ⨯₃ d₂)) ⨯₃ ((scvLen d₁)⁻¹ • d₁),
      (scvLen (d₁ ⨯₃ d₂))⁻¹ • (d₁ ⨯₃ d₂),
      scvLen (d₁ ⨯₃ d₂) / scvLen d₁ ^ 3,
      ((d₁ ⨯₃ d₂) ⬝ᵥ d₃) / scvLen (d₁ ⨯₃ d₂) ^ 2)

/-! ### The planes of the frame -/

/-- The plane through `p` spanned by `u` and `v`. -/
def scvPlane (p u v : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {x | ∃ a b : ℝ, x = p + a • u + b • v}

/-- The planes of the frame: let `β` be a unit speed curve with `κ(s) > 0`, and let `T, N, B` be
its frame at `s`. The plane through `β(s)` spanned by `T` and `N` is the osculating plane of the
curve at `s`. The plane through `β(s)` spanned by `N` and `B` is its normal plane, and the plane
through `β(s)` spanned by `T` and `B` is its rectifying plane.

In Lean: the normal plane is `scvNormalPlane` and the rectifying plane is `scvRectifyingPlane`. -/
@[book "def:scv-osculating-plane"]
noncomputable def scvOsculatingPlane (β : ℝ → Fin 3 → ℝ) (s : ℝ) : Set (Fin 3 → ℝ) :=
  scvPlane (β s) (scvTangent β s) (scvNormal β s)

/-- The normal plane of a curve. -/
noncomputable def scvNormalPlane (β : ℝ → Fin 3 → ℝ) (s : ℝ) : Set (Fin 3 → ℝ) :=
  scvPlane (β s) (scvNormal β s) (scvBinormal β s)

/-- The rectifying plane of a curve. -/
noncomputable def scvRectifyingPlane (β : ℝ → Fin 3 → ℝ) (s : ℝ) : Set (Fin 3 → ℝ) :=
  scvPlane (β s) (scvTangent β s) (scvBinormal β s)

/-! ### Rigid motions -/

/-- A rigid motion of `ℝ^3`: a map that keeps the distance between every two points. -/
def ScvRigidMotion (M : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ x y, scvLen (M x - M y) = scvLen (x - y)

/-- An orthogonal matrix keeps dot products. -/
theorem scv_dot_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, (mem_orthogonalGroup_iff' _ _).1 hQ,
    vecMul_one]

/-- An orthogonal matrix keeps lengths. -/
theorem scvLen_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (u : Fin 3 → ℝ) : scvLen (Q *ᵥ u) = scvLen u := by
  rw [scvLen, scvLen, scv_dot_orth hQ]

/-- A matrix that keeps dot products is orthogonal. -/
theorem scv_orth_of_dot {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ u v, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v) : Q ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have hv : ∀ v, (Qᵀ * Q) *ᵥ v = v := by
    intro v
    have hx : ∀ u, u ⬝ᵥ ((Qᵀ * Q) *ᵥ v - v) = 0 := by
      intro u
      rw [dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h, sub_self]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hx _))
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simp [hv])

/-- The form of a rigid motion: a map `M : ℝ^3 → ℝ^3` is a rigid motion if and only if
`M(x) = Q x + b` for an orthogonal matrix `Q` and a vector `b`. The matrix `Q` and the vector `b`
are unique. -/
@[book "prop:scv-rigid-form"]
theorem scv_rigid_form (M : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    (ScvRigidMotion M ↔
      ∃ Q ∈ orthogonalGroup (Fin 3) ℝ, ∃ b : Fin 3 → ℝ, ∀ x, M x = Q *ᵥ x + b) ∧
    ∀ Q Q' : Matrix (Fin 3) (Fin 3) ℝ, ∀ b b' : Fin 3 → ℝ,
      (∀ x, Q *ᵥ x + b = Q' *ᵥ x + b') → Q = Q' ∧ b = b' := by
  refine ⟨⟨fun hM => ?_, ?_⟩, fun Q Q' b b' h => ?_⟩
  · set N : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => M x - M 0 with hNdef
    have hNsub : ∀ x y, (N x - N y) ⬝ᵥ (N x - N y) = (x - y) ⬝ᵥ (x - y) := by
      intro x y
      rw [← scvLen_sq, ← scvLen_sq, hNdef, sub_sub_sub_cancel_right, hM]
    have hN0 : N 0 = 0 := sub_self _
    have hNn : ∀ x, N x ⬝ᵥ N x = x ⬝ᵥ x := by
      intro x
      simpa [hN0] using hNsub x 0
    have hd : ∀ x y, N x ⬝ᵥ N y = x ⬝ᵥ y := by
      intro x y
      have h := hNsub x y
      simp only [sub_dotProduct, dotProduct_sub, hNn, dotProduct_comm (N y) (N x),
        dotProduct_comm y x] at h
      linarith
    have hadd : ∀ x y, N (x + y) = N x + N y := by
      intro x y
      have hz : (N (x + y) - N x - N y) ⬝ᵥ (N (x + y) - N x - N y) = 0 := by
        simp only [sub_dotProduct, dotProduct_sub, hd, add_dotProduct, dotProduct_add,
          dotProduct_comm y x]
        ring
      rw [dotProduct_self_eq_zero, sub_sub] at hz
      exact sub_eq_zero.1 hz
    have hsmul : ∀ (a : ℝ) x, N (a • x) = a • N x := by
      intro a x
      have hz : (N (a • x) - a • N x) ⬝ᵥ (N (a • x) - a • N x) = 0 := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hd,
          smul_eq_mul]
        ring
      rw [dotProduct_self_eq_zero] at hz
      exact sub_eq_zero.1 hz
    let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
      { toFun := N
        map_add' := hadd
        map_smul' := hsmul }
    have hQ : ∀ x, LinearMap.toMatrix' L *ᵥ x = N x := fun x => LinearMap.toMatrix'_mulVec L x
    refine ⟨LinearMap.toMatrix' L, scv_orth_of_dot fun u v => by rw [hQ, hQ, hd], M 0,
      fun x => ?_⟩
    rw [hQ, hNdef, sub_add_cancel]
  · rintro ⟨Q, hQ, b, hb⟩ x y
    rw [hb, hb, add_sub_add_right_eq_sub, ← mulVec_sub, scvLen_orth hQ]
  · have hb : b = b' := by simpa using h 0
    refine ⟨Matrix.toLin'.injective (LinearMap.ext fun v => ?_), hb⟩
    simpa [hb] using h v

/-- Proper and improper rigid motions: a rigid motion `M(x) = Q x + b` of `ℝ^3` is a proper rigid
motion if `det Q = 1` and an improper rigid motion if `det Q = -1`.

In Lean: the improper rigid motions are `ScvImproperRigidMotion`. -/
@[book "def:scv-rigid-motion"]
def ScvProperRigidMotion (M : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∃ Q ∈ orthogonalGroup (Fin 3) ℝ, Q.det = 1 ∧ ∃ b : Fin 3 → ℝ, ∀ x, M x = Q *ᵥ x + b

/-- An improper rigid motion `x ↦ Q x + b` of `ℝ^3`: the matrix `Q` is orthogonal with
`det Q = -1`. -/
def ScvImproperRigidMotion (M : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∃ Q ∈ orthogonalGroup (Fin 3) ℝ, Q.det = -1 ∧ ∃ b : Fin 3 → ℝ, ∀ x, M x = Q *ᵥ x + b

/-- An orthogonal matrix has the determinant `1` or `-1`. -/
theorem scv_det_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) :
    Q.det = 1 ∨ Q.det = -1 := by
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).1 hQ)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The cross product of two images under any matrix. -/
theorem scv_mulVec_cross (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = (adjugate M)ᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Cross products and orthogonal matrices: for an orthogonal `3 × 3` matrix `Q` and vectors
`u, v`, `Q u × Q v = (det Q) Q(u × v)`. -/
@[book "lem:scv-cross-orthogonal"]
theorem scv_cross_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : (Q *ᵥ u) ⨯₃ (Q *ᵥ v) = Q.det • (Q *ᵥ (u ⨯₃ v)) := by
  have hadj : adjugate Q = Q.det • Qᵀ :=
    calc adjugate Q = (Qᵀ * Q) * adjugate Q := by rw [(mem_orthogonalGroup_iff' _ _).1 hQ, one_mul]
      _ = Qᵀ * (Q * adjugate Q) := Matrix.mul_assoc _ _ _
      _ = Q.det • Qᵀ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [scv_mulVec_cross, hadj, transpose_smul, transpose_transpose, smul_mulVec]

/-! ### Curvature and torsion under rigid motions -/

theorem scv_hasDerivAt_mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) {f : ℝ → Fin 3 → ℝ}
    {f' : Fin 3 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => Q *ᵥ f s) (Q *ᵥ f') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hf j).const_mul (Q i j)

theorem scv_deriv_mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) {f : ℝ → Fin 3 → ℝ}
    (hf : Differentiable ℝ f) : deriv (fun s => Q *ᵥ f s) = fun s => Q *ᵥ deriv f s :=
  funext fun s => (scv_hasDerivAt_mulVec Q (hf s).hasDerivAt).deriv

theorem scv_deriv_motion (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) {f : ℝ → Fin 3 → ℝ}
    (hf : Differentiable ℝ f) : deriv (fun s => Q *ᵥ f s + b) = fun s => Q *ᵥ deriv f s :=
  funext fun s => ((scv_hasDerivAt_mulVec Q (hf s).hasDerivAt).add_const b).deriv

theorem scv_differentiable_three {γ : ℝ → Fin 3 → ℝ} (hγ : ContDiff ℝ 3 γ) :
    Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧ Differentiable ℝ (deriv (deriv γ)) := by
  have h1 := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) γ from hγ)
  have h2 := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) (deriv γ) from h1.2.2)
  exact ⟨h1.1, h2.1, h2.2.2.differentiable (by norm_num)⟩

/-- Curvature and torsion under rigid motions: let `γ` be a regular curve of class `C^3` with
`κ > 0`, let `M(x) = Q x + b` be a rigid motion and `γ̃ = M ∘ γ`. Then `γ̃` has the same speed
and the same curvature as `γ`, its torsion is `τ̃ = (det Q) τ`, and its frame is `T̃ = Q T`,
`Ñ = Q N`, `B̃ = (det Q) Q B`.

In Lean: the curve need not be regular and `κ > 0` is not needed, since the frame and the
curvature are given by the formulas of `thm:scv-any-parameter`. -/
@[book "prop:scv-invariance"]
theorem scv_invariance {γ : ℝ → Fin 3 → ℝ} (hγ : ContDiff ℝ 3 γ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (t : ℝ) :
    scvSpeed (fun s => Q *ᵥ γ s + b) t = scvSpeed γ t ∧
    scvCurvature (fun s => Q *ᵥ γ s + b) t = scvCurvature γ t ∧
    scvTorsion (fun s => Q *ᵥ γ s + b) t = Q.det * scvTorsion γ t ∧
    scvTangent (fun s => Q *ᵥ γ s + b) t = Q *ᵥ scvTangent γ t ∧
    scvNormal (fun s => Q *ᵥ γ s + b) t = Q *ᵥ scvNormal γ t ∧
    scvBinormal (fun s => Q *ᵥ γ s + b) t = Q.det • (Q *ᵥ scvBinormal γ t) := by
  obtain ⟨h1, h2, h3⟩ := scv_differentiable_three hγ
  have e1 := scv_deriv_motion Q b h1
  have e2 : deriv (deriv (fun s => Q *ᵥ γ s + b)) = fun s => Q *ᵥ deriv (deriv γ) s := by
    rw [e1, scv_deriv_mulVec Q h2]
  have e3 : deriv (deriv (deriv (fun s => Q *ᵥ γ s + b))) =
      fun s => Q *ᵥ deriv (deriv (deriv γ)) s := by
    rw [e2, scv_deriv_mulVec Q h3]
  have hdet : |Q.det| = 1 := by
    rcases scv_det_orth hQ with h | h <;> simp [h]
  have hdet2 : Q.det * Q.det = 1 := by
    rcases scv_det_orth hQ with h | h <;> simp [h]
  have hc : deriv (fun s => Q *ᵥ γ s + b) t ⨯₃ deriv (deriv (fun s => Q *ᵥ γ s + b)) t =
      Q.det • (Q *ᵥ (deriv γ t ⨯₃ deriv (deriv γ) t)) := by
    rw [e2, e1, scv_cross_orthogonal hQ]
  have hlc : scvLen (deriv (fun s => Q *ᵥ γ s + b) t ⨯₃
      deriv (deriv (fun s => Q *ᵥ γ s + b)) t) = scvLen (deriv γ t ⨯₃ deriv (deriv γ) t) := by
    rw [hc, scvLen_smul, hdet, one_mul, scvLen_orth hQ]
  have hT : scvTangent (fun s => Q *ᵥ γ s + b) t = Q *ᵥ scvTangent γ t := by
    rw [scvTangent, scvTangent, e1, scvLen_orth hQ, mulVec_smul]
  have hB : scvBinormal (fun s => Q *ᵥ γ s + b) t = Q.det • (Q *ᵥ scvBinormal γ t) := by
    rw [scvBinormal, scvBinormal, hlc, hc, mulVec_smul, smul_comm]
  refine ⟨?_, ?_, ?_, hT, ?_, hB⟩
  · rw [scvSpeed, scvSpeed, e1, scvLen_orth hQ]
  · rw [scvCurvature, scvCurvature, hlc, e1, scvLen_orth hQ]
  · rw [scvTorsion, scvTorsion, hlc, e3, e2, e1, ← triple_product_eq_det,
      ← triple_product_eq_det, scv_cross_orthogonal hQ, dotProduct_smul, scv_dot_orth hQ,
      smul_eq_mul, mul_div_assoc]
  · rw [scvNormal, scvNormal, hT, hB, LinearMap.map_smul₂, scv_cross_orthogonal hQ, smul_smul,
      hdet2, one_smul]

/-! ### The theorem of Picard and Lindelöf -/

/-- Two solutions of `x' = f(t, x)` on `[t₀ - h, t₀ + h]` with values in a set `S` on which `f` is
Lipschitz in `x`, and with the same value at `t₀`, are equal on this interval. -/
private theorem scv_ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ h : ℝ} {S : Set E} {L : ℝ≥0} (h0 : 0 ≤ h)
    (hL : ∀ t ∈ Icc (t₀ - h) (t₀ + h), LipschitzOnWith L (f t) S) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt α (f t (α t)) (Icc (t₀ - h) (t₀ + h)) t ∧ α t ∈ S)
    (hβ : ∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt β (f t (β t)) (Icc (t₀ - h) (t₀ + h)) t ∧ β t ∈ S)
    (h₀ : β t₀ = α t₀) : EqOn β α (Icc (t₀ - h) (t₀ + h)) := by
  rcases h0.eq_or_lt with rfl | hpos
  · intro t ht
    have : t = t₀ := by linarith [ht.1, ht.2]
    rw [this, h₀]
  have hd : ∀ {γ : ℝ → E}, (∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt γ (f t (γ t)) (Icc (t₀ - h) (t₀ + h)) t ∧ γ t ∈ S) →
      ∀ t ∈ Ioo (t₀ - h) (t₀ + h), HasDerivAt γ (f t (γ t)) t := fun hγ t ht =>
    (hγ t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ODE_solution_unique_of_mem_Icc (s := fun _ => S)
    (fun t ht => hL t (Ioo_subset_Icc_self ht)) ⟨by linarith, by linarith⟩
    (fun t ht => (hβ t ht).1.continuousWithinAt) (hd hβ)
    (fun t ht => (hβ t (Ioo_subset_Icc_self ht)).2)
    (fun t ht => (hα t ht).1.continuousWithinAt) (hd hα)
    (fun t ht => (hα t (Ioo_subset_Icc_self ht)).2) h₀

/-- Under the hypotheses of Picard and Lindelöf in Mathlib, there is a solution with values in the
ball `B̄(x₀, r)`. -/
private theorem scv_exists_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ}
    {t₀ : Icc tmin tmax} {x₀ : E} {r M L : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ r 0 M L) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧ α t ∈ closedBall x₀ r := by
  obtain ⟨α, hα₀, hα⟩ := hf.exists_eq_forall_mem_Icc_eq_picard (mem_closedBall_self le_rfl)
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf (mem_closedBall_self le_rfl)
  refine ⟨β.compProj, by rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀],
    fun t ht => ⟨?_, β.compProj_mem_closedBall hf.mul_max_le⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    β.continuous_compProj.continuousOn (fun _ ht' ↦ β.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hβ]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Picard and Lindelöf for systems: let `U ⊆ ℝ^n` be open, `J` an open interval and
`f : J × U → ℝ^n` continuous, with `‖f(s, x) - f(s, y)‖ ≤ L ‖x - y‖` for all `s ∈ J` and
`x, y ∈ U`. For each `s₀ ∈ J` and `X₀ ∈ U` there is an interval `[s₀ - h, s₀ + h]` with `h > 0` on
which `X' = f(s, X)`, `X(s₀) = X₀` has exactly one solution. If `f` is of class `C^k` with `k ≥ 1`,
the solution is a `C^k` function of `s`, `s₀` and `X₀` together.

In Lean: the solution has its values in `U`, and it is the only one with this property. The set `J`
is any open set, and the norm of `Fin n → ℝ` is the max norm of Mathlib; a Lipschitz condition for
one norm gives one for the other with another constant.

Partial: The last statement, that the solution is a `C^k` function of `s`, `s₀` and `X₀` together,
is left out. -/
@[book "thm:scv-picard-lindelof"]
theorem scv_picard_lindelof {n : ℕ} {U : Set (Fin n → ℝ)} {J : Set ℝ}
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {L : ℝ≥0} (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (J ×ˢ U))
    (hL : ∀ s ∈ J, LipschitzOnWith L (f s) U) {s₀ : ℝ} {X₀ : Fin n → ℝ} (hs₀ : s₀ ∈ J)
    (hX₀ : X₀ ∈ U) :
    ∃ h > 0, ∃ X : ℝ → Fin n → ℝ, X s₀ = X₀ ∧ (∀ s ∈ Icc (s₀ - h) (s₀ + h),
        HasDerivWithinAt X (f s (X s)) (Icc (s₀ - h) (s₀ + h)) s ∧ X s ∈ U) ∧
      ∀ Y : ℝ → Fin n → ℝ, Y s₀ = X₀ → (∀ s ∈ Icc (s₀ - h) (s₀ + h),
        HasDerivWithinAt Y (f s (Y s)) (Icc (s₀ - h) (s₀ + h)) s ∧ Y s ∈ U) →
        EqOn Y X (Icc (s₀ - h) (s₀ + h)) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU X₀ hX₀
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ s₀ hs₀
  set r : ℝ≥0 := ⟨ε / 2, by positivity⟩
  set a : ℝ := δ / 2
  have hrU : closedBall X₀ r ⊆ U :=
    (closedBall_subset_ball (show (r : ℝ) < ε by change ε / 2 < ε; linarith)).trans hεU
  have haJ : Icc (s₀ - a) (s₀ + a) ⊆ J := by
    rw [← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball (show a < δ by change δ / 2 < δ; linarith)).trans hδJ
  have hK : IsCompact (Icc (s₀ - a) (s₀ + a) ×ˢ closedBall X₀ r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.mono (prod_mono haJ hrU))
  set M : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hM : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have ha : 0 < a := by positivity
  have hr : (0 : ℝ) < r := by change 0 < ε / 2; positivity
  set h := min a ((r : ℝ) / M)
  have hh : 0 < h := lt_min ha (div_pos hr hM)
  have hIcc : Icc (s₀ - h) (s₀ + h) ⊆ Icc (s₀ - a) (s₀ + a) :=
    Icc_subset_Icc (by linarith [min_le_left a ((r : ℝ) / M)])
      (by linarith [min_le_left a ((r : ℝ) / M)])
  have hPL : IsPicardLindelof f (tmin := s₀ - h) (tmax := s₀ + h)
      ⟨s₀, by constructor <;> linarith⟩ X₀ r 0 M L :=
    { lipschitzOnWith := fun s hs => (hL s (haJ (hIcc hs))).mono hrU
      continuousOn := fun x hx =>
        hf.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨haJ (hIcc hs), hrU hx⟩
      norm_le := fun s hs x hx => (hC (s, x) ⟨hIcc hs, hx⟩).trans (le_max_left C 1)
      mul_max_le := by
        change (M : ℝ) * max (s₀ + h - s₀) (s₀ - (s₀ - h)) ≤ (r : ℝ) - ((0 : ℝ≥0) : ℝ)
        rw [show s₀ + h - s₀ = h by ring, show s₀ - (s₀ - h) = h by ring, max_self,
          NNReal.coe_zero, sub_zero]
        calc (M : ℝ) * h ≤ M * (r / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
          _ = r := by field_simp }
  obtain ⟨X, hX₀', hX⟩ := scv_exists_sol hPL
  have hX' : ∀ s ∈ Icc (s₀ - h) (s₀ + h),
      HasDerivWithinAt X (f s (X s)) (Icc (s₀ - h) (s₀ + h)) s ∧ X s ∈ U :=
    fun s hs => ⟨(hX s hs).1, hrU (hX s hs).2⟩
  exact ⟨h, hh, X, hX₀', hX', fun Y hY₀ hY =>
    scv_ode_unique hh.le (fun s hs => hL s (haJ (hIcc hs))) hX' hY (hY₀.trans hX₀'.symm)⟩

/-! ### Special curves -/

/-- Spherical curve: a curve is a spherical curve if its trace lies on a sphere `‖x - c‖ = r`
with `r > 0`.

In Lean: the curve is given on a set `I` of parameters. -/
@[book "def:scv-spherical-curve"]
def ScvSpherical (β : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∃ c : Fin 3 → ℝ, ∃ r : ℝ, 0 < r ∧ ∀ s ∈ I, scvLen (β s - c) = r

/-- Generalized helix: a curve is a generalized helix if there are a unit vector `u` and a
constant `c` with `T · u = c` at every point. -/
@[book "def:scv-generalized-helix"]
def ScvGeneralizedHelix (β : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∃ u : Fin 3 → ℝ, ∃ c : ℝ, scvLen u = 1 ∧ ∀ s ∈ I, scvTangent β s ⬝ᵥ u = c

/-- The curve `β + a N` of the points at the signed distance `a` along the principal normal. -/
noncomputable def scvNormalOffset (β : ℝ → Fin 3 → ℝ) (a : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  β s + a s • scvNormal β s

/-- Bertrand curve: a curve `β` with `κ > 0` is a Bertrand curve if there are a function `a ≠ 0`
and a second regular curve `β̄ = β + a N` with `κ̄ > 0`, whose principal normal at `β̄(s)` is
`± N(s)`. The curve `β̄` is a Bertrand mate of `β`. -/
@[book "def:scv-bertrand-curve"]
def ScvBertrand (β : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  (∀ s ∈ I, 0 < scvCurvature β s) ∧ ∃ a : ℝ → ℝ, ∀ s ∈ I, a s ≠ 0 ∧
    deriv (scvNormalOffset β a) s ≠ 0 ∧ 0 < scvCurvature (scvNormalOffset β a) s ∧
    (scvNormal (scvNormalOffset β a) s = scvNormal β s ∨
      scvNormal (scvNormalOffset β a) s = -scvNormal β s)

/-- Involute: let `β` be a unit speed curve and `c` a constant. The curve
`ι(s) = β(s) + (c - s) T(s)` is an involute of `β`. -/
@[book "def:scv-involute"]
noncomputable def scvInvolute (β : ℝ → Fin 3 → ℝ) (c s : ℝ) : Fin 3 → ℝ :=
  β s + (c - s) • scvTangent β s

/-- Evolute: let `β` be a plane unit speed curve with `κ > 0`. The curve `e(s) = β(s) + ρ(s) N(s)`
of its centres of curvature is its evolute.

In Lean: `ρ = 1/κ` is the radius of curvature. -/
@[book "def:scv-evolute"]
noncomputable def scvEvolute (β : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  β s + (scvCurvature β s)⁻¹ • scvNormal β s

/-- The evolute: let `β` be a plane unit speed curve with `κ > 0` and `κ' ≠ 0` on an interval.
Then `e' = ρ' N`. So the evolute is regular, its tangent line at `e(s)` is the normal line of `β`
at `β(s)`, and its length from `s₁` to `s₂` is `|ρ(s₂) - ρ(s₁)|`.

In Lean: the formula `e' = ρ' N` at one point, from the Frenet equations `β' = T` and `N' = -κ T`
of a plane curve and `ρ κ = 1`.

Partial: That the evolute is regular, its tangent line and its length are left out. -/
@[book "prop:scv-evolute-centres"]
theorem scv_evolute_centres {β T N : ℝ → Fin 3 → ℝ} {κ ρ : ℝ → ℝ} {ρ' : ℝ} {s : ℝ}
    (hβ : HasDerivAt β (T s) s) (hN : HasDerivAt N (-(κ s) • T s) s) (hρ : HasDerivAt ρ ρ' s)
    (hκ : ρ s * κ s = 1) : HasDerivAt (fun u => β u + ρ u • N u) (ρ' • N s) s := by
  refine (hβ.add (hρ.smul hN)).congr_deriv ?_
  rw [smul_smul, mul_neg, hκ, neg_smul, one_smul, add_neg_cancel_left]

end Math3.G3
