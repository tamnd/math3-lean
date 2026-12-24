/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Math3.Core

/-!
# C4 Chapter 8: Newton and quasi-Newton methods

This module states and proves results of Chapter 8 of the volume C4.

* The Newton step, the fact that it is a descent direction, and the Newton decrement.
* The trust region method.
* The secant equation, the BFGS update and the fact that it keeps positive definiteness.
* The Wolfe conditions, L-BFGS and the Gauss-Newton method.

Not stated here: the affine invariance of Newton's method, its local quadratic convergence, the
bound by the decrement, the damped Newton routine and its theorem, the Cauchy point, the trust
region routine, the identity for the inverse BFGS update, the existence of Wolfe steps, the
Wolfe line search routine, the BFGS routine, the theorem of Dennis and Moré, the superlinear
convergence of BFGS, the two-loop recursion, the L-BFGS routine, the convergence of the
Gauss-Newton method, the Levenberg-Marquardt method and the Gauss-Newton routine.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Qnwt

open Matrix
open scoped Matrix

variable {n : ℕ}

section Newton

/-- **Definition (Newton step).** Let `∇²f(x_k)` be positive definite. The Newton step at `x_k`
is the solution `p_k` of the linear system `∇²f(x_k) p = -∇f(x_k)`, that is, the minimizer of
the model. Newton's method for minimization starts at `x_0` and sets `x_{k+1} = x_k + p_k` for
`k = 0, 1, 2, …`

In Lean: points of `ℝ^n` are vectors `Fin n → ℝ`, and the gradient and the Hessian at a point
are a vector `g` and a matrix `H`. The step `newtonStep H g` is `-H⁻¹ g`, which solves the system
when `H` is positive definite (`newtonStep_spec`). -/
@[book "def:qnwt-newton-step"]
noncomputable def newtonStep (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  -(H⁻¹ *ᵥ g)

/-- The Newton step solves the Newton system. -/
theorem newtonStep_spec {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (g : Fin n → ℝ) :
    H *ᵥ newtonStep H g = -g := by
  rw [newtonStep, mulVec_neg, mulVec_mulVec,
    mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit), one_mulVec]

/-- Newton's method for minimization.

In Lean: the gradient and the Hessian of `f` are given as maps `g` and `H`, and
`newton g H x₀ k` is `x_k`. -/
@[book "def:qnwt-newton-step"]
noncomputable def newton (g : (Fin n → ℝ) → Fin n → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => newton g H x₀ k + newtonStep (H (newton g H x₀ k)) (g (newton g H x₀ k))

/-- **Proposition (the Newton step is a descent direction).** If `∇²f(x)` is positive definite
and `∇f(x) ≠ 0`, then the Newton step `p = -∇²f(x)⁻¹ ∇f(x)` is a descent direction of `f` at
`x`.

In Lean: the gradient is the vector `g`, and a descent direction `p` has `gᵀ p < 0`. -/
@[book "prop:qnwt-descent"]
theorem newtonStep_descent {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {g : Fin n → ℝ}
    (hg : g ≠ 0) : g ⬝ᵥ newtonStep H g < 0 := by
  have hp := hH.inv.dotProduct_mulVec_pos hg
  rw [star_trivial] at hp
  rw [newtonStep, dotProduct_neg]
  exact neg_lt_zero.mpr hp

/-- **Proposition (the Newton step is a descent direction).** If `∇²f(x)` is positive definite
and `∇f(x) ≠ 0`, then the Newton step `p = -∇²f(x)⁻¹ ∇f(x)` is a descent direction of `f` at
`x`.

In Lean: `g` is the gradient of `f` at `x`, that is, the derivative of `f` at `x` is
`v ↦ gᵀ v`, and the derivative of `f` at `x` in the direction of the step is negative. -/
@[book "prop:qnwt-descent"]
theorem fderiv_newtonStep_neg {f : (Fin n → ℝ) → ℝ} {x g : Fin n → ℝ}
    (hf : ∀ v, fderiv ℝ f x v = g ⬝ᵥ v) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hg : g ≠ 0) : fderiv ℝ f x (newtonStep H g) < 0 := by
  rw [hf]
  exact newtonStep_descent hH hg

/-- **Definition (Newton decrement).** Let `∇²f(x)` be positive definite. The Newton decrement
of `f` at `x` is `λ(x) = (∇f(x)ᵀ ∇²f(x)⁻¹ ∇f(x))^{1/2}`.

In Lean: the gradient and the Hessian at `x` are the vector `g` and the matrix `H`, and the
square root is `Real.sqrt`. -/
@[book "def:qnwt-decrement"]
noncomputable def decrement (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  Real.sqrt (g ⬝ᵥ (H⁻¹ *ᵥ g))

/-- The square of the decrement is minus the slope of `f` along the Newton step. -/
theorem decrement_sq {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (g : Fin n → ℝ) :
    decrement H g ^ 2 = -(g ⬝ᵥ newtonStep H g) := by
  have h := hH.inv.posSemidef.dotProduct_mulVec_nonneg g
  rw [star_trivial] at h
  rw [decrement, Real.sq_sqrt h, newtonStep, dotProduct_neg, neg_neg]

end Newton

section TrustRegion

/-- The Euclidean norm `‖p‖ = (pᵀ p)^{1/2}` of a vector. -/
noncomputable def eucNorm (p : Fin n → ℝ) : ℝ :=
  Real.sqrt (p ⬝ᵥ p)

/-- The quadratic model `m(p) = f(x) + ∇f(x)ᵀ p + ½ pᵀ B p`, with `fx = f(x)` and
`g = ∇f(x)`. -/
noncomputable def model (fx : ℝ) (g : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) : ℝ :=
  fx + g ⬝ᵥ p + 1 / 2 * (p ⬝ᵥ (B *ᵥ p))

/-- The conditions on the step `p` of the trust region method: `‖p‖ ≤ Δ` and `m(p) < m(0)`. -/
def IsTrustStep (fx : ℝ) (g : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ)
    (p : Fin n → ℝ) : Prop :=
  eucNorm p ≤ Δ ∧ model fx g B p < model fx g B 0

/-- The ratio `ρ = (f(x) - f(x + p)) / (m(0) - m(p))` of the actual to the predicted decrease. -/
noncomputable def ratio (f : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x p : Fin n → ℝ) : ℝ :=
  (f x - f (x + p)) / (model (f x) g B 0 - model (f x) g B p)

/-- The new radius of the trust region method, from the ratio `ρ`, the radius `Δ` and the norm
`np = ‖p‖` of the step. -/
noncomputable def radiusUpdate (Δmax ρ Δ np : ℝ) : ℝ :=
  if ρ < 1 / 4 then Δ / 4 else if 3 / 4 < ρ ∧ np = Δ then min (2 * Δ) Δmax else Δ

/-- One step of the trust region method on the pair `(x_k, Δ_k)`. -/
noncomputable def trustStep (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (η Δmax : ℝ)
    (sub : (Fin n → ℝ) → ℝ → Fin n → ℝ) (s : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  let p := sub s.1 s.2
  let ρ := ratio f (g s.1) (B s.1) s.1 p
  (if η < ρ then s.1 + p else s.1, radiusUpdate Δmax ρ s.2 (eucNorm p))

/-- **Definition (trust region method).** Let `f` be twice continuously differentiable, let
`B_k` be symmetric, for example `∇²f(x_k)`, and let `m_k(p) = f(x_k) + ∇f(x_k)ᵀ p + ½ pᵀ B_k p`.
Fix `η ∈ [0, 1/4)` and `Δ_max > 0`. Given `Δ_k ∈ (0, Δ_max]`, the trust region method takes an
approximate solution `p_k` of `min_p m_k(p)` subject to `‖p‖ ≤ Δ_k`, with `m_k(p_k) < m_k(0)`,
and the ratio of the actual to the predicted decrease
`ρ_k = (f(x_k) - f(x_k + p_k)) / (m_k(0) - m_k(p_k))`. It sets `x_{k+1} = x_k + p_k` if
`ρ_k > η`, and `x_{k+1} = x_k` otherwise. It sets `Δ_{k+1} = Δ_k / 4` if `ρ_k < 1/4`,
`Δ_{k+1} = min(2 Δ_k, Δ_max)` if `ρ_k > 3/4` and `‖p_k‖ = Δ_k`, and `Δ_{k+1} = Δ_k` otherwise.

In Lean: `trustRegion f g B η Δmax sub x₀ Δ₀ k` is the pair `(x_k, Δ_k)`. The gradient and the
matrices `B_k` are given as maps `g` and `B`, the approximate solutions are given by a map
`sub` with `p_k = sub x_k Δ_k`, and `‖p‖` is `eucNorm p`. The conditions on `f`, `B_k`, `η`,
`Δ_max` and `Δ_0`, and the conditions `IsTrustStep` on the steps, are hypotheses where the
method is used. -/
@[book "def:qnwt-trust-region"]
noncomputable def trustRegion (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ)
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (η Δmax : ℝ)
    (sub : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (Δ₀ : ℝ) : ℕ → (Fin n → ℝ) × ℝ
  | 0 => (x₀, Δ₀)
  | k + 1 => trustStep f g B η Δmax sub (trustRegion f g B η Δmax sub x₀ Δ₀ k)

end TrustRegion

section QuasiNewton

/-- **Definition (secant equation).** The secant equation for `B_{k+1}` is `B_{k+1} s_k = y_k`.

In Lean: `SecantEq B s y` is `B s = y`. -/
@[book "def:qnwt-secant-equation"]
def SecantEq (B : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) : Prop :=
  B *ᵥ s = y

/-- **Definition (quasi-Newton method).** A quasi-Newton method takes the steps
`x_{k+1} = x_k + t_k p_k` with `B_k p_k = -∇f(x_k)`, where each `B_{k+1}` is symmetric positive
definite and satisfies the secant equation.

In Lean: the gradient is a map `g`, with `s_k = x_{k+1} - x_k` and
`y_k = g(x_{k+1}) - g(x_k)`. -/
@[book "def:qnwt-secant-equation"]
def IsQuasiNewton (g : (Fin n → ℝ) → Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ → ℝ) (p : ℕ → Fin n → ℝ) : Prop :=
  ∀ k, x (k + 1) = x k + t k • p k ∧ B k *ᵥ p k = -g (x k) ∧ (B (k + 1)).PosDef ∧
    SecantEq (B (k + 1)) (x (k + 1) - x k) (g (x (k + 1)) - g (x k))

/-- The matrix of a vector product: `(u vᵀ) w = (vᵀ w) u`. -/
theorem vecMulVec_mulVec' (u v w : Fin n → ℝ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Definition (BFGS update).** Let `B_k` be symmetric positive definite and `s_kᵀ y_k > 0`.
The BFGS update is `B_{k+1} = B_k - (B_k s_k s_kᵀ B_k)/(s_kᵀ B_k s_k) + (y_k y_kᵀ)/(y_kᵀ s_k)`.
The BFGS method is the quasi-Newton method with this update.

In Lean: `bfgs B s y` is `B_{k+1}`, with `vecMulVec u v` for `u vᵀ`; the conditions on `B_k`
and `s_k`, `y_k` are hypotheses where the update is used. -/
@[book "def:qnwt-bfgs"]
noncomputable def bfgs (B : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) + (y ⬝ᵥ s)⁻¹ • vecMulVec y y

/-- The BFGS method: the steps of a quasi-Newton method with the BFGS update.

In Lean: the gradient is a map `g`, with `s_k = x_{k+1} - x_k` and
`y_k = g(x_{k+1}) - g(x_k)`. -/
@[book "def:qnwt-bfgs"]
def IsBFGS (g : (Fin n → ℝ) → Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ → ℝ) (p : ℕ → Fin n → ℝ) : Prop :=
  ∀ k, x (k + 1) = x k + t k • p k ∧ B k *ᵥ p k = -g (x k) ∧
    B (k + 1) = bfgs (B k) (x (k + 1) - x k) (g (x (k + 1)) - g (x k))

/-- The BFGS update satisfies the secant equation. -/
theorem bfgs_secant {B : Matrix (Fin n) (Fin n) ℝ} {s y : Fin n → ℝ}
    (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hy : y ⬝ᵥ s ≠ 0) : SecantEq (bfgs B s y) s y := by
  unfold SecantEq bfgs
  rw [add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec', vecMulVec_mulVec',
    ← Matrix.dotProduct_mulVec, smul_smul, smul_smul, inv_mul_cancel₀ hs, inv_mul_cancel₀ hy,
    one_smul, one_smul, sub_self, zero_add]

/-- The update `H_{k+1} = (I - σ s yᵀ) H_k (I - σ y sᵀ) + σ s sᵀ` with `σ = 1 / (yᵀ s)` of the
inverse matrices `H_k = B_k⁻¹`. -/
noncomputable def bfgsInv (H : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) * H * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) +
    (y ⬝ᵥ s)⁻¹ • vecMulVec s s

/-- The matrix `Aᵀ H A + σ s sᵀ` with `A = I - σ y sᵀ` is positive definite when `H` is
positive definite and `σ > 0`. -/
theorem posDef_conj_add {H A : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {s y : Fin n → ℝ} (hA : A = 1 - σ • vecMulVec y s) :
    (Aᵀ * H * A + σ • vecMulVec s s).PosDef := by
  have hq : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (H *ᵥ z) := fun z hz => by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hz
  have hq0 : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ (H *ᵥ z) := fun z => by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg z
  have hAx : ∀ x, A *ᵥ x = x - (σ * (s ⬝ᵥ x)) • y := fun x => by
    rw [hA, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec', smul_smul]
  have hpsd : (Aᵀ * H * A + σ • vecMulVec s s).PosSemidef := by
    have h := (hH.posSemidef.conjTranspose_mul_mul_same A).add
      ((posSemidef_vecMulVec_self_star s).smul hσ.le)
    rwa [conjTranspose_eq_transpose_of_trivial, star_trivial] at h
  have key : ∀ x, x ⬝ᵥ ((Aᵀ * H * A + σ • vecMulVec s s) *ᵥ x) =
      (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) + σ * ((s ⬝ᵥ x) * (s ⬝ᵥ x)) := fun x => by
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec', ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec x Aᵀ,
      vecMul_transpose]
    simp only [smul_eq_mul, dotProduct_comm x s]
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx => ?_
  rw [star_trivial, key]
  by_cases h0 : s ⬝ᵥ x = 0
  · rw [hAx, h0]
    simp only [mul_zero, zero_smul, sub_zero, add_zero]
    exact hq x hx
  · exact add_pos_of_nonneg_of_pos (hq0 _) (mul_pos hσ (mul_self_pos.mpr h0))

/-- **Proposition (BFGS keeps positive definiteness).** If `H_k` is symmetric positive definite
and `sᵀ y > 0`, then `H_{k+1} = (I - σ s yᵀ) H_k (I - σ y sᵀ) + σ s sᵀ` with `σ = 1 / (yᵀ s)` is
symmetric positive definite.

In Lean: `bfgsInv H s y` is `H_{k+1}`, and a positive definite matrix of Mathlib is symmetric. -/
@[book "prop:qnwt-bfgs-positive"]
theorem bfgsInv_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {s y : Fin n → ℝ}
    (hsy : 0 < s ⬝ᵥ y) : (bfgsInv H s y).PosDef := by
  have hys : 0 < y ⬝ᵥ s := by rwa [dotProduct_comm]
  have h := posDef_conj_add (s := s) (y := y) hH (inv_pos.mpr hys) rfl
  unfold bfgsInv
  rwa [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec] at h

/-- **Definition (Wolfe conditions).** Let `0 < c_1 < c_2 < 1`. A step `t > 0` satisfies the
Wolfe conditions if `f(x + tp) ≤ f(x) + c_1 t ∇f(x)ᵀ p` and `∇f(x + tp)ᵀ p ≥ c_2 ∇f(x)ᵀ p`. The
first is the Armijo condition, and the second is the curvature condition.

In Lean: the gradient is a map `g`; the conditions on `c_1` and `c_2` are hypotheses where the
conditions are used. -/
@[book "def:qnwt-wolfe"]
def Wolfe (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (c₁ c₂ : ℝ) (x p : Fin n → ℝ)
    (t : ℝ) : Prop :=
  0 < t ∧ f (x + t • p) ≤ f x + c₁ * t * (g x ⬝ᵥ p) ∧ c₂ * (g x ⬝ᵥ p) ≤ g (x + t • p) ⬝ᵥ p

/-- **Definition (strong Wolfe conditions).** The strong Wolfe conditions replace the curvature
condition by `|∇f(x + tp)ᵀ p| ≤ c_2 |∇f(x)ᵀ p|`.

In Lean: the gradient is a map `g`; the conditions on `c_1` and `c_2` are hypotheses where the
conditions are used. -/
@[book "def:qnwt-wolfe"]
def StrongWolfe (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (c₁ c₂ : ℝ)
    (x p : Fin n → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ f (x + t • p) ≤ f x + c₁ * t * (g x ⬝ᵥ p) ∧
    |g (x + t • p) ⬝ᵥ p| ≤ c₂ * |g x ⬝ᵥ p|

end QuasiNewton

section LBFGS

/-- The scaling `γ = (sᵀ y) / (yᵀ y)` of the start matrix of L-BFGS. -/
noncomputable def lbfgsGamma (s y : Fin n → ℝ) : ℝ :=
  (s ⬝ᵥ y) / (y ⬝ᵥ y)

/-- The matrix `H_k` of L-BFGS: the BFGS updates of `γ I` by the pairs, oldest first. -/
noncomputable def lbfgsMatrix (γ : ℝ) (pairs : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    Matrix (Fin n) (Fin n) ℝ :=
  pairs.foldl (fun H q => bfgsInv H q.1 q.2) (γ • 1)

/-- The last `min m k` pairs `(s_i, y_i)` before step `k`, oldest first, with
`s_i = x_{i+1} - x_i` and `y_i = g(x_{i+1}) - g(x_i)`. -/
def lbfgsPairs (g : (Fin n → ℝ) → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (m k : ℕ) :
    List ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (List.range (min m k)).map fun j =>
    (x (k - min m k + j + 1) - x (k - min m k + j),
      g (x (k - min m k + j + 1)) - g (x (k - min m k + j)))

/-- **Definition (L-BFGS).** Let `m ≥ 1` be the memory. L-BFGS keeps the last `m` pairs
`(s_i, y_i)`, `i = k-m, …, k-1`, and takes the step `p_k = -H_k ∇f(x_k)`, where `H_k` is the
result of the BFGS updates of `H_k^0 = γ_k I` by these pairs, oldest first, with
`γ_k = (s_{k-1}ᵀ y_{k-1}) / (y_{k-1}ᵀ y_{k-1})`.

In Lean: the gradient is a map `g`, and the iterates are `x_{k+1} = x_k + t_k p_k` for `k ≥ 1`;
before step `k ≥ m` there are `m` pairs, and before step `k < m` there are `k`. -/
@[book "def:qnwt-lbfgs"]
def IsLBFGS (m : ℕ) (g : (Fin n → ℝ) → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ → ℝ) : Prop :=
  1 ≤ m ∧ ∀ k, 1 ≤ k → x (k + 1) = x k - t k •
    (lbfgsMatrix (lbfgsGamma (x k - x (k - 1)) (g (x k) - g (x (k - 1)))) (lbfgsPairs g x m k)
      *ᵥ g (x k))

end LBFGS

section GaussNewton

variable {N : ℕ}

/-- **Definition (Gauss-Newton method).** Write `r_k = r(x_k)` and `J_k = J(x_k)`, and let `J_k`
have full column rank. The Gauss-Newton method sets `x_{k+1} = x_k + d_k`, where
`J_kᵀ J_k d_k = -J_kᵀ r_k`.

In Lean: the step is `gaussNewtonStep J r = -(Jᵀ J)⁻¹ Jᵀ r`; full column rank is injectivity
of `J`, and then the step solves the system (`gaussNewtonStep_spec`). -/
@[book "def:qnwt-gauss-newton"]
noncomputable def gaussNewtonStep (J : Matrix (Fin N) (Fin n) ℝ) (r : Fin N → ℝ) : Fin n → ℝ :=
  -((Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r))

/-- The Gauss-Newton method.

In Lean: the residual and its Jacobian are maps `r` and `J`, and `gaussNewton r J x₀ k` is
`x_k`. -/
@[book "def:qnwt-gauss-newton"]
noncomputable def gaussNewton (r : (Fin n → ℝ) → Fin N → ℝ)
    (J : (Fin n → ℝ) → Matrix (Fin N) (Fin n) ℝ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    gaussNewton r J x₀ k + gaussNewtonStep (J (gaussNewton r J x₀ k)) (r (gaussNewton r J x₀ k))

/-- With full column rank, the Gauss-Newton step solves `Jᵀ J d = -Jᵀ r`. -/
theorem gaussNewtonStep_spec {J : Matrix (Fin N) (Fin n) ℝ} (hJ : Function.Injective J.mulVec)
    (r : Fin N → ℝ) : (Jᵀ * J) *ᵥ gaussNewtonStep J r = -(Jᵀ *ᵥ r) := by
  have hP : (Jᵀ * J).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self J hJ
  rw [gaussNewtonStep, mulVec_neg, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit), one_mulVec]

end GaussNewton

end Math3.C4.Qnwt
