/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Math3.Core

/-!
# N4 Chapter 2: Linear Systems with Constant Coefficients

The statements of Chapter 2 of N4 Ordinary Differential Equations. A vector of `ℝ^n` is a function
`Fin n → ℝ`, a real `n × n` matrix is a `Matrix (Fin n) (Fin n) ℝ`, and `A *ᵥ x` is the product of
the matrix `A` with the vector `x`. The exponential of a matrix is `NormedSpace.exp`. To speak of
the derivative of a function with values in matrices, we use the operator norm of matrices, with
`open scoped Matrix.Norms.Operator`.

The equilibrium `0` of a system `x' = A x` in the plane is classified by the eigenvalues of `A`.
Here the eigenvalues are given by a factorization of the characteristic polynomial `A.charpoly`.

These statements are not stated here: `cor:lsys-solution-space`, the real form of a pair of complex
eigenvalues `prop:lsys-real-pair`, the method of Putzer `prop:lsys-putzer`, the parts of
`thm:lsys-classification` on star and degenerate nodes and on stability, the variation of constants
`thm:lsys-variation-constants`, the periodic solutions `prop:lsys-periodic`, the equations of order
`n` (`lem:lsys-shift`, `thm:lsys-order-n-basis`, `prop:lsys-undetermined`), the parts of
`prop:lsys-resonance` for `c^2 ≥ 2ω₀^2` and for `c = 0`, and the rules of the Laplace transform
(`thm:lsys-laplace-derivative`, `prop:lsys-convolution`).
-/

namespace Math3.N4

open Set Matrix NormedSpace Polynomial
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-! ### The matrix exponential -/

/-- Let `A` be a real `n × n` matrix and let `b` be a continuous function from an interval `J` to
`ℝ^n`. The system `x' = A x + b(t)` is a linear system with constant coefficients. A solution is a
differentiable function `x : J → ℝ^n` that satisfies the system at each `t ∈ J`.

In Lean: `x` solves the system on `J` if it has the derivative `A *ᵥ x t + b t` at each `t ∈ J`.
The continuity of `b` is not part of the definition. -/
@[book "def:lsys-linear-system"]
def IsLinearSystemSolBook (A : Matrix (Fin n) (Fin n) ℝ) (b x : ℝ → Fin n → ℝ) (J : Set ℝ) :
    Prop :=
  ∀ t ∈ J, HasDerivAt x (A *ᵥ x t + b t) t

/-- If `AB = BA`, then `e^{A + B} = e^A e^B`.

In Lean: this is `Matrix.exp_add_of_commute`. -/
@[book "lem:lsys-exp-commute"]
theorem exp_add_of_commute_book (A B : Matrix (Fin n) (Fin n) ℝ) (h : A * B = B * A) :
    exp (A + B) = exp A * exp B :=
  Matrix.exp_add_of_commute A B h

/-- For each real `n × n` matrix `A`, the function `t ↦ e^{tA}` is differentiable on `ℝ`, and its
derivative is `A e^{tA} = e^{tA} A`.

In Lean: the two forms of the derivative are `hasDerivAt_exp_smul_const'` and
`hasDerivAt_exp_smul_const`, for the operator norm of matrices. -/
@[book "prop:lsys-exp-derivative"]
theorem hasDerivAt_exp_smul_book (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (t • A)) t ∧
      HasDerivAt (fun s : ℝ => exp (s • A)) (exp (t • A) * A) t :=
  ⟨hasDerivAt_exp_smul_const' A t, hasDerivAt_exp_smul_const A t⟩

/-- The map `M ↦ M *ᵥ v` as a continuous linear map, for the operator norm of matrices. -/
noncomputable def mulVecCLMBook (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
    ‖v‖ (fun M => by rw [mul_comm]; exact Matrix.linfty_opNorm_mulVec M v)

/-- The map `x ↦ A x` is Lipschitz with the constant `‖A‖`. -/
theorem lipschitzWith_mulVec_book (A : Matrix (Fin n) (Fin n) ℝ) :
    LipschitzWith ‖A‖₊ (fun x : Fin n → ℝ => A *ᵥ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub, coe_nnNorm]
  exact Matrix.linfty_opNorm_mulVec A (x - y)

/-- Let `A` be a real `n × n` matrix, `t₀ ∈ ℝ` and `x₀ ∈ ℝ^n`. The function
`x(t) = e^{(t - t₀)A} x₀` solves `x' = A x` on `ℝ` with `x(t₀) = x₀`. On each interval `J` that
contains `t₀`, it is the only solution with this initial value.

In Lean: an interval `J` is a set with `J.OrdConnected`, so it can be open, closed or half open,
bounded or not, and `t₀` can be an end point of `J`. -/
@[book "thm:lsys-exp-solution"]
theorem exp_solution_book (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    IsLinearSystemSolBook A 0 (fun t => exp ((t - t₀) • A) *ᵥ x₀) univ ∧
      exp ((t₀ - t₀) • A) *ᵥ x₀ = x₀ ∧
      ∀ (J : Set ℝ) (y : ℝ → Fin n → ℝ), J.OrdConnected → t₀ ∈ J →
        IsLinearSystemSolBook A 0 y J → y t₀ = x₀ →
        EqOn y (fun t => exp ((t - t₀) • A) *ᵥ x₀) J := by
  have hx : ∀ t, HasDerivAt (fun t => exp ((t - t₀) • A) *ᵥ x₀)
      (A *ᵥ (exp ((t - t₀) • A) *ᵥ x₀)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' A (t - t₀)).comp_sub_const t t₀
    have h2 := (mulVecCLMBook x₀).hasFDerivAt.comp_hasDerivAt t h1
    convert h2 using 1
    · rfl
    · exact Matrix.mulVec_mulVec _ _ _
  have h0 : exp ((t₀ - t₀) • A) *ᵥ x₀ = x₀ := by simp
  refine ⟨fun t _ => by simpa using hx t, h0, fun J y hJ ht hy hy₀ t htJ => ?_⟩
  have hyd : ∀ s ∈ J, HasDerivAt y (A *ᵥ y s) s := fun s hs => by simpa using hy s hs
  have hL := lipschitzWith_mulVec_book A
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ t ⊆ J := hJ.out ht htJ
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => A *ᵥ x) (s := fun _ => univ)
      (K := ‖A‖₊) (fun _ _ => hL.lipschitzOnWith)
      (fun s hs => (hyd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hyd s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (fun s _ => (hx s).continuousAt.continuousWithinAt)
      (fun s _ => (hx s).hasDerivWithinAt) (fun _ _ => mem_univ _) ?_ ⟨h, le_rfl⟩
    rw [hy₀, h0]
  · have hsub : Icc t t₀ ⊆ J := hJ.out htJ ht
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ x => A *ᵥ x) (s := fun _ => univ)
      (K := ‖A‖₊) (fun _ _ => hL.lipschitzOnWith)
      (fun s hs => (hyd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hyd s (hsub (Ioc_subset_Icc_self hs))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (fun s _ => (hx s).continuousAt.continuousWithinAt)
      (fun s _ => (hx s).hasDerivWithinAt) (fun _ _ => mem_univ _) ?_ ⟨le_rfl, h⟩
    rw [hy₀, h0]

/-! ### Systems in the plane -/

/-- The equilibrium `0` of `x' = A x` is a saddle if the eigenvalues are real with
`λ₁ < 0 < λ₂`.

In Lean: the characteristic polynomial of `A` is `(X - λ₁)(X - λ₂)` with `λ₁ < 0 < λ₂`. -/
@[book "def:lsys-saddle"]
def IsSaddleBook (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ < 0 ∧ 0 < l₂ ∧ A.charpoly = (X - C l₁) * (X - C l₂)

/-- The equilibrium `0` is a node if the eigenvalues are real and of the same sign.

In Lean: the characteristic polynomial of `A` is `(X - λ₁)(X - λ₂)` with `0 < λ₁ λ₂`. The stable
and unstable nodes, and the star and degenerate nodes, are not named here. -/
@[book "def:lsys-node"]
def IsNodeBook (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, 0 < l₁ * l₂ ∧ A.charpoly = (X - C l₁) * (X - C l₂)

/-- The equilibrium `0` is a focus if the eigenvalues are `a ± ib` with `b ≠ 0` and `a ≠ 0`.

In Lean: the characteristic polynomial of `A` is `(X - a)^2 + b^2`, whose roots are `a ± ib`. -/
@[book "def:lsys-focus"]
def IsFocusBook (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ A.charpoly = (X - C a) ^ 2 + C (b ^ 2)

/-- The equilibrium `0` is a center if the eigenvalues are `± ib` with `b ≠ 0`.

In Lean: the characteristic polynomial of `A` is `X^2 + b^2`, whose roots are `± ib`. -/
@[book "def:lsys-center"]
def IsCenterBook (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ b : ℝ, b ≠ 0 ∧ A.charpoly = X ^ 2 + C (b ^ 2)

/-- Let `A` be a real `2 × 2` matrix with `T = tr A` and `D = det A ≠ 0`. The equilibrium `0` of
`x' = A x` is a saddle if `D < 0`, a node if `0 < D ≤ T^2/4`, a focus if `D > T^2/4` and `T ≠ 0`,
and a center if `D > 0` and `T = 0`.

In Lean: the four cases, from `Matrix.charpoly_fin_two`.

Partial: The distinction between star nodes and degenerate nodes for `D = T^2/4` is left out. The
statements on stability for `T < 0` and `T > 0` are left out too. -/
@[book "thm:lsys-classification"]
theorem classification_book (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.det < 0 → IsSaddleBook A) ∧
      (0 < A.det → A.det ≤ A.trace ^ 2 / 4 → IsNodeBook A) ∧
      (A.trace ^ 2 / 4 < A.det → A.trace ≠ 0 → IsFocusBook A) ∧
      (0 < A.det → A.trace = 0 → IsCenterBook A) := by
  have hc := Matrix.charpoly_fin_two A
  set T := A.trace
  set D := A.det
  -- The factorization with two real roots, when `4 D ≤ T ^ 2`.
  have real_roots : 4 * D ≤ T ^ 2 → A.charpoly =
      (X - C ((T - √(T ^ 2 - 4 * D)) / 2)) * (X - C ((T + √(T ^ 2 - 4 * D)) / 2)) := by
    intro h
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    set s := √(T ^ 2 - 4 * D)
    have e1 : (C T : ℝ[X]) = C ((T - s) / 2) + C ((T + s) / 2) := by
      rw [← C_add]; congr 1; ring
    have e2 : (C D : ℝ[X]) = C ((T - s) / 2) * C ((T + s) / 2) := by
      rw [← C_mul]; congr 1; linear_combination hs / 4
    rw [hc, e1, e2]
    ring
  refine ⟨fun hD => ?_, fun hD hDT => ?_, fun hDT hT => ?_, fun hD hT => ?_⟩
  · have h : 4 * D ≤ T ^ 2 := by nlinarith [sq_nonneg T]
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    have hs0 := Real.sqrt_nonneg (T ^ 2 - 4 * D)
    refine ⟨_, _, ?_, ?_, real_roots h⟩ <;> nlinarith
  · have h : 4 * D ≤ T ^ 2 := by linarith
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    refine ⟨_, _, ?_, real_roots h⟩
    nlinarith
  · have hpos : 0 < D - T ^ 2 / 4 := by linarith
    refine ⟨T / 2, √(D - T ^ 2 / 4), div_ne_zero hT two_ne_zero,
      (Real.sqrt_pos.mpr hpos).ne', ?_⟩
    have e1 : (C T : ℝ[X]) = C (T / 2) + C (T / 2) := by
      rw [← C_add]; congr 1; ring
    have e2 : (C D : ℝ[X]) = C (T / 2) * C (T / 2) + C (D - T ^ 2 / 4) := by
      rw [← C_mul, ← C_add]; congr 1; ring
    rw [hc, Real.sq_sqrt hpos.le, e1, e2]
    ring
  · refine ⟨√D, (Real.sqrt_pos.mpr hD).ne', ?_⟩
    rw [hc, Real.sq_sqrt hD.le, hT]
    simp

/-! ### Forced oscillations -/

/-- Let `ω₀ > 0` and `c > 0`, and let `a(ω) = 1 / √((ω₀^2 - ω^2)^2 + c^2 ω^2)` be the amplitude.
If `c^2 < 2ω₀^2`, the amplitude has its maximum over `ω > 0` at `ω_r = √(ω₀^2 - c^2/2)`, with
`a(ω_r) = 1 / (c √(ω₀^2 - c^2/4))`.

In Lean: the first part of the proposition. The maximum is over all real `ω`, and the condition
`ω₀ > 0` is not needed.

Partial: That the amplitude decreases on `(0, ∞)` for `c^2 ≥ 2ω₀^2`, and that there is an unbounded
solution for `c = 0` and `ω = ω₀`, are left out. -/
@[book "prop:lsys-resonance"]
theorem resonance_book {ω₀ c : ℝ} (hc : 0 < c) (h : c ^ 2 < 2 * ω₀ ^ 2) :
    0 < √(ω₀ ^ 2 - c ^ 2 / 2) ∧
      (∀ ω : ℝ, 1 / √((ω₀ ^ 2 - ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2) ≤
        1 / √((ω₀ ^ 2 - √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2) ^ 2 + c ^ 2 * √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2)) ∧
      1 / √((ω₀ ^ 2 - √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2) ^ 2 + c ^ 2 * √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2) =
        1 / (c * √(ω₀ ^ 2 - c ^ 2 / 4)) := by
  have hu : 0 < ω₀ ^ 2 - c ^ 2 / 2 := by linarith
  have h2 := Real.sq_sqrt hu.le
  have hgr : (ω₀ ^ 2 - √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2) ^ 2 + c ^ 2 * √(ω₀ ^ 2 - c ^ 2 / 2) ^ 2 =
      c ^ 2 * (ω₀ ^ 2 - c ^ 2 / 4) := by
    rw [h2]
    ring
  have hpos : 0 < c ^ 2 * (ω₀ ^ 2 - c ^ 2 / 4) := by
    have : 0 < ω₀ ^ 2 - c ^ 2 / 4 := by nlinarith
    positivity
  refine ⟨Real.sqrt_pos.mpr hu, fun ω => ?_, ?_⟩
  · rw [hgr]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos)
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (ω ^ 2 - (ω₀ ^ 2 - c ^ 2 / 2))]
  · rw [hgr, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-! ### The Laplace transform -/

/-- Let `f` be piecewise continuous on `[0, ∞)` and of exponential order `α`. The Laplace transform
of `f` is `F(s) = ∫_0^∞ e^{-st} f(t) dt` for `s > α`.

In Lean: the integral over `(0, ∞)` for the Lebesgue measure. The conditions on `f` and `s`,
which make the integral converge, are not part of the definition. -/
@[book "def:lsys-laplace"]
noncomputable def laplaceBook (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(s * t)) * f t

end Math3.N4
