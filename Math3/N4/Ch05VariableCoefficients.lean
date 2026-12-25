/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N4 Chapter 5: Linear Systems with Variable Coefficients

The statements of Chapter 5 of N4 Ordinary Differential Equations. A vector of `ℝ^n` is a function
`Fin n → ℝ`, and a real `n × n` matrix is a `Matrix (Fin n) (Fin n) ℝ`. To speak of the derivative
of a function with values in matrices, we use the operator norm of matrices, with
`open scoped Matrix.Norms.Operator`. The principal matrix solution `Φ(t, s)` for a fixed `s` is a
function `Φ : ℝ → Matrix (Fin n) (Fin n) ℝ`.

For the theorem of Abel and the zeros of the Wronskian, we state the case of two solutions of an
equation `y'' + p y' + q y = 0` of order `2` on `ℝ`. For the Floquet theory, the matrices are
complex, and the principal matrix solution `Φ(t) = Φ(t, 0)` of a `T`-periodic system enters only
through the rule `Φ(t + T) = Φ(t) M`.

These statements are not stated here: the global existence `thm:lvar-global`, the dimension of the
space of solutions `thm:lvar-dimension`, the rules of the principal matrix solution
`prop:lvar-principal`, the case of systems and of order `n > 2` in `thm:lvar-abel` and in
`prop:lvar-wronskian-zero`, the link of the Wronskian with fundamental systems in
`prop:lvar-wronskian-zero`, the variation of constants `thm:lvar-variation`, the reduction of order
`prop:lvar-reduction`, the cases of a double root and of complex roots and the independence in
`prop:lvar-euler-cauchy`, the logarithm of a matrix `lem:lvar-log`, the theorem of Floquet
`thm:lvar-floquet`, the periods `T` and `2T` in `prop:lvar-floquet-solution`, the first two parts
of `prop:lvar-multiplier-stability`, and the theorem on Hill's equation `thm:lvar-hill`.
-/

namespace Math3.N4

open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-! ### Fundamental matrices and the Wronskian -/

/-- A basis `x_1, …, x_n` of the space of solutions of `x' = A(t) x` is a fundamental system, and
the matrix function `X(t)` with these columns is a fundamental matrix. For `s ∈ J`, the fundamental
matrix with `X(s) = I` is the principal matrix solution `Φ(t, s)`.

In Lean: a fundamental matrix on `J` is a solution of the matrix equation `X' = A(t) X` on `J` with
`X(t)` invertible at each `t ∈ J`. Its columns are then a fundamental system. -/
@[book "def:lvar-fundamental-matrix"]
def IsFundamentalMatrixBook (A X : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, HasDerivAt X (A t * X t) t) ∧ ∀ t ∈ J, IsUnit (X t)

/-- The principal matrix solution `Φ(·, s)` of `x' = A(t) x` on `J` is the fundamental matrix with
`Φ(s, s) = I`. -/
@[book "def:lvar-fundamental-matrix"]
def IsPrincipalMatrixBook (A Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : Set ℝ) (s : ℝ) : Prop :=
  IsFundamentalMatrixBook A Φ J ∧ Φ s = 1

/-- The Wronskian of `n` functions `x_1, …, x_n : J → ℝ^n` is `W(t) = det [x_1(t) ⋯ x_n(t)]`.

In Lean: the matrix has the entry `x_j(t)_i` in the row `i` and the column `j`. -/
@[book "def:lvar-wronskian"]
noncomputable def vecWronskianBook (x : Fin n → ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (Matrix.of fun i j => x j t i).det

/-- The Wronskian of `n` functions `y_1, …, y_n : J → ℝ` is the determinant of the matrix with the
entry `y_j^{(i)}(t)` in the row `i` and the column `j`, for `0 ≤ i, j ≤ n - 1`.

In Lean: the derivatives are `iteratedDeriv`. -/
@[book "def:lvar-wronskian"]
noncomputable def wronskianBook (y : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Matrix.of fun (i j : Fin n) => iteratedDeriv i (y j) t).det

/-- For two functions with the derivatives `y_1'(t)` and `y_2'(t)` at `t`, the Wronskian is
`y_1(t) y_2'(t) - y_1'(t) y_2(t)`. -/
theorem wronskianBook_two {y₁ y₂ : ℝ → ℝ} {d₁ d₂ t : ℝ} (h₁ : HasDerivAt y₁ d₁ t)
    (h₂ : HasDerivAt y₂ d₂ t) : wronskianBook ![y₁, y₂] t = y₁ t * d₂ - d₁ * y₂ t := by
  simp [wronskianBook, Matrix.det_fin_two, iteratedDeriv_one, h₁.deriv, h₂.deriv, mul_comm]

/-- Let `X` solve `X' = A(t) X` and `W = det X`. Then `W(t) = W(s) exp ∫_s^t tr A`. For `n`
solutions of a homogeneous equation of order `n`, `W(t) = W(s) exp(-∫_s^t p_{n-1})`.

In Lean: the second formula for `n = 2`, that is, for two solutions `y_1`, `y_2` of
`y'' + p y' + q y = 0` on `ℝ` with a continuous `p`. The functions `d₁`, `d₂` are the derivatives
`y_1'`, `y_2'`.

Partial: The formula `W(t) = W(s) exp ∫ tr A` for a linear system, and the formula for `n` solutions
of an equation of order `n`, are left out. -/
theorem abel_book {p q y₁ y₂ d₁ d₂ : ℝ → ℝ} (hp : Continuous p)
    (h₁ : ∀ t, HasDerivAt y₁ (d₁ t) t) (h₁' : ∀ t, HasDerivAt d₁ (-(p t * d₁ t) - q t * y₁ t) t)
    (h₂ : ∀ t, HasDerivAt y₂ (d₂ t) t) (h₂' : ∀ t, HasDerivAt d₂ (-(p t * d₂ t) - q t * y₂ t) t)
    (s t : ℝ) :
    wronskianBook ![y₁, y₂] t = wronskianBook ![y₁, y₂] s * Real.exp (-∫ r in s..t, p r) := by
  rw [wronskianBook_two (h₁ t) (h₂ t), wronskianBook_two (h₁ s) (h₂ s)]
  have hF : ∀ u, HasDerivAt (fun u => ∫ r in s..u, p r) (p u) u := fun u =>
    (hp.integral_hasStrictDerivAt s u).hasDerivAt
  have hg : ∀ u, HasDerivAt
      (fun u => (y₁ u * d₂ u - d₁ u * y₂ u) * Real.exp (∫ r in s..u, p r)) 0 u := by
    intro u
    convert (((h₁ u).mul (h₂' u)).sub ((h₁' u).mul (h₂ u))).mul (hF u).exp using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t s
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Let `x_1, …, x_n` be solutions of `x' = A(t) x` on `J` with the Wronskian `W`. Either `W = 0` on
all of `J`, or `W ≠ 0` at each point of `J`. The same holds for `n` solutions of a homogeneous
equation of order `n`.

In Lean: the alternative for two solutions of `y'' + p y' + q y = 0` on `ℝ`, from `abel_book`.

Partial: The case of `n` solutions of a system and of an equation of order `n` is left out. -/
theorem wronskian_zero_book {p q y₁ y₂ d₁ d₂ : ℝ → ℝ} (hp : Continuous p)
    (h₁ : ∀ t, HasDerivAt y₁ (d₁ t) t) (h₁' : ∀ t, HasDerivAt d₁ (-(p t * d₁ t) - q t * y₁ t) t)
    (h₂ : ∀ t, HasDerivAt y₂ (d₂ t) t) (h₂' : ∀ t, HasDerivAt d₂ (-(p t * d₂ t) - q t * y₂ t) t) :
    (∀ t, wronskianBook ![y₁, y₂] t = 0) ∨ ∀ t, wronskianBook ![y₁, y₂] t ≠ 0 := by
  by_cases h : ∃ s, wronskianBook ![y₁, y₂] s = 0
  · obtain ⟨s, hs⟩ := h
    exact Or.inl fun t => by rw [abel_book hp h₁ h₁' h₂ h₂' s t, hs, zero_mul]
  · exact Or.inr fun t ht => h ⟨t, ht⟩

/-- A real root `r` of `r(r - 1) + a r + b = 0` gives the solution `t^r` of
`t^2 y'' + a t y' + b y = 0` on `(0, ∞)`, with the derivatives `r t^{r - 1}` and
`r (r - 1) t^{r - 2}`. -/
theorem euler_cauchy_book {a b r t : ℝ} (hr : r * (r - 1) + a * r + b = 0) (ht : 0 < t) :
    HasDerivAt (fun s => s ^ r) (r * t ^ (r - 1)) t ∧
      HasDerivAt (fun s => r * s ^ (r - 1)) (r * (r - 1) * t ^ (r - 2)) t ∧
      t ^ 2 * (r * (r - 1) * t ^ (r - 2)) + a * t * (r * t ^ (r - 1)) + b * t ^ r = 0 := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl ht.ne'), ?_, ?_⟩
  · convert (Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl ht.ne')).const_mul r using 1
    rw [show r - 1 - 1 = r - 2 by ring]
    ring
  · have e1 : t * t ^ (r - 1) = t ^ r := by
      conv_rhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add ht, Real.rpow_one]
    have e2 : t ^ 2 * t ^ (r - 2) = t ^ r := by
      conv_rhs => rw [show r = 2 + (r - 2) by ring, Real.rpow_add ht, Real.rpow_two]
    linear_combination t ^ r * hr + a * r * e1 + r * (r - 1) * e2

/-! ### Periodic systems -/

/-- The matrix `M = Φ(T, 0)` is the monodromy matrix of the `T`-periodic system `x' = A(t) x`.

In Lean: `Φ` is the principal matrix solution `Φ(·, 0)`. -/
@[book "def:lvar-monodromy"]
def monodromyBook (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Φ T

/-- The eigenvalues `ρ` of the monodromy matrix are the Floquet multipliers of the periodic system.

In Lean: the complex roots of the characteristic polynomial of the monodromy matrix, seen as a
complex matrix. -/
@[book "def:lvar-floquet-multiplier"]
def IsFloquetMultiplierBook (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (ρ : ℂ) : Prop :=
  ((monodromyBook Φ T).map ((↑) : ℝ → ℂ)).charpoly.IsRoot ρ

/-- A complex number `μ` with `e^{μT} = ρ` is a Floquet exponent that belongs to the multiplier
`ρ`. -/
@[book "def:lvar-floquet-multiplier"]
def IsFloquetExponentBook (T : ℝ) (ρ μ : ℂ) : Prop :=
  Complex.exp (μ * T) = ρ

/-- Let `ρ = e^{μT}` be a multiplier with the eigenvector `v`. The solution `x(t) = Φ(t) v`
satisfies `x(t + T) = ρ x(t)`, and `x(t) = e^{μt} p(t)` with a function `p` of period `T`. In
particular, a multiplier `1` gives a solution of period `T`, and a multiplier `-1` gives a solution
of period `2T`.

In Lean: `Φ(t + T) = Φ(t) M` for all `t`, and `M v = e^{μT} v`. -/
@[book "prop:lvar-floquet-solution"]
theorem floquet_solution_book (Φ : ℝ → Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (T : ℝ) (hΦ : ∀ t, Φ (t + T) = Φ t * M) (μ : ℂ) (v : Fin n → ℂ)
    (hv : M *ᵥ v = Complex.exp (μ * T) • v) :
    (∀ t, Φ (t + T) *ᵥ v = Complex.exp (μ * T) • Φ t *ᵥ v) ∧
      (∃ p : ℝ → Fin n → ℂ, Function.Periodic p T ∧
        ∀ t, Φ t *ᵥ v = Complex.exp (μ * t) • p t) ∧
      (Complex.exp (μ * T) = 1 → Function.Periodic (fun t => Φ t *ᵥ v) T) ∧
      (Complex.exp (μ * T) = -1 → Function.Periodic (fun t => Φ t *ᵥ v) (2 * T)) := by
  have h1 : ∀ t, Φ (t + T) *ᵥ v = Complex.exp (μ * T) • Φ t *ᵥ v := fun t => by
    rw [hΦ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  refine ⟨h1, ⟨fun t => Complex.exp (-(μ * t)) • Φ t *ᵥ v, fun t => ?_, fun t => ?_⟩,
    fun h t => ?_, fun h t => ?_⟩
  · simp only [h1, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  · change Φ (t + T) *ᵥ v = Φ t *ᵥ v
    rw [h1, h, one_smul]
  · change Φ (t + 2 * T) *ᵥ v = Φ t *ᵥ v
    rw [show t + 2 * T = t + T + T by ring, h1, h1, h, smul_smul]
    norm_num

/-- For the `T`-periodic system `x' = A(t) x`: if a multiplier has `|ρ| > 1`, then there is a
solution with `‖x(kT)‖ = |ρ|^k ‖x(0)‖ → ∞`.

Here `Φ(0) = I` and `Φ(t + T) = Φ(t) M`, and `v ≠ 0` is an eigenvector of `M` for `ρ`. The
solution is `x(t) = Φ(t) v`. -/
theorem multiplier_growth_book (Φ : ℝ → Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (T : ℝ) (hΦ : ∀ t, Φ (t + T) = Φ t * M) (hΦ0 : Φ 0 = 1) (ρ : ℂ) (v : Fin n → ℂ)
    (hv : M *ᵥ v = ρ • v) (hρ : 1 < ‖ρ‖) (hv0 : v ≠ 0) :
    (∀ k : ℕ, ‖Φ (k * T) *ᵥ v‖ = ‖ρ‖ ^ k * ‖v‖) ∧
      Tendsto (fun k : ℕ => ‖Φ (k * T) *ᵥ v‖) atTop atTop := by
  have hk : ∀ k : ℕ, Φ (k * T) *ᵥ v = ρ ^ k • v := by
    intro k
    induction k with
    | zero => simp [hΦ0]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * T = k * T + T by push_cast; ring, hΦ,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hn : ∀ k : ℕ, ‖Φ (k * T) *ᵥ v‖ = ‖ρ‖ ^ k * ‖v‖ := fun k => by
    rw [hk, norm_smul, norm_pow]
  refine ⟨hn, ?_⟩
  simp only [hn]
  exact (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const (norm_pos_iff.mpr hv0)

end Math3.N4
