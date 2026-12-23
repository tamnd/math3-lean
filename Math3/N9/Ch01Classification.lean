/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Matrix.Spectrum
import Math3.Core

/-!
# N9 Chapter 1: Examples and classification

The statements of Chapter 1 of N9 Partial Differential Equations. The space `ℝⁿ` is
`Fin n → ℝ`, a multi-index is a function `α : Fin n → ℕ`, and the partial derivative
`∂u/∂x_i` is `fderiv ℝ u x (Pi.single i 1)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Filter Topology Metric Real

/-! ### Linear equations -/

/-- The partial derivative `∂u/∂x_i` of a function on `ℝⁿ`. -/
noncomputable def pclPartial {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => fderiv ℝ u x (Pi.single i 1)

/-- The derivative `D^α u = ∂_1^{α_1} ⋯ ∂_n^{α_n} u` for a multi-index `α`. -/
noncomputable def pclDeriv {n : ℕ} (α : Fin n → ℕ) (u : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldr (fun i v => (pclPartial i)^[α i] v) u

/-- The linear operator `Lu = ∑_{α ∈ S} a_α(x) D^α u`, with the coefficients `a_α` for the
multi-indices `α` of a finite set `S`. A linear equation is `Lu = f`, and it is homogeneous when
`f = 0`; its order is the largest `|α|` with `a_α ≠ 0`.

In Lean: the linear operator only.

Partial: The order of an equation, the homogeneous equations and the semilinear, quasilinear and
fully nonlinear equations are left out. -/
noncomputable def pclLinearOp {n : ℕ} (S : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ S, a α x * pclDeriv α u x

/-- The principal symbol `σ(x, ξ) = ∑_{|α| = m} a_α(x) ξ^α` of the operator
`∑_{α ∈ S} a_α D^α` of order `m`. -/
@[book "def:pcl-symbol"]
noncomputable def pclSymbol {n : ℕ} (S : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) (m : ℕ) (x ξ : Fin n → ℝ) : ℝ :=
  ∑ α ∈ S.filter (fun α => ∑ i, α i = m), a α x * ∏ i, ξ i ^ α i

/-! ### Equations of second order in two variables -/

/-- The three types of a second-order equation. -/
inductive PclType
  | hyperbolic
  | parabolic
  | elliptic
  deriving DecidableEq

/-- The type of `a u_xx + 2b u_xy + c u_yy + H = 0` at a point, by the sign of `b² - ac`:
hyperbolic if it is positive, parabolic if it is zero, elliptic if it is negative. -/
@[book "def:pcl-types"]
noncomputable def pclType (a b c : ℝ) : PclType :=
  if 0 < b ^ 2 - a * c then .hyperbolic else if b ^ 2 - a * c = 0 then .parabolic else .elliptic

/-- After the change of variables `ξ = ξ(x, y)`, `η = η(x, y)` the new coefficients satisfy
`B² - AC = (det J)² (b² - ac)`, so the type does not change where `det J ≠ 0`. Here `ξx`, `ξy`,
`ηx`, `ηy` are the entries of the Jacobian matrix `J` at the point. -/
@[book "prop:pcl-invariant"]
theorem pcl_invariant (a b c ξx ξy ηx ηy A B C : ℝ)
    (hA : A = a * ξx ^ 2 + 2 * b * ξx * ξy + c * ξy ^ 2)
    (hB : B = a * ξx * ηx + b * (ξx * ηy + ξy * ηx) + c * ξy * ηy)
    (hC : C = a * ηx ^ 2 + 2 * b * ηx * ηy + c * ηy ^ 2) :
    B ^ 2 - A * C = (ξx * ηy - ξy * ηx) ^ 2 * (b ^ 2 - a * c) ∧
      (ξx * ηy - ξy * ηx ≠ 0 → pclType A B C = pclType a b c) := by
  have h : B ^ 2 - A * C = (ξx * ηy - ξy * ηx) ^ 2 * (b ^ 2 - a * c) := by
    subst hA hB hC
    ring
  refine ⟨h, fun hJ => ?_⟩
  have hp : 0 < (ξx * ηy - ξy * ηx) ^ 2 := by positivity
  have h1 : 0 < (ξx * ηy - ξy * ηx) ^ 2 * (b ^ 2 - a * c) ↔ 0 < b ^ 2 - a * c :=
    ⟨fun h' => pos_of_mul_pos_right h' hp.le, fun h' => mul_pos hp h'⟩
  have h2 : (ξx * ηy - ξy * ηx) ^ 2 * (b ^ 2 - a * c) = 0 ↔ b ^ 2 - a * c = 0 :=
    ⟨fun h' => (mul_eq_zero.1 h').resolve_left hp.ne', fun h' => by rw [h', mul_zero]⟩
  simp only [pclType, h, h1, h2]

/-! ### Equations of second order in `n` variables -/

/-- The types of a second-order equation in `n ≥ 2` variables. -/
inductive PclTypeN
  | elliptic
  | hyperbolic
  | parabolic
  | other
  deriving DecidableEq

/-- The type of `∑ a_ij u_{x_i x_j} + ⋯ = f` at a point, from the numbers `n₊`, `n₋`, `n₀` of
positive, negative and zero eigenvalues of the symmetric matrix `M = (a_ij)`: elliptic if
`n₊ = n` or `n₋ = n`, hyperbolic if `n₀ = 0` and `{n₊, n₋} = {1, n - 1}`, parabolic if `n₀ = 1`
and the other `n - 1` eigenvalues have one sign. -/
@[book "def:pcl-types-n"]
noncomputable def pclTypeN {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    PclTypeN :=
  let p := (Finset.univ.filter fun i => 0 < hM.eigenvalues i).card
  let q := (Finset.univ.filter fun i => hM.eigenvalues i < 0).card
  let z := (Finset.univ.filter fun i => hM.eigenvalues i = 0).card
  if p = n ∨ q = n then .elliptic
  else if z = 0 ∧ ((p = 1 ∧ q = n - 1) ∨ (q = 1 ∧ p = n - 1)) then .hyperbolic
  else if z = 1 ∧ (p = n - 1 ∨ q = n - 1) then .parabolic
  else .other

/-- The characteristic points of the surface `S = {φ = 0}` for an operator with the principal
symbol `σ`: the points `x ∈ S` with `σ(x, ∇φ(x)) = 0`. The surface is characteristic when this
set is all of `S`, and noncharacteristic when it is empty. -/
@[book "def:pcl-characteristic-surface"]
def pclCharacteristicPoints {n : ℕ} (σ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | φ x = 0 ∧ σ x (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0}

/-! ### Well-posed problems -/

/-- A problem with the data in the metric space `X`, the solutions in the metric space `Y` and the
relation `Sol g u` (`u` solves the problem for the data `g`) is well posed: a solution exists, it
is unique, and it depends continuously on the data. -/
@[book "def:pcl-well-posed"]
structure PclWellPosed {X Y : Type*} [MetricSpace X] [MetricSpace Y] (Sol : X → Y → Prop) :
    Prop where
  exists_sol : ∀ g, ∃ u, Sol g u
  unique : ∀ g u v, Sol g u → Sol g v → u = v
  continuous : ∀ (g : ℕ → X) (g₀ : X) (u : ℕ → Y) (u₀ : Y), Tendsto g atTop (𝓝 g₀) →
    (∀ k, Sol (g k) (u k)) → Sol g₀ u₀ → Tendsto u atTop (𝓝 u₀)

/-- The function `u_n(x, y) = e^{-√n} n⁻¹ sin nx sinh ny` of Hadamard's example. -/
noncomputable def pclHadamardU (n : ℕ) (x y : ℝ) : ℝ :=
  rexp (-√(n : ℝ)) / n * sin (n * x) * sinh (n * y)

/-- Hadamard's example: `u_n` solves `u_xx + u_yy = 0` with `u(x, 0) = 0` and
`u_y(x, 0) = e^{-√n} sin nx`.

In Lean: part 1.

Partial: Part 2, that the data go to zero with all their derivatives, part 3, that the solutions
blow up off the line `y = 0`, and the conclusion that the problem is not well posed are left out. -/
theorem pcl_hadamard {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    deriv (fun x => deriv (fun x => pclHadamardU n x y) x) x +
        deriv (fun y => deriv (fun y => pclHadamardU n x y) y) y = 0 ∧
      pclHadamardU n x 0 = 0 ∧
      deriv (fun y => pclHadamardU n x y) 0 = rexp (-√(n : ℝ)) * sin (n * x) := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t => (n : ℝ) * t) n t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have dx : (fun x => deriv (fun x => pclHadamardU n x y) x) =
      fun x => rexp (-√(n : ℝ)) / n * (cos (n * x) * n) * sinh (n * y) := by
    funext x
    exact (((hl x).sin.const_mul _).mul_const _).deriv
  have dy : ∀ x, (fun y => deriv (fun y => pclHadamardU n x y) y) =
      fun y => rexp (-√(n : ℝ)) / n * sin (n * x) * (cosh (n * y) * n) := by
    intro x
    funext y
    exact ((hl y).sinh.const_mul _).deriv
  have dxx : deriv (fun x => rexp (-√(n : ℝ)) / n * (cos (n * x) * n) * sinh (n * y)) x =
      rexp (-√(n : ℝ)) / n * (-sin (n * x) * n * n) * sinh (n * y) :=
    ((((hl x).cos.mul_const (n : ℝ)).const_mul _).mul_const _).deriv
  have dyy : deriv (fun y => rexp (-√(n : ℝ)) / n * sin (n * x) * (cosh (n * y) * n)) y =
      rexp (-√(n : ℝ)) / n * sin (n * x) * (sinh (n * y) * n * n) :=
    (((hl y).cosh.mul_const (n : ℝ)).const_mul _).deriv
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨?_, by simp [pclHadamardU], ?_⟩
  · rw [dx, dy x, dxx, dyy]
    ring
  · have h0 : (fun y => deriv (fun y => pclHadamardU n x y) y) 0 =
        rexp (-√(n : ℝ)) / n * sin (n * x) * (cosh (n * 0) * n) := by
      rw [dy x]
    simp only at h0
    rw [h0, mul_zero, cosh_zero]
    field_simp

/-! ### Holomorphic functions -/

/-- A derivative costs a part of the radius: if `v` is holomorphic on the disc of radius `r` and
bounded there by `M`, then `|v'| ≤ M / ε` on the disc of radius `r - ε`.

In Lean: one complex variable, with values in a complex normed space.

Partial: The case of several variables, on a polydisc of `ℂⁿ`, is left out. -/
@[book "lem:pcl-loss"]
theorem pcl_loss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r ε M : ℝ} {v : ℂ → E}
    (hε : 0 < ε) (hv : DifferentiableOn ℂ v (ball 0 r)) (hM : ∀ z ∈ ball (0 : ℂ) r, ‖v z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (r - ε)) : ‖deriv v z‖ ≤ M / ε := by
  have hsub : closedBall z ε ⊆ ball (0 : ℂ) r := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < r := by linarith
  have hd : DiffContOnCl ℂ v (ball z ε) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hε.ne']
    exact hv.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε hd fun w hw =>
    hM w (hsub (sphere_subset_closedBall hw))

end Math3.N9
