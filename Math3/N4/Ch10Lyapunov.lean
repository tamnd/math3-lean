/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.Matrix.Mul
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 10: Lyapunov functions

The Lean form of the definitions and results of Chapter 10 of N4 Ordinary Differential Equations.
The autonomous system is `x' = f(x)` with `f : E → E` on a normed space `E`, and as in Chapter 3
its flow is a pair `(J, φ)`. The derivative `V̇(x) = ∇V(x) · f(x)` of a function `V` along the field
is the value `fderiv ℝ V x (f x)`. Mathlib has no theory of Lyapunov functions, so the definitions
are made here.

These statements are not stated here: the stability theorems `thm:lyap-stability` and
`thm:lyap-asymptotic`, the sublevel sets `prop:lyap-sublevel`, the Lyapunov equation
`thm:lyap-equation`, the strict Lyapunov function of `cor:lyap-linearization` for a nonlinear
field, the limit sets `lem:lyap-limit-set`, the invariance principle of LaSalle `thm:lyap-lasalle`
and `cor:lyap-lasalle-asymptotic`, the strict decrease and the second part of
`prop:lyap-gradient`, the second part of `prop:lyap-hamiltonian`, and the theorem of Chetaev
`thm:lyap-chetaev`.
-/

namespace Math3.N4

open Set Filter Topology Metric Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Stability -/

/-- The point `p` is a stable equilibrium if for each `ε > 0` there is a `δ > 0` such that every
`ξ ∈ B_δ` has a solution defined for all `t ≥ 0`, with `‖φ_t(ξ) - p‖ < ε` for all `t ≥ 0`.

In Lean: the condition on the flow `(J, φ)`. `B_δ` is the open ball of radius `δ` about `p`, and the
solution is defined for all `t ≥ 0` when `[0, ∞) ⊆ J ξ`. The condition `f(p) = 0` is not part of
the definition. -/
@[book "def:lyap-stable"]
def IsStableEqBook (J : E → Set ℝ) (φ : ℝ → E → E) (p : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ξ ∈ ball p δ, Ici 0 ⊆ J ξ ∧ ∀ t ≥ 0, ‖φ t ξ - p‖ < ε

/-- The point `p` is an asymptotically stable equilibrium if it is stable and there is an `η > 0`
such that `φ_t(ξ) → p` as `t → ∞` for every `ξ ∈ B_η`. -/
@[book "def:lyap-asymptotic"]
def IsAsymptoticallyStableBook (J : E → Set ℝ) (φ : ℝ → E → E) (p : E) : Prop :=
  IsStableEqBook J φ p ∧ ∃ η > 0, ∀ ξ ∈ ball p η, Tendsto (φ · ξ) atTop (𝓝 p)

/-! ### Lyapunov functions -/

/-- Let `p` be an equilibrium of `x' = f(x)`, and let `U ⊆ W` be an open set that contains `p`.
A function `V : U → ℝ` of class `C^1` is a Lyapunov function for `f` at `p` if `V(p) = 0`,
`V(x) > 0` for every `x ∈ U` with `x ≠ p`, and `V̇(x) ≤ 0` for every `x ∈ U`.

In Lean: `V` is a function on `E` of class `C^1` on `U`, and `V̇(x)` is `fderiv ℝ V x (f x)`. -/
@[book "def:lyap-function"]
def IsLyapunovBook (f : E → E) (V : E → ℝ) (U : Set E) (p : E) : Prop :=
  IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 V U ∧ V p = 0 ∧ (∀ x ∈ U, x ≠ p → 0 < V x) ∧
    ∀ x ∈ U, fderiv ℝ V x (f x) ≤ 0

/-- A Lyapunov function with `V̇(x) < 0` for every `x ∈ U` with `x ≠ p` is a strict Lyapunov
function. The book defines it in Section 10.3. -/
@[book "def:lyap-function"]
def IsStrictLyapunovBook (f : E → E) (V : E → ℝ) (U : Set E) (p : E) : Prop :=
  IsLyapunovBook f V U p ∧ ∀ x ∈ U, x ≠ p → fderiv ℝ V x (f x) < 0

/-- Let `p` be an asymptotically stable equilibrium. The basin of attraction `𝒜(p)` of `p` is the
set of the points `ξ ∈ W` whose solution exists for all `t ≥ 0` and tends to `p` as `t → ∞`.

In Lean: the condition that `p` is asymptotically stable is not part of the definition. -/
@[book "def:lyap-basin"]
def basinBook (W : Set E) (J : E → Set ℝ) (φ : ℝ → E → E) (p : E) : Set E :=
  {ξ ∈ W | Ici 0 ⊆ J ξ ∧ Tendsto (φ · ξ) atTop (𝓝 p)}

/-! ### Linear systems -/

/-- Let `A` be a real `n × n` matrix whose eigenvalues have negative real parts, and let `P` solve
`AᵀP + PA = -I`. Then `V(x) = (x - p)ᵀ P (x - p)` is a strict Lyapunov function at `p`.

In Lean: the key identity in the linear case `f(x) = A x` with `p = 0`. The derivative of
`V(y) = y · P y` along `y' = A y` is `V̇(y) = (A y) · (P y) + y · (P A y)`, and it equals `-|y|²`.
The condition on the eigenvalues is not needed for this identity.

Partial: The nonlinear case is left out, that is, that `V` is a strict Lyapunov function for `f`
near `p` and that `p` is asymptotically stable. -/
theorem lyap_linear_identity_book {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Aᵀ * P + P * A = -1) (y : Fin n → ℝ) :
    (A *ᵥ y) ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ (A *ᵥ y)) = -(y ⬝ᵥ y) := by
  have h1 : (A *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ ((Aᵀ * P) *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec y Aᵀ, vecMul_transpose]
  have h2 : y ⬝ᵥ (P *ᵥ (A *ᵥ y)) = y ⬝ᵥ ((P * A) *ᵥ y) := by
    rw [mulVec_mulVec]
  rw [h1, h2, ← dotProduct_add, ← add_mulVec, hP, neg_mulVec, one_mulVec, dotProduct_neg]

/-! ### Gradient systems -/

section Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Let `V : W → ℝ` be of class `C^2` on an open set `W`. The system `x' = -∇V(x)` is the gradient
system of `V`.

In Lean: the field `x ↦ -∇V(x)` on a complete real inner product space, with the gradient
`gradient V x` of Mathlib. The conditions on `V` are not part of the definition. -/
@[book "def:lyap-gradient-system"]
noncomputable def gradientFieldBook (V : F → ℝ) (x : F) : F :=
  -gradient V x

/-- Let `x' = -∇V(x)` be a gradient system. Along each solution that is not an equilibrium, `V` is
strictly decreasing.

In Lean: a part of the first statement, for a differentiable `V`. Along each solution, the
derivative of `V(x(t))` is `-‖∇V(x(t))‖²`.

Partial: The strict decrease of `V` along a solution that is not an equilibrium is left out. Part 2
on strict local minima and part 3 on limit points are left out too. -/
theorem gradient_deriv_book (V : F → ℝ) (hV : ∀ z, DifferentiableAt ℝ V z) (x : ℝ → F)
    (hx : ∀ t, HasDerivAt x (gradientFieldBook V (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => V (x s)) (-‖gradient V (x t)‖ ^ 2) t := by
  refine HasDerivAt.congr_deriv
    (HasFDerivAt.comp_hasDerivAt t (hV (x t)).hasGradientAt.hasFDerivAt (hx t)) ?_
  rw [InnerProductSpace.toDual_apply_apply, gradientFieldBook, inner_neg_right,
    real_inner_self_eq_norm_sq]

/-- Along each solution of `x' = -∇V(x)`, the function `V` does not increase. -/
theorem gradient_antitone_book (V : F → ℝ) (hV : ∀ z, DifferentiableAt ℝ V z) (x : ℝ → F)
    (hx : ∀ t, HasDerivAt x (gradientFieldBook V (x t)) t) :
    Antitone (fun s => V (x s)) :=
  antitone_of_hasDerivAt_nonpos (gradient_deriv_book V hV x hx)
    fun _ => neg_nonpos.mpr (sq_nonneg _)

end Gradient

/-! ### Hamiltonian systems -/

/-- Let `H : W → ℝ` be of class `C^2` on an open set `W ⊆ ℝ^{2m}`. The system `x' = J ∇H(x)`, that
is `u' = ∂H/∂v` and `v' = -∂H/∂u`, is the Hamiltonian system of `H`.

In Lean: the case `m = 1` on `ℝ × ℝ`, with `x = (u, v)`. The partial derivatives are the values of
`fderiv ℝ H x` on `(1, 0)` and `(0, 1)`. The conditions on `H` are not part of the definition.

Partial: The case of a general `m`, on `ℝ^(2m)`, is left out. -/
@[book "def:lyap-hamiltonian"]
noncomputable def hamiltonianFieldBook (H : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0))

/-- Let `x' = J ∇H(x)` be a Hamiltonian system. Then `H` is a first integral: it is constant along
every solution.

In Lean: the first statement, for `m = 1` and a differentiable `H`. Along each solution the
derivative of `H(x(t))` is `0`.

Partial: Part 2, that a strict local minimum or maximum of `H` is a stable equilibrium that is not
asymptotically stable, is left out. The case of a general `m` is left out too. -/
theorem hamiltonian_deriv_book (H : ℝ × ℝ → ℝ) (hH : ∀ z, DifferentiableAt ℝ H z)
    (x : ℝ → ℝ × ℝ) (hx : ∀ t, HasDerivAt x (hamiltonianFieldBook H (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => H (x s)) 0 t := by
  refine HasDerivAt.congr_deriv (HasFDerivAt.comp_hasDerivAt t (hH (x t)).hasFDerivAt (hx t)) ?_
  set L := fderiv ℝ H (x t)
  have h : hamiltonianFieldBook H (x t) = L (0, 1) • ((1 : ℝ), (0 : ℝ)) + (-L (1, 0)) • (0, 1) := by
    ext <;> simp [hamiltonianFieldBook, L]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- So `H(x(t)) = H(x(0))` along each solution defined on `ℝ`. -/
theorem hamiltonian_const_book (H : ℝ × ℝ → ℝ) (hH : ∀ z, DifferentiableAt ℝ H z)
    (x : ℝ → ℝ × ℝ) (hx : ∀ t, HasDerivAt x (hamiltonianFieldBook H (x t)) t) (t : ℝ) :
    H (x t) = H (x 0) :=
  is_const_of_deriv_eq_zero (fun s => (hamiltonian_deriv_book H hH x hx s).differentiableAt)
    (fun s => (hamiltonian_deriv_book H hH x hx s).deriv) t 0

end Math3.N4
