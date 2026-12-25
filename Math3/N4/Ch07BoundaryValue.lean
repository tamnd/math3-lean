/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N4 Chapter 7: Boundary Value Problems

The statements of Chapter 7 of N4 Ordinary Differential Equations. A boundary condition `B y = γ`
is given by a linear form `B` on `ℝ^4`, applied to the vector `(y(a), y'(a), y(b), y'(b))`, written
`![y a, y' a, y b, y' b]`. A solution on `[a, b]` comes with its derivative `y'`, and the
derivatives at the ends are one-sided, within `[a, b]`.

These statements are not stated here: the first part of the alternative `thm:bvp-alternative` and
its second part on the data with no solution, the dimension of the kernel
`prop:bvp-kernel-dimension`, the converse in `prop:bvp-solvability`, the formula for the Green's
function `thm:bvp-green`, the formula and the constant `C` in `prop:bvp-green-symmetric`, the
maximum principle `thm:bvp-maximum` and the signs of `prop:bvp-green-sign`, the Neumann and periodic
cases and the uniqueness of the eigenfunctions in `prop:bvp-dirichlet-eigen`, the nonlinear problem
`thm:bvp-nonlinear`, the shooting method `prop:bvp-shooting`, and the finite differences
`thm:bvp-finite-difference`.
-/

namespace Math3.N4

open Set Real

/-! ### Linear boundary value problems -/

/-- Let `p`, `q` and `g` be continuous on `[a, b]`. A linear boundary value problem on `[a, b]` is
the equation `y'' + p y' + q y = g` with two conditions `B₁ y = γ₁` and `B₂ y = γ₂`, where each
`B_j` is a linear form in `y(a)`, `y'(a)`, `y(b)`, `y'(b)`. A solution is a function of class
`C^2` on `[a, b]` that satisfies the equation and both conditions.

In Lean: the property of `y` to be a solution, with some derivative `y'` within `[a, b]`. Then `y`
is of class `C^2` on `[a, b]` when `p`, `q` and `g` are continuous. The conditions of the book on
the data, `a < b`, the continuity and the independence of `B₁` and `B₂`, are not part of the
definition. -/
@[book "def:bvp-problem"]
def IsBVPSolBook (p q g : ℝ → ℝ) (B₁ B₂ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (γ₁ γ₂ a b : ℝ) (y : ℝ → ℝ) :
    Prop :=
  ∃ y' : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt y' (g t - p t * y' t - q t * y t) (Icc a b) t) ∧
    B₁ ![y a, y' a, y b, y' b] = γ₁ ∧ B₂ ![y a, y' a, y b, y' b] = γ₂

/-- The conditions are separated when the first involves only the end `a` and the second only the
end `b`: `α₀ y(a) + α₁ y'(a) = γ_a` and `β₀ y(b) + β₁ y'(b) = γ_b`, with `(α₀, α₁) ≠ (0, 0)` and
`(β₀, β₁) ≠ (0, 0)`. -/
@[book "def:bvp-separated"]
def IsSeparatedBook (B₁ B₂ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∃ α₀ α₁ : ℝ, (α₀, α₁) ≠ (0, 0) ∧ ∀ v, B₁ v = α₀ * v 0 + α₁ * v 1) ∧
    ∃ β₀ β₁ : ℝ, (β₀, β₁) ≠ (0, 0) ∧ ∀ v, B₂ v = β₀ * v 2 + β₁ * v 3

/-- If the homogeneous problem has a solution `z`, and the problem has a solution `y`, then
`y + c z` is a solution for each number `c`.

In Lean: the last part of the alternative.

Partial: Case 1, that the problem always has exactly one solution when the homogeneous problem has
only the solution `0`, is left out. The data without a solution in case 2 are left out too. -/
theorem bvp_alternative_book {p q g y z : ℝ → ℝ} {B₁ B₂ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {γ₁ γ₂ a b : ℝ}
    (hy : IsBVPSolBook p q g B₁ B₂ γ₁ γ₂ a b y) (hz : IsBVPSolBook p q 0 B₁ B₂ 0 0 a b z)
    (c : ℝ) : IsBVPSolBook p q g B₁ B₂ γ₁ γ₂ a b (fun t => y t + c * z t) := by
  obtain ⟨y', hy1, hy2, hy3, hy4⟩ := hy
  obtain ⟨z', hz1, hz2, hz3, hz4⟩ := hz
  have hv : ![y a + c * z a, y' a + c * z' a, y b + c * z b, y' b + c * z' b] =
      ![y a, y' a, y b, y' b] + c • ![z a, z' a, z b, z' b] := by
    ext i
    fin_cases i <;> simp
  refine ⟨fun t => y' t + c * z' t, fun t ht => (hy1 t ht).add ((hz1 t ht).const_mul c),
    fun t ht => ?_, ?_, ?_⟩
  · convert (hy2 t ht).add ((hz2 t ht).const_mul c) using 1
    simp only [Pi.zero_apply]
    ring
  · rw [hv, map_add, map_smul, hy3, hz3, smul_zero, add_zero]
  · rw [hv, map_add, map_smul, hy4, hz4, smul_zero, add_zero]

/-- Let `q` and `g` be continuous on `[a, b]`, and let `z ≠ 0` solve `z'' + q z = 0` with
`z(a) = z(b) = 0`. Then the problem `y'' + q y = g`, `y(a) = y(b) = 0` has a solution if and only
if `∫_a^b g z = 0`.

In Lean: the part "only if", for functions on `ℝ`. The function `y' z - y z'` has the derivative
`g z`.

Partial: The part "if", that the problem has a solution when the integral of `g z` is `0`, is left
out. -/
theorem bvp_solvability_book {q g y y' z z' : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (g t - q t * y t) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : ∀ t, HasDerivAt z' (-(q t * z t)) t)
    (hya : y a = 0) (hyb : y b = 0) (hza : z a = 0) (hzb : z b = 0) :
    ∫ t in a..b, g t * z t = 0 := by
  have hF : ∀ t, HasDerivAt (fun t => y' t * z t - y t * z' t) (g t * z t) t := by
    intro t
    convert ((hy' t).mul (hz t)).sub ((hy t).mul (hz' t)) using 1
    ring
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((hg.mul hzc).intervalIntegrable _ _)]
  simp [hya, hyb, hza, hzb]

/-! ### Green's functions -/

/-- Assume that the homogeneous problem `L y = 0` with homogeneous conditions has only the solution
`y = 0`. A Green's function of the problem is a continuous function `G` on `[a, b] × [a, b]` such
that for each continuous `g` the solution of `L y = g` with these conditions is
`y(t) = ∫_a^b G(t, s) g(s) ds`.

In Lean: the assumption on the homogeneous problem is not part of the definition. -/
@[book "def:bvp-green"]
def IsGreenFunctionBook (p q : ℝ → ℝ) (B₁ B₂ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ)
    (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b) ∧
    ∀ g : ℝ → ℝ, Continuous g →
      IsBVPSolBook p q g B₁ B₂ 0 0 a b (fun t => ∫ s in a..b, G t s * g s)

/-- The function `G(t, s) = u(min(t, s)) v(max(t, s)) / C` of the self-adjoint case. -/
noncomputable def greenMinMaxBook (u v : ℝ → ℝ) (C t s : ℝ) : ℝ :=
  u (min t s) * v (max t s) / C

/-- For `L` in self-adjoint form with separated conditions, the Green's function is
`G(t, s) = u(min(t, s)) v(max(t, s)) / C`. In particular `G(t, s) = G(s, t)`.

In Lean: the symmetry of the function `G` of this form.

Partial: That the Green's function has this form is left out. -/
theorem green_symmetric_book (u v : ℝ → ℝ) (C t s : ℝ) :
    greenMinMaxBook u v C t s = greenMinMaxBook u v C s t := by
  unfold greenMinMaxBook
  rw [min_comm, max_comm]

/-! ### Eigenvalue problems -/

/-- Let `L y = y'' + p y' + q y` with homogeneous conditions `B₁ y = B₂ y = 0` on `[a, b]`. The
number `λ` is an eigenvalue if `L y + λ y = 0`, `B₁ y = B₂ y = 0` has a solution `y ≠ 0`.

In Lean: `y ≠ 0` means that `y` is not zero at some point of `[a, b]`, and `L y + λ y = 0` is the
equation with the coefficient `q + λ`. -/
@[book "def:bvp-eigenvalue"]
def IsBVPEigenvalueBook (p q : ℝ → ℝ) (B₁ B₂ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (a b l : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, (∃ t ∈ Icc a b, y t ≠ 0) ∧ IsBVPSolBook p (fun t => q t + l) 0 B₁ B₂ 0 0 a b y

/-- On `[0, L]` with the Dirichlet conditions `y(0) = y(L) = 0`, the eigenvalues of `-y'' = λ y`
are `λ_n = (nπ/L)^2` for `n ≥ 1`, with the eigenfunctions `sin(nπt/L)`.

In Lean: each `λ_n` with `n ≥ 1` is an eigenvalue, with the eigenfunction `sin(nπt/L)`. The
Dirichlet conditions are the coordinate forms `0` and `2` on `ℝ^4`. -/
@[book "prop:bvp-dirichlet-eigen"]
theorem dirichlet_eigen_book {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    IsBVPEigenvalueBook 0 0 (LinearMap.proj 0) (LinearMap.proj 2) 0 L ((n * π / L) ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set ω := n * π / L with hω
  have hd : ∀ t, HasDerivAt (fun t => sin (ω * t)) (ω * cos (ω * t)) t := fun t => by
    convert ((hasDerivAt_id' t).const_mul ω).sin using 1
    ring
  have hd' : ∀ t, HasDerivAt (fun t => ω * cos (ω * t)) (-(ω ^ 2 * sin (ω * t))) t := fun t => by
    convert ((hasDerivAt_id' t).const_mul ω).cos.const_mul ω using 1
    ring
  have hmid : ω * (L / (2 * n)) = π / 2 := by
    rw [hω]
    field_simp
  have hne : sin (ω * (L / (2 * n))) ≠ 0 := by
    rw [hmid, sin_pi_div_two]
    exact one_ne_zero
  refine ⟨fun t => sin (ω * t), ⟨L / (2 * n), ⟨by positivity, div_le_self hL.le (by linarith)⟩,
    hne⟩, fun t => ω * cos (ω * t),
    fun t _ => (hd t).hasDerivWithinAt, fun t _ => ?_, ?_, ?_⟩
  · convert (hd' t).hasDerivWithinAt using 1
    simp only [Pi.zero_apply]
    ring
  · change sin (ω * 0) = 0
    rw [mul_zero, sin_zero]
  · change sin (ω * L) = 0
    rw [hω, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]

end Math3.N4
