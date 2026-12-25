/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.C4.Ch02ConvexFunctions
import Math3.C4.Ch04LagrangeDuality
import Math3.Core

/-!
# C4 Chapter 9: Interior point methods

This module states and proves results of Chapter 9 of the volume C4.

* The quadratic penalty, the exact `ℓ_1` penalty and the bound that makes it exact.
* The augmented Lagrangian and the dual ascent step of the multipliers.
* The logarithmic barrier, the central path and the gap on the central path.
* Self-concordant functions, the neighbourhood of the central path and semidefinite programs.

Not stated here: the routines of the chapter (the penalty method, the method of multipliers, the
barrier method, the short step and the primal-dual methods), the convergence of the penalty
method, the limit of its multipliers and its conditioning, the convexity of the barrier, the
existence of the central path, the count of the barrier method, the calculus of self-concordant
functions and the Newton method on them, the relaxed KKT system, the Newton step near the central
path, the theorem on the short step method, the duality of semidefinite programs, and the barrier
of the second-order cone.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Ipm

open Set Filter Topology Kkt
open scoped Matrix

section Penalty

variable {α : Type*} {m p : ℕ}

/-- **Definition (quadratic penalty function).** For `ρ > 0` the quadratic penalty function of
the problem is `P_ρ(x) = f(x) + (ρ/2) ‖h(x)‖²`. The quadratic penalty method minimizes `P_ρ` for
an increasing sequence of values of `ρ`, each time from the last minimizer. An inequality
`g_i(x) ≤ 0` adds the term `(ρ/2) max(0, g_i(x))²`.

In Lean: the problem is a `Kkt.Problem`, `‖h(x)‖²` is `∑ j, h_j(x)²`, and the terms of the
inequalities are part of `quadPenalty`. -/
@[book "def:ipm-quadratic-penalty"]
noncomputable def quadPenalty (P : Problem α m p) (ρ : ℝ) (x : α) : ℝ :=
  P.f x + ρ / 2 * (∑ j, P.h j x ^ 2 + ∑ i, max 0 (P.g i x) ^ 2)

/-- The quadratic penalty method.

In Lean: `ρ` is an increasing sequence of positive numbers and each `x_k` minimizes `P_{ρ_k}`;
the start point of each minimization is not modelled. -/
@[book "def:ipm-quadratic-penalty"]
def IsPenaltyRun (P : Problem α m p) (ρ : ℕ → ℝ) (x : ℕ → α) : Prop :=
  (∀ k, 0 < ρ k) ∧ StrictMono ρ ∧ ∀ k y, quadPenalty P (ρ k) (x k) ≤ quadPenalty P (ρ k) y

/-- **Definition (the `ℓ_1` penalty function).** The `ℓ_1` penalty function of the problem is
`f(x) + ρ (∑_j |h_j(x)| + ∑_i max(0, g_i(x)))`. It is an exact penalty function: a finite `ρ`
makes a solution of the problem a minimizer of it. -/
@[book "def:ipm-exact-penalty"]
def l1Penalty (P : Problem α m p) (ρ : ℝ) (x : α) : ℝ :=
  P.f x + ρ * (∑ j, |P.h j x| + ∑ i, max 0 (P.g i x))

/-- **Proposition (a finite penalty is exact).** Let `f` be convex, let `h(x) = Ax - b`, and let
`x*` minimize the Lagrange function `f + ⟨ν*, h⟩` with `h(x*) = 0`. If `ρ ≥ ‖ν*‖_∞`, then `x*`
minimizes `f + ρ ‖h‖_1`.

In Lean: `‖h(x)‖_1` is `∑ j, |h_j(x)|`, and `ρ ≥ ‖ν*‖_∞` is `|ν*_j| ≤ ρ` for each `j`. The
proof does not use that `f` is convex or that `h` is affine, so these hypotheses are left
out. -/
@[book "prop:ipm-exact-penalty"]
theorem exact_penalty_min {f : α → ℝ} {h : Fin p → α → ℝ} {nu : Fin p → ℝ} {xs : α}
    (hmin : ∀ x, f xs + ∑ j, nu j * h j xs ≤ f x + ∑ j, nu j * h j x)
    (hfeas : ∀ j, h j xs = 0) {ρ : ℝ} (hρ : ∀ j, |nu j| ≤ ρ) (x : α) :
    f xs + ρ * ∑ j, |h j xs| ≤ f x + ρ * ∑ j, |h j x| := by
  have hb : ∑ j, nu j * h j x ≤ ρ * ∑ j, |h j x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hρ j) (abs_nonneg _)
  have h1 := hmin x
  simp only [hfeas, mul_zero, abs_zero, Finset.sum_const_zero, add_zero] at h1 ⊢
  linarith

/-- **Proposition (a finite penalty is exact).** If `ρ > ‖ν*‖_∞`, then every minimizer of
`f + ρ ‖h‖_1` is feasible, and so it solves the problem.

In Lean: `x*` minimizes the Lagrange function `f + ⟨ν*, h⟩` and `h(x*) = 0`, `‖h(x)‖_1` is
`∑ j, |h_j(x)|`, and `ρ > ‖ν*‖_∞` is `|ν*_j| < ρ` for each `j`. The proof does not use that `f`
is convex or that `h` is affine, so these hypotheses are left out. -/
@[book "prop:ipm-exact-penalty"]
theorem exact_penalty_feasible {f : α → ℝ} {h : Fin p → α → ℝ} {nu : Fin p → ℝ} {xs : α}
    (hmin : ∀ x, f xs + ∑ j, nu j * h j xs ≤ f x + ∑ j, nu j * h j x)
    (hfeas : ∀ j, h j xs = 0) {ρ : ℝ} (hρ : ∀ j, |nu j| < ρ) {x : α}
    (hx : ∀ y, f x + ρ * ∑ j, |h j x| ≤ f y + ρ * ∑ j, |h j y|) :
    (∀ j, h j x = 0) ∧ ∀ y, (∀ j, h j y = 0) → f x ≤ f y := by
  have hb : ∑ j, nu j * h j x ≤ ∑ j, |nu j| * |h j x| :=
    Finset.sum_le_sum fun j _ => by
      rw [← abs_mul]
      exact le_abs_self _
  have h1 := hx xs
  have h2 := hmin x
  simp only [hfeas, mul_zero, abs_zero, Finset.sum_const_zero, add_zero] at h1 h2
  have e : ∑ j, (ρ - |nu j|) * |h j x| = ρ * ∑ j, |h j x| - ∑ j, |nu j| * |h j x| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j, (ρ - |nu j|) * |h j x| ≤ 0 := by
    rw [e]
    linarith
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (ρ - |nu j|) * |h j x| := fun j _ =>
    mul_nonneg (sub_nonneg.2 (hρ j).le) (abs_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (Finset.sum_nonneg hnn))
  have hfx : ∀ j, h j x = 0 := fun j => by
    rcases mul_eq_zero.1 (hz j (Finset.mem_univ j)) with h0 | h0
    · linarith [hρ j]
    · exact abs_eq_zero.1 h0
  refine ⟨hfx, fun y hy => ?_⟩
  have h3 := hx y
  simp only [hfx, hy, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at h3
  exact h3

/-- **Definition (augmented Lagrangian).** For the problem of minimizing `f(x)` subject to
`h(x) = 0`, the augmented Lagrangian with the penalty `ρ > 0` is
`L_ρ(x, ν) = f(x) + ⟨ν, h(x)⟩ + (ρ/2) ‖h(x)‖²`.

In Lean: `‖h(x)‖²` is `∑ j, h_j(x)²`; the condition `ρ > 0` is a hypothesis where the function
is used. -/
@[book "def:ipm-augmented-lagrangian"]
noncomputable def augLag (f : α → ℝ) (h : Fin p → α → ℝ) (ρ : ℝ) (x : α) (nu : Fin p → ℝ) : ℝ :=
  f x + ∑ j, nu j * h j x + ρ / 2 * ∑ j, h j x ^ 2

/-- The dual function `d_ρ(ν) = inf_x L_ρ(x, ν)` of the augmented Lagrangian, in `EReal`. -/
noncomputable def augDual (f : α → ℝ) (h : Fin p → α → ℝ) (ρ : ℝ) (nu : Fin p → ℝ) : EReal :=
  ⨅ x, (augLag f h ρ x nu : EReal)

/-- **Proposition (the update is a step of dual ascent).** If `x_ν` minimizes `L_ρ(·, ν)`, then
for every `ν'`, `d_ρ(ν') ≤ d_ρ(ν) + ⟨h(x_ν), ν' - ν⟩`. So `h(x_ν)` is a supergradient of the
concave function `d_ρ` at `ν`, and the update `ν_+ = ν + ρ h(x_ν)` is a step of length `ρ` along
it.

In Lean: `d_ρ` is `augDual f h ρ`, with values in `EReal`. -/
@[book "prop:ipm-multipliers-dual-ascent"]
theorem augDual_le {f : α → ℝ} {h : Fin p → α → ℝ} {ρ : ℝ} {nu : Fin p → ℝ} {xν : α}
    (hmin : ∀ x, augLag f h ρ xν nu ≤ augLag f h ρ x nu) (nu' : Fin p → ℝ) :
    augDual f h ρ nu' ≤
      augDual f h ρ nu + ((∑ j, h j xν * (nu' j - nu j) : ℝ) : EReal) := by
  have hd : augDual f h ρ nu = (augLag f h ρ xν nu : EReal) := by
    unfold augDual
    exact le_antisymm (iInf_le _ xν) (le_iInf fun x => EReal.coe_le_coe_iff.2 (hmin x))
  rw [hd, ← EReal.coe_add]
  unfold augDual
  refine (iInf_le _ xν).trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
  have e : ∑ j, h j xν * (nu' j - nu j) = ∑ j, nu' j * h j xν - ∑ j, nu j * h j xν := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  unfold augLag
  ring

end Penalty

section Barrier

variable {E : Type*} {m : ℕ}

/-- The strictly feasible set `D° = {x : g_i(x) < 0 for all i}`. -/
def strictFeas (g : Fin m → E → ℝ) : Set E :=
  {x | ∀ i, g i x < 0}

/-- The barrier `-∑_i log(-g_i(x))` as a real function; it is the barrier on `D°`. -/
noncomputable def barrier (g : Fin m → E → ℝ) (x : E) : ℝ :=
  -∑ i, Real.log (-g i x)

open scoped Classical in
/-- **Definition (logarithmic barrier).** The logarithmic barrier of the constraints is
`φ(x) = -∑_{i=1}^m log(-g_i(x))` for `x ∈ D°`, and `φ(x) = +∞` for other `x`.

In Lean: `φ` takes values in `EReal`, and `D°` is `strictFeas g`. -/
@[book "def:ipm-log-barrier"]
noncomputable def logBarrier (g : Fin m → E → ℝ) (x : E) : EReal :=
  if x ∈ strictFeas g then (barrier g x : EReal) else ⊤

/-- **Definition (logarithmic barrier).** For a polyhedron `Ax ≤ b` with the rows `a_iᵀ` of `A`,
the barrier is `φ(x) = -∑_i log(b_i - a_iᵀ x)`.

In Lean: the constraints are `g_i(x) = a_iᵀ x - b_i`, and `polyBarrier_eq` gives the formula. -/
@[book "def:ipm-log-barrier"]
noncomputable def polyBarrier {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : EReal :=
  logBarrier (fun i y => (A *ᵥ y) i - b i) x

/-- The barrier of a polyhedron on its interior. -/
theorem polyBarrier_eq {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, (A *ᵥ x) i < b i) :
    polyBarrier A b x = ((-∑ i, Real.log (b i - (A *ᵥ x) i) : ℝ) : EReal) := by
  have hx' : x ∈ strictFeas (fun i (y : Fin n → ℝ) => (A *ᵥ y) i - b i) := fun i =>
    sub_neg.2 (hx i)
  unfold polyBarrier logBarrier
  rw [ite_eq_left hx', barrier]
  simp only [neg_sub]

/-- **Definition (central path).** For `t > 0` let `x*(t)` be the minimizer of `t f + φ`, when
it exists and is unique. The curve `t ↦ x*(t)` is the central path of the problem.

In Lean: `IsCentral f g t x` says that `x` is the unique minimizer of `t f + φ`; since `φ = +∞`
outside `D°`, this is a statement about the points of `D°`. -/
@[book "def:ipm-central-path"]
def IsCentral (f : E → ℝ) (g : Fin m → E → ℝ) (t : ℝ) (x : E) : Prop :=
  x ∈ strictFeas g ∧
    ∀ y ∈ strictFeas g, y ≠ x → t * f x + barrier g x < t * f y + barrier g y

/-- **Definition (central path).** The minimizer of `φ`, when it exists, is the analytic centre
of `D°`. -/
@[book "def:ipm-central-path"]
def IsAnalyticCentre (g : Fin m → E → ℝ) (x : E) : Prop :=
  x ∈ strictFeas g ∧ ∀ y ∈ strictFeas g, barrier g x ≤ barrier g y

/-- The problem with the objective `f`, the constraints `g_i(x) ≤ 0` and no equality
constraints. -/
def ineqProblem (f : E → ℝ) (g : Fin m → E → ℝ) : Problem E m 0 where
  f := f
  g := g
  h := fun j => Fin.elim0 j

/-- The multipliers `λ_i*(t) = -1 / (t g_i(x))` of a point `x` of the central path. -/
noncomputable def centralMult (g : Fin m → E → ℝ) (t : ℝ) (x : E) (i : Fin m) : ℝ :=
  -1 / (t * g i x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem (the gap on the central path).** Let `f` and `g_i` be convex and differentiable,
and let `x*(t)` minimize `t f + φ`. Put `λ_i*(t) = -1 / (t g_i(x*(t)))`. Then `λ*(t) > 0`, its
value of the dual function is `q(λ*(t)) = f(x*(t)) - m/t`, and `f(x*(t)) - p* ≤ m/t`.

In Lean: `x*(t)` is a point `xs ∈ D°` with `t f(xs) + φ(xs) ≤ t f(y) + φ(y)` for all `y ∈ D°`,
the domain of the problem is the whole space, `q` is `Ldual.dualFn`, and the last claim is
`f(x*(t)) - m/t ≤ p*` in `EReal`. -/
@[book "thm:ipm-central-path-gap"]
theorem central_gap {f : E → ℝ} {g : Fin m → E → ℝ} (hf : ConvexOn ℝ univ f)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hfd : Differentiable ℝ f)
    (hgd : ∀ i, Differentiable ℝ (g i)) {t : ℝ} (ht : 0 < t) {xs : E}
    (hxs : xs ∈ strictFeas g)
    (hmin : ∀ y ∈ strictFeas g, t * f xs + barrier g xs ≤ t * f y + barrier g y) :
    (∀ i, 0 < centralMult g t xs i) ∧
      Ldual.dualFn (ineqProblem f g) univ (centralMult g t xs) 0 =
        ((f xs - (m : ℝ) / t : ℝ) : EReal) ∧
      ((f xs - (m : ℝ) / t : ℝ) : EReal) ≤ Ldual.primalVal (ineqProblem f g) univ := by
  have hpos : ∀ i, 0 < centralMult g t xs i := fun i =>
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg ht (hxs i))
  -- the derivative of the barrier
  have hlog : ∀ i, HasFDerivAt (fun y => Real.log (-g i y))
      ((g i xs)⁻¹ • fderiv ℝ (g i) xs) xs := fun i => by
    have h := ((hgd i xs).hasFDerivAt.neg).log (neg_ne_zero.mpr (hxs i).ne)
    simpa only [Pi.neg_apply, inv_neg, neg_smul_neg] using h
  have hbar : HasFDerivAt (barrier g) (-∑ i, (g i xs)⁻¹ • fderiv ℝ (g i) xs) xs :=
    (HasFDerivAt.fun_sum fun i _ => hlog i).neg
  have htf : HasFDerivAt (fun y => t * f y + barrier g y)
      (t • fderiv ℝ f xs + -∑ i, (g i xs)⁻¹ • fderiv ℝ (g i) xs) xs :=
    ((hfd xs).hasFDerivAt.const_mul t).add hbar
  have hloc : IsLocalMin (fun y => t * f y + barrier g y) xs :=
    (Filter.eventually_all.2 fun i =>
      (hgd i).continuous.continuousAt.eventually_lt continuousAt_const (hxs i)).mono
      fun y hy => hmin y hy
  have hzero := hloc.hasFDerivAt_eq_zero htf
  -- the derivative of the Lagrange function vanishes at `xs`
  have hL0 : fderiv ℝ f xs + ∑ i, centralMult g t xs i • fderiv ℝ (g i) xs = 0 := by
    have e : ∀ i, centralMult g t xs i • fderiv ℝ (g i) xs =
        t⁻¹ • -((g i xs)⁻¹ • fderiv ℝ (g i) xs) := fun i => by
      rw [smul_neg, smul_smul, ← neg_smul]
      congr 1
      unfold centralMult
      rw [neg_div, one_div, mul_inv]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.smul_sum, Finset.sum_neg_distrib]
    calc fderiv ℝ f xs + t⁻¹ • -∑ i, (g i xs)⁻¹ • fderiv ℝ (g i) xs
        = t⁻¹ • (t • fderiv ℝ f xs + -∑ i, (g i xs)⁻¹ • fderiv ℝ (g i) xs) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = 0 := by rw [hzero, smul_zero]
  -- so `xs` minimizes the Lagrange function
  have hlow : ∀ y, f xs + ∑ i, centralMult g t xs i * g i xs ≤
      f y + ∑ i, centralMult g t xs i * g i y := fun y => by
    have h1 := Cvxf.fderiv_le_of_convexOn hf (mem_univ xs) (mem_univ y) (hfd xs)
    have h2 : ∀ i ∈ Finset.univ, centralMult g t xs i * (g i xs + fderiv ℝ (g i) xs (y - xs)) ≤
        centralMult g t xs i * g i y := fun i _ =>
      mul_le_mul_of_nonneg_left
        (Cvxf.fderiv_le_of_convexOn (hg i) (mem_univ xs) (mem_univ y) (hgd i xs)) (hpos i).le
    have h3 := Finset.sum_le_sum h2
    have h0 := congrArg (fun T => T (y - xs)) hL0
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      _root_.zero_apply] at h0
    simp only [mul_add, Finset.sum_add_distrib] at h3
    linarith
  have hlag : ∀ x, (ineqProblem f g).lagrangian (centralMult g t xs) 0 x =
      f x + ∑ i, centralMult g t xs i * g i x := fun x => by
    simp only [Problem.lagrangian, ineqProblem, Fin.sum_univ_zero, add_zero]
  have hval : f xs + ∑ i, centralMult g t xs i * g i xs = f xs - (m : ℝ) / t := by
    have hterm : ∀ i, centralMult g t xs i * g i xs = -(1 / t) := fun i => by
      unfold centralMult
      have := (hxs i).ne
      have := ht.ne'
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdual : Ldual.dualFn (ineqProblem f g) univ (centralMult g t xs) 0 =
      ((f xs - (m : ℝ) / t : ℝ) : EReal) := by
    rw [← hval]
    refine le_antisymm ((Ldual.dualFn_le_lagrangian _ univ (mem_univ xs)).trans_eq ?_) ?_
    · rw [hlag]
    · unfold Ldual.dualFn
      refine le_iInf₂ fun x _ => ?_
      rw [hlag]
      exact EReal.coe_le_coe_iff.2 (hlow x)
  refine ⟨hpos, hdual, ?_⟩
  unfold Ldual.primalVal
  refine le_iInf₂ fun x hx => ?_
  rw [← hdual]
  exact Ldual.dualFn_le _ _ (fun i => (hpos i).le) 0 hx

end Barrier

section SelfConcordant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition (self-concordant function).** Let `f` be convex and of class `C³` on an open
convex set `D ⊆ ℝ^n`. Then `f` is self-concordant if for every `x ∈ D` and `v ∈ ℝ^n` the
function `ϕ(s) = f(x + sv)` satisfies `|ϕ'''(s)| ≤ 2 ϕ''(s)^{3/2}` for all `s` with
`x + sv ∈ D`.

In Lean: `ℝ^n` is a real normed space `E`, the derivatives of `ϕ` are `iteratedDeriv`, and the
power `3/2` is `Real.rpow`. -/
@[book "def:ipm-self-concordant"]
def IsSelfConcordant (D : Set E) (f : E → ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ ConvexOn ℝ D f ∧ ContDiffOn ℝ 3 f D ∧
    ∀ x ∈ D, ∀ v : E, ∀ s : ℝ, x + s • v ∈ D →
      |iteratedDeriv 3 (fun r : ℝ => f (x + r • v)) s| ≤
        2 * iteratedDeriv 2 (fun r : ℝ => f (x + r • v)) s ^ (3 / 2 : ℝ)

end SelfConcordant

section Neighbourhood

variable {m n : ℕ}

/-- The duality measure `μ = ⟨x, s⟩ / n`. -/
noncomputable def dualityMeasure (x s : Fin n → ℝ) : ℝ :=
  (x ⬝ᵥ s) / n

/-- **Definition (the neighbourhood of the central path).** For `θ ∈ (0, 1)` the neighbourhood
`N_2(θ)` is the set of triples `(x, y, s)` with `Ax = b`, `Aᵀ y + s = c`, `x > 0`, `s > 0` and
`‖XSe - μe‖ ≤ θ μ`, where `μ = ⟨x, s⟩ / n` and `S = diag(s)`.

In Lean: `XSe - μe` is the vector with the entries `x_i s_i - μ`, its norm is the Euclidean
norm, and the condition on `θ` is a hypothesis where the set is used. -/
@[book "def:ipm-neighbourhood"]
def nbhd2 (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :=
  {z | A *ᵥ z.1 = b ∧ Aᵀ *ᵥ z.2.1 + z.2.2 = c ∧ (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2.2 i) ∧
    Real.sqrt (∑ i, (z.1 i * z.2.2 i - dualityMeasure z.1 z.2.2) ^ 2) ≤
      θ * dualityMeasure z.1 z.2.2}

end Neighbourhood

section SDP

variable {m n : ℕ}

/-- **Definition (semidefinite program).** Let `C, A_1, …, A_m ∈ S^n` and `b ∈ ℝ^m`, with
`⟨X, Y⟩ = tr(XY)`. A semidefinite program is the problem "minimize `⟨C, X⟩` subject to
`⟨A_i, X⟩ = b_i` (`i = 1, …, m`) and `X ⪰ 0`", and its dual is "maximize `⟨b, y⟩` subject to
`S = C - ∑_i y_i A_i ⪰ 0`".

In Lean: the data are a structure; the symmetry of `C` and `A_i` is the field `symm`, and
`X ⪰ 0` is `Matrix.PosSemidef`. -/
@[book "def:ipm-sdp"]
structure SDP (m n : ℕ) where
  /-- The cost matrix `C`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- The constraint matrices `A_i`. -/
  A : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- The right side `b`. -/
  b : Fin m → ℝ
  /-- The matrices `C` and `A_i` are symmetric. -/
  symm : C.IsSymm ∧ ∀ i, (A i).IsSymm

namespace SDP

variable (S : SDP m n)

/-- The objective `⟨C, X⟩ = tr(CX)` of the primal problem. -/
def obj (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (S.C * X).trace

/-- The feasible set of the primal problem: `tr(A_i X) = b_i` and `X ⪰ 0`. -/
@[book "def:ipm-sdp"]
def feasible : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | (∀ i, (S.A i * X).trace = S.b i) ∧ X.PosSemidef}

/-- The slack `S = C - ∑_i y_i A_i` of the dual problem. -/
def slack (y : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S.C - ∑ i, y i • S.A i

/-- The feasible set of the dual problem: `C - ∑_i y_i A_i ⪰ 0`. -/
@[book "def:ipm-sdp"]
def dualFeasible : Set (Fin m → ℝ) :=
  {y | (S.slack y).PosSemidef}

/-- The optimal value of the primal problem, in `EReal`. -/
noncomputable def primalVal : EReal :=
  ⨅ X ∈ S.feasible, (S.obj X : EReal)

/-- The optimal value of the dual problem, in `EReal`. -/
noncomputable def dualVal : EReal :=
  ⨆ y ∈ S.dualFeasible, ((S.b ⬝ᵥ y : ℝ) : EReal)

end SDP

end SDP

end Math3.C4.Ipm
