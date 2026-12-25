/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Math3.C4.Ch02ConvexFunctions
import Math3.C4.Ch06GradientDescent
import Math3.Core

/-!
# C4 Chapter 12: Nonconvex optimization

This module states and proves results of Chapter 12 of the volume C4.

* ε-stationary points, the rate of gradient descent towards them and its limit points.
* The Polyak-Łojasiewicz inequality, strongly convex functions and the linear rate.
* Second-order stationary points, strict saddle points and benign functions.
* The sawtooth of Piyavskii's algorithm and the algorithm itself.

Not stated here: the routines of the chapter, the PL examples, the strict saddle example, the
measure zero result for saddle points, perturbed gradient descent, the Newton method at a
saddle, the hardness of local minimization, the count of Piyavskii's algorithm, the lower bound
in high dimension, the landscape of the Rayleigh quotient and the Baldi-Hornik theorem.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Ncvx

open Set Filter Topology
open scoped RealInnerProductSpace Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

section Stationary

/-- **Definition (ε-stationary point).** Let `f : ℝ^n → ℝ` be differentiable and let `ε > 0`.
A point `x` is an ε-stationary point of `f` if `‖∇f(x)‖ ≤ ε`.

In Lean: `ℝ^n` is a real Hilbert space `F`, and `∇f(x)` is Mathlib's `gradient`. -/
@[book "def:ncvx-eps-stationary"]
def IsEpsStationary (f : F → ℝ) (ε : ℝ) (x : F) : Prop :=
  ‖∇ f x‖ ≤ ε

/-- The sum of the one step bounds of gradient descent with the fixed step `t`. -/
theorem gd_sum {f : F → ℝ} {L t : ℝ} (hf : Cvxf.IsLSmooth L f) {x : ℕ → F}
    (hx : ∀ j, x (j + 1) = x j - t • ∇ f (x j)) (k : ℕ) :
    t * (1 - L * t / 2) * ∑ j ∈ Finset.range k, ‖∇ f (x j)‖ ^ 2 ≤ f (x 0) - f (x k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := Gdes.one_step hf (x k) t
    rw [← hx k] at h1
    linarith

/-- From `0 < t < 2/L` follow `L > 0` and `t (1 - L t / 2) > 0`. -/
theorem step_pos {L t : ℝ} (ht : 0 < t) (htL : t < 2 / L) : 0 < L ∧ 0 < t * (1 - L * t / 2) := by
  have hL : 0 < L := by
    rcases div_pos_iff.1 (ht.trans htL) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · norm_num at h
  have hLt : L * t < 2 := by
    rw [lt_div_iff₀ hL] at htL
    linarith [mul_comm L t]
  exact ⟨hL, mul_pos ht (by linarith)⟩

/-- **Theorem (gradient descent finds ε-stationary points).** Let `f` be L-smooth and bounded
below. Let `x_{k+1} = x_k - t ∇f(x_k)` with a fixed step `0 < t < 2/L`. Then for each `k ≥ 1`
`min_{0 ≤ j < k} ‖∇f(x_j)‖² ≤ (f(x_0) - f_inf) / (k t (1 - L t / 2))`.

In Lean: `f_inf = inf f`, and the bound on the minimum is given by an index `j < k` that meets
it. -/
@[book "thm:ncvx-gd-stationary"]
theorem gd_stationary {f : F → ℝ} {L t : ℝ} (hf : Cvxf.IsLSmooth L f) (hb : BddBelow (range f))
    (ht : 0 < t) (htL : t < 2 / L) (x₀ : F) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j < k, ‖∇ f (Gdes.gdSeq f (fun _ => t) x₀ j)‖ ^ 2 ≤
      (f x₀ - ⨅ y, f y) / (k * t * (1 - L * t / 2)) := by
  set x := Gdes.gdSeq f (fun _ => t) x₀
  have hx : ∀ j, x (j + 1) = x j - t • ∇ f (x j) := fun j => rfl
  have h0 : f (x 0) = f x₀ := rfl
  have hc := (step_pos ht htL).2
  have hinf : f x₀ - f (x k) ≤ f x₀ - ⨅ y, f y := by linarith [ciInf_le hb (x k)]
  have hS : ∑ j ∈ Finset.range k, ‖∇ f (x j)‖ ^ 2 ≤
      (f x₀ - ⨅ y, f y) / (t * (1 - L * t / 2)) :=
    (le_div_iff₀ hc).2 (by linarith [gd_sum hf hx k])
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hconst : ∑ _j ∈ Finset.range k, (f x₀ - ⨅ y, f y) / (k * t * (1 - L * t / 2)) =
      (f x₀ - ⨅ y, f y) / (t * (1 - L * t / 2)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc (k : ℝ), mul_div_assoc',
      mul_div_mul_left _ _ hk'.ne']
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne (hS.trans_eq hconst.symm)
  exact ⟨j, Finset.mem_range.1 hj, hle⟩

/-- **Theorem (gradient descent finds ε-stationary points), the step `1/L`.** With `t = 1/L`,
the right side is `2L(f(x_0) - f_inf)/k`. Then for each `ε > 0` some index
`j ≤ 2L(f(x_0) - f_inf)/ε²` has `‖∇f(x_j)‖ ≤ ε`.

In Lean: `L > 0`, `f_inf = inf f`, and the two parts are given in this order. -/
@[book "thm:ncvx-gd-stationary"]
theorem gd_stationary_inv {f : F → ℝ} {L : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L)
    (hb : BddBelow (range f)) (x₀ : F) :
    (∀ k : ℕ, (f x₀ - ⨅ y, f y) / (k * (1 / L) * (1 - L * (1 / L) / 2)) =
      2 * L * (f x₀ - ⨅ y, f y) / k) ∧
    ∀ ε > 0, ∃ j : ℕ, (j : ℝ) ≤ 2 * L * (f x₀ - ⨅ y, f y) / ε ^ 2 ∧
      ‖∇ f (Gdes.gdSeq f (fun _ => 1 / L) x₀ j)‖ ≤ ε := by
  refine ⟨fun k => ?_, fun ε hε => ?_⟩
  · rw [mul_one_div_cancel hL.ne']
    have e : (k : ℝ) * (1 / L) * (1 - 1 / 2) = k / (2 * L) := by ring
    rw [e, div_div_eq_mul_div]
    ring
  · have hA : 0 ≤ f x₀ - ⨅ y, f y := sub_nonneg.2 (ciInf_le hb x₀)
    obtain ⟨N, hN⟩ : ∃ N, N = 2 * L * (f x₀ - ⨅ y, f y) / ε ^ 2 := ⟨_, rfl⟩
    rw [← hN]
    have hN0 : 0 ≤ N := by
      rw [hN]
      exact div_nonneg (mul_nonneg (by linarith) hA) (by positivity)
    obtain ⟨j, hj, hle⟩ := (Gdes.nonconvex_rate hf hL hb x₀).1 (⌊N⌋₊ + 1) (by omega)
    have hk' : (0 : ℝ) < ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hNk : N ≤ ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one N).le
    refine ⟨j, ?_, ?_⟩
    · have hj' : j ≤ ⌊N⌋₊ := by omega
      exact (Nat.cast_le.2 hj').trans (Nat.floor_le hN0)
    · have e : 2 * L * (f x₀ - ⨅ y, f y) = N * ε ^ 2 := by
        rw [hN, div_mul_cancel₀ _ (pow_pos hε 2).ne']
      have h5 := mul_le_mul_of_nonneg_right hNk (sq_nonneg ε)
      have h3 : 2 * L * (f x₀ - ⨅ y, f y) / ((⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ ε ^ 2 :=
        (div_le_iff₀ hk').2 (by rw [mul_comm (ε ^ 2)]; linarith)
      exact (sq_le_sq₀ (norm_nonneg _) hε.le).1 (hle.trans h3)

/-- **Proposition (limit points are critical).** Let `f` be L-smooth and bounded below, and let
`0 < t < 2/L`. Every limit point of the iterates of gradient descent with the step `t` is a
critical point of `f`.

In Lean: a limit point is the limit of a subsequence `x_{φ(k)}`, and a critical point is a
point where the gradient is `0`. -/
@[book "prop:ncvx-limit-points"]
theorem limit_points {f : F → ℝ} {L t : ℝ} (hf : Cvxf.IsLSmooth L f) (hb : BddBelow (range f))
    (ht : 0 < t) (htL : t < 2 / L) (x₀ : F) {xbar : F} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => Gdes.gdSeq f (fun _ => t) x₀ (φ k)) atTop (𝓝 xbar)) :
    ∇ f xbar = 0 := by
  set x := Gdes.gdSeq f (fun _ => t) x₀
  have hx : ∀ j, x (j + 1) = x j - t • ∇ f (x j) := fun j => rfl
  have h0 : f (x 0) = f x₀ := rfl
  have hc := (step_pos ht htL).2
  have hle : ∀ k, ∑ j ∈ Finset.range k, ‖∇ f (x j)‖ ^ 2 ≤
      (f x₀ - ⨅ y, f y) / (t * (1 - L * t / 2)) := fun k =>
    (le_div_iff₀ hc).2 (by linarith [gd_sum hf hx k, ciInf_le hb (x k)])
  have hS : Summable fun j => ‖∇ f (x j)‖ ^ 2 :=
    summable_of_sum_range_le (fun j => by positivity) hle
  have h1 := (Real.continuous_sqrt.tendsto 0).comp hS.tendsto_atTop_zero
  rw [Real.sqrt_zero] at h1
  have hg : Tendsto (fun j => ∇ f (x j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)
  have hsub : Tendsto (fun k => ∇ f (x (φ k))) atTop (𝓝 0) := hg.comp hφ.tendsto_atTop
  have hd := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul L
  rw [mul_zero] at hd
  have hcont : Tendsto (fun k => ∇ f (x (φ k))) atTop (𝓝 (∇ f xbar)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hd)
    rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hf.2 _ _
  exact tendsto_nhds_unique hcont hsub

end Stationary

section PL

/-- **Definition (Polyak-Łojasiewicz inequality).** Let `f : ℝ^n → ℝ` be differentiable and
bounded below, with `f_inf = inf f`, and let `μ > 0`. The function `f` satisfies the
Polyak-Łojasiewicz inequality with the constant `μ` if
`(1/2) ‖∇f(x)‖² ≥ μ (f(x) - f_inf)` for all `x`.

In Lean: `ℝ^n` is a real Hilbert space `F`, and the conditions on `f` and `μ` are part of the
definition. -/
@[book "def:ncvx-pl"]
def IsPL (f : F → ℝ) (μ : ℝ) : Prop :=
  Differentiable ℝ f ∧ BddBelow (range f) ∧ 0 < μ ∧
    ∀ x, μ * (f x - ⨅ y, f y) ≤ 1 / 2 * ‖∇ f x‖ ^ 2

/-- **Proposition (strongly convex functions).** A differentiable function that is μ-strongly
convex satisfies the PL inequality with the constant `μ`.

In Lean: `μ > 0`, and strong convexity is `Cvxf.IsStronglyConvex univ μ f`. -/
@[book "prop:ncvx-strongly-convex-pl"]
theorem strongly_convex_pl {f : F → ℝ} {μ : ℝ} (hf : Cvxf.IsStronglyConvex univ μ f)
    (hd : Differentiable ℝ f) (hμ : 0 < μ) : IsPL f μ := by
  have hlow : ∀ x y, f x - ‖∇ f x‖ ^ 2 / (2 * μ) ≤ f y := fun x y => by
    have h := Gdes.gap_le_grad hf hd hμ y x
    have h2 : f x - f y ≤ ‖∇ f x‖ ^ 2 / (2 * μ) :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * μ)).2 (by linarith)
    linarith
  have hb : BddBelow (range f) := ⟨f 0 - ‖∇ f 0‖ ^ 2 / (2 * μ), by
    rintro _ ⟨y, rfl⟩
    exact hlow 0 y⟩
  refine ⟨hd, hb, hμ, fun x => ?_⟩
  have h1 : f x - ‖∇ f x‖ ^ 2 / (2 * μ) ≤ ⨅ y, f y := le_ciInf (hlow x)
  have h2 : f x - ⨅ y, f y ≤ ‖∇ f x‖ ^ 2 / (2 * μ) := by linarith
  have e : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  calc μ * (f x - ⨅ y, f y) ≤ μ * (‖∇ f x‖ ^ 2 / (2 * μ)) := mul_le_mul_of_nonneg_left h2 hμ.le
    _ = 1 / 2 * ‖∇ f x‖ ^ 2 := by linear_combination (1 / 2 * ‖∇ f x‖ ^ 2) * e

/-- **Theorem (linear rate under the PL inequality).** Let `f` be L-smooth and satisfy the PL
inequality with the constant `μ`. Gradient descent with the step `t = 1/L` satisfies
`f(x_k) - f_inf ≤ (1 - μ/L)^k (f(x_0) - f_inf)`. The iterates converge to a global minimizer
`x̄` of `f`, and `‖x_k - x̄‖ ≤ C q^k` with `q = √(1 - μ/L)` and a constant `C`.

In Lean: `L > 0` and `f_inf = inf f`.

Partial: The convergence of the iterates to a global minimizer with the bound `C q^k` is left
out. Only the linear rate for the values is proved. -/
@[book "thm:ncvx-pl-linear"]
theorem pl_linear {f : F → ℝ} {L μ : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L) (hpl : IsPL f μ)
    (x₀ : F) (k : ℕ) :
    f (Gdes.gdSeq f (fun _ => 1 / L) x₀ k) - ⨅ y, f y ≤ (1 - μ / L) ^ k * (f x₀ - ⨅ y, f y) := by
  obtain ⟨_, hb, _, hpl⟩ := hpl
  set x := Gdes.gdSeq f (fun _ => 1 / L) x₀
  set m := ⨅ y, f y
  have hstep : ∀ j, f (x (j + 1)) ≤ f (x j) - ‖∇ f (x j)‖ ^ 2 / (2 * L) := fun j =>
    Gdes.step_inv hf hL (x j)
  have hm : ∀ j, m ≤ f (x j) := fun j => ciInf_le hb (x j)
  have hrec : ∀ j, f (x (j + 1)) - m ≤ (1 - μ / L) * (f (x j) - m) := fun j => by
    have h0 := div_le_div_of_nonneg_right (hpl (x j)) hL.le
    have h1 : μ / L * (f (x j) - m) ≤ ‖∇ f (x j)‖ ^ 2 / (2 * L) :=
      calc μ / L * (f (x j) - m) = μ * (f (x j) - m) / L := by ring
        _ ≤ 1 / 2 * ‖∇ f (x j)‖ ^ 2 / L := h0
        _ = ‖∇ f (x j)‖ ^ 2 / (2 * L) := by ring
    linarith [hstep j]
  have hdec : ∀ j, f (x j) ≤ f x₀ := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have : 0 ≤ ‖∇ f (x j)‖ ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by linarith)
      linarith [hstep j]
  rcases (sub_nonneg.2 (hm 0)).eq_or_lt with h0 | h0
  · have h0' : f x₀ - m = 0 := h0.symm
    rw [h0', mul_zero]
    linarith [hdec k]
  · have h0' : 0 < f x₀ - m := h0
    have s0 : f (x 1) ≤ f x₀ - ‖∇ f x₀‖ ^ 2 / (2 * L) := hstep 0
    have g1 : ‖∇ f x₀‖ ^ 2 ≤ (f x₀ - m) * (2 * L) :=
      (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * L)).1 (by linarith [hm 1])
    have g0 : μ * (f x₀ - m) ≤ L * (f x₀ - m) := by linarith [hpl x₀]
    have hμL : μ ≤ L := le_of_mul_le_mul_right g0 h0'
    have hq : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL).2 hμL)
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_rfl
    | succ k ih =>
      calc f (x (k + 1)) - m ≤ (1 - μ / L) * (f (x k) - m) := hrec k
        _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (f x₀ - m)) := mul_le_mul_of_nonneg_left ih hq
        _ = (1 - μ / L) ^ (k + 1) * (f x₀ - m) := by ring

end PL

section SecondOrder

/-- **Definition (second-order stationary point).** Let `f : ℝ^n → ℝ` be of class `C²`. A
point `x` is a second-order stationary point of `f` if `∇f(x) = 0` and
`λ_min(∇²f(x)) ≥ 0`.

In Lean: `ℝ^n` is a real Hilbert space `F`, the Hessian is the second derivative
`fderiv ℝ (fderiv ℝ f) x`, and `λ_min(∇²f(x)) ≥ c` is the bound `∇²f(x)(v, v) ≥ c ‖v‖²` for
all `v`, the form of the least eigenvalue by the Rayleigh quotient. -/
@[book "def:ncvx-second-order-stationary"]
def IsSecondOrderStationary (f : F → ℝ) (x : F) : Prop :=
  ∇ f x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v

/-- **Definition (second-order stationary point).** Let the Hessian be Lipschitz with the
constant `ρ`.

In Lean: the second derivative is Lipschitz with the constant `ρ` for the operator norm. -/
@[book "def:ncvx-second-order-stationary"]
def IsHessLipschitz (f : F → ℝ) (ρ : ℝ) : Prop :=
  ∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ ρ * ‖x - y‖

/-- **Definition (second-order stationary point).** Let `ε > 0`. A point `x` is an
ε-second-order stationary point if `‖∇f(x)‖ ≤ ε` and `λ_min(∇²f(x)) ≥ -√(ρ ε)`.

In Lean: the bound on the least eigenvalue is the bound
`∇²f(x)(v, v) ≥ -√(ρ ε) ‖v‖²` for all `v`. -/
@[book "def:ncvx-second-order-stationary"]
def IsEpsSecondOrderStationary (f : F → ℝ) (ρ ε : ℝ) (x : F) : Prop :=
  ‖∇ f x‖ ≤ ε ∧ ∀ v, -Real.sqrt (ρ * ε) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v

/-- **Definition (strict saddle point).** Let `f` be of class `C²`. A critical point `x` of `f`
is a strict saddle point if `λ_min(∇²f(x)) < 0`.

In Lean: `λ_min(∇²f(x)) < 0` says that `∇²f(x)(v, v) < 0` for some direction `v`. -/
@[book "def:ncvx-strict-saddle"]
def IsStrictSaddle (f : F → ℝ) (x : F) : Prop :=
  ∇ f x = 0 ∧ ∃ v, fderiv ℝ (fderiv ℝ f) x v v < 0

/-- **Definition (benign function).** A function `f : ℝ^n → ℝ` of class `C²` is a benign
function if every local minimizer of `f` is a global minimizer and every other critical point
of `f` is a strict saddle point.

In Lean: `ℝ^n` is a real Hilbert space `F`. -/
@[book "def:ncvx-benign"]
def IsBenign (f : F → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, IsLocalMin f x → ∀ y, f x ≤ f y) ∧
    ∀ x, ∇ f x = 0 → ¬ IsLocalMin f x → IsStrictSaddle f x

end SecondOrder

section Piyavskii

/-- **Definition (Piyavskii's algorithm).** Let `f` be L-Lipschitz on `[a, b]`, and let
`x_1, …, x_k` be points of `[a, b]`. The sawtooth of these points is
`ℓ_k(x) = max_{1 ≤ i ≤ k} (f(x_i) - L |x - x_i|) ≤ f(x)`.

In Lean: `sawtooth f L x k` is the sawtooth of the points `x_0, …, x_k` of a sequence, and
`sawtooth_le` gives the bound `ℓ_k(x) ≤ f(x)`. -/
@[book "def:ncvx-piyavskii"]
noncomputable def sawtooth (f : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.2 k.succ_pos⟩ fun i => f (x i) - L * |y - x i|

/-- The sawtooth is at most `f`, `ℓ_k(x) ≤ f(x)`, when `f` is L-Lipschitz on `[a, b]` and the
points and `y` lie in `[a, b]`. -/
theorem sawtooth_le {f : ℝ → ℝ} {L a b : ℝ}
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) {x : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, x i ∈ Icc a b) {y : ℝ} (hy : y ∈ Icc a b) : sawtooth f L x k y ≤ f y := by
  unfold sawtooth
  refine Finset.sup'_le _ _ fun i hi => ?_
  change f (x i) - L * |y - x i| ≤ f y
  have hik : i ≤ k := by
    have := Finset.mem_range.1 hi
    omega
  have h := hf (x i) (hx i hik) y hy
  rw [abs_sub_comm (x i) y] at h
  linarith [le_abs_self (f (x i) - f y)]

/-- The best value `min_{0 ≤ i ≤ k} f(x_i)` found among the points `x_0, …, x_k`. -/
noncomputable def bestVal (f : ℝ → ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 k.succ_pos⟩ fun i => f (x i)

/-- **Definition (Piyavskii's algorithm).** Piyavskii's algorithm evaluates `f` at `a` and
`b`, and then at a least point of the current sawtooth. It stops when the best value found is
within `ε` of the least value of the sawtooth.

In Lean: `IsPiyavskiiRun f L a b ε x K` says that `x_0 = a`, `x_1 = b`, that each later point
`x_{k+1}` is a least point on `[a, b]` of the sawtooth of `x_0, …, x_k` while the method has
not stopped, and that the method stops after the point `x_K`. -/
@[book "def:ncvx-piyavskii"]
def IsPiyavskiiRun (f : ℝ → ℝ) (L a b ε : ℝ) (x : ℕ → ℝ) (K : ℕ) : Prop :=
  1 ≤ K ∧ x 0 = a ∧ x 1 = b ∧
    (∀ k, 1 ≤ k → k < K →
      ε < bestVal f x k - sInf (sawtooth f L x k '' Icc a b) ∧ x (k + 1) ∈ Icc a b ∧
        ∀ y ∈ Icc a b, sawtooth f L x k (x (k + 1)) ≤ sawtooth f L x k y) ∧
    bestVal f x K - sInf (sawtooth f L x K '' Icc a b) ≤ ε

end Piyavskii

end Math3.C4.Ncvx
