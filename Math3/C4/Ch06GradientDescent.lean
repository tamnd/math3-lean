/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch02ConvexFunctions
import Math3.Core

/-!
# C4 Chapter 6: Gradient descent

This module states and proves results of Chapter 6 of the volume C4.

* Descent directions, the iteration of gradient descent and its step sizes.
* The bound for one step of an L-smooth function, the rate for nonconvex functions and the
  linear rate for strongly convex functions.
* The best fixed step for the contraction factor.
* The Armijo condition and the length of the step that backtracking finds.
* The projected gradient method and the gradient mapping.

Not stated here: the routines of the chapter (the fixed step, backtracking, the projected
gradient method, the method of Frank and Wolfe and coordinate descent), the monotone distance to
a minimizer, the rate for convex functions, the contraction under bounds on the Hessian and the
count of iterations, the constants of least squares, exact line search, the rate with
backtracking, the properties of the gradient mapping and the rate of the projected gradient
method, the rate of the method of Frank and Wolfe, and coordinate descent with random
coordinates.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Gdes

open Set Filter Topology
open scoped RealInnerProductSpace Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

section Descent

/-- **Definition (descent direction).** A vector `d ∈ ℝ^n` is a descent direction of `f` at the
point `x` when `⟨∇f(x), d⟩ < 0`.

In Lean: `ℝ^n` is a complete real inner product space `F`, and `∇f(x)` is the gradient
`gradient f x` of Mathlib. -/
@[book "def:gdes-descent-direction"]
def IsDescentDir (f : F → ℝ) (x d : F) : Prop :=
  ⟪∇ f x, d⟫ < 0

/-- **Definition (step size).** Gradient descent from a point `x_0` is the iteration
`x_{k+1} = x_k - t_k ∇f(x_k)`, `k = 0, 1, 2, …`. The number `t_k > 0` is the step size of step
`k`.

In Lean: the sequence of the iterates for the step sizes `t : ℕ → ℝ`. -/
@[book "def:gdes-step-size"]
noncomputable def gdSeq (f : F → ℝ) (t : ℕ → ℝ) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 => gdSeq f t x₀ k - t k • ∇ f (gdSeq f t x₀ k)

/-- The derivative in the direction `v` is the inner product with the gradient. -/
theorem fderiv_eq_inner (f : F → ℝ) (x v : F) : fderiv ℝ f x v = ⟪∇ f x, v⟫ :=
  inner_gradient_left.symm

/-- **Proposition (one step with a fixed step size).** Let `f` be L-smooth, let `x ∈ ℝ^n`, and
let `g = ∇f(x)`. Then for each `t > 0`, `f(x - t g) ≤ f(x) - t (1 - L t / 2) ‖g‖²`.

In Lean: the bound holds for every real `t`. -/
@[book "prop:gdes-one-step"]
theorem one_step {f : F → ℝ} {L : ℝ} (hf : Cvxf.IsLSmooth L f) (x : F) (t : ℝ) :
    f (x - t • ∇ f x) ≤ f x - t * (1 - L * t / 2) * ‖∇ f x‖ ^ 2 := by
  have h := Cvxf.descent_lemma hf x (x - t • ∇ f x)
  rw [sub_sub_cancel_left, map_neg, map_smul, fderiv_eq_inner, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- **Proposition (one step with a fixed step size), the strict decrease.** In particular
`f(x - t g) < f(x)` when `0 < t < 2/L` and `g ≠ 0`. -/
@[book "prop:gdes-one-step"]
theorem one_step_lt {f : F → ℝ} {L : ℝ} (hf : Cvxf.IsLSmooth L f) (x : F) {t : ℝ} (ht : 0 < t)
    (htL : t < 2 / L) (hg : ∇ f x ≠ 0) : f (x - t • ∇ f x) < f x := by
  have hL : 0 < L := by
    rcases div_pos_iff.1 (ht.trans htL) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · norm_num at h
  have hLt : L * t < 2 := by
    rw [lt_div_iff₀ hL] at htL
    linarith [mul_comm L t]
  have hpos : 0 < t * (1 - L * t / 2) * ‖∇ f x‖ ^ 2 :=
    mul_pos (mul_pos ht (by linarith)) (pow_pos (norm_pos_iff.2 hg) 2)
  linarith [one_step hf x t]

/-- The step `t = 1/L` lowers `f` by at least `‖∇f(x)‖² / (2L)`. -/
theorem step_inv {f : F → ℝ} {L : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L) (x : F) :
    f (x - (1 / L) • ∇ f x) ≤ f x - ‖∇ f x‖ ^ 2 / (2 * L) := by
  have h := one_step hf x (1 / L)
  have e : 1 / L * (1 - L * (1 / L) / 2) * ‖∇ f x‖ ^ 2 = ‖∇ f x‖ ^ 2 / (2 * L) := by
    rw [mul_one_div_cancel hL.ne']
    ring
  linarith

/-- **Theorem (rate of gradient descent for nonconvex functions).** Let `f` be L-smooth and
bounded below, with `f_inf = inf f`. Gradient descent with the fixed step `t = 1/L` satisfies,
for each `k ≥ 1`, `min_{0 ≤ j < k} ‖∇f(x_j)‖² ≤ 2L (f(x_0) - f_inf) / k`. Moreover
`∇f(x_k) → 0`.

In Lean: `L > 0`, and the bound on the minimum is given by an index `j < k` that meets it. -/
@[book "thm:gdes-nonconvex-rate"]
theorem nonconvex_rate {f : F → ℝ} {L : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L)
    (hb : BddBelow (range f)) (x₀ : F) :
    (∀ k, 1 ≤ k → ∃ j < k,
      ‖∇ f (gdSeq f (fun _ => 1 / L) x₀ j)‖ ^ 2 ≤ 2 * L * (f x₀ - ⨅ y, f y) / k) ∧
    Tendsto (fun k => ∇ f (gdSeq f (fun _ => 1 / L) x₀ k)) atTop (𝓝 0) := by
  set x := gdSeq f (fun _ => 1 / L) x₀
  set m := ⨅ y, f y
  have hstep : ∀ j, f (x (j + 1)) ≤ f (x j) - ‖∇ f (x j)‖ ^ 2 / (2 * L) := fun j =>
    step_inv hf hL (x j)
  have hsum : ∀ k, ∑ j ∈ Finset.range k, ‖∇ f (x j)‖ ^ 2 ≤ 2 * L * (f x₀ - f (x k)) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero]
      change (0 : ℝ) ≤ 2 * L * (f x₀ - f x₀)
      rw [sub_self, mul_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h2 : ‖∇ f (x k)‖ ^ 2 ≤ (f (x k) - f (x (k + 1))) * (2 * L) :=
        (div_le_iff₀ (by positivity)).1 (by linarith [hstep k])
      linarith
  have hinf : ∀ k, 2 * L * (f x₀ - f (x k)) ≤ 2 * L * (f x₀ - m) := fun k =>
    mul_le_mul_of_nonneg_left (by linarith [ciInf_le hb (x k)]) (by positivity)
  refine ⟨fun k hk => ?_, ?_⟩
  · have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hconst : ∑ _j ∈ Finset.range k, 2 * L * (f x₀ - m) / k = 2 * L * (f x₀ - m) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
        div_mul_cancel₀ _ hk'.ne']
    obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne
      (((hsum k).trans (hinf k)).trans_eq hconst.symm)
    exact ⟨j, Finset.mem_range.1 hj, hle⟩
  · have hS : Summable fun j => ‖∇ f (x j)‖ ^ 2 :=
      summable_of_sum_range_le (fun j => by positivity) fun k => (hsum k).trans (hinf k)
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hS.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)

end Descent

section Strong

/-- The gradient bound of a strongly convex function: `2μ (f(x) - f(y)) ≤ ‖∇f(x)‖²`. -/
theorem gap_le_grad {f : F → ℝ} {μ : ℝ} (hf : Cvxf.IsStronglyConvex univ μ f)
    (hd : Differentiable ℝ f) (hμ : 0 < μ) (y x : F) :
    2 * μ * (f x - f y) ≤ ‖∇ f x‖ ^ 2 := by
  have h := Cvxf.strong_quadratic_bound hf hd x y
  rw [fderiv_eq_inner] at h
  have hi := neg_le_of_abs_le (abs_real_inner_le_norm (∇ f x) (y - x))
  have H : f x - ‖∇ f x‖ * ‖y - x‖ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left H hμ.le, sq_nonneg (‖∇ f x‖ - μ * ‖y - x‖)]

/-- **Theorem (linear rate of gradient descent).** Let `f` be strongly convex with the modulus
`μ` and L-smooth. Gradient descent with the fixed step `t = 1/L` satisfies, for each `k ≥ 0`,
`f(x_k) - f* ≤ (1 - μ/L)^k (f(x_0) - f*)` and
`‖x_k - x*‖² ≤ (2/μ) (1 - μ/L)^k (f(x_0) - f*)`.

In Lean: `μ > 0`, `L > 0`, and `x*` is a minimizer of `f` with the value `f* = f(x*)`. -/
@[book "thm:gdes-strong-rate"]
theorem strong_rate {f : F → ℝ} {μ L : ℝ} (hf : Cvxf.IsStronglyConvex univ μ f)
    (hs : Cvxf.IsLSmooth L f) (hμ : 0 < μ) (hL : 0 < L) {xs : F} (hmin : ∀ y, f xs ≤ f y)
    (x₀ : F) (k : ℕ) :
    f (gdSeq f (fun _ => 1 / L) x₀ k) - f xs ≤ (1 - μ / L) ^ k * (f x₀ - f xs) ∧
      ‖gdSeq f (fun _ => 1 / L) x₀ k - xs‖ ^ 2 ≤ 2 / μ * (1 - μ / L) ^ k * (f x₀ - f xs) := by
  set x := gdSeq f (fun _ => 1 / L) x₀
  have hnn : ∀ j, 0 ≤ f (x j) - f xs := fun j => sub_nonneg.2 (hmin _)
  have hstep : ∀ j, f (x (j + 1)) - f xs ≤ (1 - μ / L) * (f (x j) - f xs) := fun j => by
    have h1 : f (x (j + 1)) ≤ f (x j) - ‖∇ f (x j)‖ ^ 2 / (2 * L) := step_inv hs hL (x j)
    have h2 := gap_le_grad hf hs.1 hμ xs (x j)
    have h3 : μ / L * (f (x j) - f xs) ≤ ‖∇ f (x j)‖ ^ 2 / (2 * L) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hL (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h2 hL.le]
    linarith
  have hrate : ∀ k, f (x k) - f xs ≤ (1 - μ / L) ^ k * (f x₀ - f xs) := by
    rcases (hnn 0).eq_or_lt with h0 | h0
    · have hz : ∀ k, f (x k) - f xs = 0 := by
        intro k
        induction k with
        | zero => exact h0.symm
        | succ k ih =>
          refine le_antisymm ?_ (hnn _)
          have h := hstep k
          rwa [ih, mul_zero] at h
      intro k
      have e : f x₀ - f xs = 0 := hz 0
      rw [hz k, e, mul_zero]
    · have h1 : f (x 1) ≤ f (x 0) - ‖∇ f (x 0)‖ ^ 2 / (2 * L) := step_inv hs hL (x 0)
      have h2 := gap_le_grad hf hs.1 hμ xs (x 0)
      have h3 : ‖∇ f (x 0)‖ ^ 2 ≤ (f (x 0) - f xs) * (2 * L) :=
        (div_le_iff₀ (by positivity)).1 (by linarith [hnn 1])
      have h4 : μ * (f (x 0) - f xs) ≤ L * (f (x 0) - f xs) := by linarith
      have hq0 : 0 ≤ 1 - μ / L :=
        sub_nonneg.2 ((div_le_one hL).2 (le_of_mul_le_mul_right h4 h0))
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_mul]
        exact le_rfl
      | succ k ih =>
        calc f (x (k + 1)) - f xs ≤ (1 - μ / L) * (f (x k) - f xs) := hstep k
          _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (f x₀ - f xs)) :=
            mul_le_mul_of_nonneg_left ih hq0
          _ = (1 - μ / L) ^ (k + 1) * (f x₀ - f xs) := by ring
  refine ⟨hrate k, ?_⟩
  have hgrad : fderiv ℝ f xs = 0 :=
    (show IsLocalMin f xs from Filter.Eventually.of_forall hmin).fderiv_eq_zero
  have h := Cvxf.strong_quadratic_bound hf hs.1 xs (x k)
  rw [hgrad, zero_apply, add_zero] at h
  have h5 : ‖x k - xs‖ ^ 2 ≤ 2 / μ * (f (x k) - f xs) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  calc ‖x k - xs‖ ^ 2 ≤ 2 / μ * (f (x k) - f xs) := h5
    _ ≤ 2 / μ * ((1 - μ / L) ^ k * (f x₀ - f xs)) :=
      mul_le_mul_of_nonneg_left (hrate k) (by positivity)
    _ = 2 / μ * (1 - μ / L) ^ k * (f x₀ - f xs) := by ring

/-- The contraction factor `q(t) = max(|1 - tμ|, |1 - tL|)` of a step of gradient descent. -/
noncomputable def contraction (μ L t : ℝ) : ℝ :=
  max |1 - t * μ| |1 - t * L|

/-- **Proposition (the best fixed step).** The factor `q(t)` is smallest at `t = 2/(μ + L)`,
where `q(2/(μ + L)) = (L - μ)/(L + μ) = (κ - 1)/(κ + 1)`.

In Lean: `0 < μ ≤ L`, and `κ = L/μ`.

Partial: The rate `‖x_k - x*‖ ≤ ((κ - 1)/(κ + 1))^k ‖x_0 - x*‖` of gradient descent with this
step is left out, since it needs bounds on the Hessian, which Mathlib does not have for
functions of several variables. -/
@[book "prop:gdes-optimal-step"]
theorem optimal_step {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    (∀ t, contraction μ L (2 / (μ + L)) ≤ contraction μ L t) ∧
      contraction μ L (2 / (μ + L)) = (L - μ) / (L + μ) ∧
      (L - μ) / (L + μ) = (L / μ - 1) / (L / μ + 1) := by
  have hne : μ + L ≠ 0 := by linarith
  have h1 : 1 - 2 / (μ + L) * μ = (L - μ) / (L + μ) := by
    rw [div_mul_eq_mul_div, one_sub_div hne, add_comm L μ]
    ring
  have h2 : 1 - 2 / (μ + L) * L = -((L - μ) / (L + μ)) := by
    rw [div_mul_eq_mul_div, one_sub_div hne, add_comm L μ]
    ring
  have hval : contraction μ L (2 / (μ + L)) = (L - μ) / (L + μ) := by
    rw [contraction, h1, h2, abs_neg, max_self,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  refine ⟨fun t => ?_, hval, ?_⟩
  · rw [hval, contraction]
    rcases le_total t (2 / (μ + L)) with h | h
    · refine le_max_of_le_left ?_
      have h' := mul_le_mul_of_nonneg_right h hμ.le
      rw [← h1]
      exact (by linarith : 1 - 2 / (μ + L) * μ ≤ 1 - t * μ).trans (le_abs_self _)
    · refine le_max_of_le_right ?_
      have h' := mul_le_mul_of_nonneg_right h (hμ.le.trans hμL)
      have e : (L - μ) / (L + μ) = -(1 - 2 / (μ + L) * L) := by rw [h2, neg_neg]
      rw [e]
      exact (by linarith : -(1 - 2 / (μ + L) * L) ≤ -(1 - t * L)).trans (neg_le_abs _)
  · rw [div_sub_one hμ.ne', div_add_one hμ.ne', div_div_div_cancel_right₀ hμ.ne']

end Strong

section LineSearch

/-- **Definition (Armijo condition).** Let `d` be a descent direction of `f` at `x`, and
`c ∈ (0, 1)`. A step `t > 0` satisfies the Armijo condition when
`f(x + t d) ≤ f(x) + c t ⟨∇f(x), d⟩`. For the direction `d = -g` with `g = ∇f(x)`, the condition
is `f(x - t g) ≤ f(x) - c t ‖g‖²`.

In Lean: the inequality; the conditions on `d`, `c` and `t` are hypotheses where it is used, and
`armijo_neg_grad_iff` gives the form for `d = -g`. -/
@[book "def:gdes-armijo"]
def Armijo (f : F → ℝ) (c : ℝ) (x d : F) (t : ℝ) : Prop :=
  f (x + t • d) ≤ f x + c * t * ⟪∇ f x, d⟫

theorem armijo_neg_grad_iff (f : F → ℝ) (c : ℝ) (x : F) (t : ℝ) :
    Armijo f c x (-∇ f x) t ↔ f (x - t • ∇ f x) ≤ f x - c * t * ‖∇ f x‖ ^ 2 := by
  rw [Armijo, smul_neg, ← sub_eq_add_neg, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg,
    ← sub_eq_add_neg]

/-- **Proposition (backtracking finds a long enough step), part 1.** Let `f` be L-smooth,
`g = ∇f(x) ≠ 0` and `c ∈ (0, 1)`. Every step `t` with `0 < t ≤ 2(1 - c)/L` satisfies the Armijo
condition for `d = -g`.

In Lean: `L > 0`; the conditions `g ≠ 0` and `c ∈ (0, 1)` are not needed. -/
@[book "prop:gdes-armijo-step-bound"]
theorem armijo_of_le {f : F → ℝ} {L c : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L) (x : F)
    {t : ℝ} (ht : 0 < t) (htc : t ≤ 2 * (1 - c) / L) : Armijo f c x (-∇ f x) t := by
  rw [armijo_neg_grad_iff]
  have h := one_step hf x t
  have h1 : t * L ≤ 2 * (1 - c) := (le_div_iff₀ hL).1 htc
  have h2 : c * t ≤ t * (1 - L * t / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show c ≤ 1 - L * t / 2 by linarith [mul_comm t L])
      ht.le]
  have h3 : c * t * ‖∇ f x‖ ^ 2 ≤ t * (1 - L * t / 2) * ‖∇ f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

open scoped Classical in
/-- **Proposition (backtracking finds a long enough step), part 2.** Backtracking stops after
finitely many reductions, and the step `t` it returns satisfies
`t ≥ min(t_0, 2β(1 - c)/L)`.

In Lean: backtracking tries the steps `t_0, β t_0, β² t_0, …` and returns the first one that
satisfies the Armijo condition for `d = -g`; the first such power is `Nat.find`. Here `L > 0`,
`c < 1`, `0 < β < 1` and `t_0 > 0`. -/
@[book "prop:gdes-armijo-step-bound"]
theorem backtracking_stops {f : F → ℝ} {L c β t₀ : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L)
    (hc : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (ht₀ : 0 < t₀) (x : F) :
    ∃ h : ∃ j, Armijo f c x (-∇ f x) (β ^ j * t₀),
      min t₀ (2 * β * (1 - c) / L) ≤ β ^ Nat.find h * t₀ := by
  have hb : 0 < 2 * (1 - c) / L := div_pos (by linarith) hL
  have hex : ∃ j, Armijo f c x (-∇ f x) (β ^ j * t₀) := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hb ht₀) hβ1
    exact ⟨j, armijo_of_le hf hL x (mul_pos (pow_pos hβ0 j) ht₀) ((lt_div_iff₀ ht₀).1 hj).le⟩
  refine ⟨hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    exact min_le_left _ _
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hfail : ¬ Armijo f c x (-∇ f x) (β ^ i * t₀) := Nat.find_min hex (by omega)
    have hlt : 2 * (1 - c) / L < β ^ i * t₀ := by
      by_contra hle
      exact hfail (armijo_of_le hf hL x (mul_pos (pow_pos hβ0 i) ht₀) (not_lt.1 hle))
    rw [hi, pow_succ]
    refine (min_le_right _ _).trans ?_
    calc 2 * β * (1 - c) / L = β * (2 * (1 - c) / L) := by ring
      _ ≤ β * (β ^ i * t₀) := mul_le_mul_of_nonneg_left hlt.le hβ0.le
      _ = β ^ i * β * t₀ := by ring

open scoped Classical in
/-- **Proposition (backtracking finds a long enough step), the case `c = 1/2`.** For `c = 1/2`
the bound is `t ≥ min(t_0, β/L)`. -/
@[book "prop:gdes-armijo-step-bound"]
theorem backtracking_half {f : F → ℝ} {L β t₀ : ℝ} (hf : Cvxf.IsLSmooth L f) (hL : 0 < L)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht₀ : 0 < t₀) (x : F) :
    ∃ h : ∃ j, Armijo f (1 / 2) x (-∇ f x) (β ^ j * t₀),
      min t₀ (β / L) ≤ β ^ Nat.find h * t₀ := by
  obtain ⟨h, hle⟩ := backtracking_stops hf hL (by norm_num : (1 : ℝ) / 2 < 1) hβ0 hβ1 ht₀ x
  refine ⟨h, ?_⟩
  have e : 2 * β * (1 - 1 / 2) / L = β / L := by ring
  rwa [e] at hle

end LineSearch

section Projected

/-- **Definition (projected gradient method).** Let `f` be differentiable and `t > 0`. The
projected gradient method starts at `x_0 ∈ C` and sets `x_{k+1} = P_C(x_k - t ∇f(x_k))`,
`k = 0, 1, 2, …`.

In Lean: `P_C` is the projection `Cvxs.proj C` of Chapter 1, the nearest point of `C` when `C`
is closed, convex and not empty. -/
@[book "def:gdes-projected-gradient"]
noncomputable def projGradSeq (C : Set F) (f : F → ℝ) (t : ℝ) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 => Cvxs.proj C (projGradSeq C f t x₀ k - t • ∇ f (projGradSeq C f t x₀ k))

/-- **Definition (gradient mapping).** Let `f` be differentiable and `t > 0`. The gradient
mapping of `f` on `C` is `G_t(x) = (1/t) (x - P_C(x - t ∇f(x)))`, `x ∈ C`.

In Lean: `P_C` is the projection `Cvxs.proj C` of Chapter 1. -/
@[book "def:gdes-gradient-mapping"]
noncomputable def gradMap (C : Set F) (f : F → ℝ) (t : ℝ) (x : F) : F :=
  (1 / t) • (x - Cvxs.proj C (x - t • ∇ f x))

end Projected

end Math3.C4.Gdes
