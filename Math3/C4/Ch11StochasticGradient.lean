/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Distributions.Uniform
import Math3.Core

/-!
# C4 Chapter 11: Stochastic gradient methods

This module states and proves results of Chapter 11 of the volume C4.

* Finite sums, the stochastic gradient, its mean and the shortcut formula for its variance.
* The logistic loss, its derivatives and the gradient and Hessian of its terms.
* Stochastic gradient descent, the Robbins-Monro conditions, mini-batches and averaging.
* The methods SVRG, AdaGrad and Adam.

Not stated here: the routines of the chapter, the convexity and smoothness constants of the
logistic problem, the rates of SGD with constant and with decreasing steps, the bounds for
mini-batches and for averaging, the rate of SVRG and the examples where Adam fails.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Sgd

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section FiniteSum

/-- **Definition (finite-sum problem).** A finite-sum problem is the problem to minimize
`f(x) = (1/n) ∑_{i=1}^n f_i(x)` over `x ∈ ℝ^d`, where each term `f_i : ℝ^d → ℝ` is
differentiable.

In Lean: `ℝ^d` is a real Hilbert space `E`, the terms are indexed by `Fin n`, and
`finSum f x` is the value `f(x)`. -/
@[book "def:sgd-finite-sum"]
noncomputable def finSum {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f i x

/-- **Definition (finite-sum problem).** Each term `f_i` is differentiable.

In Lean: `IsFiniteSum f` says that each term `f i` is differentiable. -/
@[book "def:sgd-finite-sum"]
def IsFiniteSum {n : ℕ} (f : Fin n → E → ℝ) : Prop :=
  ∀ i, Differentiable ℝ (f i)

/-- **Definition (stochastic gradient).** Let `f` be a finite sum and let the index `i` be
uniform on `{1, …, n}`, so that each index has the probability `1/n`.

In Lean: the law of the index is the uniform law on `Fin n`. -/
@[book "def:sgd-stochastic-gradient"]
noncomputable def indexLaw (n : ℕ) : MeasureTheory.Measure (Fin n) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- **Definition (stochastic gradient).** The expectation of a quantity `g_i` with the
uniform index `i`.

In Lean: `uMean g` is the mean `(1/n) ∑_i g_i`, the expectation under the uniform law. -/
@[book "def:sgd-stochastic-gradient"]
noncomputable def uMean {n : ℕ} (g : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i, g i

/-- **Definition (stochastic gradient).** The stochastic gradient of `f` at `x` is the random
variable `∇f_i(x)`.

In Lean: `stochGrad f x i` is the value `∇f_i(x)` at the index `i`. -/
@[book "def:sgd-stochastic-gradient"]
noncomputable def stochGrad {n : ℕ} (f : Fin n → E → ℝ) (x : E) (i : Fin n) : E :=
  gradient (f i) x

/-- **Definition (stochastic gradient).** The variance of the stochastic gradient at `x` is
`σ²(x) = (1/n) ∑_{i=1}^n ‖∇f_i(x) - ∇f(x)‖²`.

In Lean: `sgdVar f x` is this number. -/
@[book "def:sgd-stochastic-gradient"]
noncomputable def sgdVar {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ‖gradient (f i) x - gradient (finSum f) x‖ ^ 2

/-- A function has the gradient `g` at `x` if its derivative `L` satisfies `⟪g, v⟫ = L v`. -/
theorem hasGradientAt_of_hasFDerivAt {f : E → ℝ} {L : E →L[ℝ] ℝ} {g x : E}
    (h : HasFDerivAt f L x) (hg : ∀ v, ⟪g, v⟫ = L v) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  exact hg v

theorem hasGradientAt_finSum {n : ℕ} {f : Fin n → E → ℝ} {x : E}
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    HasGradientAt (finSum f) (uMean (stochGrad f x)) x := by
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).hasFDerivAt).const_mul
    ((n : ℝ)⁻¹)
  refine hasGradientAt_of_hasFDerivAt hd fun v => ?_
  simp only [uMean, stochGrad, real_inner_smul_left, sum_inner, gradient,
    InnerProductSpace.toDual_symm_apply]
  simp

omit [CompleteSpace E] in
/-- The mean of the squared distances to the mean is the mean of the squares minus the square
of the mean. -/
theorem uMean_sub_sq {n : ℕ} (g : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i, ‖g i - uMean g‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i, ‖g i‖ ^ 2 - ‖uMean g‖ ^ 2 := by
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [uMean, hn]
  · have hs : ∑ i, g i = (n : ℝ) • uMean g := by
      rw [uMean, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h1 : ∀ i, ‖g i - uMean g‖ ^ 2 = ‖g i‖ ^ 2 - 2 * ⟪g i, uMean g⟫ + ‖uMean g‖ ^ 2 :=
      fun i => norm_sub_sq_real _ _
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, hs, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn
    linear_combination (-‖uMean g‖ ^ 2) * e

/-- **Proposition (the stochastic gradient is unbiased).** For each `x`,
`𝔼 ∇f_i(x) = ∇f(x)` and
`𝔼 ‖∇f_i(x) - ∇f(x)‖² = σ²(x) = (1/n) ∑_{i=1}^n ‖∇f_i(x)‖² - ‖∇f(x)‖²`.

In Lean: the terms are differentiable at `x`, the expectation is the mean `uMean` under the
uniform index, and the three parts are given in this order. -/
@[book "prop:sgd-unbiased"]
theorem sgd_unbiased {n : ℕ} {f : Fin n → E → ℝ} {x : E}
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    uMean (stochGrad f x) = gradient (finSum f) x ∧
      (n : ℝ)⁻¹ * ∑ i, ‖stochGrad f x i - gradient (finSum f) x‖ ^ 2 = sgdVar f x ∧
      sgdVar f x = (n : ℝ)⁻¹ * ∑ i, ‖gradient (f i) x‖ ^ 2 - ‖gradient (finSum f) x‖ ^ 2 := by
  have hg := (hasGradientAt_finSum h).gradient
  refine ⟨hg.symm, rfl, ?_⟩
  rw [sgdVar, hg]
  exact uMean_sub_sq (stochGrad f x)

end FiniteSum

section Logistic

open Real

/-- **Definition (logistic loss).** The logistic loss of the margin `m` is
`ℓ(m) = log(1 + e^{-m})`.

In Lean: `logLoss m` is this number. -/
@[book "def:sgd-logistic-loss"]
noncomputable def logLoss (m : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-m))

/-- **Definition (logistic loss).** Logistic regression with the penalty `λ ≥ 0` minimizes the
finite sum `f(x) = (1/n) ∑_{i=1}^n f_i(x)`,
`f_i(x) = log(1 + e^{-y_i ⟨a_i, x⟩}) + (λ/2) ‖x‖²`.

In Lean: `logisticTerm y a λ x` is the term `f_i(x)` with the label `y` and the sample `a`
in a real Hilbert space `E` in place of `ℝ^d`. -/
@[book "def:sgd-logistic-loss"]
noncomputable def logisticTerm (y : ℝ) (a : E) (lam : ℝ) (x : E) : ℝ :=
  logLoss (y * ⟪a, x⟫) + lam / 2 * ‖x‖ ^ 2

/-- **Definition (logistic loss).** The objective of logistic regression.

In Lean: `logistic y a λ` is the finite sum of the terms `logisticTerm (y i) (a i) λ`. -/
@[book "def:sgd-logistic-loss"]
noncomputable def logistic {n : ℕ} (y : Fin n → ℝ) (a : Fin n → E) (lam : ℝ) : E → ℝ :=
  finSum fun i => logisticTerm (y i) (a i) lam

/-- The first derivative `ℓ'(m) = -1/(1 + e^m)` of the logistic loss. -/
noncomputable def logLossD (m : ℝ) : ℝ :=
  -1 / (1 + Real.exp m)

/-- The second derivative `ℓ''(m) = 1/((1 + e^m)(1 + e^{-m}))` of the logistic loss. -/
noncomputable def logLossDD (m : ℝ) : ℝ :=
  1 / ((1 + Real.exp m) * (1 + Real.exp (-m)))

/-- The gradient `-(y/(1 + e^m)) a + λ x` of a term, with `m = y ⟨a, x⟩`. -/
noncomputable def logisticGrad (y : ℝ) (a : E) (lam : ℝ) (x : E) : E :=
  -(y / (1 + Real.exp (y * ⟪a, x⟫))) • a + lam • x

theorem exp_mul_exp_neg (m : ℝ) : Real.exp m * Real.exp (-m) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem hasDerivAt_logLoss (m : ℝ) : HasDerivAt logLoss (logLossD m) m := by
  have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (Real.exp (-m) * -1) m :=
    ((Real.hasDerivAt_exp (-m)).comp m (hasDerivAt_neg m)).const_add 1
  have h2 := h1.log (by positivity : (1 : ℝ) + Real.exp (-m) ≠ 0)
  change HasDerivAt (fun t => Real.log (1 + Real.exp (-t))) (logLossD m) m
  convert h2 using 1
  have he := exp_mul_exp_neg m
  have hp := Real.exp_pos m
  have hq := Real.exp_pos (-m)
  rw [logLossD, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination he

theorem hasDerivAt_logLossD (m : ℝ) : HasDerivAt logLossD (logLossDD m) m := by
  have h1 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp m) m :=
    (Real.hasDerivAt_exp m).const_add 1
  have h2 := (hasDerivAt_const m (-1 : ℝ)).div h1 (by positivity : (1 : ℝ) + Real.exp m ≠ 0)
  change HasDerivAt (fun t => -1 / (1 + Real.exp t)) (logLossDD m) m
  convert h2 using 1
  have he := exp_mul_exp_neg m
  have hp := Real.exp_pos m
  have hq := Real.exp_pos (-m)
  rw [logLossDD, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(1 + Real.exp m)) * he

theorem logLossDD_pos (m : ℝ) : 0 < logLossDD m := by
  rw [logLossDD]
  positivity

theorem logLossDD_le (m : ℝ) : logLossDD m ≤ 1 / 4 := by
  have he := exp_mul_exp_neg m
  have hq := Real.exp_pos (-m)
  have h3 : (Real.exp m - 1) ^ 2 * Real.exp (-m) = Real.exp m + Real.exp (-m) - 2 := by
    linear_combination (Real.exp m - 2) * he
  have h4 : 0 ≤ (Real.exp m - 1) ^ 2 * Real.exp (-m) := by positivity
  have h5 : 4 ≤ (1 + Real.exp m) * (1 + Real.exp (-m)) := by nlinarith
  rw [logLossDD]
  exact one_div_le_one_div_of_le (by norm_num) h5

omit [CompleteSpace E] in
theorem hasFDerivAt_margin (y : ℝ) (a x : E) :
    HasFDerivAt (fun z => y * ⟪a, z⟫) (y • innerSL ℝ a) x :=
  ((innerSL ℝ a).hasFDerivAt (x := x)).const_mul y

theorem hasGradientAt_logisticTerm (y : ℝ) (a : E) (lam : ℝ) (x : E) :
    HasGradientAt (logisticTerm y a lam) (logisticGrad y a lam x) x := by
  have h1 := (hasDerivAt_logLoss (y * ⟪a, x⟫)).comp_hasFDerivAt x (hasFDerivAt_margin y a x)
  have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (lam / 2)
  refine hasGradientAt_of_hasFDerivAt (h1.add h2) fun v => ?_
  simp only [logisticGrad, logLossD, inner_add_left, real_inner_smul_left, add_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

omit [CompleteSpace E] in
theorem hasFDerivAt_logisticGrad {y : ℝ} (hy : y = 1 ∨ y = -1) (a : E) (lam : ℝ) (x : E) :
    HasFDerivAt (logisticGrad y a lam)
      (logLossDD (y * ⟪a, x⟫) • (innerSL ℝ a).smulRight a + lam • ContinuousLinearMap.id ℝ E)
      x := by
  have h1 := (hasDerivAt_logLossD (y * ⟪a, x⟫)).comp_hasFDerivAt x (hasFDerivAt_margin y a x)
  have h2 := ((h1.const_mul y).smul_const a).add ((hasFDerivAt_id x).const_smul lam)
  have hyy : y * y = 1 := by rcases hy with rfl | rfl <;> norm_num
  convert h2 using 1
  · funext z
    simp only [logisticGrad, logLossD, Function.comp_apply, id_eq, Pi.add_apply,
      Pi.smul_apply]
    module
  · ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
    linear_combination (norm := module) (-(logLossDD (y * ⟪a, x⟫) * ⟪a, v⟫) * hyy) • a

/-- **Proposition (gradient of the logistic loss).** The logistic loss has the derivatives
`ℓ'(m) = -1/(1 + e^m)` and `ℓ''(m) = 1/((1 + e^m)(1 + e^{-m}))`, with `0 < ℓ''(m) ≤ 1/4`.
The terms of the logistic problem have, with `m_i = y_i ⟨a_i, x⟩`,
`∇f_i(x) = -(y_i/(1 + e^{m_i})) a_i + λ x` and `∇²f_i(x) = ℓ''(m_i) a_i a_iᵀ + λ I`.

In Lean: `ℝ^d` is a real Hilbert space `E`, the labels are `1` or `-1` as in the book, the
matrix `a aᵀ` is the map `v ↦ ⟨a, v⟩ a`, and the Hessian is the derivative of the gradient
map `logisticGrad y a λ`. -/
@[book "prop:sgd-logistic-gradient"]
theorem sgd_logistic_gradient {y : ℝ} (hy : y = 1 ∨ y = -1) (a : E) (lam : ℝ) (x : E) :
    (∀ m, HasDerivAt logLoss (-1 / (1 + Real.exp m)) m) ∧
      (∀ m, HasDerivAt (fun t => -1 / (1 + Real.exp t))
        (1 / ((1 + Real.exp m) * (1 + Real.exp (-m)))) m) ∧
      (∀ m, 0 < 1 / ((1 + Real.exp m) * (1 + Real.exp (-m))) ∧
        1 / ((1 + Real.exp m) * (1 + Real.exp (-m))) ≤ 1 / 4) ∧
      HasGradientAt (logisticTerm y a lam)
        (-(y / (1 + Real.exp (y * ⟪a, x⟫))) • a + lam • x) x ∧
      HasFDerivAt (fun z => -(y / (1 + Real.exp (y * ⟪a, z⟫))) • a + lam • z)
        (logLossDD (y * ⟪a, x⟫) • (innerSL ℝ a).smulRight a + lam • ContinuousLinearMap.id ℝ E)
        x :=
  ⟨hasDerivAt_logLoss, hasDerivAt_logLossD, fun m => ⟨logLossDD_pos m, logLossDD_le m⟩,
    hasGradientAt_logisticTerm y a lam x, hasFDerivAt_logisticGrad hy a lam x⟩

end Logistic

section Methods

/-- **Definition (stochastic gradient descent).** Let `f` be a finite sum. Stochastic
gradient descent starts at `x_0` with steps `α_0, α_1, … > 0` fixed in advance. At each step
`k` it draws an index `i_k` uniformly from `{1, …, n}`, independently of the earlier indices,
and sets `x_{k+1} = x_k - α_k ∇f_{i_k}(x_k)`.

In Lean: `IsSGDRun f α i x` says that the steps are positive and that the iterates `x` follow
the update with the indices `i`. The law of the indices is `indexSeqLaw`. -/
@[book "def:sgd-method"]
def IsSGDRun {n : ℕ} (f : Fin n → E → ℝ) (α : ℕ → ℝ) (i : ℕ → Fin n) (x : ℕ → E) : Prop :=
  (∀ k, 0 < α k) ∧ ∀ k, x (k + 1) = x k - α k • gradient (f (i k)) (x k)

/-- **Definition (stochastic gradient descent).** The indices are uniform on `{1, …, n}` and
independent.

In Lean: the law of the first `K` indices is the uniform law on `Fin K → Fin n`, which is the
law of `K` independent uniform indices. -/
@[book "def:sgd-method"]
noncomputable def indexSeqLaw (n K : ℕ) : MeasureTheory.Measure (Fin K → Fin n) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- **Definition (Robbins-Monro conditions).** Steps `α_k > 0` satisfy the Robbins-Monro
conditions if `∑_{k=0}^∞ α_k = ∞` and `∑_{k=0}^∞ α_k² < ∞`.

In Lean: for positive steps, the sum is infinite when the series is not summable. -/
@[book "def:sgd-robbins-monro"]
def RobbinsMonro (α : ℕ → ℝ) : Prop :=
  (∀ k, 0 < α k) ∧ ¬ Summable α ∧ Summable fun k => α k ^ 2

/-- **Definition (mini-batch).** A mini-batch of size `b` is a list of indices
`i_1, …, i_b` from `{1, …, n}`. The mini-batch gradient at `x` is
`g = (1/b) ∑_{l=1}^b ∇f_{i_l}(x)`.

In Lean: a mini-batch is a map `Fin b → Fin n`. -/
@[book "def:sgd-minibatch"]
noncomputable def batchGrad {n b : ℕ} (f : Fin n → E → ℝ) (I : Fin b → Fin n) (x : E) : E :=
  (b : ℝ)⁻¹ • ∑ l, gradient (f (I l)) x

/-- **Definition (mini-batch).** With replacement, the indices are independent and uniform.

In Lean: the uniform law on `Fin b → Fin n`. -/
@[book "def:sgd-minibatch"]
noncomputable def withReplacementLaw (n b : ℕ) : MeasureTheory.Measure (Fin b → Fin n) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

open scoped Classical in
/-- **Definition (mini-batch).** Without replacement, the indices are `b` distinct indices,
and all lists of `b` distinct indices have the same probability.

In Lean: the uniform law on the injective maps `Fin b → Fin n`. -/
@[book "def:sgd-minibatch"]
noncomputable def noReplacementLaw (n b : ℕ) : MeasureTheory.Measure (Fin b → Fin n) :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ.filter Function.Injective)

/-- **Definition (mini-batch).** Mini-batch SGD is the SGD step with `g` in place of
`∇f_{i_k}(x_k)`, with a new mini-batch at each step.

In Lean: `IsBatchRun f α I x` says that the iterates follow the update with the mini-batch
`I k` at the step `k`. -/
@[book "def:sgd-minibatch"]
def IsBatchRun {n b : ℕ} (f : Fin n → E → ℝ) (α : ℕ → ℝ) (I : ℕ → Fin b → Fin n)
    (x : ℕ → E) : Prop :=
  (∀ k, 0 < α k) ∧ ∀ k, x (k + 1) = x k - α k • batchGrad f (I k) (x k)

/-- **Definition (iterate averaging).** Iterate averaging returns, in place of the last
iterate `x_k` of SGD, the average `x̄_k = (1/k) ∑_{j=1}^k x_j`, computed as
`x̄_k = x̄_{k-1} + (1/k)(x_k - x̄_{k-1})`.

In Lean: `avg x k` is this average, and `avg_succ` gives the recursive form. -/
@[book "def:sgd-average"]
noncomputable def avg (x : ℕ → E) (k : ℕ) : E :=
  (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k, x j

omit [CompleteSpace E] in
/-- The average is computed as `x̄_k = x̄_{k-1} + (1/k)(x_k - x̄_{k-1})`, here the step from
`k` to `k + 1`. -/
theorem avg_succ (x : ℕ → E) (k : ℕ) :
    avg x (k + 1) = avg x k + ((k : ℝ) + 1)⁻¹ • (x (k + 1) - avg x k) := by
  have hS : ∑ j ∈ Finset.Icc 1 (k + 1), x j = ∑ j ∈ Finset.Icc 1 k, x j + x (k + 1) :=
    Finset.sum_Icc_succ_top (by omega) x
  simp only [avg, hS, Nat.cast_add, Nat.cast_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Finset.Icc_eq_empty_of_lt]
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hc : ((k : ℝ) + 1)⁻¹ = (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ * (k : ℝ)⁻¹ := by
      have e1 : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) = 1 := inv_mul_cancel₀ hk1
      have e2 : (k : ℝ)⁻¹ * (k : ℝ) = 1 := inv_mul_cancel₀ hk'
      linear_combination (k : ℝ)⁻¹ * e1 - ((k : ℝ) + 1)⁻¹ * e2
    calc ((k : ℝ) + 1)⁻¹ • (∑ j ∈ Finset.Icc 1 k, x j + x (k + 1))
        = ((k : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.Icc 1 k, x j + ((k : ℝ) + 1)⁻¹ • x (k + 1) :=
          smul_add _ _ _
      _ = ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ * (k : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 k, x j +
          ((k : ℝ) + 1)⁻¹ • x (k + 1) := by rw [← hc]
      _ = _ := by
          rw [sub_smul, smul_sub, smul_smul]
          abel

/-- **Definition (SVRG).** Let `f` be a finite sum. For a snapshot `x̃` and a point `x`, the
SVRG gradient with the index `i` is `v = ∇f_i(x) - ∇f_i(x̃) + ∇f(x̃)`.

In Lean: `svrgGrad f i x̃ x` is this vector. -/
@[book "def:sgd-svrg"]
noncomputable def svrgGrad {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (xs x : E) : E :=
  gradient (f i) x - gradient (f i) xs + gradient (finSum f) xs

/-- **Definition (SVRG).** The method SVRG runs in epochs. Each epoch computes `∇f(x̃)`,
starts at `x_0 = x̃`, makes `m` steps `x_{t+1} = x_t - η v_t` with the SVRG gradient at `x_t`
and a new uniform index `i_t` at each step, and then sets a new snapshot.

In Lean: `IsSVRGEpoch f η m x̃ i x` says that the points `x_0, …, x_m` of an epoch follow
these steps with the indices `i`. The new snapshot is a point chosen from the epoch. -/
@[book "def:sgd-svrg"]
def IsSVRGEpoch {n : ℕ} (f : Fin n → E → ℝ) (η : ℝ) (m : ℕ) (xs : E) (i : ℕ → Fin n)
    (x : ℕ → E) : Prop :=
  x 0 = xs ∧ ∀ t < m, x (t + 1) = x t - η • svrgGrad f (i t) xs (x t)

/-- **Definition (AdaGrad).** The sums `G_{k,j} = ∑_{s=0}^k g_{s,j}²` of the squared entries
of the stochastic gradients.

In Lean: `adaSum g k j` is `G_{k,j}`. -/
@[book "def:sgd-adagrad"]
def adaSum {d : ℕ} (g : ℕ → Fin d → ℝ) (k : ℕ) (j : Fin d) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), g s j ^ 2

/-- **Definition (AdaGrad).** Let `g_0, g_1, …` be the stochastic gradients of a run, with
the entries `g_{k,j}`. The method AdaGrad with the step `η > 0` and a small `ε > 0` updates
each coordinate `j` by `x_{k+1,j} = x_{k,j} - η/(√G_{k,j} + ε) g_{k,j}`.

In Lean: `IsAdaGradRun η ε g x` says this for the points `x k : Fin d → ℝ`. -/
@[book "def:sgd-adagrad"]
def IsAdaGradRun {d : ℕ} (η ε : ℝ) (g x : ℕ → Fin d → ℝ) : Prop :=
  0 < η ∧ 0 < ε ∧
    ∀ k j, x (k + 1) j = x k j - η / (Real.sqrt (adaSum g k j) + ε) * g k j

/-- **Definition (Adam).** Let `α > 0`, `0 ≤ β_1 < 1`, `0 ≤ β_2 < 1` and `ε > 0`. The method
Adam starts at `m_0 = v_0 = 0` and, at the step `k = 1, 2, …` with the stochastic gradient
`g_k` at `x_{k-1}`, sets for each coordinate `j`
`m_{k,j} = β_1 m_{k-1,j} + (1 - β_1) g_{k,j}`, `v_{k,j} = β_2 v_{k-1,j} + (1 - β_2) g_{k,j}²`,
`x_{k,j} = x_{k-1,j} - α (m_{k,j}/(1 - β_1^k))/(√(v_{k,j}/(1 - β_2^k)) + ε)`.

In Lean: `IsAdamRun α β₁ β₂ ε g m v x` says this for the points `x k : Fin d → ℝ`, with the
step `k + 1` in place of `k`. -/
@[book "def:sgd-adam"]
def IsAdamRun {d : ℕ} (α β₁ β₂ ε : ℝ) (g m v x : ℕ → Fin d → ℝ) : Prop :=
  0 < α ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 ≤ β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ m 0 = 0 ∧ v 0 = 0 ∧
    ∀ k j, m (k + 1) j = β₁ * m k j + (1 - β₁) * g (k + 1) j ∧
      v (k + 1) j = β₂ * v k j + (1 - β₂) * g (k + 1) j ^ 2 ∧
      x (k + 1) j = x k j - α * (m (k + 1) j / (1 - β₁ ^ (k + 1))) /
        (Real.sqrt (v (k + 1) j / (1 - β₂ ^ (k + 1))) + ε)

end Methods

end Math3.C4.Sgd
