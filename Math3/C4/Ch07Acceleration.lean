/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Real.Sqrt
import Math3.Core

/-!
# C4 Chapter 7: Acceleration

This module states and proves results of Chapter 7 of the volume C4.

* The heavy ball method.
* The first-order methods of the model for lower bounds.
* The accelerated gradient method of Nesterov and its sequence `t_k`.
* Adaptive restart by function values.

Not stated here: the routines of the chapter (the heavy ball method, the worst function, the
accelerated method, its form for strongly convex functions and its restart), the rate of the
heavy ball method on quadratics and its failure on other functions, the worst function and the
zeros of the Krylov iterates, the lower bounds for convex and for strongly convex functions,
the rates of the accelerated method and its energy bound, the example where it is not monotone,
the linear rate with restart, and the limit as a differential equation.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Nest

open Set
open scoped RealInnerProductSpace Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

section HeavyBall

/-- The pairs `(x_k, x_{k-1})` of the heavy ball method, with `x_{-1} = x_0`. -/
@[book "def:nest-heavy-ball"]
noncomputable def heavyBallPair (f : F → ℝ) (α β : ℝ) (x₀ : F) : ℕ → F × F
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := heavyBallPair f α β x₀ k
    (p.1 - α • ∇ f p.1 + β • (p.1 - p.2), p.1)

/-- **Definition (heavy ball method).** Let `f` be differentiable, let `α > 0` and
`0 ≤ β < 1`, and let `x_0` be a start. The heavy ball method sets `x_{-1} = x_0` and, for
`k = 0, 1, 2, …`, `x_{k+1} = x_k - α ∇f(x_k) + β (x_k - x_{k-1})`. The term `β (x_k - x_{k-1})`
is the momentum, and the number `β` is its coefficient.

In Lean: `heavyBall f α β x₀ k` is `x_k`; the conditions on `α` and `β` are hypotheses where
the method is used. -/
@[book "def:nest-heavy-ball"]
noncomputable def heavyBall (f : F → ℝ) (α β : ℝ) (x₀ : F) (k : ℕ) : F :=
  (heavyBallPair f α β x₀ k).1

/-- The recursion of the heavy ball method. -/
theorem heavyBall_succ_succ (f : F → ℝ) (α β : ℝ) (x₀ : F) (k : ℕ) :
    heavyBall f α β x₀ (k + 2) = heavyBall f α β x₀ (k + 1) -
      α • ∇ f (heavyBall f α β x₀ (k + 1)) +
      β • (heavyBall f α β x₀ (k + 1) - heavyBall f α β x₀ k) :=
  rfl

/-- **Definition (first-order method).** Let `f : ℝ^n → ℝ` be differentiable. A method that
starts at `x_0` is a first-order method if it evaluates the gradient at points
`y_0 = x_0, y_1, y_2, …`, and if for each `k ≥ 1` the query point `y_k` and the iterate `x_k`
lie in `x_0 + span {∇f(y_0), …, ∇f(y_{k-1})}`. The coefficients of the combination may depend on
everything the method has seen, in any way.

In Lean: the method is given by its iterates `x` and its query points `y`. -/
@[book "def:nest-first-order-model"]
def IsFirstOrder (f : F → ℝ) (x y : ℕ → F) : Prop :=
  y 0 = x 0 ∧ ∀ k, 1 ≤ k →
    y k - x 0 ∈ Submodule.span ℝ (range fun j : Fin k => ∇ f (y j)) ∧
      x k - x 0 ∈ Submodule.span ℝ (range fun j : Fin k => ∇ f (y j))

end HeavyBall

section Accelerated

/-- The step `t ↦ (1 + √(1 + 4t²))/2` of the numbers `t_k`. -/
noncomputable def tStep (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2

/-- One step of the accelerated gradient method on the triple `(x_k, y_k, t_k)`. -/
@[book "def:nest-accelerated"]
noncomputable def agdStep (f : F → ℝ) (L : ℝ) (s : F × F × ℝ) : F × F × ℝ :=
  let x' := s.2.1 - (1 / L) • ∇ f s.2.1
  let t' := tStep s.2.2
  (x', x' + ((s.2.2 - 1) / t') • (x' - s.1), t')

/-- **Definition (accelerated gradient method).** Let `f` be convex and L-smooth, and let
`x_0 ∈ ℝ^n`. The accelerated gradient method starts from `y_0 = x_0` and `t_0 = 1`, and for
`k = 0, 1, 2, …` sets `x_{k+1} = y_k - (1/L) ∇f(y_k)`, `t_{k+1} = (1 + √(1 + 4 t_k²))/2` and
`y_{k+1} = x_{k+1} + ((t_k - 1)/t_{k+1}) (x_{k+1} - x_k)`.

In Lean: `agd f L x₀ k` is the triple `(x_k, y_k, t_k)`; the conditions on `f` are hypotheses
where the method is used. -/
@[book "def:nest-accelerated"]
noncomputable def agd (f : F → ℝ) (L : ℝ) (x₀ : F) : ℕ → F × F × ℝ
  | 0 => (x₀, x₀, 1)
  | k + 1 => agdStep f L (agd f L x₀ k)

/-- The numbers `t_k` of the accelerated gradient method: `t_0 = 1` and `t_{k+1} = tStep t_k`. -/
noncomputable def nestT : ℕ → ℝ
  | 0 => 1
  | k + 1 => tStep (nestT k)

/-- The third part of the iterates of the accelerated gradient method is `t_k`. -/
theorem agd_t (f : F → ℝ) (L : ℝ) (x₀ : F) (k : ℕ) : (agd f L x₀ k).2.2 = nestT k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tStep (agd f L x₀ k).2.2 = tStep (nestT k)
    rw [ih]

theorem tStep_sq_sub (t : ℝ) : tStep t ^ 2 - tStep t = t ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * t ^ 2 by positivity)
  unfold tStep
  linear_combination (1 / 4 : ℝ) * h

/-- **Proposition (the sequence of Nesterov's method).** The numbers `t_k` of the accelerated
gradient method satisfy, for each `k ≥ 0`, `t_{k+1}² - t_{k+1} = t_k²` and
`(k + 2)/2 ≤ t_k ≤ k + 1`.

In Lean: the numbers `t_k` are `nestT k`, and `agd_t` says that they are the third part of the
iterates `agd f L x₀ k`. -/
@[book "prop:nest-t-sequence"]
theorem t_sequence (k : ℕ) :
    nestT (k + 1) ^ 2 - nestT (k + 1) = nestT k ^ 2 ∧
      ((k : ℝ) + 2) / 2 ≤ nestT k ∧ nestT k ≤ k + 1 := by
  refine ⟨tStep_sq_sub (nestT k), ?_⟩
  induction k with
  | zero =>
    norm_num [nestT]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have ht : 0 ≤ nestT k := by linarith
    have hlo : 2 * nestT k ≤ Real.sqrt (1 + 4 * nestT k ^ 2) := by
      calc 2 * nestT k = Real.sqrt ((2 * nestT k) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 + 4 * nestT k ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hhi : Real.sqrt (1 + 4 * nestT k ^ 2) ≤ 1 + 2 * nestT k := by
      calc Real.sqrt (1 + 4 * nestT k ^ 2) ≤ Real.sqrt ((1 + 2 * nestT k) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 + 2 * nestT k := Real.sqrt_sq (by linarith)
    change (((k + 1 : ℕ) : ℝ) + 2) / 2 ≤ tStep (nestT k) ∧
      tStep (nestT k) ≤ ((k + 1 : ℕ) : ℝ) + 1
    push_cast
    unfold tStep
    constructor <;> linarith

/-- One step of the accelerated gradient method with adaptive restart: if the step raises the
value of `f`, then the method keeps the new iterate, sets `t = 1` and takes the new iterate as
the next query point. -/
@[book "def:nest-restart"]
noncomputable def restartStep (f : F → ℝ) (L : ℝ) (s : F × F × ℝ) : F × F × ℝ :=
  if f s.1 < f (agdStep f L s).1 then ((agdStep f L s).1, (agdStep f L s).1, 1)
  else agdStep f L s

/-- **Definition (adaptive restart).** Adaptive restart by function values is the following
change of the accelerated gradient method, due to O'Donoghue and Candès. If a step gives
`f(x_{k+1}) > f(x_k)`, the method keeps `x_{k+1}`, sets `t = 1` and `y_{k+1} = x_{k+1}`, and
continues.

In Lean: `agdRestart f L x₀ k` is the triple `(x_k, y_k, t_k)` of the method with restart. -/
@[book "def:nest-restart"]
noncomputable def agdRestart (f : F → ℝ) (L : ℝ) (x₀ : F) : ℕ → F × F × ℝ
  | 0 => (x₀, x₀, 1)
  | k + 1 => restartStep f L (agdRestart f L x₀ k)

end Accelerated

end Math3.C4.Nest
