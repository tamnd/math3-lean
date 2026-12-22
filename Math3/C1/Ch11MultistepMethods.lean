/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# C1 Chapter 11: Linear Multistep Methods

The statements of Chapter 11 of C1 Numerical Analysis: linear multistep methods and their
operator `L[y, h]`, the characteristic polynomials, the constants `C_q` and the error constant,
the root condition and zero-stability, an unstable method of order 3, and convergent methods.

These statements are not stated here: the error of the Adams methods
`prop:lmm-adams-coefficients`, the order conditions `thm:lmm-order-conditions`, the solutions
of a linear difference equation `thm:lmm-difference-equation`, the companion matrix and the root
condition `lem:lmm-companion-norm`, Dahlquist's equivalence theorem `thm:lmm-equivalence`, the
order of convergence `thm:lmm-order-convergence`, the first Dahlquist barrier
`thm:lmm-first-barrier`, and the zero-stability of BDF `prop:lmm-bdf-zero-stable`. Of
consistency `prop:lmm-consistency` the equivalence of `ρ(1) = 0`, `ρ'(1) = σ(1)` with
`C_0 = C_1 = 0` is stated.
-/

namespace Math3.C1

open Finset Filter Topology Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Multistep methods and their constants -/

/-- A linear multistep method (`def:lmm-method`) with `k` steps: the coefficients `α_0, ..., α_k`
and `β_0, ..., β_k`, with `α_k = 1` and `|α_0| + |β_0| > 0`. -/
@[book "def:lmm-method"]
structure LmmMethod (k : ℕ) where
  /-- The coefficients `α_j`. -/
  α : ℕ → ℝ
  /-- The coefficients `β_j`. -/
  β : ℕ → ℝ
  /-- The leading coefficient is `α_k = 1`. -/
  hα : α k = 1
  /-- Not both `α_0` and `β_0` are zero. -/
  h0 : 0 < |α 0| + |β 0|

/-- The step `∑_j α_j y_{n+j} = h ∑_j β_j f(t_{n+j}, y_{n+j})` of a multistep method. -/
def LmmStep {k : ℕ} (M : LmmMethod k) (f : ℝ → E → E) (t₀ h : ℝ) (y : ℕ → E) (n : ℕ) : Prop :=
  ∑ j ∈ range (k + 1), M.α j • y (n + j) =
    h • ∑ j ∈ range (k + 1), M.β j • f (t₀ + (n + j) * h) (y (n + j))

/-- The operator `L[y, h](t) = ∑_j (α_j y(t + j h) - h β_j y'(t + j h))`. The local truncation
error at step `n + k` is `L[y, h](t_n)`. -/
noncomputable def lmmOperator {k : ℕ} (M : LmmMethod k) (y : ℝ → E) (h t : ℝ) : E :=
  ∑ j ∈ range (k + 1), (M.α j • y (t + j * h) - (h * M.β j) • deriv y (t + j * h))

/-- The first characteristic polynomial (`def:lmm-characteristic`) `ρ(ζ) = ∑_j α_j ζ^j`. The
second characteristic polynomial is `lmmSigma`. -/
@[book "def:lmm-characteristic"]
noncomputable def lmmRho {k : ℕ} (M : LmmMethod k) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (M.α j) * X ^ j

/-- The second characteristic polynomial `σ(ζ) = ∑_j β_j ζ^j`. -/
noncomputable def lmmSigma {k : ℕ} (M : LmmMethod k) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (M.β j) * X ^ j

/-- The constants of a multistep method: `C_0 = ∑_j α_j` and
`C_q = ∑_j (j^q / q! α_j - j^{q-1} / (q-1)! β_j)` for `q ≥ 1`. -/
noncomputable def lmmConst {k : ℕ} (M : LmmMethod k) (q : ℕ) : ℝ :=
  if q = 0 then ∑ j ∈ range (k + 1), M.α j
  else ∑ j ∈ range (k + 1), ((j : ℝ) ^ q / (q.factorial : ℝ) * M.α j -
    (j : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ) * M.β j)

/-- The error constant (`def:lmm-error-constant`) of a method of order `p`: `C_{p+1} / σ(1)`. -/
@[book "def:lmm-error-constant"]
noncomputable def lmmErrorConst {k : ℕ} (M : LmmMethod k) (p : ℕ) : ℝ :=
  lmmConst M (p + 1) / (lmmSigma M).eval 1

/-- The constants `C_0` and `C_1` through the characteristic polynomials: `C_0 = ρ(1)` and
`C_1 = ρ'(1) - σ(1)`. -/
theorem lmmConst_zero_one {k : ℕ} (M : LmmMethod k) :
    lmmConst M 0 = (lmmRho M).eval 1 ∧
      lmmConst M 1 = (derivative (lmmRho M)).eval 1 - (lmmSigma M).eval 1 := by
  constructor
  · simp [lmmConst, lmmRho, eval_finsetSum]
  · rw [lmmConst, ite_eq_right one_ne_zero, sum_sub_distrib]
    simp only [lmmRho, lmmSigma, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, pow_one, pow_zero,
      Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_self, one_mul]
    congr 1 <;> exact sum_congr rfl fun j _ => by ring

/-- Consistency (`prop:lmm-consistency`): the conditions `ρ(1) = 0` and `ρ'(1) = σ(1)` of a
consistent method hold if and only if `C_0 = C_1 = 0`.

In Lean: the equivalence with order at least 1 rests on the order conditions
`thm:lmm-order-conditions`, and the bound `|τ_{n+k}| ≤ c h ω(k h)` of part 2 is not stated. -/
@[book "prop:lmm-consistency"]
theorem lmm_consistency {k : ℕ} (M : LmmMethod k) :
    ((lmmRho M).eval 1 = 0 ∧ (derivative (lmmRho M)).eval 1 = (lmmSigma M).eval 1) ↔
      lmmConst M 0 = 0 ∧ lmmConst M 1 = 0 := by
  rw [(lmmConst_zero_one M).1, (lmmConst_zero_one M).2, sub_eq_zero]

/-! ### Zero-stability -/

/-- The root condition (`def:lmm-root-condition`): every root lies in the closed unit disc, and
the roots on the unit circle are simple. -/
@[book "def:lmm-root-condition"]
def LmmRootCondition (ρ : ℂ[X]) : Prop :=
  ∀ z, ρ.IsRoot z → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.rootMultiplicity z = 1)

/-- A zero-stable method (`def:lmm-zero-stable`): its first characteristic polynomial, over `ℂ`,
satisfies the root condition. -/
@[book "def:lmm-zero-stable"]
def LmmZeroStable {k : ℕ} (M : LmmMethod k) : Prop :=
  LmmRootCondition (∑ j ∈ range (k + 1), C ((M.α j : ℝ) : ℂ) * X ^ j)

/-- The method `y_{n+2} + 4 y_{n+1} - 5 y_n = h (4 f_{n+1} + 2 f_n)`. -/
noncomputable def lmmUnstable : LmmMethod 2 where
  α j := if j = 0 then -5 else if j = 1 then 4 else if j = 2 then 1 else 0
  β j := if j = 0 then 2 else if j = 1 then 4 else 0
  hα := by norm_num
  h0 := by norm_num

/-- An unstable method of order 3 (`prop:lmm-unstable-example`): the method
`y_{n+2} + 4 y_{n+1} - 5 y_n = h (4 f_{n+1} + 2 f_n)` has `C_0 = ... = C_3 = 0`, so order 3, and
the error constant `1/36`, and it is not zero-stable. On `y' = 0` with `y_0 = 0` and
`y_1 = ε` it gives `y_n = (ε / 6) (1 - (-5)^n)`. -/
@[book "prop:lmm-unstable-example"]
theorem lmm_unstable_example (t₀ h ε : ℝ) :
    (∀ q ≤ 3, lmmConst lmmUnstable q = 0) ∧ lmmConst lmmUnstable 4 ≠ 0 ∧
    lmmErrorConst lmmUnstable 3 = 1 / 36 ∧ ¬ LmmZeroStable lmmUnstable ∧
    ∀ y : ℕ → ℝ, y 0 = 0 → y 1 = ε → (∀ n, LmmStep lmmUnstable (fun _ _ => 0) t₀ h y n) →
      ∀ n, y n = ε / 6 * (1 - (-5) ^ n) := by
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, fun y h0 h1 hy n => ?_⟩
  · interval_cases q <;> norm_num [lmmConst, lmmUnstable, sum_range_succ, Nat.factorial_succ]
  · norm_num [lmmConst, lmmUnstable, sum_range_succ, Nat.factorial_succ]
  · norm_num [lmmErrorConst, lmmConst, lmmSigma, lmmUnstable, sum_range_succ, Nat.factorial_succ,
      eval_finsetSum]
  · intro hs
    have hr : (∑ j ∈ range (2 + 1), C ((lmmUnstable.α j : ℝ) : ℂ) * X ^ j).IsRoot (-5) := by
      rw [IsRoot.def]
      norm_num [eval_finsetSum, lmmUnstable, sum_range_succ]
    have h5 := (hs (-5) hr).1
    norm_num at h5
  · have hs : ∀ m, y (m + 2) = 5 * y m - 4 * y (m + 1) := by
      intro m
      have := hy m
      norm_num [LmmStep, lmmUnstable, sum_range_succ] at this
      linarith
    have key : ∀ m, y m = ε / 6 * (1 - (-5) ^ m) ∧ y (m + 1) = ε / 6 * (1 - (-5) ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, pow_zero, pow_one]
        rw [h0, h1]
        constructor <;> ring
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have e2 : y (m + 1 + 1) = 5 * y m - 4 * y (m + 1) := hs m
        rw [e2, ih.1, ih.2]
        ring
    exact (key n).1

/-! ### Convergence -/

/-- A convergent multistep method (`def:lmm-convergent`): for every problem `y' = f(t, y)` on
`[t₀, T]` in `ℝ^d` with a continuous `f` that is Lipschitz in `y`, and for all computed values
`y_n(h)` whose starting errors `max_{j < k} ‖y(t_j) - y_j‖` tend to `0` as `h → 0⁺`, the errors
`max_{t_n ≤ T} ‖y(t_n) - y_n‖` tend to `0`. -/
@[book "def:lmm-convergent"]
def LmmConvergent {k : ℕ} (M : LmmMethod k) : Prop :=
  ∀ (d : ℕ) (f : ℝ → (Fin d → ℝ) → Fin d → ℝ) (y : ℝ → Fin d → ℝ) (t₀ T : ℝ),
    Continuous (Function.uncurry f) →
    (∃ L, ∀ t u w, ‖f t u - f t w‖ ≤ L * ‖u - w‖) →
    (∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ T) t) →
    ∀ ys : ℝ → ℕ → Fin d → ℝ,
      (∀ h, 0 < h → ∀ n : ℕ, t₀ + (n + k) * h ≤ T → LmmStep M f t₀ h (ys h) n) →
      (∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ j < k, ‖y (t₀ + j * h) - ys h j‖ ≤ ε) →
      ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ n : ℕ, t₀ + n * h ≤ T → ‖y (t₀ + n * h) - ys h n‖ ≤ ε

end Math3.C1
