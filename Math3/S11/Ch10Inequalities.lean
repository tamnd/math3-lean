/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Math3.S11.Ch03LikeTerms

/-!
# S11 Chapter 10: When is it bigger? Inequalities

An inequality joins two expressions with one of the signs `<`, `>`, `≤` and `≥`. Adding a
number, and multiplying or dividing by a positive number, keep the sign. Multiplying or dividing
by a negative number turns it round.
-/

namespace Math3.S11

/-- The four signs of an inequality. -/
inductive InequalitySign
  | lt
  | gt
  | le
  | ge
  deriving DecidableEq

/-- The sentence `a < b`, `a > b`, `a ≤ b` or `a ≥ b`, for the sign `s`. -/
def InequalitySign.Holds : InequalitySign → ℝ → ℝ → Prop
  | .lt, a, b => a < b
  | .gt, a, b => b < a
  | .le, a, b => a ≤ b
  | .ge, a, b => b ≤ a

/-- **Definition (Inequality).** An inequality is a sentence in which two expressions are
joined by one of the signs $<$, $>$, $\le$ or $\ge$. A number is a solution of an inequality
when the sentence is true for that number. The solution set of an inequality is the set of all
its solutions. -/
@[book "def:ine-inequality"]
def inequalitySolutionSet (A : ℝ → ℝ) (s : InequalitySign) (B : ℝ → ℝ) : Set ℝ :=
  {x | s.Holds (A x) (B x)}

/-- **Proposition (Moves on an inequality).** Let $a < b$, and let $c$ be a number.

1. Then $a + c < b + c$ and $a - c < b - c$.
2. If $c > 0$, then $ac < bc$ and $\frac{a}{c} < \frac{b}{c}$.
3. If $c < 0$, then $ac > bc$ and $\frac{a}{c} > \frac{b}{c}$.

The same rules hold for $a \le b$, with $\le$ in place of $<$ and $\ge$ in place of $>$. -/
@[book "prop:ine-moves"]
theorem inequality_moves {a b : ℝ} (c : ℝ) :
    (a < b → a + c < b + c ∧ a - c < b - c ∧
      (0 < c → a * c < b * c ∧ a / c < b / c) ∧
      (c < 0 → b * c < a * c ∧ b / c < a / c)) ∧
    (a ≤ b → a + c ≤ b + c ∧ a - c ≤ b - c ∧
      (0 < c → a * c ≤ b * c ∧ a / c ≤ b / c) ∧
      (c < 0 → b * c ≤ a * c ∧ b / c ≤ a / c)) := by
  refine ⟨fun h => ⟨by linarith, by linarith, fun hc => ?_, fun hc => ?_⟩,
    fun h => ⟨by linarith, by linarith, fun hc => ?_, fun hc => ?_⟩⟩
  · have hi : 0 < c⁻¹ := inv_pos.mpr hc
    simp only [div_eq_mul_inv]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hi : c⁻¹ < 0 := inv_lt_zero.mpr hc
    simp only [div_eq_mul_inv]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hi : 0 < c⁻¹ := inv_pos.mpr hc
    simp only [div_eq_mul_inv]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hi : c⁻¹ < 0 := inv_lt_zero.mpr hc
    simp only [div_eq_mul_inv]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Definition (Linear inequality).** A linear inequality in $x$ is an inequality whose two
sides are linear expressions in $x$. To solve a linear inequality is to find its solution set. -/
@[book "def:ine-linear"]
def IsLinearInequality (A B : ℝ → ℝ) : Prop :=
  IsLinearExpression A ∧ IsLinearExpression B

/-- **Definition (Double inequality).** A double inequality is a sentence of the form
$a < x < b$, in which $x$ is between two numbers. It means that $a < x$ and $x < b$ are both
true. Each of the two signs can also be $\le$. A number is a solution when it makes both parts
true. Here each of the signs `s` and `t` is `<` or `≤`. -/
@[book "def:ine-double"]
def doubleSolutionSet (a : ℝ) (s t : InequalitySign) (b : ℝ) : Set ℝ :=
  {x | s.Holds a x ∧ t.Holds x b}

/-- The double inequality $a < x \le b$ has the interval `Set.Ioc a b` as its solution set. -/
theorem doubleSolutionSet_lt_le (a b : ℝ) :
    doubleSolutionSet a .lt .le b = Set.Ioc a b :=
  rfl

end Math3.S11
