/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Math3.S11.Ch03LikeTerms
import Math3.S11.Ch05Balance

/-!
# S11 Chapter 7: Unknowns on both sides

A linear equation has a linear expression on each side. When the coefficients of `x` differ, it
has exactly one solution. A term may move to the other side when its sign changes.
-/

namespace Math3.S11

/-- **Definition (Linear equation).** A linear equation in the unknown $x$ is an equation of the
form $ax + b = cx + d$, where $a$, $b$, $c$ and $d$ are numbers. We also call an equation linear
when it takes this form after you simplify each side. -/
@[book "def:bot-linear-equation"]
def IsLinearEquation (A B : ℝ → ℝ) : Prop :=
  IsLinearExpression A ∧ IsLinearExpression B

/-- **Proposition (One solution when the coefficients differ).** Let $a$, $b$, $c$, $d$ be
numbers with $a \ne c$. Then the equation $ax + b = cx + d$ has exactly one solution, the number
$x = \frac{d - b}{a - c}$. -/
@[book "prop:bot-one-solution"]
theorem solutionSet_linear {a b c d : ℝ} (h : a ≠ c) :
    solutionSet (fun x => a * x + b) (fun x => c * x + d) = {(d - b) / (a - c)} := by
  have hac : a - c ≠ 0 := sub_ne_zero.mpr h
  ext x
  rw [mem_solutionSet, Set.mem_singleton_iff, eq_div_iff hac]
  constructor <;> intro h' <;> linear_combination h'

/-- **Proposition (Moving a term).** Let $A$, $B$ and $T$ be expressions in $x$. The equations
$A + T = B$ and $A = B - T$ have the same solution set. -/
@[book "prop:bot-move-term"]
theorem solutionSet_move_term (A B T : ℝ → ℝ) :
    solutionSet (fun x => A x + T x) B = solutionSet A (fun x => B x - T x) := by
  ext x
  rw [mem_solutionSet, mem_solutionSet]
  constructor <;> intro h <;> linarith

end Math3.S11
