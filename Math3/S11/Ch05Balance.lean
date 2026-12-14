/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S11 Chapter 5: Balance scales: what is an equation?

An equation in one unknown has two sides, the expressions `A` and `B`, each a function `ℝ → ℝ`.
A number `x` is a solution when `A x = B x`, and the solution set is the set of all solutions.
The moves of the balance keep the solution set.
-/

namespace Math3.S11

/-- **Definition (Equation, unknown and solution).** An equation is a sentence that says that
two expressions have the same value. A letter in the equation whose number we want to find is an
unknown. A number is a solution of the equation if the sentence is true when you substitute the
number for the unknown. -/
@[book "def:bal-equation"]
def IsSolution (A B : ℝ → ℝ) (x : ℝ) : Prop :=
  A x = B x

/-- **Definition (Solution set).** The solution set of an equation is the set of all its
solutions. We write a set with braces around a list of its members. -/
@[book "def:bal-solution-set"]
def solutionSet (A B : ℝ → ℝ) : Set ℝ :=
  {x | IsSolution A B x}

/-- A number is in the solution set exactly when it solves the equation. -/
theorem mem_solutionSet {A B : ℝ → ℝ} {x : ℝ} : x ∈ solutionSet A B ↔ A x = B x :=
  Iff.rfl

/-- **Proposition (No number solves $x + 1 = x$).** The equation $x + 1 = x$ has the solution
set $\{\ \}$. -/
@[book "prop:bal-no-solution"]
theorem solutionSet_add_one_eq_self : solutionSet (fun x => x + 1) (fun x => x) = ∅ := by
  ext x
  simp only [mem_solutionSet, Set.mem_empty_iff_false, iff_false]
  intro h
  linarith

/-- **Proposition (The solutions of $x^2 = 9$).** The equation $x^2 = 9$ has the solution set
$\{-3, 3\}$. -/
@[book "prop:bal-two-solutions"]
theorem solutionSet_sq_eq_nine : solutionSet (fun x => x ^ 2) (fun _ => 9) = {-3, 3} := by
  ext x
  simp only [mem_solutionSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : (x + 3) * (x - 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- **Definition (Equivalent equations).** Two equations are equivalent equations if they have
the same solution set. -/
@[book "def:bal-equivalent-equations"]
def EquivalentEquations (A B C D : ℝ → ℝ) : Prop :=
  solutionSet A B = solutionSet C D

/-- **Theorem (Moves that keep the solution set).** Let $A = B$ be an equation, and let $c$ be a
number.

(a) The equation $A + c = B + c$ has the same solution set as $A = B$.

(b) If $c \ne 0$, the equation $c \cdot A = c \cdot B$ has the same solution set as $A = B$. -/
@[book "thm:bal-moves"]
theorem solutionSet_moves (A B : ℝ → ℝ) (c : ℝ) :
    solutionSet (fun x => A x + c) (fun x => B x + c) = solutionSet A B ∧
      (c ≠ 0 → solutionSet (fun x => c * A x) (fun x => c * B x) = solutionSet A B) := by
  refine ⟨?_, fun hc => ?_⟩
  · ext x
    simp only [mem_solutionSet, add_left_inj]
  · ext x
    simp only [mem_solutionSet, mul_right_inj' hc]

end Math3.S11
