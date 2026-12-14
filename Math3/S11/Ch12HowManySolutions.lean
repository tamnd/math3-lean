/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Basic
import Math3.S11.Ch04SameExpressions
import Math3.S11.Ch05Balance

/-!
# S11 Chapter 12: No solution, one solution, every number

An equation `a * x = b` has exactly one solution, no solution, or every number as a solution.
An identity is an equation that every number solves. Squaring both sides keeps each solution,
but it can add new ones.
-/

namespace Math3.S11

/-- **Definition (Identity).** An equation is an identity if every number is a solution of it.
An equation is an identity exactly when its two sides are equivalent expressions. -/
@[book "def:how-identity"]
def IsIdentity (A B : ℝ → ℝ) : Prop :=
  ∀ x, IsSolution A B x

/-- An equation is an identity exactly when its two sides are equivalent expressions. -/
theorem isIdentity_iff_equivalent (A B : ℝ → ℝ) : IsIdentity A B ↔ Equivalent A B :=
  Iff.rfl

/-- **Theorem (The three cases of ax = b).** Let $a$ and $b$ be numbers.

(a) If $a \ne 0$, the equation $ax = b$ has exactly one solution, $x = \frac{b}{a}$.

(b) If $a = 0$ and $b \ne 0$, the equation $ax = b$ has no solution.

(c) If $a = 0$ and $b = 0$, every number is a solution of $ax = b$. -/
@[book "thm:how-ax-b"]
theorem solutionSet_mul_eq (a b : ℝ) :
    (a ≠ 0 → solutionSet (fun x => a * x) (fun _ => b) = {b / a}) ∧
      (a = 0 → b ≠ 0 → solutionSet (fun x => a * x) (fun _ => b) = ∅) ∧
      (a = 0 → b = 0 → solutionSet (fun x => a * x) (fun _ => b) = Set.univ) := by
  refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · ext x
    rw [mem_solutionSet, Set.mem_singleton_iff, eq_div_iff ha, mul_comm]
  · ext x
    rw [mem_solutionSet, ha, zero_mul]
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun h => hb h.symm
  · ext x
    rw [mem_solutionSet, ha, hb, zero_mul]
    simp only [Set.mem_univ]

/-- **Proposition (Squaring keeps the old solutions).** Let $A = B$ be an equation. Every
solution of $A = B$ is also a solution of $A^2 = B^2$. -/
@[book "prop:how-square-keeps"]
theorem solutionSet_subset_sq (A B : ℝ → ℝ) :
    solutionSet A B ⊆ solutionSet (fun x => A x ^ 2) (fun x => B x ^ 2) := by
  intro x hx
  rw [mem_solutionSet] at hx ⊢
  rw [hx]

end Math3.S11
