/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S11 Chapter 4: When are two expressions the same?

Equivalent expressions have the same value for each choice of numbers for the letters. The
letters together are one point of a type `α`, so one definition covers one letter or several.
-/

namespace Math3.S11

/-- **Definition (Equivalent expressions).** Two expressions are equivalent if they have the
same value for every number that you substitute for the letter. If the expressions have more
than one letter, they must have the same value for every choice of numbers for the letters. -/
@[book "def:sam-equivalent"]
def Equivalent {α : Type*} (f g : α → ℝ) : Prop :=
  ∀ x, f x = g x

/-- **Proposition (Two values decide for linear expressions).** Let $a$, $b$, $c$ and $d$ be
numbers. Suppose that $ax + b$ and $cx + d$ have the same value at $x = 0$ and the same value at
$x = 1$. Then $a = c$ and $b = d$, so the two expressions are equivalent. -/
@[book "prop:sam-two-values"]
theorem eq_of_two_values {a b c d : ℝ} (h0 : a * 0 + b = c * 0 + d)
    (h1 : a * 1 + b = c * 1 + d) :
    a = c ∧ b = d ∧ Equivalent (fun x : ℝ => a * x + b) (fun x => c * x + d) := by
  have hb : b = d := by linarith
  have ha : a = c := by linarith
  subst ha hb
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- **Proposition (The square of a sum).** For all numbers $a$ and $b$,
$(a + b)^2 = a^2 + 2ab + b^2$. -/
@[book "prop:sam-square-of-sum"]
theorem square_of_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

end Math3.S11
