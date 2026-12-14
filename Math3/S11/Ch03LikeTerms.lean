/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# S11 Chapter 3: Like terms and brackets

The distributive law, and linear expressions. An expression in `x` is a function `ℝ → ℝ`. It is
linear when it has the values of `a * x + b` for two fixed numbers `a` and `b`.
-/

namespace Math3.S11

/-- **Proposition (The distributive law).** For all numbers $a$, $b$ and $c$, we have
$a(b + c) = ab + ac$. -/
@[book "prop:lik-distributive"]
theorem distributive (a b c : ℝ) : a * (b + c) = a * b + a * c :=
  mul_add a b c

/-- **Definition (Linear expression).** A linear expression in $x$ is an expression that we can
write as $ax + b$, where $a$ and $b$ are numbers. -/
@[book "def:lik-linear-expression"]
def IsLinearExpression (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x, f x = a * x + b

end Math3.S11
