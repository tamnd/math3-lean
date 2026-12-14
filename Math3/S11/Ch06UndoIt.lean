/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# S11 Chapter 6: Undo it: one-step and two-step equations

Each operation has an inverse operation that undoes it: adding and taking away the same number,
and, for a number other than 0, multiplying and dividing by it.
-/

namespace Math3.S11

/-- **Proposition (Inverse operations undo each other).** Let $x$ and $a$ be numbers. Then
$(x + a) - a = x$ and $(x - a) + a = x$. If $a \ne 0$, then also $(x \cdot a) \div a = x$ and
$(x \div a) \cdot a = x$. -/
@[book "prop:und-undo"]
theorem undo (x a : ℝ) :
    (x + a) - a = x ∧ (x - a) + a = x ∧ (a ≠ 0 → (x * a) / a = x ∧ (x / a) * a = x) :=
  ⟨add_sub_cancel_right x a, sub_add_cancel x a,
    fun ha => ⟨mul_div_cancel_right₀ x ha, div_mul_cancel₀ x ha⟩⟩

end Math3.S11
