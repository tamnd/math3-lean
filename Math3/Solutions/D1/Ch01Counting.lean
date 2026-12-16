/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch01Counting

/-!
# D1 Discrete Mathematics, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of D1 Discrete Mathematics. Each proof here is
complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:cnt-product-rule-lean`. The type `α × β × γ` is
`α × (β × γ)`, so two uses of `Fintype.card_prod` and `Nat.mul_assoc` give the product rule.
`simp` uses `Fintype.card_fun` and `Fintype.card_fin` to give `n ^ m` functions. -/
@[book "exr:cnt-product-rule-lean"]
theorem cntProductRuleLean : Math3.Exercises.D1.CntProductRuleLean := by
  refine ⟨fun α β γ _ _ _ => ?_, fun m n => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_assoc]
  · simp

end Math3.Solutions.D1
