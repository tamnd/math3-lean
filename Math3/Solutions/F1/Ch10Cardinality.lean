/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch10Cardinality

/-!
# F1 Proofs, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:card-lean-pigeonhole`. The lemma
`Fintype.exists_ne_map_eq_of_card_lt` needs `9 < 10`, and `simp` checks it. Ten pigeons in nine
holes: two pigeons share a hole. -/
@[book "exr:card-lean-pigeonhole"]
theorem cardLeanPigeonhole : Math3.Exercises.F1.CardLeanPigeonhole := fun f =>
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

/-- Solution of the exercise `exr:card-lean-cantor`. Apply `ha` to `a`: then `f a a` equals its
own flip `!f a a`, and no Boolean value does. -/
@[book "exr:card-lean-cantor"]
theorem cardLeanCantor : Math3.Exercises.F1.CardLeanCantor := by
  intro α f hf
  obtain ⟨a, ha⟩ := hf (fun x => !f x x)
  have h := congrFun ha a
  simp at h

/-- The bijection between `ℕ` and the odd natural numbers. -/
def cardOddEquiv : ℕ ≃ {n : ℕ // Odd n} where
  toFun n := ⟨2 * n + 1, odd_two_mul_add_one n⟩
  invFun m := m.1 / 2
  left_inv n := by
    change (2 * n + 1) / 2 = n
    omega
  right_inv m := by
    obtain ⟨k, hk⟩ := m.2
    ext
    change 2 * (m.1 / 2) + 1 = m.1
    omega

/-- Solution of the exercise `exr:card-lean-odd`. Both proofs are `omega`: `(2n + 1) / 2 = n`,
and `2(m / 2) + 1 = m` for `m = 2k + 1`. So `(cardOddEquiv 4).1 = 9`, and
`cardOddEquiv.symm ⟨11, _⟩ = 5`. -/
@[book "exr:card-lean-odd"]
theorem cardLeanOdd : Math3.Exercises.F1.CardLeanOdd :=
  ⟨cardOddEquiv, fun _ => rfl, fun _ => rfl⟩

end Math3.Solutions.F1
