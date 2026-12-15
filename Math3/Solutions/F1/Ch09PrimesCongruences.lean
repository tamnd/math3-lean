/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.F1.Ch09PrimesCongruences

/-!
# F1 Proofs, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:pc-lean-euclid`. Let `p` be the least prime factor of `n! + 1`,
which is prime because `n! + 1 ≠ 1`. If `p ≤ n`, then `p ∣ n!` (`h1`). Also `p ∣ n! + 1` (`h2`),
so `p ∣ 1` (`h3`). Then `p = 1`, but a prime is greater than 1. -/
@[book "exr:pc-lean-euclid"]
theorem pcLeanEuclid : Math3.Exercises.F1.PcLeanEuclid := by
  intro n
  have hp : (n.factorial + 1).minFac.Prime :=
    Nat.minFac_prime (by have := Nat.factorial_pos n; omega)
  refine ⟨(n.factorial + 1).minFac, ?_, hp⟩
  by_contra h
  push Not at h
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := (hp.dvd_factorial).mpr h
  have h2 := Nat.minFac_dvd (n.factorial + 1)
  have h3 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- Solution of the exercise `exr:pc-lean-congr`. The first part is `Int.modEq_iff_dvd`. For the
sum the witness is `k + l`. For the product, `bd - ac = c(b - a) + b(d - c)`, so the witness is
`c * k + b * l`, as in the proof of the rules of congruences. -/
@[book "exr:pc-lean-congr"]
theorem pcLeanCongr : Math3.Exercises.F1.PcLeanCongr := by
  refine ⟨fun n a b => Int.modEq_iff_dvd.symm, ?_, ?_⟩
  · intro n a b c d h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    exact ⟨k + l, by linear_combination hk + hl⟩
  · intro n a b c d h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    exact ⟨c * k + b * l, by linear_combination c * hk + b * hl⟩

end Math3.Solutions.F1
