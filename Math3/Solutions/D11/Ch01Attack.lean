/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Math3.Exercises.D11.Ch01Attack

/-!
# D11 Olympiad Combinatorics, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of D11 Olympiad Combinatorics, stated in
`Math3.Exercises.D11.Ch01Attack`. Each proof here is complete.
-/

namespace Math3.Solutions.D11

open Math3.Exercises.D11

/-- Solution of the exercise `exr:atk-lean`: induction on `m`, with a split of `l` into an even and
an odd case, and `decide` for the eleven values. -/
@[book "exr:atk-lean"]
theorem atkLean : AtkLean := by
  refine ⟨fun J h1 hrec m => ?_, by decide⟩
  induction m with
  | zero =>
    intro l hl
    obtain rfl : l = 0 := by simpa using hl
    simpa using h1
  | succ m ih =>
    intro l hl
    have hm : ∀ k, 1 ≤ 2 ^ m + k := fun k => by have := Nat.one_le_two_pow (n := m); omega
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < 2 ^ m := by rw [pow_succ] at hl; omega
      have h := (hrec (2 ^ m + k) (hm k)).1
      rw [ih k hk] at h
      rw [show 2 ^ (m + 1) + (k + k) = 2 * (2 ^ m + k) by ring, h]
      omega
    · have hk : k < 2 ^ m := by rw [pow_succ] at hl; omega
      have h := (hrec (2 ^ m + k) (hm k)).2
      rw [ih k hk] at h
      rw [show 2 ^ (m + 1) + (2 * k + 1) = 2 * (2 ^ m + k) + 1 by ring, h]

end Math3.Solutions.D11
