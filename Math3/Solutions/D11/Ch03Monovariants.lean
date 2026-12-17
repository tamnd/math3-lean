/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.WellFounded
import Math3.Exercises.D11.Ch03Monovariants

/-!
# D11 Olympiad Combinatorics, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of D11 Olympiad Combinatorics, stated in
`Math3.Exercises.D11.Ch03Monovariants`. Each proof here is complete.
-/

namespace Math3.Solutions.D11

open Math3.Exercises.D11

/-- Solution of the exercise `exr:mono-lean`: the values `f (s n) + n` stay at most `f (s 0)`,
which fails for `n = f (s 0) + 1`. The order on pairs is `WellFounded.prod_lex`. -/
@[book "exr:mono-lean"]
theorem monoLean : MonoLean := by
  refine ⟨fun σ step f hf => ?_, WellFounded.prod_lex wellFounded_lt wellFounded_lt⟩
  rintro ⟨s, hs⟩
  have key : ∀ n, f (s n) + n ≤ f (s 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hf _ _ (hs n); omega
  have := key (f (s 0) + 1)
  omega

end Math3.Solutions.D11
