/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Totient
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch05InclusionExclusion`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (the totient in Lean).** In Lean with Mathlib, `Nat.totient n` is `φ(n)`, and
`Nat.totient_prime_pow` says that for a prime `p` and `0 < n`, `φ (p ^ n) = p ^ (n - 1) * (p - 1)`.

1. Prove `Nat.totient 8 = 4` from `Nat.totient_prime_pow` and `Nat.prime_two`.
2. State the formula `φ(p ^ a) = p ^ a - p ^ (a - 1)` in Lean, for a prime `p` and `a ≥ 1`, and
   prove it from `Nat.totient_prime_pow`. -/
@[book "exr:ie-totient-lean"]
def IeTotientLean : Prop :=
  Nat.totient 8 = 4 ∧
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.totient (p ^ a) = p ^ a - p ^ (a - 1)

/-- Replace `sorry` by your proof. -/
theorem ieTotientLean : IeTotientLean := by
  sorry

end Math3.Exercises.D1
