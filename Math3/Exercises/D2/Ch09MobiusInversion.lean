/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch09MobiusInversion
import Math3.Core

/-!
# D2 Combinatorics, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch09MobiusInversion`.
-/

namespace Math3.Exercises.D2

open Finset

/-- **Exercise (the totient function).** Compute `φ(360)` with the totient sum. Show that `∑_{d ∣ n}
μ(d)^2 = 2^r`, where `r` is the number of prime factors of `n`. Let `g(n) = ∑_{d ∣ n} μ(d) φ(d)`.
Show that `g(p^a) = 2 - p` for `a ≥ 1`, and that `g(mn) = g(m) g(n)` when `gcd(m, n) = 1`.

In Lean: part 1, the value `φ(360) = 96`, and the product formula at `360 = 2^3 · 3^2 · 5`.

Partial: Task 1 is stated and proved. Tasks 2 and 3 are not proved in Lean. -/
@[book "exr:mob-totient"]
def MobTotient : Prop :=
  Nat.totient 360 = 96 ∧ (360 : ℚ) * (1 - 2⁻¹) * (1 - 3⁻¹) * (1 - 5⁻¹) = 96

/-- Replace `sorry` by your proof. -/
theorem mobTotient : MobTotient := by
  sorry

end Math3.Exercises.D2
