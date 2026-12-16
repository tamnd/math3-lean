/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.GroupTheory.Perm.Cycle.Type
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch08PartitionsStirling`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (cycles and Stirling numbers in Lean).** In Mathlib a permutation of a finite type
`α` is `σ : Equiv.Perm α`, and `σ.cycleType : Multiset ℕ` is the multiset of the lengths of the
cycles of `σ` of length at least 2. Mathlib leaves out the fixed points. The numbers `S(n, k)` and
`c(n, k)` are `Nat.stirlingSecond n k` and `Nat.stirlingFirst n k`.

1. The theorem `Equiv.Perm.card_fixedPoints` says
   `Fintype.card (Function.fixedPoints σ) = Fintype.card α - σ.cycleType.sum`. Explain how to get
   the cycle type of this chapter from `σ.cycleType` and `Fintype.card α`.
2. Prove `(1 : Equiv.Perm (Fin 5)).cycleType = 0` with `Equiv.Perm.cycleType_one`, and say what
   it means.
3. State the recurrence for `S(n, k)` in Lean with `Nat.stirlingSecond_succ_succ`, and prove
   `Nat.stirlingSecond 6 3 = 90` and `Nat.stirlingFirst 5 2 = 50`.
4. If `τ = π σ π⁻¹` and `(a_1 ⋯ a_ℓ)` is a cycle of `σ`, then `(π(a_1) ⋯ π(a_ℓ))` is a cycle of
   `τ`.

In Lean: part 1 is the count of fixed points for the permutations of `Fin 8`. In part 4 the
cycle is a list `l` without repeats on which `σ` maps each entry to the next one, the last to the
first, and the claim is the same rule for `π * σ * π⁻¹` on the list `l.map π`. -/
@[book "exr:ptn-lean"]
def PtnLean : Prop :=
  (∀ σ : Equiv.Perm (Fin 8),
    Fintype.card (Function.fixedPoints σ) = 8 - σ.cycleType.sum) ∧
  (1 : Equiv.Perm (Fin 5)).cycleType = 0 ∧
  ((∀ n k : ℕ, Nat.stirlingSecond (n + 1) (k + 1) =
      (k + 1) * Nat.stirlingSecond n (k + 1) + Nat.stirlingSecond n k) ∧
    Nat.stirlingSecond 6 3 = 90 ∧ Nat.stirlingFirst 5 2 = 50) ∧
  ∀ (α : Type) (σ π : Equiv.Perm α) (l : List α), l.Nodup →
    (∀ (i : ℕ) (hi : i < l.length), σ l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) →
    (l.map π).Nodup ∧ ∀ (i : ℕ) (hi : i < (l.map π).length),
      (π * σ * π⁻¹) (l.map π)[i] =
        (l.map π)[(i + 1) % (l.map π).length]'(Nat.mod_lt _ (by omega))

/-- Replace `sorry` by your proof. -/
theorem ptnLean : PtnLean := by
  sorry

end Math3.Exercises.D1
