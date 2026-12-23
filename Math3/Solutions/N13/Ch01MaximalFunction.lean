/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Math3.Exercises.N13.Ch01MaximalFunction

/-!
# N13 Harmonic Analysis, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch01MaximalFunction`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- A point lies in the dyadic interval `[k 2^(-i), (k+1) 2^(-i))` if and only if the floor of
`x 2^i` is `k`. -/
theorem mem_dyadicIco_iff (x : ℝ) (i k : ℤ) :
    x ∈ Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)) ↔ ⌊x * 2 ^ i⌋ = k := by
  rw [Int.floor_eq_iff, Set.mem_Ico, zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]

/-- The floor at a coarser level is the integer quotient of the floor at a finer level. -/
theorem floor_coarse (x : ℝ) (i : ℤ) (d : ℕ) : ⌊x * 2 ^ i⌋ = ⌊x * 2 ^ (i + d)⌋ / 2 ^ d := by
  have h : x * 2 ^ i = x * 2 ^ (i + d) / ((2 ^ d : ℕ) : ℝ) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero d two_ne_zero)]
  rw [h, Int.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- An interval of the level `i + d` lies in the interval of the level `i` that holds it, or it
is disjoint from the interval of the level `i`. -/
theorem dyadicIco_aux (i : ℤ) (d : ℕ) (k l : ℤ) :
    Set.Ico ((l : ℝ) * 2 ^ (-(i + d))) ((l + 1) * 2 ^ (-(i + d))) ⊆
        Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)) ∨
      Disjoint (Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)))
        (Set.Ico ((l : ℝ) * 2 ^ (-(i + d))) ((l + 1) * 2 ^ (-(i + d)))) := by
  by_cases h : k = l / 2 ^ d
  · left
    intro x hx
    rw [mem_dyadicIco_iff] at hx ⊢
    rw [floor_coarse x i d, hx, h]
  · right
    refine Set.disjoint_left.2 fun x hk hl => h ?_
    rw [mem_dyadicIco_iff] at hk hl
    rw [← hk, floor_coarse x i d, hl]

/-- Solution of the exercise `exr:hmx-lean`.
A point `x` lies in `[k 2^(-i), (k+1) 2^(-i))` exactly when `⌊x 2^i⌋ = k`. For `i ≤ j` write
`j = i + d`. The floor at the level `i` is the quotient of the floor at the level `j` by `2^d`.
So the interval of the level `j` lies in the interval of the level `i` with the index
`l / 2^d`, and it is disjoint from all other intervals of the level `i`. -/
@[book "exr:hmx-lean"]
theorem hmxLean : HmxLean := by
  delta HmxLean
  intro i j k l
  rcases le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d := ⟨(j - i).toNat, by omega⟩
    rcases dyadicIco_aux i d k l with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = j + d := ⟨(i - j).toNat, by omega⟩
    rcases dyadicIco_aux j d l k with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

end Math3.Solutions.N13
