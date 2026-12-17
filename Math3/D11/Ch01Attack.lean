/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 1: how to attack a problem

This module states and proves the results of Chapter 1 of the volume D11.

* The Josephus game as a process on a list, its halving recursion and the closed form of the
  survivor.
* The product of `k` consecutive integers and the factorial `k!`.
* The bound `1 + 1/4 + ⋯ + 1/n² ≤ 2 - 1/n`.
* The split of `{1, …, n}` into two sets with the same sum.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### The Josephus game -/

/-- The game on a circle of people, given as a list read from the person whose turn it is: the
first person skips, the second person leaves, and the turn passes to the third. The value is the
last person left. -/
def atkSurvivor : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: _ :: rest => atkSurvivor (rest ++ [a])
termination_by l => l.length

/-- The survivor `J(n)` of the Josephus game with the people `1, …, n`. -/
def atkJ (n : ℕ) : ℕ := atkSurvivor (List.range' 1 n)

theorem atkSurvivor_cons_cons (a b : ℕ) (rest : List ℕ) :
    atkSurvivor (a :: b :: rest) = atkSurvivor (rest ++ [a]) := by
  rw [atkSurvivor]

/-- The game commutes with a renaming of the people. -/
theorem atkSurvivor_map (f : ℕ → ℕ) (l : List ℕ) (hl : l ≠ []) :
    atkSurvivor (l.map f) = f (atkSurvivor l) := by
  induction l using atkSurvivor.induct with
  | case1 => exact absurd rfl hl
  | case2 a => simp [atkSurvivor]
  | case3 a b rest ih =>
    rw [List.map_cons, List.map_cons, atkSurvivor_cons_cons, atkSurvivor_cons_cons, ← ih (by simp),
      List.map_append, List.map_singleton]

/-- One round of the game on the pairs `f k, g k` keeps the first person of each pair. -/
theorem atkSurvivor_flatMap (f g : ℕ → ℕ) (l rest : List ℕ) :
    atkSurvivor (l.flatMap (fun k => [f k, g k]) ++ rest) = atkSurvivor (rest ++ l.map f) := by
  induction l generalizing rest with
  | nil => simp
  | cons k l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [atkSurvivor_cons_cons, List.append_assoc, ih]
    simp

theorem atk_range'_double (n : ℕ) :
    List.range' 1 (2 * n) = (List.range' 1 n).flatMap (fun k => [2 * k - 1, 2 * k]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : List.range' (1 + 2 * n) 2 = [2 * (1 + 1 * n) - 1, 2 * (1 + 1 * n)] := by
      rw [show 2 * (1 + 1 * n) - 1 = 1 + 2 * n by omega,
        show 2 * (1 + 1 * n) = 1 + 2 * n + 1 by ring]
      rfl
    rw [show 2 * (n + 1) = 2 * n + 2 by ring,
      ← List.range'_append_1 (s := 1) (m := 2 * n) (n := 2), ih,
      List.range'_concat (s := 1) (n := n), List.flatMap_append, e]
    simp

/-- **The halving recursion.** For each `n ≥ 1`, `J(2n) = 2J(n) - 1` and `J(2n + 1) = 2J(n) + 1`,
with `J(1) = 1`. -/
@[book "lem:atk-josephus-rec"]
theorem atkJ_rec (n : ℕ) (hn : 1 ≤ n) :
    atkJ (2 * n) = 2 * atkJ n - 1 ∧ atkJ (2 * n + 1) = 2 * atkJ n + 1 ∧ atkJ 1 = 1 := by
  have hne : List.range' 1 n ≠ [] := by
    rw [Ne, List.range'_eq_nil_iff]; omega
  refine ⟨?_, ?_, by simp [atkJ, List.range'_succ, atkSurvivor]⟩
  · have h := atkSurvivor_flatMap (fun k => 2 * k - 1) (fun k => 2 * k) (List.range' 1 n) []
    rw [List.append_nil, List.nil_append] at h
    simp only [atkJ]
    rw [atk_range'_double, h, atkSurvivor_map _ _ hne]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hshift : ∀ s k, (List.range' (s + 1) k).map (fun k => 2 * k - 1) =
        (List.range' s k).map (fun k => 2 * k + 1) := by
      intro s k
      induction k generalizing s with
      | zero => rfl
      | succ k ih =>
        rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, ih]
        congr 1
    have h1 : List.range' 1 (2 * (m + 1) + 1) =
        List.range' 1 (2 * (m + 1)) ++ [2 * m + 3] := by
      rw [← List.range'_append_1 (s := 1) (m := 2 * (m + 1)) (n := 1)]
      rw [show 1 + 2 * (m + 1) = 2 * m + 3 by ring]
      rfl
    have h2 : (List.range' 1 m).map (fun k => 2 * k + 1) ++ [2 * m + 3] =
        (List.range' 1 (m + 1)).map (fun k => 2 * k + 1) := by
      rw [List.range'_concat (s := 1) (n := m), List.map_append, List.map_singleton]
      congr 2
      omega
    have h3 := atkSurvivor_flatMap (fun k => 2 * k - 1) (fun k => 2 * k) (List.range' 1 (m + 1))
      [2 * m + 3]
    simp only [atkJ]
    rw [h1, atk_range'_double, h3, List.range'_succ (s := 1) (n := m), List.map_cons,
      List.singleton_append, atkSurvivor_cons_cons, hshift, h2, atkSurvivor_map _ _ (by simp)]
    rfl

/-- **The survivor.** If `n = 2^m + l` with `0 ≤ l < 2^m`, then `J(n) = 2l + 1`. -/
@[book "prop:atk-josephus"]
theorem atkJ_eq (m l : ℕ) (hl : l < 2 ^ m) : atkJ (2 ^ m + l) = 2 * l + 1 := by
  induction m generalizing l with
  | zero =>
    obtain rfl : l = 0 := by simpa using hl
    simp [atkJ, atkSurvivor]
  | succ m ih =>
    have h1 : ∀ k, 1 ≤ 2 ^ m + k := fun k => by have := Nat.one_le_two_pow (n := m); omega
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < 2 ^ m := by rw [pow_succ] at hl; omega
      have h := (atkJ_rec (2 ^ m + k) (h1 k)).1
      rw [ih k hk] at h
      rw [show 2 ^ (m + 1) + (k + k) = 2 * (2 ^ m + k) by ring, h]
      omega
    · have hk : k < 2 ^ m := by rw [pow_succ] at hl; omega
      have h := (atkJ_rec (2 ^ m + k) (h1 k)).2.1
      rw [ih k hk] at h
      rw [show 2 ^ (m + 1) + (2 * k + 1) = 2 * (2 ^ m + k) + 1 by ring, h]

/-! ### Products of consecutive integers -/

/-- **Products of consecutive integers.** The product of `k` consecutive integers is divisible
by `k!`. -/
@[book "prop:atk-consecutive-product"]
theorem atk_factorial_dvd_prod (k : ℕ) (n : ℤ) : (k.factorial : ℤ) ∣ ∏ i ∈ range k, (n + i) :=
  Nat.factorial_coe_dvd_prod k n

/-! ### A stronger bound -/

/-- **A stronger bound.** For each `n ≥ 1`, `1 + 1/4 + ⋯ + 1/n² ≤ 2 - 1/n`. In particular the sum
is less than 2. -/
@[book "prop:atk-inverse-squares"]
theorem atk_inverse_squares (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / n ∧
      ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 < 2 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ hn0.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (mul_pos hn0 (by positivity))]
        nlinarith
      push_cast
      linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨key n hn, lt_of_le_of_lt (key n hn) ?_⟩
  have : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
  linarith

/-! ### Equal sums -/

theorem atk_sum_Icc_mul_two (n : ℕ) : (∑ i ∈ Icc 1 n, i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring

/-- **Equal sums.** The set `{1, 2, …, n}` can be split into two sets with the same sum if and only
if `n ≡ 0 (mod 4)` or `n ≡ 3 (mod 4)`. -/
@[book "prop:atk-equal-split"]
theorem atk_equal_split (n : ℕ) :
    (∃ A ⊆ Icc 1 n, ∑ i ∈ A, i = ∑ i ∈ Icc 1 n \ A, i) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  have hsplit : ∀ A ⊆ Icc 1 n,
      (∑ i ∈ A, i = ∑ i ∈ Icc 1 n \ A, i ↔ (∑ i ∈ A, i) * 4 = n * (n + 1)) := by
    intro A hA
    have h1 : ∑ i ∈ Icc 1 n \ A, i + ∑ i ∈ A, i = ∑ i ∈ Icc 1 n, i := sum_sdiff hA
    rw [← atk_sum_Icc_mul_two n]
    omega
  constructor
  · rintro ⟨A, hA, h⟩
    rw [hsplit A hA] at h
    have h0 : n * (n + 1) % 4 = 0 := by rw [← h]; simp
    have h4 := Nat.mod_lt n (show 4 > 0 by norm_num)
    rw [Nat.mul_mod, Nat.add_mod] at h0
    interval_cases hr : n % 4 <;> omega
  · intro h
    suffices ∀ q, (∃ A ⊆ Icc 1 (4 * q), (∑ i ∈ A, i) * 4 = 4 * q * (4 * q + 1)) ∧
        (∃ A ⊆ Icc 1 (4 * q + 3), (∑ i ∈ A, i) * 4 = (4 * q + 3) * (4 * q + 3 + 1)) by
      rcases h with h | h
      · obtain ⟨A, hA, hs⟩ := (this (n / 4)).1
        rw [show 4 * (n / 4) = n by omega] at hA hs
        exact ⟨A, hA, (hsplit A hA).2 hs⟩
      · obtain ⟨A, hA, hs⟩ := (this (n / 4)).2
        rw [show 4 * (n / 4) + 3 = n by omega] at hA hs
        exact ⟨A, hA, (hsplit A hA).2 hs⟩
    have step : ∀ m, (∃ A ⊆ Icc 1 m, (∑ i ∈ A, i) * 4 = m * (m + 1)) →
        ∃ A ⊆ Icc 1 (m + 4), (∑ i ∈ A, i) * 4 = (m + 4) * (m + 4 + 1) := by
      rintro m ⟨A, hA, hs⟩
      have h1 : m + 1 ∉ A := fun h => by have := mem_Icc.1 (hA h); omega
      have h4 : m + 4 ∉ insert (m + 1) A := by
        rw [mem_insert]
        rintro (h | h)
        · omega
        · have := mem_Icc.1 (hA h); omega
      refine ⟨insert (m + 4) (insert (m + 1) A), ?_, ?_⟩
      · intro x hx
        simp only [mem_insert] at hx
        rw [mem_Icc]
        rcases hx with rfl | rfl | hx
        · omega
        · omega
        · have := mem_Icc.1 (hA hx); omega
      · have e : (m + 4) * (m + 4 + 1) = m * (m + 1) + 8 * m + 20 := by ring
        rw [sum_insert h4, sum_insert h1, e]
        omega
    intro q
    induction q with
    | zero => exact ⟨⟨∅, by simp, by simp⟩, ⟨{3}, by simp, by simp⟩⟩
    | succ q ih =>
      refine ⟨?_, ?_⟩
      · rw [show 4 * (q + 1) = 4 * q + 4 by ring]
        exact step _ ih.1
      · rw [show 4 * (q + 1) + 3 = 4 * q + 3 + 4 by ring]
        exact step _ ih.2

end Math3.D11
