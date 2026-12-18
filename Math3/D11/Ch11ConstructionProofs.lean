/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Function
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 11: construction proofs

This module states and proves results of Chapter 11 of the volume D11.

* The reflected Gray code and the proof that it works.
* De Bruijn sequences, the definition.
* The doubling step for the boxes of IMO 2010, Problem 5.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

/-! ### Gray codes -/

/-- **Definition (The reflected Gray code).** The reflected Gray code `G_d` is a list of the
binary words of length `d`. The list `G_1` is `0, 1`. For `d ≥ 1`, the list `G_{d+1}` is the
list `G_d` with a 0 put in front of each word, followed by the list `G_d` in reverse order with
a 1 put in front of each word.

In Lean: a word is a list of booleans, with `false` for 0 and `true` for 1. The list `G_0`
holds the empty word, and the rule for `G_{d+1}` gives `G_1 = 0, 1`. -/
@[book "def:cons-gray"]
def consGray : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (consGray d).map (false :: ·) ++ (consGray d).reverse.map (true :: ·)

/-- Two words differ in exactly one place: `v` is `u` with the letter at one place changed. -/
def ConsAdj (u v : List Bool) : Prop :=
  ∃ i, ∃ h : i < u.length, v = u.set i (!u[i])

lemma consAdj_symm {u v : List Bool} (h : ConsAdj u v) : ConsAdj v u := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, by simpa using hi, ?_⟩
  simp [List.set_set]

lemma consAdj_cons {u v : List Bool} (b : Bool) (h : ConsAdj u v) : ConsAdj (b :: u) (b :: v) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i + 1, by simpa using hi, by simp⟩

lemma consAdj_head (u : List Bool) : ConsAdj (false :: u) (true :: u) :=
  ⟨0, by simp, by simp⟩

lemma consGray_mem (d : ℕ) (w : List Bool) : w ∈ consGray d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [consGray]
  | succ d ih =>
    cases w with
    | nil => simp [consGray]
    | cons b u => cases b <;> simp [consGray, ih]

lemma consGray_nodup (d : ℕ) : (consGray d).Nodup := by
  induction d with
  | zero => simp [consGray]
  | succ d ih =>
    rw [consGray, List.nodup_append]
    refine ⟨ih.map List.cons_injective, (List.nodup_reverse.2 ih).map List.cons_injective, ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha hb
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨v, _, rfl⟩ := hb
    simp

lemma consGray_chain (d : ℕ) : (consGray d).IsChain ConsAdj := by
  induction d with
  | zero => exact List.isChain_singleton _
  | succ d ih =>
    rw [consGray, List.isChain_append, List.isChain_map, List.isChain_map, List.isChain_reverse]
    refine ⟨ih.imp fun a b h => consAdj_cons false h,
      ih.imp fun a b h => consAdj_cons true (consAdj_symm h), ?_⟩
    intro x hx y hy
    rw [List.getLast?_map] at hx
    rw [List.head?_map, List.head?_reverse] at hy
    cases h : (consGray d).getLast? with
    | none =>
      rw [h] at hx
      simp at hx
    | some u =>
      rw [h] at hx hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
      subst hx
      subst hy
      exact consAdj_head u

lemma consGray_cyclic (d : ℕ) (hd : 1 ≤ d) :
    ∀ u ∈ (consGray d).getLast?, ∀ v ∈ (consGray d).head?, ConsAdj u v := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  intro u hu v hv
  cases h : (consGray k).head? with
  | none =>
    rw [List.head?_eq_none_iff] at h
    have := (consGray_mem k (List.replicate k false)).2 (by simp)
    rw [h] at this
    simp at this
  | some w =>
    have h1 : (consGray (k + 1)).getLast? = some (true :: w) := by
      simp [consGray, List.getLast?_append, h]
    have h2 : (consGray (k + 1)).head? = some (false :: w) := by
      simp [consGray, List.head?_append, h]
    rw [h1, Option.mem_some_iff] at hu
    rw [h2, Option.mem_some_iff] at hv
    subst hu hv
    exact consAdj_symm (consAdj_head w)

/-- **Proposition (The Gray code works).** For every `d ≥ 1`, the list `G_d` contains each binary
word of length `d` exactly once. Each word of `G_d` differs from the next one in exactly one
place, and the last word differs from the first one in exactly one place. -/
@[book "prop:cons-gray"]
theorem cons_gray (d : ℕ) (hd : 1 ≤ d) :
    (∀ w, w ∈ consGray d ↔ w.length = d) ∧ (consGray d).Nodup ∧
      (consGray d).IsChain ConsAdj ∧
      ∀ u ∈ (consGray d).getLast?, ∀ v ∈ (consGray d).head?, ConsAdj u v :=
  ⟨consGray_mem d, consGray_nodup d, consGray_chain d, consGray_cyclic d hd⟩

/-- **Definition (De Bruijn sequence).** Let `k ≥ 1`. A de Bruijn sequence of order `k` is a
sequence `b₁, b₂, …, b_{2^k}` of bits such that the `2^k` words `b_i b_{i+1} … b_{i+k-1}`, for
`i = 1, …, 2^k`, are all different. The indices are taken modulo `2^k`.

In Lean: the sequence is a function `b` on `ℕ` with period `2^k`, the bits are booleans, and the
words start at `i = 0, …, 2^k - 1`. -/
@[book "def:cons-de-bruijn"]
def ConsDeBruijn (k : ℕ) (b : ℕ → Bool) : Prop :=
  (∀ i, b (i + 2 ^ k) = b i) ∧
    Set.InjOn (fun i => fun j : Fin k => b (i + j)) (Set.Iio (2 ^ k))

/-! ### Boxes of coins -/

/-- The moves inside three boxes `B_k, B_{k+1}, B_{k+2}` of IMO 2010, Problem 5. A move of type 1
takes a coin from a box and adds two coins to the next box. A move of type 2 takes a coin from
`B_k` and exchanges the contents of `B_{k+1}` and `B_{k+2}`. -/
inductive ConsBoxStep : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop
  | first (x y z : ℕ) : ConsBoxStep (x + 1, y, z) (x, y + 2, z)
  | second (x y z : ℕ) : ConsBoxStep (x, y + 1, z) (x, y, z + 2)
  | swap (x y z : ℕ) : ConsBoxStep (x + 1, y, z) (x, z, y)

lemma cons_box_empty (x z : ℕ) :
    ∀ y, Relation.ReflTransGen ConsBoxStep (x, y, z) (x, 0, z + 2 * y) := by
  intro y
  induction y generalizing z with
  | zero => exact Relation.ReflTransGen.refl
  | succ y ih =>
    have h := ih (z + 2)
    rw [show z + 2 + 2 * y = z + 2 * (y + 1) by omega] at h
    exact Relation.ReflTransGen.head (ConsBoxStep.second x y z) h

lemma cons_box_double (x y : ℕ) :
    Relation.ReflTransGen ConsBoxStep (x + 1, y, 0) (x, 2 * y, 0) := by
  have h := cons_box_empty (x + 1) 0 y
  rw [zero_add] at h
  exact h.tail (ConsBoxStep.swap x 0 (2 * y))

lemma cons_box_iterate (x : ℕ) :
    ∀ y, Relation.ReflTransGen ConsBoxStep (x, y, 0) (0, 2 ^ x * y, 0) := by
  induction x with
  | zero =>
    intro y
    simp only [pow_zero, one_mul]
    exact Relation.ReflTransGen.refl
  | succ x ih =>
    intro y
    have h := ih (2 * y)
    rw [show 2 ^ x * (2 * y) = 2 ^ (x + 1) * y by ring] at h
    exact (cons_box_double x y).trans h

/-- **Lemma (Doubling).** Let `a ≥ 1` and `k ≤ 4`. The state `(a, 0, 0)` of the boxes
`B_k, B_{k+1}, B_{k+2}` can become `(0, 2^a, 0)`.

In Lean: the three boxes are a triple, and the moves are those of `ConsBoxStep`, which stay
inside the three boxes. -/
@[book "lem:cons-double"]
theorem cons_double (a : ℕ) (ha : 1 ≤ a) :
    Relation.ReflTransGen ConsBoxStep (a, 0, 0) (0, 2 ^ a, 0) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  have h := cons_box_iterate x 2
  rw [show 2 ^ x * 2 = 2 ^ (x + 1) by ring] at h
  exact Relation.ReflTransGen.head (ConsBoxStep.first x 0 0) h

end Math3.D11
