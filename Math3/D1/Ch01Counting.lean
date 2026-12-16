/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Math3.Core

/-!
# D1 Chapter 1: Counting principles

This module states and proves the results of Chapter 1 of the volume D1.

* The set `[n] = {1, ..., n}` is `cntUpTo n`, and a set has `n` elements when it is in bijection
  with `[n]`. This agrees with Mathlib's `Set.ncard` on finite sets. A bijection keeps the size.
* The sum rule and the rule of the complement, for Mathlib's finite sets `Finset`, with
  `Finset.card`.
* The product rule, for pairs and for sets of lists built in `k` steps with a fixed number of
  options at each step.
* Words of length `k` over `A` are the maps `Fin k → A`. The counts of functions and of subsets,
  from Mathlib's `Fintype.card_fun` and `Finset.card_powerset`.
* The two listing algorithms of the chapter, all subsets of `[n]` by bit masks and all words of
  length `k` by an odometer, as programs that run, with the proof that each lists every object
  exactly once.
* Even and odd subsets by a bijection, double counting, the handshake count and its corollary on
  odd counts, with Mathlib's form for a `SimpleGraph`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Function

/-! ### What it means to count -/

/-- The set `[n] = {1, 2, ..., n}` of the book, with `[0] = ∅`. -/
def cntUpTo (n : ℕ) : Set ℕ :=
  Set.Icc 1 n

/-- The set `[n]` has `n` elements in Mathlib's sense. -/
theorem natCard_cntUpTo (n : ℕ) : Nat.card (cntUpTo n) = n := by
  rw [cntUpTo, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Set.toFinset_Icc,
    Nat.card_Icc]
  omega

instance (n : ℕ) : Finite (cntUpTo n) := by
  rw [cntUpTo]
  infer_instance

/-- For an integer `n ≥ 0`, let `[n] = {1, 2, ..., n}`, with `[0] = ∅`. A set `A` is finite with
`n` elements if there is a bijection `f : [n] → A`. The number `n` is the size of `A`, written
`|A|`.

In Lean: `CntHasSize A n` says that `A` is finite with `n` elements. By `cntHasSize_iff` this is
Mathlib's `A.Finite ∧ A.ncard = n`, so the size `|A|` is `A.ncard`, and `Finset.card` for a
`Finset`. -/
@[book "def:finite-count"]
def CntHasSize {α : Type*} (A : Set α) (n : ℕ) : Prop :=
  ∃ f : cntUpTo n → A, Bijective f

/-- A set has `n` elements in the sense of the book exactly when it is finite and Mathlib's
`Set.ncard` gives `n`. -/
theorem cntHasSize_iff {α : Type*} (A : Set α) (n : ℕ) :
    CntHasSize A n ↔ A.Finite ∧ A.ncard = n := by
  constructor
  · rintro ⟨f, hf⟩
    have : Finite A := Finite.of_surjective f hf.2
    refine ⟨Set.toFinite A, ?_⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective f hf, natCard_cntUpTo]
  · rintro ⟨hA, hn⟩
    have : Finite A := hA
    have h : Nat.card (cntUpTo n) = Nat.card A := by
      rw [natCard_cntUpTo, Nat.card_coe_set_eq, hn]
    obtain ⟨e⟩ := Finite.card_eq.1 h
    exact ⟨e, e.bijective⟩

/-- Let `A` be a finite set and let `g : A → B` be a bijection. Then `B` is finite and
`|B| = |A|`.

In Lean: the hypothesis is that `A` has `n` elements, and the conclusion is that `B` has `n`
elements. -/
@[book "prop:cnt-same-size"]
theorem cnt_same_size {α β : Type*} {A : Set α} {B : Set β} {n : ℕ} (hA : CntHasSize A n)
    (g : A → B) (hg : Bijective g) : CntHasSize B n := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨g ∘ f, hg.comp hf⟩

/-- The integers from 15 to 40 number 26. -/
theorem cnt_range_example : (Finset.Icc 15 40).card = 26 := by
  rw [Nat.card_Icc]

/-! ### The sum rule -/

/-- Let `A` and `B` be disjoint finite sets. Then `A ∪ B` is finite and `|A ∪ B| = |A| + |B|`.
More generally, if `A₁, ..., A_k` are finite sets and `Aᵢ ∩ Aⱼ = ∅` for all `i ≠ j`, then
`|A₁ ∪ ... ∪ A_k| = |A₁| + ... + |A_k|`.

In Lean: finite sets are `Finset`s, so the union is finite by its type. The family
`A₁, ..., A_k` is a map `A : Fin k → Finset α`, and its union is `Finset.univ.biUnion A`. -/
@[book "thm:sum-rule"]
theorem cnt_sum_rule {α : Type*} [DecidableEq α] :
    (∀ A B : Finset α, Disjoint A B → (A ∪ B).card = A.card + B.card) ∧
    ∀ (k : ℕ) (A : Fin k → Finset α), (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (Finset.univ.biUnion A).card = ∑ i, (A i).card := by
  refine ⟨fun A B h => Finset.card_union_of_disjoint h, fun k A h => ?_⟩
  exact Finset.card_biUnion fun i _ j _ hij => h i j hij

/-- Let `A` be a finite set and `B ⊆ A`. Then `|A \ B| = |A| - |B|`. -/
@[book "cor:cnt-complement"]
theorem cnt_complement {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card :=
  Finset.card_sdiff_of_subset h

/-! ### The product rule -/

/-- The beginnings of length `j + 1` of the lists of `S` that begin with `p` are the
beginnings of length `j + 1` of `S` whose beginning of length `j` is `p`. -/
theorem cnt_filter_image_take {α : Type*} [DecidableEq α] (S : Finset (List α)) (j : ℕ)
    (p : List α) :
    (S.image (List.take (j + 1))).filter (fun q => q.take j = p) =
      (S.filter fun l => l.take j = p).image (List.take (j + 1)) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hp⟩
    refine ⟨l, ⟨hl, ?_⟩, rfl⟩
    rwa [List.take_take, Nat.min_eq_left (Nat.le_succ j)] at hp
  · rintro ⟨l, ⟨hl, hp⟩, rfl⟩
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rwa [List.take_take, Nat.min_eq_left (Nat.le_succ j)]

/-- The product rule for lists, counted by the beginnings of length `j`. -/
theorem cnt_product_rule_take {α : Type*} [DecidableEq α] (S : Finset (List α)) (k : ℕ)
    (hlen : ∀ l ∈ S, l.length = k) (n : ℕ → ℕ)
    (hn : ∀ i < k, ∀ p : List α, p.length = i → (i = 0 ∨ ∃ l ∈ S, l.take i = p) →
      ((S.filter fun l => l.take i = p).image (List.take (i + 1))).card = n i) :
    ∀ j, 1 ≤ j → j ≤ k → (S.image (List.take j)).card = ∏ i ∈ Finset.range j, n i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hk
    have h := hn 0 hk [] rfl (Or.inl rfl)
    rw [Finset.filter_true_of_mem (fun _ _ => List.take_zero)] at h
    rw [Finset.prod_range_one, h]
  | succ j hj ih =>
    intro hjk
    have hmaps : ∀ q ∈ S.image (List.take (j + 1)), q.take j ∈ S.image (List.take j) := by
      intro q hq
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
      refine Finset.mem_image.2 ⟨l, hl, ?_⟩
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ j)]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.prod_range_succ, ← ih (by omega)]
    rw [Finset.sum_congr rfl (g := fun _ => n j), Finset.sum_const, smul_eq_mul]
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    rw [cnt_filter_image_take]
    refine hn j (by omega) _ ?_ (Or.inr ⟨l, hl, rfl⟩)
    rw [List.length_take, hlen l hl]
    omega

/-- 1. Let `A` and `B` be finite sets. Then `|A × B| = |A| · |B|`.
2. Let `S` be a nonempty finite set of lists `(x₁, ..., x_k)` of length `k ≥ 1`, and let
`n₁, ..., n_k` be integers at least 0. Suppose that for each `i` from 1 to `k`, and for each list
`(x₁, ..., x_{i-1})` that begins some list of `S`, exactly `nᵢ` elements `xᵢ` make
`(x₁, ..., xᵢ)` the beginning of some list of `S`. Then `|S| = n₁ n₂ ⋯ n_k`.

In Lean: the steps are numbered from `0` to `k - 1`, so `n i` is the `nᵢ₊₁` of the book. A list
`p` begins a list `l` of `S` at step `i` when `l.take i = p`. The elements `xᵢ` that extend `p` are
counted by the beginnings `take (i + 1) l` of the lists `l` of `S` that begin with `p`. -/
@[book "thm:product-rule"]
theorem cnt_product_rule {α β : Type*} [DecidableEq α] :
    (∀ (A : Finset α) (B : Finset β), (A ×ˢ B).card = A.card * B.card) ∧
    ∀ (S : Finset (List α)) (k : ℕ), 1 ≤ k → S.Nonempty → (∀ l ∈ S, l.length = k) →
      ∀ n : ℕ → ℕ, (∀ i < k, ∀ p : List α, (∃ l ∈ S, l.take i = p) →
        ((S.filter fun l => l.take i = p).image (List.take (i + 1))).card = n i) →
      S.card = ∏ i ∈ Finset.range k, n i := by
  refine ⟨fun A B => Finset.card_product A B, fun S k hk hS hlen n hn => ?_⟩
  have hn' : ∀ i < k, ∀ p : List α, p.length = i → (i = 0 ∨ ∃ l ∈ S, l.take i = p) →
      ((S.filter fun l => l.take i = p).image (List.take (i + 1))).card = n i := by
    intro i hi p hp h
    refine hn i hi p ?_
    rcases h with rfl | h
    · obtain ⟨l, hl⟩ := hS
      refine ⟨l, hl, ?_⟩
      cases p with
      | nil => exact List.take_zero
      | cons a t => simp at hp
    · exact h
  rw [← cnt_product_rule_take S k hlen n hn' k hk le_rfl]
  congr 1
  ext l
  rw [Finset.mem_image]
  constructor
  · intro hl
    exact ⟨l, hl, List.take_of_length_le (hlen l hl).le⟩
  · rintro ⟨l', hl', rfl⟩
    rwa [List.take_of_length_le (hlen l' hl').le]

/-- Licence plates of three letters and three digits: `26³ · 10³` of them. -/
theorem cnt_plates_example :
    Fintype.card ((Fin 3 → Fin 26) × (Fin 3 → Fin 10)) = 17576000 := by
  simp

/-! ### Functions, subsets and words -/

/-- Let `A` be a finite set, the alphabet, and let `k ≥ 0` be an integer. A word of length `k`
over `A` is a list `(a₁, a₂, ..., a_k)` of elements of `A`, written `a₁a₂ ⋯ a_k`. The set of
these words is `A^k`. For `k = 0` there is one word, the empty word.

In Lean: a word is read as the map `Fin k → A`, `i ↦ aᵢ₊₁`, as the book does after the
definition. The lists of length `k` are Mathlib's `List.Vector A k`; see `cntWordEquivVector`. -/
@[book "def:word"]
abbrev CntWord (A : Type*) (k : ℕ) : Type _ :=
  Fin k → A

/-- Words as maps and words as lists of length `k` are the same thing. -/
def cntWordEquivVector (A : Type*) (k : ℕ) : CntWord A k ≃ List.Vector A k :=
  (Equiv.vectorEquivFin A k).symm

/-- There is one word of length `0`, the empty word. -/
theorem cnt_card_word_zero (A : Type*) : Nat.card (CntWord A 0) = 1 := by
  simp

/-- Let `A` and `B` be finite sets with `|A| = m` and `|B| = n`. The set `B^A` of all functions
from `A` to `B` has `n^m` elements. In particular `|A^k| = |A|^k`.

In Lean: `A` and `B` are finite types `α` and `β`, and `B^A` is the type `α → β`. -/
@[book "thm:count-functions"]
theorem cnt_count_functions (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] {m n : ℕ}
    (hm : Fintype.card α = m) (hn : Fintype.card β = n) :
    Fintype.card (α → β) = n ^ m ∧ ∀ k, Fintype.card (CntWord α k) = Fintype.card α ^ k := by
  refine ⟨by rw [Fintype.card_fun, hm, hn], fun k => ?_⟩
  simp

/-- Let `A` be a finite set with `n` elements. Its power set `𝒫(A)` has `2^n` elements.

In Lean: `A` is a `Finset` and its power set is `A.powerset`. -/
@[book "thm:count-subsets"]
theorem cnt_count_subsets {α : Type*} (A : Finset α) {n : ℕ} (hn : A.card = n) :
    A.powerset.card = 2 ^ n := by
  rw [Finset.card_powerset, hn]

/-! ### Listing the subsets -/

/-- The subset of `[n]` that the bit mask `mask` stands for: bit `i` says whether `i + 1` is in
it. -/
def cntMaskSubset (n mask : ℕ) : Finset ℕ :=
  ((Finset.range n).filter fun i => mask.testBit i).image (· + 1)

/-- All subsets of `[n]`:
1. for each integer `mask` from 0 to `2^n - 1`:
2. `S ← ∅`
3. for `i` from 0 to `n - 1`: if bit `i` of `mask` is 1, add `i + 1` to `S`
4. output `S`

In Lean: the program returns the list of the outputs, in order. -/
@[book "alg:enumerate-subsets"]
def cntEnumerateSubsets (n : ℕ) : List (Finset ℕ) :=
  (List.range (2 ^ n)).map (cntMaskSubset n)

/-- For a mask below `2^n` the bits up to `n` are all the bits. -/
theorem cnt_filter_testBit {n mask : ℕ} (h : mask < 2 ^ n) :
    (Finset.range n).filter (fun i => mask.testBit i) = mask.bitIndices.toFinset := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
  refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
  have h2 := Nat.ge_two_pow_of_testBit h'
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (h2.trans_lt h)

/-- The algorithm outputs `2^n` subsets. -/
theorem cntEnumerateSubsets_length (n : ℕ) : (cntEnumerateSubsets n).length = 2 ^ n := by
  rw [cntEnumerateSubsets, List.length_map, List.length_range]

/-- The algorithm outputs each subset at most once. -/
theorem cntEnumerateSubsets_nodup (n : ℕ) : (cntEnumerateSubsets n).Nodup := by
  refine (List.nodup_range).map_on fun a ha b hb hab => ?_
  rw [List.mem_range] at ha hb
  rw [cntMaskSubset, cntMaskSubset, cnt_filter_testBit ha, cnt_filter_testBit hb] at hab
  have h := Finset.image_injective (add_left_injective 1) hab
  exact Finset.equivBitIndices.injective h

/-- The algorithm outputs exactly the subsets of `[n]`. -/
theorem mem_cntEnumerateSubsets (n : ℕ) (S : Finset ℕ) :
    S ∈ cntEnumerateSubsets n ↔ S ⊆ Finset.Icc 1 n := by
  rw [cntEnumerateSubsets, List.mem_map]
  constructor
  · rintro ⟨mask, -, rfl⟩ x hx
    simp only [cntMaskSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hx
    rw [Finset.mem_Icc]
    omega
  · intro hS
    set T := S.image (· - 1) with hT
    have hTn : ∀ i ∈ T, i < n := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      have := Finset.mem_Icc.1 (hS hx)
      omega
    have hlt : ∑ i ∈ T, 2 ^ i < 2 ^ n := Nat.geomSum_lt le_rfl hTn
    refine ⟨∑ i ∈ T, 2 ^ i, List.mem_range.2 hlt, ?_⟩
    rw [cntMaskSubset, cnt_filter_testBit hlt, Finset.toFinset_bitIndices_sum_two_pow, hT,
      Finset.image_image]
    rw [Finset.image_congr (g := id), Finset.image_id]
    intro x hx
    have := Finset.mem_Icc.1 (hS hx)
    simp only [comp_apply, id_eq]
    omega

/-- The list of all subsets of `[3]`. -/
example : cntEnumerateSubsets 3 =
    [∅, {1}, {2}, {1, 2}, {3}, {1, 3}, {2, 3}, {1, 2, 3}] := by
  decide

/-! ### Listing the words -/

/-- One turn of the odometer. The wheels are read from the right, so the head of the list is the
last wheel. From the right, each wheel that shows the last letter turns back to the first letter,
and the next wheel moves on by one letter; the result is `none` when no wheel is left. -/
def cntOdometerStep {m : ℕ} : List (Fin m) → Option (List (Fin m))
  | [] => none
  | j :: js =>
    if h : j.val + 1 < m then some (⟨j.val + 1, h⟩ :: js)
    else (cntOdometerStep js).map (⟨0, Nat.zero_lt_of_lt j.isLt⟩ :: ·)

/-- Run the odometer for at most `fuel` words, from the wheels `w` read from the right. Each word
is output from left to right. -/
def cntOdometerRun {m : ℕ} : ℕ → List (Fin m) → List (List (Fin m))
  | 0, _ => []
  | fuel + 1, w => w.reverse :: match cntOdometerStep w with
    | none => []
    | some w' => cntOdometerRun fuel w'

/-- All words of length `k` over the alphabet `a 0, ..., a (m - 1)`:
1. set each of the `k` wheels to the first letter
2. repeat:
3. output the word on the wheels
4. from the right, turn each wheel that shows the last letter back to the first letter
5. if no wheel is left, stop; otherwise move the next wheel on by one letter

In Lean: a wheel shows the index of its letter in `Fin m`, and the loop runs at most `m^k` times,
which is the number of words (`cntEnumerateWords_length`). Words are lists. With no letters the
only word is the empty word, of length 0. -/
@[book "alg:cnt-enumerate-words"]
def cntEnumerateWords {α : Type*} : {m : ℕ} → (Fin m → α) → ℕ → List (List α)
  | 0, _, k => if k = 0 then [[]] else []
  | m + 1, a, k => (cntOdometerRun ((m + 1) ^ k) (List.replicate k 0)).map (List.map a)

/-- The number shown by the wheels, read from the right in base `m`. -/
def cntOdometerVal {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | j :: js => j.val + m * cntOdometerVal js

theorem cntOdometerVal_lt {m : ℕ} : ∀ w : List (Fin m), cntOdometerVal w < m ^ w.length
  | [] => by simp [cntOdometerVal]
  | j :: js => by
    have ih := cntOdometerVal_lt js
    have hj := j.isLt
    have h : m * (cntOdometerVal js + 1) ≤ m * m ^ js.length := Nat.mul_le_mul_left m ih
    rw [cntOdometerVal, List.length_cons, pow_succ, mul_comm (m ^ _) m]
    rw [mul_add, mul_one] at h
    omega

theorem cntOdometerVal_inj {m : ℕ} :
    ∀ w w' : List (Fin m), w.length = w'.length → cntOdometerVal w = cntOdometerVal w' → w = w'
  | [], [], _, _ => rfl
  | j :: js, j' :: js', hl, hv => by
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    simp only [cntOdometerVal] at hv
    have h1 : j.val = j'.val := by
      have := congrArg (· % m) hv
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt]
        using this
    have h2 : cntOdometerVal js = cntOdometerVal js' := by
      have := congrArg (· / m) hv
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt]
        using this
    rw [Fin.ext h1, cntOdometerVal_inj js js' (by simpa using hl) h2]

theorem cntOdometerStep_spec {m : ℕ} : ∀ w : List (Fin m),
    (cntOdometerStep w = none ∧ cntOdometerVal w + 1 = m ^ w.length) ∨
    ∃ w', cntOdometerStep w = some w' ∧ w'.length = w.length ∧
      cntOdometerVal w' = cntOdometerVal w + 1
  | [] => Or.inl ⟨rfl, by simp [cntOdometerVal]⟩
  | j :: js => by
    by_cases h : j.val + 1 < m
    · refine Or.inr ⟨⟨j.val + 1, h⟩ :: js, by simp [cntOdometerStep, h], rfl, ?_⟩
      simp only [cntOdometerVal]
      omega
    · have hj : j.val + 1 = m := by have := j.isLt; omega
      rcases cntOdometerStep_spec js with ⟨h0, hv⟩ | ⟨w', h0, hl, hv⟩
      · refine Or.inl ⟨by simp [cntOdometerStep, h, h0], ?_⟩
        simp only [cntOdometerVal, List.length_cons, pow_succ]
        rw [← hv, mul_comm, add_mul, one_mul]
        omega
      · refine Or.inr ⟨⟨0, Nat.zero_lt_of_lt j.isLt⟩ :: w', by simp [cntOdometerStep, h, h0],
          by simp [hl], ?_⟩
        simp only [cntOdometerVal, hv, mul_add, mul_one]
        omega

theorem cntOdometerRun_spec {m : ℕ} : ∀ (fuel : ℕ) (w : List (Fin m)),
    cntOdometerVal w + fuel = m ^ w.length →
    (cntOdometerRun fuel w).length = fuel ∧
    (∀ v ∈ cntOdometerRun fuel w,
      v.length = w.length ∧ cntOdometerVal w ≤ cntOdometerVal v.reverse) ∧
    (cntOdometerRun fuel w).Nodup ∧
    ∀ u : List (Fin m), u.length = w.length → cntOdometerVal w ≤ cntOdometerVal u →
      u.reverse ∈ cntOdometerRun fuel w
  | 0, w, h => by
    refine ⟨rfl, by simp [cntOdometerRun], by simp [cntOdometerRun], fun u hu hv => ?_⟩
    have := cntOdometerVal_lt u
    rw [hu] at this
    omega
  | fuel + 1, w, h => by
    rcases cntOdometerStep_spec w with ⟨h0, hv⟩ | ⟨w', h0, hl, hv⟩
    · have hf : fuel = 0 := by omega
      simp only [cntOdometerRun, h0, List.length_cons, List.length_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq, List.length_reverse, List.reverse_reverse,
        le_refl, and_self, List.nodup_cons, List.nodup_nil, not_false_eq_true, true_and,
        List.reverse_inj, hf]
      intro u hu hle
      have := cntOdometerVal_lt u
      rw [hu] at this
      exact cntOdometerVal_inj u w hu (by omega)
    · have ih := cntOdometerRun_spec fuel w' (by rw [hl]; omega)
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      simp only [cntOdometerRun, h0]
      refine ⟨by simp [ih1], ?_, ?_, ?_⟩
      · intro v hv'
        rcases List.mem_cons.1 hv' with rfl | hv'
        · simp
        · obtain ⟨h1, h2⟩ := ih2 v hv'
          exact ⟨h1.trans hl, by omega⟩
      · refine List.nodup_cons.2 ⟨fun hmem => ?_, ih3⟩
        have := (ih2 _ hmem).2
        rw [List.reverse_reverse] at this
        omega
      · intro u hu hle
        by_cases he : cntOdometerVal u = cntOdometerVal w
        · rw [cntOdometerVal_inj u w hu he]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih4 u (hu.trans hl.symm) (by omega))

theorem cntOdometerVal_replicate {m : ℕ} (z : Fin m) (hz : z.val = 0) :
    ∀ k, cntOdometerVal (List.replicate k z) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, cntOdometerVal, hz, cntOdometerVal_replicate z hz k]

/-- The odometer outputs `m^k` words of length `k`, each word exactly once. -/
theorem cntOdometerRun_words (m k : ℕ) :
    (cntOdometerRun ((m + 1) ^ k) (List.replicate k (0 : Fin (m + 1)))).length = (m + 1) ^ k ∧
    (cntOdometerRun ((m + 1) ^ k) (List.replicate k (0 : Fin (m + 1)))).Nodup ∧
    ∀ u : List (Fin (m + 1)),
      u ∈ cntOdometerRun ((m + 1) ^ k) (List.replicate k (0 : Fin (m + 1))) ↔ u.length = k := by
  have h0 := cntOdometerVal_replicate (0 : Fin (m + 1)) rfl k
  obtain ⟨h1, h2, h3, h4⟩ := cntOdometerRun_spec ((m + 1) ^ k) (List.replicate k 0)
    (by rw [h0, List.length_replicate, zero_add])
  refine ⟨h1, h3, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · simpa using (h2 u hu).1
  · have := h4 u.reverse (by simp [hu]) (by rw [h0]; exact Nat.zero_le _)
    rwa [List.reverse_reverse] at this

/-- The algorithm outputs `m^k` words. -/
theorem cntEnumerateWords_length {α : Type*} {m : ℕ} (a : Fin m → α) (k : ℕ) :
    (cntEnumerateWords a k).length = m ^ k := by
  cases m with
  | zero => cases k <;> simp [cntEnumerateWords]
  | succ m => rw [cntEnumerateWords, List.length_map, (cntOdometerRun_words m k).1]

/-- The algorithm outputs exactly the words of length `k`. -/
theorem mem_cntEnumerateWords {α : Type*} {m : ℕ} (a : Fin m → α) (k : ℕ) (u : List α) :
    u ∈ cntEnumerateWords a k ↔ u.length = k ∧ ∀ x ∈ u, x ∈ Set.range a := by
  cases m with
  | zero =>
    cases k with
    | zero =>
      simp only [cntEnumerateWords, ↓reduceIte, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl
        simp
      · exact fun h => h.1
    | succ k =>
      simp only [cntEnumerateWords, Nat.add_one_ne_zero, ↓reduceIte, List.not_mem_nil, false_iff,
        not_and]
      intro hu
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < u.length)
      exact fun h => (h x hx).elim fun i _ => i.elim0
  | succ m =>
    rw [cntEnumerateWords, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨by simpa using ((cntOdometerRun_words m k).2.2 v).1 hv, ?_⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, rfl⟩
    · rintro ⟨hl, hr⟩
      choose f hf using fun (x : α) (hx : x ∈ u) => hr x hx
      refine ⟨u.attach.map fun x => f x.1 x.2, ((cntOdometerRun_words m k).2.2 _).2 (by simp [hl]),
        ?_⟩
      rw [List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val u]
      exact List.map_congr_left fun x _ => hf x.1 x.2

/-- With different letters, the algorithm outputs each word once. -/
theorem cntEnumerateWords_nodup {α : Type*} {m : ℕ} (a : Fin m → α) (ha : Injective a)
    (k : ℕ) : (cntEnumerateWords a k).Nodup := by
  cases m with
  | zero => cases k <;> simp [cntEnumerateWords]
  | succ m =>
    rw [cntEnumerateWords]
    exact (cntOdometerRun_words m k).2.1.map (List.map_injective_iff.2 ha)

/-- The binary words of length 3. -/
example : cntEnumerateWords (fun i : Fin 2 => i.val) 3 =
    [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]] := by
  decide

/-! ### Bijections and double counting -/

/-- Let `n ≥ 1`. Then `[n]` has as many subsets of even size as of odd size, namely `2^(n-1)` of
each. -/
@[book "prop:cnt-even-odd"]
theorem cnt_even_odd {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).powerset.filter fun S => Even S.card).card = 2 ^ (n - 1) ∧
    ((Finset.Icc 1 n).powerset.filter fun S => Odd S.card).card = 2 ^ (n - 1) := by
  -- Toggle the element `1`.
  let t : Finset ℕ → Finset ℕ := fun S => if 1 ∈ S then S.erase 1 else insert 1 S
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
  have htt : ∀ S, t (t S) = S := by
    intro S
    by_cases h : 1 ∈ S
    · simp [t, h, Finset.insert_erase h]
    · simp [t, h]
  have hsub : ∀ S, S ⊆ Finset.Icc 1 n → t S ⊆ Finset.Icc 1 n := by
    intro S hS
    by_cases h : 1 ∈ S
    · simp only [t, h, ↓reduceIte]
      exact (Finset.erase_subset 1 S).trans hS
    · simp only [t, h, ↓reduceIte]
      exact Finset.insert_subset h1 hS
  have hpar : ∀ S : Finset ℕ, (t S).card % 2 = (S.card + 1) % 2 := by
    intro S
    by_cases h : 1 ∈ S
    · simp only [t, h, ↓reduceIte]
      have := Finset.card_pos.2 ⟨1, h⟩
      rw [Finset.card_erase_of_mem h]
      omega
    · simp only [t, h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem h]
  have heq : ((Finset.Icc 1 n).powerset.filter fun S => Even S.card).card =
      ((Finset.Icc 1 n).powerset.filter fun S => Odd S.card).card := by
    refine Finset.card_bij' (fun S _ => t S) (fun S _ => t S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Nat.even_iff, Nat.odd_iff] at hS ⊢
      exact ⟨hsub S hS.1, by rw [hpar]; omega⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Nat.even_iff, Nat.odd_iff] at hS ⊢
      exact ⟨hsub S hS.1, by rw [hpar]; omega⟩
    · intro S _
      exact htt S
    · intro S _
      exact htt S
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 n).powerset)
    (fun S => Even S.card)
  simp only [Nat.not_even_iff_odd, Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel] at hsum
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2] at hsum
  omega

/-- Let `A` and `B` be finite sets and `R ⊆ A × B`. For `a ∈ A` let `r(a)` be the number of
`b ∈ B` with `(a, b) ∈ R`, and for `b ∈ B` let `c(b)` be the number of `a ∈ A` with
`(a, b) ∈ R`. Then `∑_{a ∈ A} r(a) = |R| = ∑_{b ∈ B} c(b)`.

In Lean: `A`, `B` and `R` are `Finset`s, and `R ⊆ A ×ˢ B`. -/
@[book "thm:double-counting"]
theorem cnt_double_counting {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (B : Finset β) (R : Finset (α × β)) (hR : R ⊆ A ×ˢ B) :
    ∑ a ∈ A, (B.filter fun b => (a, b) ∈ R).card = R.card ∧
    R.card = ∑ b ∈ B, (A.filter fun a => (a, b) ∈ R).card := by
  have hR' : R = (A ×ˢ B).filter (· ∈ R) := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hR]
  have h1 : R.card = ∑ p ∈ A ×ˢ B, if p ∈ R then 1 else 0 := by
    conv_lhs => rw [hR']
    rw [Finset.card_filter]
  refine ⟨?_, ?_⟩
  · rw [h1, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
  · rw [h1, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm

/-- A society of 10 members, committees of 4 members, each member on 6 committees: then there
are 15 committees. -/
theorem cnt_committees_example (c : ℕ) (h : 10 * 6 = 4 * c) : c = 15 := by
  omega

/-! ### The handshake count -/

/-- The number `deg(p)` of handshakes of `H` that contain `p`. -/
def cntDeg {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (p : α) : ℕ :=
  (H.filter fun h => p ∈ h).card

/-- Let `P` be a finite set of people and `H` a set of handshakes, each a set `{p, q}` of two
different people of `P`, and let `deg(p)` be the number of handshakes that contain `p`. Then
`∑_{p ∈ P} deg(p) = 2 |H|`.

In Lean: `P` is a `Finset α`, and `H` is a `Finset` of `Finset`s with two elements each, all
inside `P`. Mathlib's form for a simple graph is `cnt_handshake_simpleGraph`. -/
@[book "prop:handshake-count"]
theorem cnt_handshake_count {α : Type*} [DecidableEq α] (P : Finset α) (H : Finset (Finset α))
    (hH : ∀ h ∈ H, h ⊆ P ∧ h.card = 2) :
    ∑ p ∈ P, cntDeg H p = 2 * H.card := by
  let R := (P ×ˢ H).filter fun x : α × Finset α => x.1 ∈ x.2
  obtain ⟨h1, h2⟩ := cnt_double_counting P H R (Finset.filter_subset _ _)
  have hr : ∀ p ∈ P, (H.filter fun h => (p, h) ∈ R).card = cntDeg H p := by
    intro p hp
    unfold cntDeg
    congr 1
    refine Finset.filter_congr fun h hh => ?_
    simp [R, hp, hh]
  have hc : ∀ h ∈ H, (P.filter fun p => (p, h) ∈ R).card = 2 := by
    intro h hh
    have : (P.filter fun p => (p, h) ∈ R) = h := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, R]
      constructor
      · rintro ⟨-, -, h'⟩
        exact h'
      · intro hp
        exact ⟨(hH h hh).1 hp, ⟨(hH h hh).1 hp, hh⟩, hp⟩
    rw [this, (hH h hh).2]
  rw [← Finset.sum_congr rfl hr, h1, h2, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- In any meeting, the number of people who shook an odd number of hands is even.

In Lean: the meeting is given by `P` and `H` as in `cnt_handshake_count`. -/
@[book "cor:cnt-odd-handshakes"]
theorem cnt_odd_handshakes {α : Type*} [DecidableEq α] (P : Finset α) (H : Finset (Finset α))
    (hH : ∀ h ∈ H, h ⊆ P ∧ h.card = 2) :
    Even (P.filter fun p => Odd (cntDeg H p)).card := by
  rw [← Finset.even_sum_iff_even_card_odd, cnt_handshake_count P H hH]
  exact even_two_mul _

/-- The handshake count for a Mathlib `SimpleGraph`: the degrees add up to twice the number of
edges. -/
theorem cnt_handshake_simpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- Nine people cannot each shake exactly 3 hands. -/
theorem cnt_nine_three {α : Type*} [DecidableEq α] (P : Finset α) (H : Finset (Finset α))
    (hH : ∀ h ∈ H, h ⊆ P ∧ h.card = 2) (hP : P.card = 9) : ¬ ∀ p ∈ P, cntDeg H p = 3 := by
  intro h
  have := cnt_handshake_count P H hH
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, hP] at this
  omega

end Math3.D1
