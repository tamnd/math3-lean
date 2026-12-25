/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.NumberTheory.Harmonic.Bounds
import Math3.Core

/-!
# D12 Chapter 2: sorting and selection

This module states and proves results of Chapter 2 of the volume D12.

* Stable sorts, inversions, and the number of neighbour exchanges, shifts and comparisons of
  insertion sort. The mean number of inversions of a random permutation is `n(n-1)/4`.
* Binary heaps and the height of a node.
* The expected number of comparisons of randomized quicksort, `2(n+1)H_n - 4n ≤ 2n ln n`.
* The sum of the depths of the leaves of a binary tree, and the lower bound `log₂ n!` on the
  mean number of comparisons of a comparison sort.
* Order statistics.

Not stated here: the linear construction of a heap, the bound of heapsort, the partition step,
the lower bound for merging, the correctness of radix sort, the mean cost of bucket sort, the
minimum and the maximum together, and the two selection algorithms.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset

variable {α : Type*} [LinearOrder α]

/-! ### Stable sorts and inversions -/

/-- A sorting method is a **stable sort** if records with equal keys appear in the output in
the same order as in the input. An algorithm is an **in-place algorithm** if it uses, besides
its input array, only `O(1)` extra words of memory, or `O(log n)` words for a stack of
recursive calls.

In Lean: a sorting method is a function on lists of records with a key. It sorts if its result is a
permutation of the input that is sorted by the keys, and it is stable if, for each key, the records
with that key keep their order.

Partial: The definition of an in-place algorithm is left out, since the memory of a method is not
modelled. -/
@[book "def:srt-stable"]
def SrtIsStableSort {ρ κ : Type*} [LinearOrder κ] (key : ρ → κ) (sort : List ρ → List ρ) :
    Prop :=
  ∀ l, (sort l).Perm l ∧ (sort l).Pairwise (fun a b => key a ≤ key b) ∧
    ∀ k, (sort l).filter (fun r => key r = k) = l.filter (fun r => key r = k)

/-- Let `a_0, …, a_{n-1}` be a sequence of keys. An **inversion of a sequence** is a pair of
indices `(i, j)` with `i < j` and `a_i > a_j`. The number of inversions of `a` is written
`inv(a)`.

In Lean: the inversions `(0, j)` of `x :: xs` are the later keys less than `x`, and the other
inversions are those of `xs`. -/
@[book "def:srt-inversion"]
def srtInv : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (· < x) + srtInv xs

theorem srtInv_eq_zero (l : List α) (h : l.Pairwise (· ≤ ·)) : srtInv l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    have hc : xs.countP (· < x) = 0 :=
      List.countP_eq_zero.2 fun y hy => by simpa using h.1 y hy
    simp [srtInv, hc, ih h.2]

/-- An exchange of two neighbours changes the number of inversions by at most one. -/
theorem srtInv_swap (p : List α) (x y : α) (q : List α) :
    srtInv (p ++ x :: y :: q) ≤ srtInv (p ++ y :: x :: q) + 1 := by
  induction p with
  | nil =>
    simp only [List.nil_append, srtInv, List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega
  | cons a p ih =>
    simp only [List.cons_append, srtInv]
    rw [List.Perm.countP_eq _ ((List.Perm.swap y x q).append_left p)]
    omega

/-- `SrtSwaps k l l'`: the list `l` becomes `l'` after `k` exchanges of neighbours. -/
inductive SrtSwaps : ℕ → List α → List α → Prop
  | refl (l : List α) : SrtSwaps 0 l l
  | step {k : ℕ} {l' : List α} (p : List α) (x y : α) (q : List α) :
      SrtSwaps k (p ++ y :: x :: q) l' → SrtSwaps (k + 1) (p ++ x :: y :: q) l'

theorem srtSwaps_inv {k : ℕ} {l l' : List α} (h : SrtSwaps k l l') :
    srtInv l ≤ srtInv l' + k := by
  induction h with
  | refl l => omega
  | step p x y q _ ih =>
    have := srtInv_swap p x y q
    omega

/-- Insertion of `x` into a sorted list, from the front. It returns the new list, the number of
keys that `x` passes (the shifts) and the number of comparisons. -/
def srtInsert (x : α) : List α → List α × ℕ × ℕ
  | [] => ([x], 0, 0)
  | y :: ys =>
    if x ≤ y then (x :: y :: ys, 0, 1)
    else ((y :: (srtInsert x ys).1), (srtInsert x ys).2.1 + 1, (srtInsert x ys).2.2 + 1)

/-- Insertion sort: sort the tail, then insert the head. It returns the sorted list, the number
of shifts and the number of comparisons. -/
def srtInsSort : List α → List α × ℕ × ℕ
  | [] => ([], 0, 0)
  | x :: xs =>
    ((srtInsert x (srtInsSort xs).1).1, (srtInsSort xs).2.1 + (srtInsert x (srtInsSort xs).1).2.1,
      (srtInsSort xs).2.2 + (srtInsert x (srtInsSort xs).1).2.2)

theorem srtInsert_fst (x : α) (l : List α) :
    (srtInsert x l).1 = l.orderedInsert (· ≤ ·) x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold srtInsert
    split_ifs with h
    · simp [List.orderedInsert, h]
    · simp [List.orderedInsert, h, ih]

theorem srtInsert_shifts (x : α) (l : List α) (hl : l.Pairwise (· ≤ ·)) :
    (srtInsert x l).2.1 = l.countP (· < x) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold srtInsert
    split_ifs with h
    · symm
      refine List.countP_eq_zero.2 fun z hz => ?_
      simp only [decide_eq_true_eq, not_lt]
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h
      · exact h.trans (hl.1 z hz)
    · rw [List.countP_cons_of_pos (by simpa using h), ih hl.2]

theorem srtInsert_comps (x : α) (l : List α) :
    (srtInsert x l).2.2 ≤ (srtInsert x l).2.1 + 1 ∧ (l = [] → (srtInsert x l).2.2 = 0) := by
  induction l with
  | nil => exact ⟨by simp [srtInsert], fun _ => rfl⟩
  | cons y ys ih =>
    refine ⟨?_, fun h => absurd h (List.cons_ne_nil _ _)⟩
    unfold srtInsert
    split_ifs
    · simp
    · simp only
      omega

theorem srtInsSort_fst (l : List α) : (srtInsSort l).1 = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [srtInsSort, srtInsert_fst, ih]
    rfl

theorem srtInsSort_counts (l : List α) :
    (srtInsSort l).2.1 = srtInv l ∧ (srtInsSort l).2.2 ≤ l.length - 1 + srtInv l := by
  induction l with
  | nil => exact ⟨rfl, by simp [srtInsSort]⟩
  | cons x xs ih =>
    have hsort : (srtInsSort xs).1.Pairwise (· ≤ ·) := by
      rw [srtInsSort_fst]
      exact List.pairwise_insertionSort _ xs
    have hperm : (srtInsSort xs).1.Perm xs := by
      rw [srtInsSort_fst]
      exact List.perm_insertionSort _ xs
    have hsh := srtInsert_shifts x _ hsort
    rw [List.Perm.countP_eq _ hperm] at hsh
    obtain ⟨hc1, hc2⟩ := srtInsert_comps x (srtInsSort xs).1
    have e : srtInsSort (x :: xs) = ((srtInsert x (srtInsSort xs).1).1,
        (srtInsSort xs).2.1 + (srtInsert x (srtInsSort xs).1).2.1,
        (srtInsSort xs).2.2 + (srtInsert x (srtInsSort xs).1).2.2) := rfl
    rw [e]
    simp only [srtInv, List.length_cons]
    refine ⟨by omega, ?_⟩
    rcases xs with _ | ⟨z, zs⟩
    · simp [srtInsSort, srtInsert]
    · have := ih.2
      simp only [List.length_cons] at this ⊢
      omega

/-- `srtInv (l ++ [x])` counts the inversions of `l` and the keys of `l` larger than `x`. -/
theorem srtInv_append_singleton (l : List α) (x : α) :
    srtInv (l ++ [x]) = srtInv l + l.countP (x < ·) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, srtInv, List.countP_append, List.countP_cons, List.countP_nil,
      ih]
    omega

theorem srtInv_add_reverse (l : List α) (hl : l.Nodup) :
    2 * (srtInv l + srtInv l.reverse) + l.length = l.length * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    have hc : xs.countP (· < x) + xs.countP (x < ·) = xs.length := by
      rw [List.length_eq_countP_add_countP (· < x)]
      congr 1
      refine List.countP_congr fun y hy => ?_
      have hne : y ≠ x := fun h => hl.1 (h ▸ hy)
      simp only [decide_eq_true_eq, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
    have := ih hl.2
    rw [List.reverse_cons, srtInv_append_singleton, List.countP_reverse]
    simp only [srtInv, List.length_cons]
    nlinarith

theorem srt_ofFn_rev {β : Type*} {n : ℕ} (f : Fin n → β) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp only [List.length_ofFn] at h1
  omega

/-- 1. A sorting method that changes the order of the records only by exchanges of neighbours
makes at least `inv(a)` exchanges on the input `a`. Insertion sort makes exactly `inv(a)` shifts
and at most `n - 1 + inv(a)` comparisons.
2. If `a` is a uniformly random permutation of `n` distinct keys, then
`E[inv(a)] = n(n-1)/4`.

In Lean: `srtInsSort` inserts the head of the list into the sorted tail and counts the keys it
passes. The random permutation is `a ∘ σ` for the `n!` permutations `σ`, each with the same
weight. -/
@[book "prop:srt-insertion-inversions"]
theorem srt_insertion_inversions :
    (∀ (k : ℕ) (l l' : List α), SrtSwaps k l l' → l'.Pairwise (· ≤ ·) → srtInv l ≤ k) ∧
    (∀ l : List α, (srtInsSort l).1 = l.insertionSort (· ≤ ·) ∧
      (srtInsSort l).2.1 = srtInv l ∧ (srtInsSort l).2.2 ≤ l.length - 1 + srtInv l) ∧
    (∀ (n : ℕ) (a : Fin n → α), Function.Injective a →
      (∑ σ : Equiv.Perm (Fin n), (srtInv (List.ofFn (a ∘ σ)) : ℝ)) / n.factorial =
        n * (n - 1) / 4) := by
  refine ⟨fun k l l' h hs => ?_, fun l => ⟨srtInsSort_fst l, srtInsSort_counts l⟩, ?_⟩
  · have := srtSwaps_inv h
    rw [srtInv_eq_zero l' hs] at this
    omega
  · intro n a ha
    let r : Equiv.Perm (Fin n) := Fin.revPerm
    have hrev : ∀ σ : Equiv.Perm (Fin n), 2 * ((srtInv (List.ofFn (a ∘ σ)) : ℝ) +
        srtInv (List.ofFn (a ∘ ⇑(σ * r)))) = n * n - n := by
      intro σ
      have hnd : (List.ofFn (a ∘ σ)).Nodup := List.nodup_ofFn.2 (ha.comp σ.injective)
      have h := srtInv_add_reverse _ hnd
      rw [List.length_ofFn] at h
      have he : List.ofFn (a ∘ ⇑(σ * r)) = (List.ofFn (a ∘ σ)).reverse := srt_ofFn_rev (a ∘ σ)
      rw [he]
      have h' : ((2 * (srtInv (List.ofFn (a ∘ σ)) + srtInv (List.ofFn (a ∘ σ)).reverse) + n :
        ℕ) : ℝ) = ((n * n : ℕ) : ℝ) := by rw [h]
      push_cast at h'
      linarith
    have hsum : ∑ σ : Equiv.Perm (Fin n), (srtInv (List.ofFn (a ∘ ⇑(σ * r))) : ℝ) =
        ∑ σ : Equiv.Perm (Fin n), (srtInv (List.ofFn (a ∘ σ)) : ℝ) :=
      Equiv.sum_comp (Equiv.mulRight r) fun σ => (srtInv (List.ofFn (a ∘ σ)) : ℝ)
    have htot : 2 * (∑ σ : Equiv.Perm (Fin n), (srtInv (List.ofFn (a ∘ σ)) : ℝ) +
        ∑ σ : Equiv.Perm (Fin n), (srtInv (List.ofFn (a ∘ ⇑(σ * r))) : ℝ)) =
        n.factorial * (n * n - n) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_congr rfl fun σ _ => hrev σ,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at htot
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_eq_iff hf.ne']
    linarith

/-! ### Binary heaps -/

/-- A **binary heap** is an array `a_0, …, a_{n-1}` of keys, seen as a tree, in which every key
is at least as large as the keys of its children: `a_{⌊(i-1)/2⌋} ≥ a_i` for `1 ≤ i < n`.
The height of a node is the number of edges on the longest path from it down to a leaf, and the
height of the heap is the height of its root. -/
@[book "def:srt-heap"]
def SrtIsHeap (a : ℕ → α) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < n → a i ≤ a ((i - 1) / 2)

/-- The height of the node `i` in a heap of `n` keys: the descendants of `i` at the depth `d`
start at `(i + 1) 2^d - 1`, so the height is the largest `d` with `(i + 1) 2^d ≤ n`. -/
@[book "def:srt-heap"]
def srtNodeHeight (n i : ℕ) : ℕ :=
  Nat.log 2 (n / (i + 1))

theorem srtNodeHeight_spec (n i : ℕ) (hi : i < n) :
    (i + 1) * 2 ^ srtNodeHeight n i ≤ n ∧ n < (i + 1) * 2 ^ (srtNodeHeight n i + 1) := by
  have hpos : 0 < n / (i + 1) := Nat.div_pos (by omega) (by omega)
  constructor
  · have h1 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 := Nat.div_mul_le_self n (i + 1)
    calc (i + 1) * 2 ^ srtNodeHeight n i ≤ (i + 1) * (n / (i + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ n := by rw [mul_comm]; exact h2
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / (i + 1))
    rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
    unfold srtNodeHeight
    rw [mul_comm]
    exact h1

/-! ### The expected cost of quicksort -/

/-- The expected number of comparisons of randomized quicksort on a set `S` of distinct keys.
The pivot `x` is uniform on `S`. Partition compares it with the other `|S| - 1` keys, and then
quicksort sorts the keys less than `x` and the keys larger than `x`. -/
noncomputable def srtQuickAvg (S : Finset α) : ℝ :=
  if S.card = 0 then 0 else
    (S.card - 1 : ℝ) + (1 / S.card) * ∑ x ∈ S.attach,
      (srtQuickAvg (S.filter (· < x.1)) + srtQuickAvg (S.filter (x.1 < ·)))
termination_by S.card
decreasing_by
  all_goals exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x.1, x.2, by simp⟩)

/-- The closed form `2(n+1)H_n - 4n`. -/
noncomputable def srtQuickClosed (n : ℕ) : ℝ :=
  2 * (n + 1) * (harmonic n : ℝ) - 4 * n

theorem srtQuickClosed_sum (n : ℕ) :
    2 * ∑ k ∈ range n, srtQuickClosed k = n * (srtQuickClosed n - (n - 1)) := by
  induction n with
  | zero => simp [srtQuickClosed]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [srtQuickClosed, harmonic_succ]
    push_cast
    field_simp
    ring

/-- The sum of `f` of the ranks of the keys of `S`. -/
theorem srt_sum_rank_lt (S : Finset α) (f : ℕ → ℝ) :
    ∑ x ∈ S, f (S.filter (· < x)).card = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ]
    have e1 : (insert a s).filter (· < a) = s := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, ha y h⟩
    have e2 : ∀ x ∈ s, (insert a s).filter (· < x) = s.filter (· < x) := by
      intro x hx
      simp only [Finset.filter_insert, not_lt.2 (ha x hx).le, ↓reduceIte]
    rw [e1, Finset.sum_congr rfl fun x hx => by rw [e2 x hx], ih]
    ring

theorem srt_sum_rank_gt (S : Finset α) (f : ℕ → ℝ) :
    ∑ x ∈ S, f (S.filter (x < ·)).card = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_max generalizing f with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ']
    have e1 : (insert a s).filter (a < ·) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | h)
      · exact lt_irrefl _
      · exact fun h' => lt_irrefl _ (h'.trans (ha y h))
    have e2 : ∀ x ∈ s, ((insert a s).filter (x < ·)).card = (s.filter (x < ·)).card + 1 := by
      intro x hx
      simp only [Finset.filter_insert, ha x hx, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      simp [has]
    rw [e1, Finset.sum_congr rfl fun x hx => by rw [e2 x hx], ih (fun k => f (k + 1))]
    simp [add_comm]

theorem srtQuickAvg_eq (S : Finset α) : srtQuickAvg S = srtQuickClosed S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [srtQuickAvg]
    split_ifs with h0
    · rw [← hn, h0]
      simp [srtQuickClosed]
    · rw [Finset.sum_attach S (fun x =>
        srtQuickAvg (S.filter (· < x)) + srtQuickAvg (S.filter (x < ·)))]
      have hlt : ∀ x ∈ S, srtQuickAvg (S.filter (· < x)) =
          srtQuickClosed (S.filter (· < x)).card := fun x hx =>
        ih _ (hn ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, by simp⟩)) _ rfl
      have hgt : ∀ x ∈ S, srtQuickAvg (S.filter (x < ·)) =
          srtQuickClosed (S.filter (x < ·)).card := fun x hx =>
        ih _ (hn ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, by simp⟩)) _ rfl
      rw [Finset.sum_congr rfl fun x hx => by rw [hlt x hx, hgt x hx], Finset.sum_add_distrib,
        srt_sum_rank_lt S srtQuickClosed, srt_sum_rank_gt S srtQuickClosed, hn]
      have hs := srtQuickClosed_sum n
      have hn0 : (n : ℝ) ≠ 0 := by
        rw [← hn]
        exact_mod_cast h0
      field_simp
      linarith

/-- On each input of `n` distinct keys, randomized quicksort makes on average
`2(n + 1) H_n - 4n ≤ 2 n ln n` comparisons, where `H_n = 1 + 1/2 + ⋯ + 1/n`.

In Lean: `srtQuickAvg S` is the mean number of comparisons on the set `S` of keys, with a
uniform pivot in each call. -/
@[book "thm:srt-quicksort-expected"]
theorem srt_quicksort_expected (S : Finset α) :
    srtQuickAvg S = 2 * (S.card + 1) * (harmonic S.card : ℝ) - 4 * S.card ∧
      srtQuickAvg S ≤ 2 * S.card * Real.log S.card := by
  rw [srtQuickAvg_eq]
  refine ⟨rfl, ?_⟩
  unfold srtQuickClosed
  set n := S.card
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    simp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have hH := harmonic_le_one_add_log n
    have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    have h2 : 2 * ((n : ℝ) + 1) * (harmonic n : ℝ) ≤ 2 * ((n : ℝ) + 1) * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    nlinarith

/-! ### The lower bound for the average -/

/-- Binary trees: a leaf, or a node with two subtrees. -/
inductive SrtTree
  | leaf
  | node (l r : SrtTree)

/-- The number of leaves. -/
def SrtTree.leaves : SrtTree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

/-- The sum `D(T)` of the depths of the leaves. -/
def SrtTree.depthSum : SrtTree → ℕ
  | leaf => 0
  | node l r => l.depthSum + r.depthSum + l.leaves + r.leaves

theorem SrtTree.one_le_leaves (T : SrtTree) : 1 ≤ T.leaves := by
  induction T with
  | leaf => exact le_rfl
  | node l r ihl _ =>
    simp only [SrtTree.leaves]
    omega

/-- `(a + b) log (a + b) ≤ a log a + b log b + (a + b) log 2` for `a, b > 0`. -/
theorem srt_log_split (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.log (a + b) ≤ a * Real.log a + b * Real.log b + (a + b) * Real.log 2 := by
  have hs : 0 < a + b := by linarith
  have key : ∀ c : ℝ, 0 < c → c - (a + b) / 2 ≤
      c * (Real.log 2 + Real.log c - Real.log (a + b)) := by
    intro c hc
    have h := Real.one_sub_inv_le_log_of_pos (x := 2 * c / (a + b)) (by positivity)
    rw [Real.log_div (by positivity) hs.ne', Real.log_mul (by norm_num) hc.ne', inv_div] at h
    have h' := mul_le_mul_of_nonneg_left h hc.le
    have e : c * (1 - (a + b) / (2 * c)) = c - (a + b) / 2 := by
      field_simp
    linarith
  have h1 := key a ha
  have h2 := key b hb
  nlinarith

/-- Let `T` be a binary tree with `N ≥ 1` leaves, and let `D(T)` be the sum of the depths of its
leaves. Then `D(T) ≥ N log₂ N`. So every comparison sort makes, on a uniformly random order of
`n` distinct keys, at least `log₂ n!` comparisons on average.

In Lean: the decision tree of a comparison sort has one leaf for each of the `n!` orders, and
the mean number of comparisons is `D(T) / n!`. -/
@[book "thm:srt-average-lower-bound"]
theorem srt_average_lower_bound (T : SrtTree) :
    (T.leaves : ℝ) * Real.logb 2 T.leaves ≤ T.depthSum ∧
      (∀ n : ℕ, T.leaves = n.factorial → Real.logb 2 n.factorial ≤ T.depthSum / n.factorial) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have main : (T.leaves : ℝ) * Real.log T.leaves ≤ T.depthSum * Real.log 2 := by
    induction T with
    | leaf => simp [SrtTree.leaves, SrtTree.depthSum]
    | node l r ihl ihr =>
      have hl : (1 : ℝ) ≤ l.leaves := by exact_mod_cast l.one_le_leaves
      have hr : (1 : ℝ) ≤ r.leaves := by exact_mod_cast r.one_le_leaves
      have hs := srt_log_split (l.leaves : ℝ) r.leaves (by linarith) (by linarith)
      simp only [SrtTree.leaves, SrtTree.depthSum]
      push_cast
      nlinarith
  have hb : (T.leaves : ℝ) * Real.logb 2 T.leaves ≤ T.depthSum := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ h2]
    exact main
  refine ⟨hb, fun n hn => ?_⟩
  rw [hn] at hb
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [le_div_iff₀ hf, mul_comm]
  exact hb

/-! ### Order statistics -/

/-- Let `a_1, …, a_n` be keys and let `b_1 ≤ b_2 ≤ ⋯ ≤ b_n` be the same keys in sorted order.
For `1 ≤ k ≤ n`, the key `b_k` is the **order statistic** of rank `k`, or the `k`-th smallest
key. The minimum has rank 1, the maximum has rank `n`, and the lower median has rank `⌈n/2⌉`.
The selection problem asks for `b_k`, given the keys and `k`. -/
@[book "def:srt-order-statistic"]
def srtOrderStat (l : List α) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ l.length) : α :=
  (l.insertionSort (· ≤ ·))[k - 1]'(by rw [List.length_insertionSort]; omega)

end Math3.D12
