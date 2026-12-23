/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Math3.D12.Ch06GraphAlgorithms

/-!
# D12 Chapter 8: dynamic programming

This module states and proves results of Chapter 8 of the volume D12.

* The subproblem graph of a recurrence.
* Weighted interval scheduling and its recurrence
  `OPT(j) = max(OPT(j - 1), v_j + OPT(p(j)))`.
* Longest common subsequences and the recurrence for their length.
* Edit distance and its recurrence.
* The knapsack problem and the recurrence of its table.
* Pseudo-polynomial time.
* Subwalks of shortest walks are shortest.

Not stated here: the cost of memoization, the patience method for increasing subsequences,
matrix chains, optimal binary search trees, independent sets of a tree, and the algorithm of
Bellman, Held and Karp.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset
open scoped List

/-! ### Subproblems -/

/-- The **subproblem graph** of a recurrence is the directed graph with a vertex for each
subproblem and an arc from `P` to `Q` when the recurrence for `P` uses the answer to `Q`
directly.

In Lean: the recurrence is given by the set `uses P` of the subproblems that the answer to `P`
uses directly. -/
@[book "def:dyp-subproblem-graph"]
def dypSubproblemGraph {P : Type*} (uses : P → Set P) : Digraph P where
  Adj p q := q ∈ uses p

/-! ### Weighted interval scheduling -/

section WeightedIntervals

variable (s f : ℕ → ℕ) (v : ℕ → ℕ)

/-- The requests `i` and `j` are disjoint: one finishes by the start of the other. -/
def DypDisjoint (i j : ℕ) : Prop := f i ≤ s j ∨ f j ≤ s i

/-- `p(j)`: the largest `i < j` with `f_i ≤ s_j`, or `0` if there is none. The requests are
`1, 2, ..., n`. -/
def dypP (j : ℕ) : ℕ := Nat.findGreatest (fun i => 1 ≤ i ∧ f i ≤ s j) (j - 1)

/-- `OPT(j)`: the largest value of a set of pairwise disjoint requests among `1, ..., j`. -/
noncomputable def dypOpt (j : ℕ) : ℕ := by
  classical
  exact ((Icc 1 j).powerset.filter fun S : Finset ℕ => (S : Set ℕ).Pairwise (DypDisjoint s f)).sup
    fun S => ∑ i ∈ S, v i

variable {s f v}

theorem dypOpt_le {j : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 j)
    (hd : (S : Set ℕ).Pairwise (DypDisjoint s f)) : ∑ i ∈ S, v i ≤ dypOpt s f v j := by
  classical
  unfold dypOpt
  exact Finset.le_sup (f := fun S => ∑ i ∈ S, v i)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hd⟩)

theorem dypOpt_spec (j : ℕ) : ∃ S ⊆ Icc 1 j, (S : Set ℕ).Pairwise (DypDisjoint s f) ∧
    ∑ i ∈ S, v i = dypOpt s f v j := by
  classical
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup
    ((Icc 1 j).powerset.filter fun S : Finset ℕ => (S : Set ℕ).Pairwise (DypDisjoint s f))
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩ fun S => ∑ i ∈ S, v i
  obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
  refine ⟨S, Finset.mem_powerset.1 hS1, hS2, ?_⟩
  unfold dypOpt
  convert heq.symm

theorem dypP_lt (j : ℕ) (hj : 1 ≤ j) : dypP s f j < j :=
  lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)

theorem dypP_iff (hf : Monotone f) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    f i ≤ s j ↔ i ≤ dypP s f j := by
  constructor
  · intro h
    unfold dypP
    exact Nat.le_findGreatest (by omega) ⟨hi, h⟩
  · intro h
    have h0 : dypP s f j ≠ 0 := by omega
    have hspec : 1 ≤ dypP s f j ∧ f (dypP s f j) ≤ s j :=
      Nat.findGreatest_of_ne_zero (P := fun i => 1 ≤ i ∧ f i ≤ s j) (n := j - 1) rfl h0
    exact (hf h).trans hspec.2

/-- For `j = 1, ..., n`,
`OPT(j) = max(OPT(j - 1), v_j + OPT(p(j)))`.

In Lean: the requests `1, 2, ...` have starts `s` and finishes `f` with `s_i < f_i`, and are
numbered by finish time (`f` is monotone). -/
@[book "prop:dyp-weighted-intervals"]
theorem dyp_weighted_intervals (hf : Monotone f) (hsf : ∀ i, s i < f i) (j : ℕ) (hj : 1 ≤ j) :
    dypOpt s f v j = max (dypOpt s f v (j - 1)) (v j + dypOpt s f v (dypP s f j)) := by
  classical
  have hpj := dypP_lt (s := s) (f := f) j hj
  apply le_antisymm
  · obtain ⟨S, hS, hd, heq⟩ := dypOpt_spec (s := s) (f := f) (v := v) j
    rw [← heq]
    by_cases hjS : j ∈ S
    · apply le_max_of_le_right
      rw [← Finset.add_sum_erase S v hjS]
      apply Nat.add_le_add_left
      apply dypOpt_le _ (hd.mono (Finset.coe_subset.2 (Finset.erase_subset j S)))
      intro i hi
      obtain ⟨hij, hiS⟩ := Finset.mem_erase.1 hi
      have hi' := Finset.mem_Icc.1 (hS hiS)
      have hlt : i < j := lt_of_le_of_ne hi'.2 hij
      refine Finset.mem_Icc.2 ⟨hi'.1, (dypP_iff hf hi'.1 hlt).1 ?_⟩
      rcases hd hiS hjS hij with h | h
      · exact h
      · exact absurd (lt_of_le_of_lt h (hsf i)) (not_lt.2 (hf hlt.le))
    · apply le_max_of_le_left
      apply dypOpt_le _ hd
      intro i hi
      have hi' := Finset.mem_Icc.1 (hS hi)
      have : i ≠ j := fun h => hjS (h ▸ hi)
      exact Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
  · apply max_le
    · obtain ⟨S, hS, hd, heq⟩ := dypOpt_spec (s := s) (f := f) (v := v) (j - 1)
      rw [← heq]
      exact dypOpt_le (hS.trans (Finset.Icc_subset_Icc le_rfl (by omega))) hd
    · obtain ⟨S, hS, hd, heq⟩ := dypOpt_spec (s := s) (f := f) (v := v) (dypP s f j)
      rw [← heq]
      have hjS : j ∉ S := fun h => by have := (Finset.mem_Icc.1 (hS h)).2; omega
      rw [← Finset.sum_insert hjS]
      apply dypOpt_le
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Finset.mem_Icc.2 ⟨hj, le_rfl⟩
        · have := Finset.mem_Icc.1 (hS hi)
          exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
      · have hcomp : ∀ i ∈ S, DypDisjoint s f i j := by
          intro i hi
          have := Finset.mem_Icc.1 (hS hi)
          exact Or.inl ((dypP_iff hf this.1 (by omega)).2 this.2)
        rw [Finset.coe_insert]
        refine hd.insert fun i hi _ => ⟨?_, hcomp i hi⟩
        rcases hcomp i hi with h | h
        · exact Or.inr h
        · exact Or.inl h

end WeightedIntervals

/-! ### Longest common subsequences -/

section Lcs

variable {α : Type*}

theorem dyp_sublist_tail {a : α} {x z : List α} (h : z <+ a :: x) : z.tail <+ x := by
  cases z with
  | nil => exact List.nil_sublist _
  | cons c z' =>
    cases h with
    | cons _ h' => exact (List.sublist_cons_self c z').trans h'
    | cons_cons _ h' => exact h'

theorem dyp_sublist_of_ne {a c : α} {x z : List α} (h : c :: z <+ a :: x) (hne : c ≠ a) :
    c :: z <+ x := by
  cases h with
  | cons _ h' => exact h'
  | cons_cons _ _ => exact absurd rfl hne

variable [DecidableEq α]

/-- Let `x = x_1 ⋯ x_m` and `y = y_1 ⋯ y_n` be words over an alphabet. A **longest common
subsequence** of `x` and `y` is a word of largest length that is a subsequence of both `x`
and `y`. Write `lcs(x, y)` for its length.

In Lean: words are lists, subsequences are sublists (`<+`), and `dypLcs x y` is the largest
length of a common sublist. -/
@[book "def:dyp-lcs"]
def dypLcs (x y : List α) : ℕ :=
  (x.sublists.toFinset.filter fun z => z <+ y).sup List.length

theorem dypLcs_le {x y z : List α} (hx : z <+ x) (hy : z <+ y) : z.length ≤ dypLcs x y :=
  Finset.le_sup (f := List.length)
    (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_sublists.2 hx), hy⟩)

theorem dypLcs_spec (x y : List α) : ∃ z, z <+ x ∧ z <+ y ∧ z.length = dypLcs x y := by
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_sup (x.sublists.toFinset.filter fun z => z <+ y)
    ⟨[], Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_sublists.2 (List.nil_sublist _)),
      List.nil_sublist _⟩⟩ List.length
  obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
  exact ⟨z, List.mem_sublists.1 (List.mem_toFinset.1 hz1), hz2, heq.symm⟩

theorem dypLcs_nil_left (y : List α) : dypLcs [] y = 0 := by
  obtain ⟨z, hz, -, heq⟩ := dypLcs_spec ([] : List α) y
  rw [← heq, List.sublist_nil.1 hz, List.length_nil]

theorem dypLcs_nil_right (x : List α) : dypLcs x [] = 0 := by
  obtain ⟨z, -, hz, heq⟩ := dypLcs_spec x ([] : List α)
  rw [← heq, List.sublist_nil.1 hz, List.length_nil]

theorem dypLcs_cons (a b : α) (x y : List α) :
    dypLcs (a :: x) (b :: y) =
      if a = b then dypLcs x y + 1 else max (dypLcs x (b :: y)) (dypLcs (a :: x) y) := by
  obtain ⟨z, hzx, hzy, heq⟩ := dypLcs_spec (a :: x) (b :: y)
  split_ifs with hab
  · subst hab
    apply le_antisymm
    · rw [← heq]
      have := dypLcs_le (dyp_sublist_tail hzx) (dyp_sublist_tail hzy)
      have hlen : z.length ≤ z.tail.length + 1 := by
        cases z <;> simp
      omega
    · obtain ⟨z0, h0x, h0y, h0⟩ := dypLcs_spec x y
      have := dypLcs_le (h0x.cons_cons a) (h0y.cons_cons a)
      simp only [List.length_cons] at this
      omega
  · apply le_antisymm
    · rw [← heq]
      cases z with
      | nil => simp
      | cons c z' =>
        by_cases hca : c = a
        · subst hca
          exact le_max_of_le_right (dypLcs_le hzx (dyp_sublist_of_ne hzy hab))
        · exact le_max_of_le_left (dypLcs_le (dyp_sublist_of_ne hzx hca) hzy)
    · apply max_le
      · obtain ⟨z0, h0x, h0y, h0⟩ := dypLcs_spec x (b :: y)
        rw [← h0]
        exact dypLcs_le (h0x.cons a) h0y
      · obtain ⟨z0, h0x, h0y, h0⟩ := dypLcs_spec (a :: x) y
        rw [← h0]
        exact dypLcs_le h0x (h0y.cons b)

theorem dypLcs_reverse (x y : List α) : dypLcs x.reverse y.reverse = dypLcs x y := by
  have key : ∀ x y : List α, dypLcs x y ≤ dypLcs x.reverse y.reverse := by
    intro x y
    obtain ⟨z, hx, hy, heq⟩ := dypLcs_spec x y
    rw [← heq, ← List.length_reverse]
    exact dypLcs_le (List.reverse_sublist.2 hx) (List.reverse_sublist.2 hy)
  apply le_antisymm ?_ (key x y)
  have := key x.reverse y.reverse
  rwa [List.reverse_reverse, List.reverse_reverse] at this

/-- For all `i, j ≥ 0`, `c(i, 0) = c(0, j) = 0`. For `i, j ≥ 1`,
`c(i, j) = c(i - 1, j - 1) + 1` if `x_i = y_j`, and
`c(i, j) = max(c(i - 1, j), c(i, j - 1))` if `x_i ≠ y_j`.

In Lean: `c(i, j)` is `lcs` of the prefixes of lengths `i` and `j`. A prefix with the last
letter `a` is `x ++ [a]`. -/
@[book "thm:dyp-lcs"]
theorem dyp_lcs (x y : List α) (a b : α) :
    dypLcs x [] = 0 ∧ dypLcs [] y = 0 ∧
    dypLcs (x ++ [a]) (y ++ [b]) =
      if a = b then dypLcs x y + 1 else max (dypLcs x (y ++ [b])) (dypLcs (x ++ [a]) y) := by
  refine ⟨dypLcs_nil_right x, dypLcs_nil_left y, ?_⟩
  have h1 : dypLcs x.reverse (b :: y.reverse) = dypLcs x (y ++ [b]) := by
    rw [← dypLcs_reverse x (y ++ [b]), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have h2 : dypLcs (a :: x.reverse) y.reverse = dypLcs (x ++ [a]) y := by
    rw [← dypLcs_reverse (x ++ [a]) y, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  rw [← dypLcs_reverse (x ++ [a]) (y ++ [b])]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [dypLcs_cons, dypLcs_reverse, h1, h2]

end Lcs

/-! ### Edit distance -/

section EditDistance

variable {α : Type*} [DecidableEq α]

/-- `DypAlign x y c`: there is a sequence alignment of `x` and `y` of cost `c`. The alignment
is read column by column from the left. A column `(a, -)` or `(-, b)` costs 1, and a column
`(a, b)` costs 1 when `a ≠ b` and 0 when `a = b`. -/
inductive DypAlign : List α → List α → ℕ → Prop
  | nil : DypAlign [] [] 0
  | del (a : α) {x y : List α} {c : ℕ} : DypAlign x y c → DypAlign (a :: x) y (c + 1)
  | ins (b : α) {x y : List α} {c : ℕ} : DypAlign x y c → DypAlign x (b :: y) (c + 1)
  | sub (a b : α) {x y : List α} {c : ℕ} :
      DypAlign x y c → DypAlign (a :: x) (b :: y) (c + if a = b then 0 else 1)

theorem dypAlign_exists : ∀ x y : List α, ∃ c, DypAlign x y c
  | [], [] => ⟨0, .nil⟩
  | [], b :: y => by
    obtain ⟨c, h⟩ := dypAlign_exists [] y
    exact ⟨c + 1, .ins b h⟩
  | a :: x, y => by
    obtain ⟨c, h⟩ := dypAlign_exists x y
    exact ⟨c + 1, .del a h⟩

/-- The *edit distance* `d(x, y)` of two words `x` and `y` is the least cost of an alignment
of `x` and `y`.

In Lean: an alignment of cost `c` is a proof of `DypAlign x y c`. -/
@[book "def:dyp-edit-distance"]
noncomputable def dypEdit (x y : List α) : ℕ := sInf {c | DypAlign x y c}

theorem dypEdit_le {x y : List α} {c : ℕ} (h : DypAlign x y c) : dypEdit x y ≤ c :=
  Nat.sInf_le h

theorem dypEdit_spec (x y : List α) : DypAlign x y (dypEdit x y) :=
  Nat.sInf_mem (s := {c | DypAlign x y c}) (dypAlign_exists x y)

theorem DypAlign.append {x y x' y' : List α} {c c' : ℕ} (h : DypAlign x y c)
    (h' : DypAlign x' y' c') : DypAlign (x ++ x') (y ++ y') (c + c') := by
  induction h with
  | nil => simpa using h'
  | del a _ ih =>
    rw [Nat.add_right_comm]
    exact .del a ih
  | ins b _ ih =>
    rw [Nat.add_right_comm]
    exact .ins b ih
  | sub a b _ ih =>
    rw [Nat.add_right_comm]
    exact .sub a b ih

theorem DypAlign.reverse {x y : List α} {c : ℕ} (h : DypAlign x y c) :
    DypAlign x.reverse y.reverse c := by
  induction h with
  | nil => exact .nil
  | del a _ ih => simpa using ih.append (.del a .nil)
  | ins b _ ih => simpa using ih.append (.ins b .nil)
  | sub a b _ ih => simpa using ih.append (.sub a b .nil)

theorem dypEdit_reverse (x y : List α) : dypEdit x.reverse y.reverse = dypEdit x y :=
  le_antisymm (dypEdit_le (dypEdit_spec x y).reverse)
    (by simpa using dypEdit_le (dypEdit_spec x.reverse y.reverse).reverse)

theorem dypAlign_nil_left : ∀ {y : List α} {c : ℕ}, DypAlign [] y c → c = y.length
  | [], _, h => by
    cases h
    rfl
  | b :: y, _, h => by
    cases h with
    | ins _ h => simp [dypAlign_nil_left h]

theorem dypAlign_nil_right : ∀ {x : List α} {c : ℕ}, DypAlign x [] c → c = x.length
  | [], _, h => by
    cases h
    rfl
  | a :: x, _, h => by
    cases h with
    | del _ h => simp [dypAlign_nil_right h]

/-- The recurrence for the edit distance, read from the left end of the words. -/
theorem dypEdit_cons (a b : α) (x y : List α) :
    dypEdit (a :: x) (b :: y) = min (dypEdit x (b :: y) + 1)
      (min (dypEdit (a :: x) y + 1) (dypEdit x y + if a = b then 0 else 1)) := by
  apply le_antisymm
  · exact le_min (dypEdit_le (.del a (dypEdit_spec _ _)))
      (le_min (dypEdit_le (.ins b (dypEdit_spec _ _))) (dypEdit_le (.sub a b (dypEdit_spec _ _))))
  · have h := dypEdit_spec (a :: x) (b :: y)
    generalize dypEdit (a :: x) (b :: y) = c at h
    cases h with
    | del _ h => exact min_le_of_left_le (Nat.add_le_add_right (dypEdit_le h) 1)
    | ins _ h =>
      exact min_le_of_right_le (min_le_of_left_le (Nat.add_le_add_right (dypEdit_le h) 1))
    | sub _ _ h =>
      exact min_le_of_right_le (min_le_of_right_le (Nat.add_le_add_right (dypEdit_le h) _))

/-- Let `d(i, j) = d(x_{≤ i}, y_{≤ j})`. Then `d(i, 0) = i`, `d(0, j) = j`, and for
`i, j ≥ 1`,
`d(i, j) = min(d(i - 1, j) + 1, d(i, j - 1) + 1, d(i - 1, j - 1) + [x_i ≠ y_j])`,
where `[x_i ≠ y_j]` is 1 if the letters differ and 0 if they are equal.

In Lean: the prefixes `x_{≤ i}` and `y_{≤ j}` with `i, j ≥ 1` are the words `x ++ [a]` and
`y ++ [b]`, so that `a` is `x_i` and `b` is `y_j`. -/
@[book "thm:dyp-edit-distance"]
theorem dyp_edit_distance (x y : List α) (a b : α) :
    dypEdit x [] = x.length ∧ dypEdit [] y = y.length ∧
      dypEdit (x ++ [a]) (y ++ [b]) = min (dypEdit x (y ++ [b]) + 1)
        (min (dypEdit (x ++ [a]) y + 1) (dypEdit x y + if a = b then 0 else 1)) := by
  refine ⟨dypAlign_nil_right (dypEdit_spec x []), dypAlign_nil_left (dypEdit_spec [] y), ?_⟩
  rw [← dypEdit_reverse (x ++ [a]) (y ++ [b]), ← dypEdit_reverse x (y ++ [b]),
    ← dypEdit_reverse (x ++ [a]) y, ← dypEdit_reverse x y]
  simpa using dypEdit_cons a b x.reverse y.reverse

end EditDistance

/-! ### Knapsack -/

section Knapsack

variable (wt v : ℕ → ℕ)

/-- In the **knapsack problem** the input is `n` items, item `i` with an integer weight
`w_i ≥ 1` and a value `v_i ≥ 0`, and an integer capacity `W ≥ 0`. A set `S` of items is
*feasible* if `∑_{i ∈ S} w_i ≤ W`. The goal is a feasible set with the largest value
`∑_{i ∈ S} v_i`.

In Lean: the items are `0, 1, ..., n - 1`, and `dypKnap wt v i W` is the largest value of a
feasible set among the first `i` items, the entry `K(i, W)` of the table. -/
@[book "def:dyp-knapsack"]
def DypFeasible (S : Finset ℕ) (W : ℕ) : Prop := ∑ k ∈ S, wt k ≤ W

/-- `K(i, W)`: the largest value of a feasible set among the items `0, ..., i - 1`. -/
@[book "def:dyp-knapsack"]
def dypKnap (i W : ℕ) : ℕ :=
  ((range i).powerset.filter fun S => ∑ k ∈ S, wt k ≤ W).sup fun S => ∑ k ∈ S, v k

variable {wt v}

theorem dypKnap_le {i W : ℕ} {S : Finset ℕ} (hS : S ⊆ range i) (hW : ∑ k ∈ S, wt k ≤ W) :
    ∑ k ∈ S, v k ≤ dypKnap wt v i W :=
  Finset.le_sup (f := fun S => ∑ k ∈ S, v k)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hW⟩)

theorem dypKnap_spec (i W : ℕ) : ∃ S ⊆ range i, ∑ k ∈ S, wt k ≤ W ∧
    ∑ k ∈ S, v k = dypKnap wt v i W := by
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup
    ((range i).powerset.filter fun S => ∑ k ∈ S, wt k ≤ W)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩ fun S => ∑ k ∈ S, v k
  obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 hS1, hS2, heq.symm⟩

/-- `K(0, w) = 0` for all `w`. For `i ≥ 1`, `K(i, w) = K(i - 1, w)` if `w_i > w`, and
otherwise `K(i, w) = max(K(i - 1, w), v_i + K(i - 1, w - w_i))`. So the algorithm finds the
best value `K(n, W)` and a best set in `O(nW)` steps.

In Lean: the recurrence, with the item `i` of the book as the item `i` of the step from `K(i, w)` to
`K(i + 1, w)`.

Partial: That the algorithm finds the best value and a best set in `O(nW)` steps is left out. -/
@[book "thm:dyp-knapsack"]
theorem dyp_knapsack (i W : ℕ) :
    dypKnap wt v 0 W = 0 ∧
    dypKnap wt v (i + 1) W = if W < wt i then dypKnap wt v i W
      else max (dypKnap wt v i W) (v i + dypKnap wt v i (W - wt i)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, -, heq⟩ := dypKnap_spec (wt := wt) (v := v) 0 W
    rw [Finset.range_zero, Finset.subset_empty] at hS
    rw [← heq, hS, Finset.sum_empty]
  · have hmono : dypKnap wt v i W ≤ dypKnap wt v (i + 1) W := by
      obtain ⟨S, hS, hW, heq⟩ := dypKnap_spec (wt := wt) (v := v) i W
      rw [← heq]
      exact dypKnap_le (hS.trans (Finset.range_subset_range.2 (Nat.le_succ i))) hW
    obtain ⟨S, hS, hW, heq⟩ := dypKnap_spec (wt := wt) (v := v) (i + 1) W
    have hcase : ∑ k ∈ S, v k ≤ dypKnap wt v i W ∨
        (i ∈ S ∧ wt i ≤ W ∧ ∑ k ∈ S, v k ≤ v i + dypKnap wt v i (W - wt i)) := by
      by_cases hi : i ∈ S
      · right
        have hsplit := Finset.add_sum_erase S wt hi
        have hsub : S.erase i ⊆ range i := by
          intro k hk
          obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk
          have := Finset.mem_range.1 (hS hkS)
          exact Finset.mem_range.2 (by omega)
        refine ⟨hi, by omega, ?_⟩
        rw [← Finset.add_sum_erase S v hi]
        exact Nat.add_le_add_left (dypKnap_le hsub (by omega)) _
      · left
        apply dypKnap_le _ hW
        intro k hk
        have := Finset.mem_range.1 (hS hk)
        have : k ≠ i := fun h => hi (h ▸ hk)
        exact Finset.mem_range.2 (by omega)
    split_ifs with hWi
    · apply le_antisymm ?_ hmono
      rw [← heq]
      rcases hcase with h | ⟨-, h, -⟩
      · exact h
      · omega
    · apply le_antisymm
      · rw [← heq]
        rcases hcase with h | ⟨-, -, h⟩
        · exact le_max_of_le_left h
        · exact le_max_of_le_right h
      · apply max_le hmono
        obtain ⟨T, hT, hTW, hTeq⟩ := dypKnap_spec (wt := wt) (v := v) i (W - wt i)
        have hiT : i ∉ T := fun h => by have := Finset.mem_range.1 (hT h); omega
        rw [← hTeq, ← Finset.sum_insert hiT]
        apply dypKnap_le
        · intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact Finset.mem_range.2 (Nat.lt_succ_self _)
          · exact Finset.mem_range.2 (by have := Finset.mem_range.1 (hT hk); omega)
        · rw [Finset.sum_insert hiT]
          omega

end Knapsack

/-! ### Pseudo-polynomial time -/

/-- Let the input of an algorithm contain integers, and let `U` be the largest absolute value
of these integers. The algorithm runs in **pseudo-polynomial time** if its number of steps is
at most a polynomial in `U` and the length of the input.

In Lean: for inputs of a type `ι` with their length `len x`, the bound `U x` and the number of
steps `cost x`, a bound `c (U + len + 1)^k` for constants `c` and `k`. -/
@[book "def:dyp-pseudo-polynomial"]
def DypPseudoPolynomial {ι : Type*} (len U cost : ι → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ x, cost x ≤ c * (U x + len x + 1) ^ k

/-! ### Shortest paths -/

theorem dyp_walk_append {V : Type*} {G : Digraph V} {w : V → V → ℝ} {s u v : V} {d₁ d₂ : ℝ}
    (h₁ : GraWalkW G w s u d₁) (h₂ : GraWalkW G w u v d₂) : GraWalkW G w s v (d₁ + d₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | @snoc a b d _ hab ih =>
    have := ih.snoc hab
    rwa [add_assoc] at this

/-- Let `G` be a directed graph with arc weights and no cycle of negative weight. If `P` is a
shortest path from `s` to `t`, and `u` comes before `v` on `P`, then the part of `P` from `u`
to `v` is a shortest path from `u` to `v`.

In Lean: for walks. A walk from `s` to `t` of least weight is made of walks from `s` to `u`,
from `u` to `v` and from `v` to `t`; then the middle walk has the least weight of a walk from
`u` to `v`. For walks no condition on cycles is needed.

Partial: The form for paths without repeated vertices in a graph with no cycle of negative weight is
left out. -/
@[book "prop:dyp-optimality"]
theorem dyp_optimality {V : Type*} (G : Digraph V) (w : V → V → ℝ) {s u v t : V}
    {d₁ d₂ d₃ : ℝ} (h₁ : GraWalkW G w s u d₁) (h₃ : GraWalkW G w v t d₃)
    (hmin : ∀ d, GraWalkW G w s t d → d₁ + d₂ + d₃ ≤ d) :
    ∀ d, GraWalkW G w u v d → d₂ ≤ d := by
  intro d hd
  have := hmin _ (dyp_walk_append (dyp_walk_append h₁ hd) h₃)
  linarith

end Math3.D12
