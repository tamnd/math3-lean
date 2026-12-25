/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Math3.Core

/-!
# D12 Chapter 7: greedy algorithms and exchange arguments

This module states and proves results of Chapter 7 of the volume D12.

* Interval scheduling: the rule of the earliest finish time gives a compatible set, and no
  compatible set is larger.
* Lateness, maximum lateness and inversions of a schedule.
* Prefix codes, their cost, and the Kraft inequality `∑ 2^{-ℓ_i} ≤ 1`.
* Matroids on a finite set from their independent sets, as Mathlib matroids, the graphic
  matroid, bases and the rank; all bases of a matroid have the same size.

Not stated here: the partition of intervals into rooms, the optimality of earliest deadline
first, Smith's rule, the converse of the Kraft inequality, the two rare letters of an optimal
code, Huffman's algorithm, the cycle property, the minimum spanning tree for distinct weights,
Borůvka's algorithm, the proof that forests form a matroid, the theorem of Rado and Edmonds,
and the fractional knapsack.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset
open scoped List

/-! ### Interval scheduling -/

section Intervals

variable {α : Type*} [LinearOrder α]

/-- Two requests `[s, f)` are compatible if one finishes before or when the other starts. A
request is a pair `(s, f)`. -/
def GrdCompat (a b : α × α) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

/-- The loop of the rule of the earliest finish time: it runs through the requests in the
given order, and takes a request when it starts at or after the finish `ℓ` of the last
request taken. The value `⊥` of `ℓ` is `-∞`. -/
def grdSchedule (last : WithBot α) : List (α × α) → List (α × α)
  | [] => []
  | x :: xs => if last ≤ (x.1 : WithBot α) then x :: grdSchedule x.2 xs else grdSchedule last xs

theorem grdSchedule_sublist (last : WithBot α) (L : List (α × α)) :
    grdSchedule last L <+ L := by
  induction L generalizing last with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    unfold grdSchedule
    split_ifs
    · exact (ih _).cons_cons x
    · exact (ih _).cons x

theorem grdSchedule_start (L : List (α × α)) (hv : ∀ x ∈ L, x.1 < x.2) (last : WithBot α) :
    ∀ y ∈ grdSchedule last L, last ≤ (y.1 : WithBot α) := by
  induction L generalizing last with
  | nil => simp [grdSchedule]
  | cons x xs ih =>
    have hv' : ∀ y ∈ xs, y.1 < y.2 := fun y hy => hv y (List.mem_cons_of_mem x hy)
    unfold grdSchedule
    split_ifs with h
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h
      · have h1 := ih hv' (x.2 : WithBot α) y hy
        have h2 : ((x.1 : α) : WithBot α) ≤ (x.2 : WithBot α) :=
          WithBot.coe_le_coe.2 (hv x List.mem_cons_self).le
        exact h.trans (h2.trans h1)
    · exact ih hv' last

theorem grdSchedule_compat (L : List (α × α)) (hv : ∀ x ∈ L, x.1 < x.2) (last : WithBot α) :
    (grdSchedule last L).Pairwise GrdCompat := by
  induction L generalizing last with
  | nil => simp [grdSchedule]
  | cons x xs ih =>
    have hv' : ∀ y ∈ xs, y.1 < y.2 := fun y hy => hv y (List.mem_cons_of_mem x hy)
    unfold grdSchedule
    split_ifs
    · refine List.Pairwise.cons (fun y hy => Or.inl ?_) (ih hv' _)
      exact WithBot.coe_le_coe.1 (grdSchedule_start xs hv' (x.2 : WithBot α) y hy)
    · exact ih hv' last

theorem grdSchedule_max (L : List (α × α)) (hs : L.Pairwise (fun a b => a.2 ≤ b.2))
    (hv : ∀ x ∈ L, x.1 < x.2) (last : WithBot α) (O : List (α × α)) (hO : O <+ L)
    (hc : O.Pairwise GrdCompat) (hl : ∀ o ∈ O, last ≤ (o.1 : WithBot α)) :
    O.length ≤ (grdSchedule last L).length := by
  induction L generalizing last O with
  | nil => simp [List.sublist_nil.1 hO]
  | cons x xs ih =>
    have hv' : ∀ y ∈ xs, y.1 < y.2 := fun y hy => hv y (List.mem_cons_of_mem x hy)
    have hs' := hs.of_cons
    cases O with
    | nil => simp
    | cons o O' =>
      have hO' : O' <+ xs := by
        cases hO with
        | cons _ h => exact (List.sublist_cons_self o O').trans h
        | cons_cons _ h => exact h
      have hox : x.2 ≤ o.2 := by
        rcases List.mem_cons.1 (hO.subset List.mem_cons_self) with h | h
        · rw [h]
        · exact List.rel_of_pairwise_cons hs h
      have hOs : (o :: O').Pairwise (fun a b => a.2 ≤ b.2) := hs.sublist hO
      have hvo : o.1 < o.2 := hv o (hO.subset List.mem_cons_self)
      have hp : ∀ p ∈ O', x.2 ≤ p.1 := by
        intro p hp
        have hpv : p.1 < p.2 := hv' p (hO'.subset hp)
        have h1 : o.2 ≤ p.2 := List.rel_of_pairwise_cons hOs hp
        rcases List.rel_of_pairwise_cons hc hp with h | h
        · exact hox.trans h
        · exact absurd (lt_of_le_of_lt h hvo) (not_lt.2 h1)
      unfold grdSchedule
      split_ifs with h
      · have := ih hs' hv' (x.2 : WithBot α) O' hO' hc.of_cons
          (fun q hq => WithBot.coe_le_coe.2 (hp q hq))
        simpa using this
      · have hne : o ≠ x := by
          rintro rfl
          exact h (hl o List.mem_cons_self)
        have hO2 : o :: O' <+ xs := by
          cases hO with
          | cons _ h' => exact h'
          | cons_cons _ _ => exact absurd rfl hne
        exact ih hs' hv' last _ hO2 hc hl

/-- Let `A = {i_1, ..., i_k}` be the output of the rule of the earliest finish time, with
`f_{i_1} ≤ ... ≤ f_{i_k}`, and let `O = {j_1, ..., j_m}` be any set of pairwise compatible
intervals, with `f_{j_1} ≤ ... ≤ f_{j_m}`. Then `f_{i_r} ≤ f_{j_r}` for `r = 1, ..., min(k, m)`,
and `m ≤ k`. So `A` is a largest compatible set.

In Lean: the requests are a list `L` sorted by finish time, each with `s < f`, and the output is
`grdSchedule ⊥ L`. It is a sublist of `L`, it is pairwise compatible, and each pairwise compatible
sublist of `L` has at most as many requests. The proof replaces the first request of `O` by the
first request of the output.

Partial: The inequalities `f_{i_r} ≤ f_{j_r}` are left out. -/
@[book "thm:grd-interval-scheduling"]
theorem grd_interval_scheduling (L : List (α × α)) (hs : L.Pairwise (fun a b => a.2 ≤ b.2))
    (hv : ∀ x ∈ L, x.1 < x.2) :
    grdSchedule ⊥ L <+ L ∧ (grdSchedule ⊥ L).Pairwise GrdCompat ∧
    ∀ O, O <+ L → O.Pairwise GrdCompat → O.length ≤ (grdSchedule ⊥ L).length :=
  ⟨grdSchedule_sublist _ _, grdSchedule_compat L hv _,
    fun O hO hc => grdSchedule_max L hs hv ⊥ O hO hc (fun _ _ => bot_le)⟩

end Intervals

/-! ### Lateness -/

/-- The lateness of job `j` in a schedule is `L_j = max(0, C_j - d_j)`. The maximum lateness
of the schedule is `L_max = max_j L_j`. A pair of jobs is an inversion if `i` runs before `j`
but `d_i > d_j`.

In Lean: the times are natural numbers, so `C - d` with the subtraction of `ℕ` is
`max(0, C - d)`. A schedule gives each job `j` its completion time `C j` and its place
`pos j` in the order. -/
@[book "def:grd-lateness"]
def grdLateness (C d : ℕ) : ℕ := C - d

/-- The maximum lateness `L_max = max_j L_j`. -/
@[book "def:grd-lateness"]
def grdMaxLateness {ι : Type*} [Fintype ι] (C d : ι → ℕ) : ℕ :=
  univ.sup fun j => grdLateness (C j) (d j)

/-- An inversion: `i` runs before `j` but `d_i > d_j`. -/
@[book "def:grd-lateness"]
def GrdInversion {ι : Type*} (pos d : ι → ℕ) (i j : ι) : Prop := pos i < pos j ∧ d j < d i

theorem grdLateness_eq (C d : ℕ) : (grdLateness C d : ℤ) = max 0 ((C : ℤ) - d) := by
  unfold grdLateness
  omega

/-! ### Prefix codes and the Kraft inequality -/

/-- A binary code gives each letter of an alphabet a nonempty word over `{0, 1}`, its code
word. It is a **prefix code** if no code word is a prefix of another code word. For
frequencies `f_1, ..., f_n > 0` of the letters and code words of lengths `ℓ_1, ..., ℓ_n`, the
cost of the code is `∑_i f_i ℓ_i`.

In Lean: the letters are a type `ι`, a code is `c : ι → List Bool`, and the cost is
`grdCodeCost`. -/
@[book "def:grd-prefix-code"]
def GrdIsPrefixCode {ι : Type*} (c : ι → List Bool) : Prop :=
  (∀ i, c i ≠ []) ∧ ∀ i j, i ≠ j → ¬ c i <+: c j

/-- The cost `∑_i f_i ℓ_i` of a code. -/
@[book "def:grd-prefix-code"]
def grdCodeCost {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ι → List Bool) : ℝ :=
  ∑ i, f i * (c i).length

/-- The words of length `m` over `{0, 1}`. -/
def grdWords (m : ℕ) : Finset (List Bool) := (univ : Finset (Fin m → Bool)).image List.ofFn

theorem grd_mem_words {m : ℕ} {w : List Bool} : w ∈ grdWords m ↔ w.length = m := by
  constructor
  · intro h
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => w.get i, mem_univ _, List.ofFn_get w⟩

theorem grd_card_words (m : ℕ) : #(grdWords m) = 2 ^ m := by
  rw [grdWords, Finset.card_image_of_injective _ List.ofFn_injective, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- A prefix code with the lengths `ℓ_1, ..., ℓ_n` satisfies `∑_i 2^{-ℓ_i} ≤ 1`. Conversely,
for any positive integers `ℓ_1, ..., ℓ_n` with `∑_i 2^{-ℓ_i} ≤ 1` there is a prefix code with
these lengths.

In Lean: the first sentence.

Partial: The converse, that a prefix code with given lengths exists, is left out. -/
@[book "prop:grd-kraft"]
theorem grd_kraft {ι : Type*} [Fintype ι] (c : ι → List Bool) (hc : GrdIsPrefixCode c) :
    ∑ i, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  classical
  set L := univ.sup fun i => (c i).length
  have hle : ∀ i, (c i).length ≤ L := fun i =>
    Finset.le_sup (f := fun i => (c i).length) (mem_univ i)
  let S : ι → Finset (List Bool) := fun i => (grdWords (L - (c i).length)).image (c i ++ ·)
  have hS : ∀ i, #(S i) = 2 ^ (L - (c i).length) := fun i => by
    rw [Finset.card_image_of_injective _ (List.append_right_injective (c i)), grd_card_words]
  have hsub : univ.biUnion S ⊆ grdWords L := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [grd_mem_words] at ht ⊢
    rw [List.length_append, ht]
    have := hle i
    omega
  have hdisj : ((univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hvi
    obtain ⟨t', -, ht'⟩ := Finset.mem_image.1 hvj
    have hpi : c i <+: c i ++ t := List.prefix_append _ _
    have hpj : c j <+: c i ++ t := ht' ▸ List.prefix_append _ _
    rcases le_total (c i).length (c j).length with h | h
    · exact hc.2 i j hij (List.prefix_of_prefix_length_le hpi hpj h)
    · exact hc.2 j i (Ne.symm hij) (List.prefix_of_prefix_length_le hpj hpi h)
  have hcard : ∑ i, 2 ^ (L - (c i).length) ≤ 2 ^ L := by
    calc ∑ i, 2 ^ (L - (c i).length) = #(univ.biUnion S) := by
          rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun i _ => (hS i).symm
      _ ≤ #(grdWords L) := Finset.card_le_card hsub
      _ = 2 ^ L := grd_card_words L
  have hcardR : ∑ i, (2 : ℝ) ^ (L - (c i).length) ≤ 2 ^ L := by exact_mod_cast hcard
  have hterm : ∀ i, (1 / 2 : ℝ) ^ (c i).length = 2 ^ (L - (c i).length) / 2 ^ L := by
    intro i
    have h2 : (2 : ℝ) ^ L = 2 ^ (L - (c i).length) * 2 ^ (c i).length := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [h2, one_div_pow]
    field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div]
  rw [div_le_one (by positivity)]
  exact hcardR

/-! ### Matroids -/

/-- A **matroid** is a pair `M = (E, 𝓘)` of a finite set `E`, the ground set, and a family
`𝓘` of subsets of `E`, the independent sets, with three properties:

1. `∅ ∈ 𝓘`;
2. if `J ∈ 𝓘` and `I ⊆ J`, then `I ∈ 𝓘`;
3. if `I, J ∈ 𝓘` and `|I| < |J|`, then there is an element `e ∈ J \ I` with `I ∪ {e} ∈ 𝓘`.

A pair with the properties 1 and 2 is an independence system. Property 3 is the exchange
axiom.

In Lean: the ground set is a finite type `E`, and `GrdMatroid.toMatroid` turns the structure
into a matroid of Mathlib with the same independent sets. -/
@[book "def:grd-matroid"]
structure GrdMatroid (E : Type*) [DecidableEq E] where
  /-- The independent sets. -/
  Indep : Finset E → Prop
  indep_empty : Indep ∅
  indep_subset : ∀ ⦃I J⦄, Indep J → I ⊆ J → Indep I
  indep_aug : ∀ ⦃I J⦄, Indep I → Indep J → #I < #J → ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)

/-- The matroid of Mathlib on the ground set `E` with the same independent sets. -/
@[book "def:grd-matroid"]
def GrdMatroid.toMatroid {E : Type*} [DecidableEq E] (M : GrdMatroid E) : Matroid E :=
  (IndepMatroid.ofFinset Set.univ M.Indep M.indep_empty M.indep_subset M.indep_aug
    fun _ _ => Set.subset_univ _).matroid

theorem GrdMatroid.toMatroid_indep {E : Type*} [DecidableEq E] (M : GrdMatroid E)
    (I : Finset E) : M.toMatroid.Indep I ↔ M.Indep I := by
  simp [GrdMatroid.toMatroid]

/-- The **graphic matroid** `M(G)` of a graph `G = (V, E)` has the ground set `E`, and a set
of edges is independent if it is a forest, that is, if it contains no cycle.

In Lean: a set of edges of `G` is independent when the graph with these edges has no
cycle. -/
@[book "def:grd-graphic-matroid"]
def GrdGraphicIndep {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

/-- A **base of a matroid** is an independent set that is maximal: no element can be added
to it. The rank `r(A)` of a set `A ⊆ E` is the largest size of an independent subset of
`A`. -/
@[book "def:grd-matroid-base"]
def GrdMatroid.IsBase {E : Type*} [DecidableEq E] (M : GrdMatroid E) (B : Finset E) : Prop :=
  M.Indep B ∧ ∀ e ∉ B, ¬ M.Indep (insert e B)

/-- The rank `r(A)`: the largest size of an independent subset of `A`. -/
@[book "def:grd-matroid-base"]
noncomputable def GrdMatroid.rank {E : Type*} [DecidableEq E] (M : GrdMatroid E) (A : Finset E) :
    ℕ := by
  classical
  exact (A.powerset.filter M.Indep).sup Finset.card

/-- All bases of a matroid have the same size. -/
theorem GrdMatroid.isBase_card {E : Type*} [DecidableEq E] (M : GrdMatroid E)
    {B₁ B₂ : Finset E} (h₁ : M.IsBase B₁) (h₂ : M.IsBase B₂) : #B₁ = #B₂ := by
  have key : ∀ {B B' : Finset E}, M.IsBase B → M.IsBase B' → ¬ #B < #B' := by
    intro B B' hB hB' hlt
    obtain ⟨e, -, heB, hins⟩ := M.indep_aug hB.1 hB'.1 hlt
    exact hB.2 e heB hins
  rcases lt_trichotomy #B₁ #B₂ with h | h | h
  · exact absurd h (key h₁ h₂)
  · exact h
  · exact absurd h (key h₂ h₁)

end Math3.D12
