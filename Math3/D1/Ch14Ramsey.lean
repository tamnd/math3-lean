/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Math3.D1.Ch15Probability
import Math3.Core

/-!
# D1 Chapter 14: Ramsey theory

This module states and proves the results of Chapter 14 of the volume D1.

* Colorings of the edges of a complete graph and monochromatic sets. The property `k` of a
  complete graph: each coloring has, for some color `i`, a monochromatic set of `k i` vertices
  in the color `i`.
* The split at a vertex, for any finite set of colors. Ramsey's theorem for two colors and for
  any finite number of colors, the Ramsey numbers, their first values, the bound by the sum of
  two smaller numbers, the binomial bound, the party problem `R(3, 3) ≤ 6`, the bound by merging
  two colors, and `R(3, 3, 3) ≤ 17`.
* A backtracking search for a coloring with no red `K_s` and no blue `K_t`, with the proof that
  the coloring it reports is correct.
* The lower bound of Erdős `R(k, k) > 2^(k/2)` from the random graph of Chapter 15.
* Sum-free sets and Schur's theorem, the infinite Ramsey theorem for pairs, and the theorem of
  van der Waerden from the theorem of Hales and Jewett in Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset

/-! ### Colorings and monochromatic sets -/

/-- Let `n ≥ 1` and `r ≥ 1`. A coloring of the edges of `K_n` with `r` colors is a function `c`
from the set of edges of `K_n` to `{1, …, r}`. A set `S` of vertices is **monochromatic** in the
color `i` if each edge with both ends in `S` has the color `i`. If `|S| = s`, we call `S` a `K_s`
in the color `i`. A monochromatic triangle is a monochromatic set of 3 vertices.

In Lean: the vertices are a type `V` and the colors a type `κ`. A coloring is a function
`c : Sym2 V → κ`; its values on the loops `s(x, x)` play no role. -/
@[book "def:monochromatic"]
def RamMono {V κ : Type*} (c : Sym2 V → κ) (S : Finset V) (i : κ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = i

instance {V κ : Type*} [DecidableEq V] [DecidableEq κ] (c : Sym2 V → κ) (S : Finset V)
    (i : κ) : Decidable (RamMono c S i) := by
  unfold RamMono; infer_instance

/-- The complete graph on `V` has the property `k`: each coloring of its edges with the colors
`κ` has, for some color `i`, a set of `k i` vertices that is monochromatic in the color `i`. -/
def RamPropOn (V : Type*) {κ : Type*} (k : κ → ℕ) : Prop :=
  ∀ c : Sym2 V → κ, ∃ i, ∃ S : Finset V, #S = k i ∧ RamMono c S i

/-- `K_n` has the property `k`. -/
def RamProp (n : ℕ) {κ : Type*} (k : κ → ℕ) : Prop :=
  RamPropOn (Fin n) k

/-- The two colors red (`true`) and blue (`false`), with `s` vertices asked for in red and `t`
in blue. `RamProp n (ramPair s t)` is the property `(s, t)` of `K_n` in the book. -/
def ramPair (s t : ℕ) : Bool → ℕ := fun b => cond b s t

theorem ramMono_pair {V κ : Type*} [DecidableEq V] {c : Sym2 V → κ} {x y : V} {i : κ}
    (h : c s(x, y) = i) : RamMono c {x, y} i := by
  intro a ha b hb hab
  rw [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact h
  · rw [Sym2.eq_swap]; exact h
  · exact absurd rfl hab

/-- A monochromatic set of a pulled back coloring maps to a monochromatic set. -/
theorem RamMono.map {V W κ : Type*} {c : Sym2 W → κ} {S : Finset V} {i : κ} (e : V ↪ W)
    (h : RamMono (c ∘ Sym2.map e) S i) : RamMono c (S.map e) i := by
  intro x hx y hy hxy
  rw [mem_map] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  simpa [Sym2.map_mk] using h x hx y hy (fun h => hxy (by rw [h]))

theorem RamPropOn.of_embedding {V W κ : Type*} {k : κ → ℕ} (h : RamPropOn V k) (e : V ↪ W) :
    RamPropOn W k := by
  intro c
  obtain ⟨i, S, hS, hm⟩ := h (c ∘ Sym2.map e)
  exact ⟨i, S.map e, by rw [card_map, hS], hm.map e⟩

theorem RamPropOn.of_card {V κ : Type*} [Fintype V] {k : κ → ℕ} {n : ℕ} (h : RamProp n k)
    (hn : n ≤ Fintype.card V) : RamPropOn V k :=
  RamPropOn.of_embedding h
    ((⟨Fin.castLE hn, Fin.castLE_injective hn⟩ : Fin n ↪ Fin (Fintype.card V)).trans
      (Fintype.equivFin V).symm.toEmbedding)

theorem RamProp.mono {n m : ℕ} {κ : Type*} {k : κ → ℕ} (h : RamProp n k) (hnm : n ≤ m) :
    RamProp m k :=
  RamPropOn.of_card h (by rw [Fintype.card_fin]; exact hnm)

theorem RamProp.pos {n : ℕ} {κ : Type*} {k : κ → ℕ} (h : RamProp n k) (hk : ∀ i, 1 ≤ k i) :
    1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, S, hS, -⟩ := h fun e => e.out.1.elim0
    have h1 := card_le_univ S
    rw [Fintype.card_fin] at h1
    have := hk i
    omega
  · exact hn

/-- `K_1` has the property `k` when some color asks for one vertex. -/
theorem ramProp_one {κ : Type*} {k : κ → ℕ} (i : κ) (hi : k i = 1) : RamProp 1 k := fun _ =>
  ⟨i, {0}, by rw [hi, card_singleton], fun x hx y hy hxy => by
    rw [mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy⟩

/-! ### The split at a vertex and Ramsey's theorem -/

/-- The split at a vertex for any finite set of colors: if `K_{n i}` has the property `k` with
`k i` lowered by one, for each color `i`, then each complete graph with at least
`∑ (n i - 1) + 2` vertices has the property `k`. -/
theorem RamPropOn.split {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 1 ≤ k i) (n : κ → ℕ)
    (hn : ∀ i, RamProp (n i) (Function.update k i (k i - 1)))
    (hV : ∑ i, (n i - 1) + 2 ≤ Fintype.card V) : RamPropOn V k := by
  classical
  intro c
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card V by omega)
  have hfib : ∃ i, n i ≤ #((univ.erase v).filter fun w => c s(v, w) = i) := by
    by_contra hne
    push Not at hne
    have hW := card_eq_sum_card_fiberwise (s := univ.erase v) (t := univ)
      (f := fun w => c s(v, w)) (fun w _ => mem_univ _)
    have hle : ∑ i, #((univ.erase v).filter fun w => c s(v, w) = i) ≤ ∑ i, (n i - 1) :=
      sum_le_sum fun i _ => by have := hne i; omega
    rw [card_erase_of_mem (mem_univ v), card_univ] at hW
    omega
  obtain ⟨i, hi⟩ := hfib
  set F := (univ.erase v).filter fun w => c s(v, w) = i with hF
  have hFp : RamPropOn F (Function.update k i (k i - 1)) :=
    RamPropOn.of_card (hn i) (by rw [Fintype.card_coe]; exact hi)
  obtain ⟨j, S, hS, hm⟩ := hFp (c ∘ Sym2.map (Function.Embedding.subtype fun x => x ∈ F))
  have hT := hm.map (Function.Embedding.subtype fun x => x ∈ F)
  have hTc : #(S.map (Function.Embedding.subtype fun x => x ∈ F)) =
      Function.update k i (k i - 1) j := by rw [card_map, hS]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at hTc
    have hTF : ∀ w ∈ S.map (Function.Embedding.subtype fun x => x ∈ F), w ∈ F := by
      intro w hw
      rw [mem_map] at hw
      obtain ⟨⟨w, hw'⟩, -, rfl⟩ := hw
      exact hw'
    have hvT : v ∉ S.map (Function.Embedding.subtype fun x => x ∈ F) := by
      intro h
      have := hTF v h
      simp [hF] at this
    refine ⟨j, insert v (S.map (Function.Embedding.subtype fun x => x ∈ F)), ?_, ?_⟩
    · rw [card_insert_of_notMem hvT, hTc]; have := hk j; omega
    · have hvF : ∀ w ∈ S.map (Function.Embedding.subtype fun x => x ∈ F), c s(v, w) = j :=
        fun w hw => (mem_filter.1 (hTF w hw)).2
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact hvF y hy
      · rw [Sym2.eq_swap]; exact hvF x hx
      · exact hT x hx y hy hxy
  · rw [Function.update_of_ne hji] at hTc
    exact ⟨j, _, hTc, hT⟩

/-- For any finite set of colors and any sizes `k`, some `K_n` has the property `k`. -/
theorem ram_exists {κ : Type*} [Finite κ] (k : κ → ℕ) : ∃ n, RamProp n k := by
  classical
  cases nonempty_fintype κ
  suffices h : ∀ m (k : κ → ℕ), ∑ i, k i = m → ∃ n, RamProp n k from h _ k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm
  by_cases h0 : ∃ i, k i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨0, fun _ => ⟨i, ∅, by rw [hi, card_empty], fun x hx => absurd hx (notMem_empty x)⟩⟩
  push Not at h0
  have hk : ∀ i, 1 ≤ k i := fun i => Nat.one_le_iff_ne_zero.2 (h0 i)
  have hn : ∀ i, ∃ n, RamProp n (Function.update k i (k i - 1)) := by
    intro i
    refine ih _ ?_ _ rfl
    rw [← hm]
    refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hj]
    · rw [Function.update_self]; have := hk i; omega
  choose n hn using hn
  exact ⟨∑ i, (n i - 1) + 2, RamPropOn.split hk n hn (by rw [Fintype.card_fin])⟩

/-- Let `s, t ≥ 2`. Suppose that `K_a` has the property `(s - 1, t)` and `K_b` has the property
`(s, t - 1)`. Then `K_{a + b}` has the property `(s, t)`. -/
@[book "lem:ram-split"]
theorem ram_split {s t a b : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (ha : RamProp a (ramPair (s - 1) t))
    (hb : RamProp b (ramPair s (t - 1))) : RamProp (a + b) (ramPair s t) := by
  have ha1 := ha.pos (by intro i; cases i <;> simp [ramPair] <;> omega)
  have hb1 := hb.pos (by intro i; cases i <;> simp [ramPair] <;> omega)
  refine RamPropOn.split (by intro i; cases i <;> simp [ramPair] <;> omega) (ramPair a b)
    (fun i => ?_) ?_
  · cases i
    · have e : Function.update (ramPair s t) false (ramPair s t false - 1) = ramPair s (t - 1) := by
        funext x; cases x <;> simp [ramPair]
      rw [e]; exact hb
    · have e : Function.update (ramPair s t) true (ramPair s t true - 1) = ramPair (s - 1) t := by
        funext x; cases x <;> simp [ramPair]
      rw [e]; exact ha
  · rw [Fintype.card_fin, Fintype.sum_bool]
    simp only [ramPair, Bool.cond_true, Bool.cond_false]
    omega

/-- For all integers `s, t ≥ 1` there is an `n` such that `K_n` has the property `(s, t)`.

In Lean: the statement holds for all `s` and `t`. -/
@[book "thm:ramsey-finite"]
theorem ramsey_finite (s t : ℕ) : ∃ n, RamProp n (ramPair s t) :=
  ram_exists _

/-! ### Ramsey numbers -/

section Numbers

variable {κ : Type*} [Finite κ]

/-- Let `r ≥ 1` and `k_1, …, k_r ≥ 1`. The Ramsey number `R(k_1, …, k_r)` is the least `n` such
that every coloring of the edges of `K_n` with the colors `1, …, r` has, for some `i`, a
`K_{k_i}` in the color `i`. We write `R_r(3)` for `R(3, …, 3)` with `r` entries.

In Lean: the colors are any finite type `κ`, and `R_r(3)` is `ramseyNum fun _ : Fin r => 3`. -/
@[book "def:ram-multicolor"]
noncomputable def ramseyNum (k : κ → ℕ) : ℕ := by
  classical exact Nat.find (ram_exists k)

theorem ramseyNum_spec (k : κ → ℕ) : RamProp (ramseyNum k) k := by
  classical exact Nat.find_spec (ram_exists k)

theorem ramseyNum_le_iff (k : κ → ℕ) {n : ℕ} : ramseyNum k ≤ n ↔ RamProp n k := by
  classical
  refine ⟨fun h => (ramseyNum_spec k).mono h, fun h => ?_⟩
  unfold ramseyNum
  convert Nat.find_min' (ram_exists k) h

end Numbers

/-- Let `s, t ≥ 1`. The **Ramsey number** `R(s, t)` is the least `n` such that every coloring of
the edges of `K_n` in red and blue has a red `K_s` or a blue `K_t`. -/
@[book "def:ramsey-number"]
noncomputable def ramsey (s t : ℕ) : ℕ :=
  ramseyNum (ramPair s t)

theorem ramProp_swap {n s t : ℕ} (h : RamProp n (ramPair s t)) : RamProp n (ramPair t s) := by
  intro c
  obtain ⟨i, S, hS, hm⟩ := h fun e => !c e
  refine ⟨!i, S, by cases i <;> simpa [ramPair] using hS, fun x hx y hy hxy => ?_⟩
  rw [← hm x hx y hy hxy, Bool.not_not]

/-- Let `s, t ≥ 1`.

1. `R(s, t) = R(t, s)`.
2. `R(1, t) = 1` and `R(2, t) = t`.

In Lean: the symmetry holds for all `s` and `t`. -/
@[book "prop:ram-small"]
theorem ram_small {s t : ℕ} (ht : 1 ≤ t) :
    ramsey s t = ramsey t s ∧ ramsey 1 t = 1 ∧ ramsey 2 t = t := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (ramseyNum_le_iff _).2 (ramProp_swap (ramseyNum_spec _))
  · exact (ramseyNum_le_iff _).2 (ramProp_swap (ramseyNum_spec _))
  · exact (ramseyNum_le_iff _).2 (ramProp_one true rfl)
  · exact (ramseyNum_spec _).pos (by intro i; cases i <;> simp [ramPair]; omega)
  · refine (ramseyNum_le_iff _).2 fun c => ?_
    by_cases h : ∃ x y : Fin t, x ≠ y ∧ c s(x, y) = true
    · obtain ⟨x, y, hxy, hc⟩ := h
      exact ⟨true, {x, y}, card_pair hxy, ramMono_pair hc⟩
    · push Not at h
      exact ⟨false, univ, by rw [card_univ, Fintype.card_fin]; rfl,
        fun x _ y _ hxy => by simpa using h x y hxy⟩
  · by_contra hlt
    push Not at hlt
    have h := (ramseyNum_spec (ramPair 2 t)).mono (show ramsey 2 t ≤ t - 1 by
      unfold ramsey at hlt ⊢; omega)
    obtain ⟨i, S, hS, hm⟩ := h fun _ => false
    cases i
    · have h1 := card_le_univ S
      rw [Fintype.card_fin] at h1
      simp only [ramPair, Bool.cond_false] at hS
      omega
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hS
      have := hm x (mem_insert_self _ _) y (mem_insert_of_mem (mem_singleton_self _)) hxy
      simp at this

/-- The binomial bound in the form used for the induction: `K_m` with `m = C(s + t, s)` has the
property `(s + 1, t + 1)`. -/
theorem ram_choose : ∀ s t : ℕ, RamProp ((s + t).choose s) (ramPair (s + 1) (t + 1))
  | 0, t => by simpa using ramProp_one (k := ramPair 1 (t + 1)) true rfl
  | s + 1, 0 => by simpa using ramProp_one (k := ramPair (s + 1 + 1) 1) false rfl
  | s + 1, t + 1 => by
    have h := ram_split (s := s + 2) (t := t + 2) (by omega) (by omega)
      (a := (s + (t + 1)).choose s) (b := (s + 1 + t).choose (s + 1))
      (ram_choose s (t + 1)) (ram_choose (s + 1) t)
    have e : (s + 1 + (t + 1)).choose (s + 1) =
        (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
      rw [show s + 1 + (t + 1) = s + t + 1 + 1 by omega, Nat.choose_succ_succ,
        show s + (t + 1) = s + t + 1 by omega, show s + 1 + t = s + t + 1 by omega]
    rw [e]
    exact h

/-- Let `s, t ≥ 2`. Then `R(s, t) ≤ R(s - 1, t) + R(s, t - 1)`, and for all `s, t ≥ 1`,
`R(s, t) ≤ C(s + t - 2, s - 1)`. -/
@[book "thm:ramsey-upper-bound"]
theorem ramsey_upper_bound :
    (∀ s t, 2 ≤ s → 2 ≤ t → ramsey s t ≤ ramsey (s - 1) t + ramsey s (t - 1)) ∧
      ∀ s t, 1 ≤ s → 1 ≤ t → ramsey s t ≤ (s + t - 2).choose (s - 1) := by
  refine ⟨fun s t hs ht => ?_, fun s t hs ht => ?_⟩
  · exact (ramseyNum_le_iff _).2 (ram_split hs ht (ramseyNum_spec _) (ramseyNum_spec _))
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + (t + 1) - 2 = s + t by omega, Nat.add_sub_cancel]
    exact (ramseyNum_le_iff _).2 (ram_choose s t)

/-- Each coloring of the edges of `K_6` in red and blue has a monochromatic triangle. -/
@[book "thm:r33"]
theorem ram_r33 : RamProp 6 (ramPair 3 3) :=
  ram_choose 2 2

/-! ### A search for a coloring -/

/-- The coloring `c` of `K_n` has no red `K_s` and no blue `K_t`. -/
def RamGood (n s t : ℕ) (c : Sym2 (Fin n) → Bool) : Prop :=
  (∀ S : Finset (Fin n), #S = s → ¬RamMono c S true) ∧
    ∀ S : Finset (Fin n), #S = t → ¬RamMono c S false

instance (n s t : ℕ) (c : Sym2 (Fin n) → Bool) : Decidable (RamGood n s t c) := by
  unfold RamGood; infer_instance

/-- A partial coloring, where `none` marks an edge with no color yet, already has a red `K_s` or
a blue `K_t` among its colored edges. -/
def ramPartialBad (n s t : ℕ) (p : Sym2 (Fin n) → Option Bool) : Bool :=
  decide (∃ S : Finset (Fin n),
    (#S = s ∧ RamMono p S (some true)) ∨ (#S = t ∧ RamMono p S (some false)))

/-- The edges `{i, j}` with `i < j` of `K_n`, in the order of `j`, and for equal `j` in the
order of `i`. -/
def ramEdges (n : ℕ) : List (Sym2 (Fin n)) :=
  (List.finRange n).flatMap fun j =>
    ((List.finRange n).filter fun i => i < j).map fun i => s(i, j)

/-- The backtracking step: color the edges of the list `es` in turn, red first, and go back when
both colors fail. -/
def ramSearchAux (n s t : ℕ) :
    List (Sym2 (Fin n)) → (Sym2 (Fin n) → Option Bool) → Option (Sym2 (Fin n) → Bool)
  | [], p => if RamGood n s t (fun e => (p e).getD false) then some (fun e => (p e).getD false)
      else none
  | e :: es, p =>
    match (if ramPartialBad n s t (Function.update p e (some true)) then none
        else ramSearchAux n s t es (Function.update p e (some true))) with
    | some c => some c
    | none =>
      if ramPartialBad n s t (Function.update p e (some false)) then none
      else ramSearchAux n s t es (Function.update p e (some false))

/-- Input: integers `n`, `s` and `t`. Output: a coloring of the edges of `K_n` with no red `K_s`
and no blue `K_t`, or the answer that there is none.

1. List the edges `{i, j}` with `i < j` in the order of `j`, and for equal `j` in the order of
   `i`.
2. Go through the list. Give the current edge the color red, and check the vertex sets that
   contain this edge and only edges already colored. If one of them is a red `K_s`, change the
   color to blue and check for a blue `K_t`.
3. If both colors fail, go back to the previous edge. If it is red, change it to blue and check
   again. If it is blue, go back one more edge. If you go back past the first edge, report that
   there is no coloring.
4. If all edges are colored, report the coloring.

In Lean: the search returns `some c` for a coloring `c` or `none`. The check in step 2 looks at
all the vertex sets of the colored edges, and step 4 checks the full coloring once more.
`ramseySearch_sound` proves that a reported coloring is correct, so that `K_n` does not have the
property `(s, t)`. -/
@[book "alg:ramsey-search"]
def ramseySearch (n s t : ℕ) : Option (Sym2 (Fin n) → Bool) :=
  ramSearchAux n s t (ramEdges n) fun _ => none

theorem ramSearchAux_sound {n s t : ℕ} (es : List (Sym2 (Fin n))) :
    ∀ (p : Sym2 (Fin n) → Option Bool) (c : Sym2 (Fin n) → Bool),
      ramSearchAux n s t es p = some c → RamGood n s t c := by
  induction es with
  | nil =>
    intro p c h
    rw [ramSearchAux] at h
    split_ifs at h with hg
    cases h
    exact hg
  | cons e es ih =>
    intro p c h
    rw [ramSearchAux] at h
    split at h
    · rename_i c' hc'
      cases h
      split_ifs at hc'
      exact ih _ _ hc'
    · split_ifs at h
      exact ih _ _ h

/-- A coloring reported by the search has no red `K_s` and no blue `K_t`, so `K_n` does not
have the property `(s, t)`. -/
@[book "alg:ramsey-search"]
theorem ramseySearch_sound {n s t : ℕ} {c : Sym2 (Fin n) → Bool}
    (h : ramseySearch n s t = some c) : RamGood n s t c ∧ ¬RamProp n (ramPair s t) := by
  have hg := ramSearchAux_sound _ _ _ h
  refine ⟨hg, fun hR => ?_⟩
  obtain ⟨i, S, hS, hm⟩ := hR c
  cases i
  · exact hg.2 S hS hm
  · exact hg.1 S hS hm

/-! ### More colors -/

/-- Merge the last two colors: if `K_n` has the property `k` with one more color that asks for
`m` vertices, and `K_m` has the property `(s, t)`, then `K_n` has the property `k` with two more
colors that ask for `s` and `t` vertices. -/
theorem ramProp_merge {κ : Type*} {n m s t : ℕ} {k : κ → ℕ}
    (hn : RamProp n (Sum.elim k fun _ : Unit => m)) (hm : RamProp m (ramPair s t)) :
    RamProp n (Sum.elim k (ramPair s t)) := by
  intro c
  obtain ⟨i, S, hS, hmono⟩ := hn (Sum.map id (fun _ => ()) ∘ c)
  rcases i with j | u
  · refine ⟨Sum.inl j, S, hS, fun x hx y hy hxy => ?_⟩
    have := hmono x hx y hy hxy
    rcases h : c s(x, y) with j' | b
    · simp_all
    · simp_all
  · have hS' : RamPropOn S (ramPair s t) :=
      RamPropOn.of_card hm (by rw [Fintype.card_coe]; exact hS.ge)
    obtain ⟨b, T, hT, hTm⟩ := hS' fun e => (c (Sym2.map Subtype.val e)).elim (fun _ => true) id
    refine ⟨Sum.inr b, T.map (Function.Embedding.subtype _), by rw [card_map]; exact hT, ?_⟩
    apply RamMono.map
    intro x hx y hy hxy
    have h1 := hTm x hx y hy hxy
    have h2 := hmono x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))
    simp only [Function.comp_apply, Sym2.map_mk] at h1 h2 ⊢
    rcases h : c s(↑x, ↑y) with j' | b'
    · simp [h] at h2
    · simp only [h, Sum.elim_inr, id] at h1
      exact h.trans (congrArg Sum.inr h1)

/-- For all `r ≥ 1` and `k_1, …, k_r ≥ 1`, the number `R(k_1, …, k_r)` exists. For `r ≥ 3`,
`R(k_1, …, k_r) ≤ R(k_1, …, k_{r-2}, R(k_{r-1}, k_r))`.

In Lean: the colors are any finite type `κ`. For the bound, the first `r - 2` colors are `κ`,
the last two colors are `Bool` with the sizes `s` and `t`, and the merged color is `Unit`. -/
@[book "thm:ram-multicolor"]
theorem ram_multicolor {κ : Type*} [Finite κ] (k : κ → ℕ) (s t : ℕ) :
    (∃ n, RamProp n k) ∧
      ramseyNum (Sum.elim k (ramPair s t)) ≤
        ramseyNum (Sum.elim k fun _ : Unit => ramsey s t) :=
  ⟨ram_exists k, (ramseyNum_le_iff _).2 (ramProp_merge (ramseyNum_spec _) (ramseyNum_spec _))⟩

theorem ram_r333_aux (i : Fin 3) : RamProp 6 (Function.update (fun _ : Fin 3 => 3) i 2) := by
  intro c
  have hall : ∀ x : Fin 3, x = i ∨ x = i + 1 ∨ x = i + 2 := by
    revert i; decide
  have h1 : i + 1 ≠ i := by revert i; decide
  have h2 : i + 2 ≠ i := by revert i; decide
  have h12 : i + 2 ≠ i + 1 := by revert i; decide
  by_cases h : ∃ x y : Fin 6, x ≠ y ∧ c s(x, y) = i
  · obtain ⟨x, y, hxy, hc⟩ := h
    exact ⟨i, {x, y}, by rw [card_pair hxy, Function.update_self], ramMono_pair hc⟩
  push Not at h
  obtain ⟨b, S, hS, hm⟩ := ram_r33 fun e => decide (c e = i + 1)
  cases b
  · refine ⟨i + 2, S, by rw [Function.update_of_ne h2]; exact hS, fun x hx y hy hxy => ?_⟩
    have hx := hm x hx y hy hxy
    simp only [decide_eq_false_iff_not] at hx
    rcases hall (c s(x, y)) with h' | h' | h'
    · exact absurd h' (h x y hxy)
    · exact absurd h' hx
    · exact h'
  · refine ⟨i + 1, S, by rw [Function.update_of_ne h1]; exact hS, fun x hx y hy hxy => ?_⟩
    simpa using hm x hx y hy hxy

/-- `R(3, 3, 3) ≤ 17`. -/
@[book "prop:ram-r333"]
theorem ram_r333 : ramseyNum (fun _ : Fin 3 => 3) ≤ 17 := by
  rw [ramseyNum_le_iff]
  exact RamPropOn.split (fun _ => by norm_num) (fun _ => 6) (fun i => ram_r333_aux i) (by simp)

/-! ### The lower bound of Erdős -/

/-- For each `k ≥ 3`, `R(k, k) > 2^(k/2)`.

In Lean: the proof takes the graph of `dp_random_graph` from Chapter 15, with no clique and no
independent set of size `k`, and colors its edges red and the other pairs blue. -/
@[book "thm:erdos-lower-bound"]
theorem erdos_lower_bound {k : ℕ} (hk : 3 ≤ k) : (2 : ℝ) ^ ((k : ℝ) / 2) < ramsey k k := by
  classical
  by_contra h
  push Not at h
  obtain ⟨G, h1, h2⟩ := dp_random_graph hk h
  have hR : RamProp (ramsey k k) (ramPair k k) := ramseyNum_spec _
  obtain ⟨i, S, hS, hm⟩ := hR fun e => decide (e ∈ G.edgeSet)
  cases i
  · refine h2 S ⟨fun x hx y hy hxy => ?_, hS⟩
    have := hm x hx y hy hxy
    simpa [SimpleGraph.compl_adj, SimpleGraph.mem_edgeSet, hxy] using this
  · refine h1 S ⟨fun x hx y hy hxy => ?_, hS⟩
    simpa [SimpleGraph.mem_edgeSet] using hm x hx y hy hxy

/-! ### Schur's theorem -/

/-- A set `A` of positive integers is **sum-free** if there are no `x, y ∈ A` with `x + y ∈ A`.
Here `x = y` is allowed: a sum-free set never contains both `x` and `2x`. -/
@[book "def:sum-free"]
def SumFree (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

theorem exists_three_lt {m : ℕ} {S : Finset (Fin m)} (hS : #S = 3) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, (a : ℕ) < b ∧ (b : ℕ) < d := by
  refine ⟨S.orderEmbOfFin hS 0, S.orderEmbOfFin_mem hS 0, S.orderEmbOfFin hS 1,
    S.orderEmbOfFin_mem hS 1, S.orderEmbOfFin hS 2, S.orderEmbOfFin_mem hS 2, ?_, ?_⟩
  · exact (S.orderEmbOfFin hS).strictMono (by decide : (0 : Fin 3) < 1)
  · exact (S.orderEmbOfFin hS).strictMono (by decide : (1 : Fin 3) < 2)

/-- Let `r ≥ 1` and `N = R_r(3) - 1`. Then for each coloring of `{1, …, N}` with `r` colors,
there are `x, y ∈ {1, …, N}` such that `x`, `y` and `x + y` have the same color.

In Lean: the coloring is a function `col : ℕ → Fin r`, and `x + y ≤ N`. -/
@[book "thm:schur"]
theorem schur (r : ℕ) (col : ℕ → Fin r) :
    ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ ramseyNum (fun _ : Fin r => 3) - 1 ∧
      col x = col y ∧ col (x + y) = col x := by
  set N := ramseyNum fun _ : Fin r => 3
  let c : Sym2 (Fin N) → Fin r := Sym2.lift
    ⟨fun a b => col (max (a : ℕ) b - min (a : ℕ) b),
      fun a b => by dsimp only; rw [max_comm, min_comm]⟩
  obtain ⟨i, S, hS, hm⟩ := ramseyNum_spec (fun _ : Fin r => 3) c
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd⟩ := exists_three_lt hS
  have hc : ∀ x ∈ S, ∀ y ∈ S, (x : ℕ) < y → col (y - x) = i := by
    intro x hx y hy hxy
    have := hm x hx y hy (fun h => by rw [h] at hxy; exact lt_irrefl _ hxy)
    simp only [c, Sym2.lift_mk] at this
    rwa [show max (x : ℕ) y - min (x : ℕ) y = y - x by omega] at this
  have hdN := d.isLt
  refine ⟨b - a, d - b, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hc a ha b hb hab, hc b hb d hd hbd]
  · rw [show b - a + (d - b) = (d : ℕ) - a by omega, hc a ha d hd (hab.trans hbd),
      hc a ha b hb hab]

/-! ### The infinite Ramsey theorem and van der Waerden's theorem -/

theorem ram_inf_step (c : Sym2 ℕ → Bool) (A : Set ℕ) (hA : A.Infinite) (a : ℕ) :
    ∃ b, {y | y ∈ A ∧ a < y ∧ c s(a, y) = b}.Infinite := by
  have h1 : {y | y ∈ A ∧ a < y}.Infinite := by
    have : {y | y ∈ A ∧ a < y} = A \ Set.Iic a := by
      ext y; simp [not_le]
    rw [this]
    exact hA.sdiff (Set.finite_Iic a)
  by_cases ht : {y | y ∈ A ∧ a < y ∧ c s(a, y) = true}.Infinite
  · exact ⟨true, ht⟩
  by_cases hf : {y | y ∈ A ∧ a < y ∧ c s(a, y) = false}.Infinite
  · exact ⟨false, hf⟩
  refine absurd (((Set.not_infinite.1 ht).union (Set.not_infinite.1 hf)).subset ?_) h1
  intro y hy
  cases h : c s(a, y)
  · exact Set.mem_union_right _ ⟨hy.1, hy.2, h⟩
  · exact Set.mem_union_left _ ⟨hy.1, hy.2, h⟩

/-- For each coloring of the edges of `K_ℕ` with two colors, there is an infinite set
`H ⊆ ℕ` such that all edges between elements of `H` have the same color. -/
@[book "prop:ramsey-infinite-pairs"]
theorem ramsey_infinite_pairs (c : Sym2 ℕ → Bool) :
    ∃ H : Set ℕ, H.Infinite ∧ ∃ b, ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = b := by
  have step : ∀ A : {A : Set ℕ // A.Infinite}, ∃ a : ℕ, ∃ b : Bool,
      ∃ A' : {A : Set ℕ // A.Infinite},
        a ∈ A.1 ∧ A'.1 ⊆ A.1 ∧ ∀ y ∈ A'.1, a < y ∧ c s(a, y) = b := by
    rintro ⟨A, hA⟩
    obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨b, hb⟩ := ram_inf_step c A hA a
    exact ⟨a, b, ⟨_, hb⟩, ha, fun y hy => hy.1, fun y hy => hy.2⟩
  choose f g A' hP using step
  obtain ⟨seq, hseq⟩ : ∃ seq : ℕ → {A : Set ℕ // A.Infinite}, ∀ n, seq (n + 1) = A' (seq n) :=
    ⟨fun n => Nat.rec (motive := fun _ => {A : Set ℕ // A.Infinite})
      ⟨Set.univ, Set.infinite_univ⟩ (fun _ A => A' A) n, fun _ => rfl⟩
  have hanti : ∀ n k, (seq (n + k)).1 ⊆ (seq n).1 := by
    intro n k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [← add_assoc, hseq]; exact (hP _).2.1.trans ih
  have key : ∀ n m, n < m → f (seq n) < f (seq m) ∧ c s(f (seq n), f (seq m)) = g (seq n) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h1 : f (seq (n + k + 1)) ∈ (seq (n + 1)).1 := by
      have := hanti (n + 1) k
      rw [show n + 1 + k = n + k + 1 by omega] at this
      exact this (hP _).1
    rw [hseq] at h1
    exact (hP _).2.2 _ h1
  have hmono : StrictMono fun n => f (seq n) := fun n m h => (key n m h).1
  have hcol : ∃ b, {n | g (seq n) = b}.Infinite := by
    by_cases ht : {n | g (seq n) = true}.Infinite
    · exact ⟨true, ht⟩
    by_cases hf : {n | g (seq n) = false}.Infinite
    · exact ⟨false, hf⟩
    refine absurd (((Set.not_infinite.1 ht).union (Set.not_infinite.1 hf)).subset ?_)
      Set.infinite_univ
    intro n _
    cases h : g (seq n)
    · exact Set.mem_union_right _ h
    · exact Set.mem_union_left _ h
  obtain ⟨b, hb⟩ := hcol
  refine ⟨(fun n => f (seq n)) '' {n | g (seq n) = b},
    (Set.infinite_image_iff hmono.injective.injOn).2 hb, b, ?_⟩
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ hne
  have hn' : g (seq n) = b := hn
  have hm' : g (seq m) = b := hm
  rcases lt_trichotomy n m with h | rfl | h
  · rw [← hn']; exact (key n m h).2
  · exact absurd rfl hne
  · rw [Sym2.eq_swap, ← hm']; exact (key m n h).2

/-- For each `r ≥ 1` and `k ≥ 1` there is a number `W(r, k)` such that each coloring of
`{1, …, W(r, k)}` with `r` colors has a monochromatic `k`-term arithmetic progression.

In Lean: the coloring is a function `col : ℕ → Fin r`, and the progression is
`a, a + d, …, a + (k - 1) d` with `d > 0`, `a ≥ 1` and `a + (k - 1) d ≤ W`. The proof maps the
combinatorial lines of the theorem of Hales and Jewett in Mathlib to progressions by the sum of
the coordinates. -/
@[book "thm:van-der-waerden"]
theorem van_der_waerden (r k : ℕ) :
    ∃ W, ∀ col : ℕ → Fin r, ∃ a d, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ W ∧
      ∀ j < k, col (a + j * d) = col a := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun _ => ⟨1, 1, one_pos, le_rfl, by simp, fun j hj => absurd hj (by omega)⟩⟩
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  refine ⟨1 + Fintype.card ι * k, fun col => ?_⟩
  obtain ⟨l, i, hl⟩ := hι fun v => col (1 + ∑ x, (v x : ℕ))
  set s : Finset ι := univ.filter fun x => l.idxFun x = none with hs
  set rest := ∑ x ∈ sᶜ, ((l.idxFun x).map fun m : Fin k => (m : ℕ)).getD 0 with hrest
  have hval : ∀ m : Fin k, ∑ x, (l m x : ℕ) = (m : ℕ) * #s + rest := by
    intro m
    rw [← sum_add_sum_compl s]
    congr 1
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro x hx
      rw [hs, mem_filter] at hx
      rw [l.apply_none _ _ hx.2]
    · apply sum_congr rfl
      intro x hx
      rw [hs, mem_compl, mem_filter] at hx
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp fun h => hx ⟨mem_univ _, h⟩
      simp [← hy]
  have hbound : ∀ m : Fin k, ∑ x, (l m x : ℕ) ≤ Fintype.card ι * k := by
    intro m
    calc ∑ x, (l m x : ℕ) ≤ ∑ _x : ι, k := sum_le_sum fun x _ => (l m x).isLt.le
      _ = Fintype.card ι * k := by rw [sum_const, card_univ, smul_eq_mul]
  have hcol : ∀ m : Fin k, col (1 + rest + m * #s) = i := by
    intro m
    have := hl m
    simp only at this
    rwa [hval m, show 1 + ((m : ℕ) * #s + rest) = 1 + rest + m * #s by ring] at this
  have hs0 : 0 < #s :=
    card_pos.2 ⟨l.proper.choose, mem_filter.2 ⟨mem_univ _, l.proper.choose_spec⟩⟩
  have h0 : col (1 + rest) = i := by simpa using hcol ⟨0, hk⟩
  refine ⟨1 + rest, #s, hs0, by omega, ?_, fun j hj => (hcol ⟨j, hj⟩).trans h0.symm⟩
  have h1 := hval ⟨k - 1, by omega⟩
  have h2 := hbound ⟨k - 1, by omega⟩
  simp only at h1
  omega

end Math3.D1
