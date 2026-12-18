/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Chain
import Math3.Core

/-!
# D11 Chapter 9: olympiad graphs

This module states and proves the results of Chapter 9 of the volume D11.

* Two cities with many flights are joined by a route with at most one change.
* Rédei's theorem: every tournament has a ranking, a path through all of its players.
* Landau's theorem: a player with the largest score is a king.
* Mantel's theorem: a graph with no triangle has at most `n ^ 2 / 4` edges, from Mathlib.

A tournament is given by a relation `beats` on the players, with `beats u v` or `beats v u` for
any two different players `u` and `v`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### Models -/

/-- **Proposition (One change of planes).** A country has `n ≥ 2` cities. Each city has direct
flights, in both directions, to at least `(n - 1) / 2` other cities. Then any two cities are
joined by a direct flight or by a route with exactly one change.

In Lean: the cities are the vertices of a finite simple graph `G`, and each degree `d` has
`n - 1 ≤ 2 d`. -/
@[book "prop:ogr-close"]
theorem ogr_close {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v, Fintype.card V - 1 ≤ 2 * G.degree v) (u v : V)
    (huv : u ≠ v) : G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  classical
  by_cases hadj : G.Adj u v
  · exact Or.inl hadj
  right
  set s := (univ.erase u).erase v
  have hs : #s = Fintype.card V - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, mem_univ v⟩), card_erase_of_mem (mem_univ u),
      card_univ]
    omega
  have hsub : ∀ x, ¬ G.Adj x u → ¬ G.Adj x v → G.neighborFinset x ⊆ s := by
    intro x hxu hxv w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine mem_erase.2 ⟨fun h => hxv (h ▸ hw), mem_erase.2 ⟨fun h => hxu (h ▸ hw), mem_univ w⟩⟩
  have hu := hsub u (G.loopless.irrefl u) hadj
  have hv := hsub v (fun h => hadj h.symm) (G.loopless.irrefl v)
  have hcard : #s < #(G.neighborFinset u) + #(G.neighborFinset v) := by
    rw [hs, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hd u
    have h2 := hd v
    have h3 : 2 ≤ Fintype.card V := by
      rw [← card_univ]
      exact one_lt_card.2 ⟨u, mem_univ u, v, mem_univ v, huv⟩
    omega
  obtain ⟨w, hw⟩ := inter_nonempty_of_card_lt_card_add_card hu hv hcard
  rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, hw.1, hw.2.symm⟩

/-! ### Tournaments -/

section Tournament

variable {V : Type*} (beats : V → V → Prop)

/-- Insertion behind a player `a` that beats `v`: the path `a :: t` becomes `a :: t'`, where
`t'` is `t` with `v` put in. -/
lemma ogr_insert_after (v : V) (htot : ∀ x y, x ≠ y → beats x y ∨ beats y x) :
    ∀ (t : List V) (a : V), v ∉ t → beats a v → (a :: t).IsChain beats →
      ∃ t' : List V, (a :: t').IsChain beats ∧ t'.Perm (v :: t) := by
  intro t
  induction t with
  | nil =>
    intro a _ hav _
    exact ⟨[v], List.isChain_pair.2 hav, List.Perm.refl _⟩
  | cons b t ih =>
    intro a hv hav hc
    rw [List.isChain_cons_cons] at hc
    have hvb : v ≠ b := fun h => hv (h ▸ List.mem_cons_self)
    by_cases hb : beats v b
    · exact ⟨v :: b :: t, List.isChain_cons_cons.2 ⟨hav, List.isChain_cons_cons.2 ⟨hb, hc.2⟩⟩,
        List.Perm.refl _⟩
    · have hbv : beats b v := (htot v b hvb).resolve_left hb
      obtain ⟨t', ht', hperm⟩ := ih b (fun h => hv (List.mem_cons_of_mem b h)) hbv hc.2
      exact ⟨b :: t', List.isChain_cons_cons.2 ⟨hc.1, ht'⟩,
        (hperm.cons b).trans (List.Perm.swap v b t)⟩

/-- Insertion of a new player `v` into a path `l`. -/
lemma ogr_insert (v : V) (htot : ∀ x y, x ≠ y → beats x y ∨ beats y x) (l : List V)
    (hv : v ∉ l) (hl : l.IsChain beats) :
    ∃ l' : List V, l'.IsChain beats ∧ l'.Perm (v :: l) := by
  cases l with
  | nil => exact ⟨[v], List.isChain_singleton v, List.Perm.refl _⟩
  | cons a t =>
    have hva : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
    by_cases ha : beats v a
    · exact ⟨v :: a :: t, List.isChain_cons_cons.2 ⟨ha, hl⟩, List.Perm.refl _⟩
    · have hav : beats a v := (htot v a hva).resolve_left ha
      obtain ⟨t', ht', hperm⟩ :=
        ogr_insert_after beats v htot t a (fun h => hv (List.mem_cons_of_mem a h)) hav hl
      exact ⟨a :: t', ht', (hperm.cons a).trans (List.Perm.swap v a t)⟩

/-- **Theorem (Rédei).** Every tournament has a path through all of its players.

In Lean: the players are a finite type `V`, and the path is a list `l` with no repeated player
that holds every player, with `beats x y` for any two neighbours `x, y` of `l`. -/
@[book "thm:ogr-redei"]
theorem ogr_redei [Finite V] (htot : ∀ x y, x ≠ y → beats x y ∨ beats y x) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧ l.IsChain beats := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ s : Finset V, ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ s) ∧ l.IsChain beats := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], List.nodup_nil, by simp, List.isChain_nil⟩
    | insert v s hvs ih =>
      obtain ⟨l, hnd, hmem, hc⟩ := ih
      have hvl : v ∉ l := fun h => hvs ((hmem v).1 h)
      obtain ⟨l', hc', hperm⟩ := ogr_insert beats v htot l hvl hc
      refine ⟨l', hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hvl, hnd⟩), fun x => ?_, hc'⟩
      rw [hperm.mem_iff, List.mem_cons, hmem, mem_insert]
  obtain ⟨l, hnd, hmem, hc⟩ := key univ
  exact ⟨l, hnd, fun v => (hmem v).2 (mem_univ v), hc⟩

/-- **Proposition (Landau).** In every tournament, a player with the largest score is a king.

In Lean: the score of `v` is the number of players that `v` beats, and `v` is a king when it
beats each other player `w` directly or through a helper `u` with `beats v u` and `beats u w`. -/
@[book "prop:ogr-king"]
theorem ogr_king [Fintype V] [DecidableRel beats] (hirr : ∀ v, ¬ beats v v)
    (htot : ∀ x y, x ≠ y → beats x y ∨ beats y x) (v : V)
    (hmax : ∀ w, #{u | beats w u} ≤ #{u | beats v u}) :
    ∀ w, w ≠ v → beats v w ∨ ∃ u, beats v u ∧ beats u w := by
  classical
  intro w hwv
  by_contra hcon
  push Not at hcon
  obtain ⟨hvw, hnot⟩ := hcon
  have hwv' : beats w v := (htot w v hwv).resolve_right hvw
  have hsub : insert v ({u | beats v u} : Finset V) ⊆ ({u | beats w u} : Finset V) := by
    intro u hu
    rw [mem_insert, mem_filter] at hu
    rw [mem_filter]
    refine ⟨mem_univ u, ?_⟩
    rcases hu with rfl | ⟨_, hu⟩
    · exact hwv'
    · have huw : u ≠ w := by
        rintro rfl
        exact hvw hu
      exact (htot w u huw.symm).resolve_right (hnot u hu)
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hirr])] at h1
  have h2 := hmax w
  omega

end Tournament

/-! ### Many edges -/

/-- **Proposition (Mantel).** A graph on `n` vertices with no triangle has at most `n ^ 2 / 4`
edges.

In Lean: the bound is `n ^ 2 / 4` with division of natural numbers, which rounds down. The
statement is the case `r = 2` of `SimpleGraph.CliqueFree.card_edgeFinset_le` of Mathlib. -/
@[book "prop:ogr-triangle"]
theorem ogr_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.CliqueFree 3) : #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  classical
  simpa [SimpleGraph.turanNumber_two] using h.card_edgeFinset_le (r := 2)

end Math3.D11
