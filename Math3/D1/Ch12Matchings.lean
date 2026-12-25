/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Math3.D1.Ch11Trees

/-!
# D1 Chapter 12: Matchings

This module states and proves the results of Chapter 12 of the volume D1.

* Matchings, perfect matchings and vertex covers, and their link to Mathlib's
  `SimpleGraph.Subgraph.IsMatching` and `SimpleGraph.IsVertexCover`. Weak duality: a matching
  is never larger than a vertex cover.
* Hall's theorem, and the perfect matching of a regular bipartite graph.
* Kőnig's theorem: in a bipartite graph the largest matching and the smallest vertex cover have
  the same size.
* Augmenting paths, the switch along an augmenting path, and the direction of Berge's theorem
  that says that a maximum matching has no augmenting path.
* The bipartite matching algorithm as a program that runs, with the proof that it returns a
  matching.
* Stable matchings, and the algorithm of Gale and Shapley as a program that runs, with the proof
  that it returns a matching.
* Tutte's theorem, from Mathlib's `SimpleGraph.tutte`.

Not stated here: the correctness of the bipartite matching algorithm, the vertex cover and the
Hall set from its last search, the theorem of Gale and Shapley, and Petersen's theorem.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset SimpleGraph Function

variable {V : Type*}

/-! ### Matchings and covers -/

/-- A vertex `v` is covered by a set `M` of edges when it is an end of an edge of `M`, and free
otherwise. -/
@[book "def:matching"]
def MatchCovers (M : Set (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- A matching in a graph `G` is a set `M` of edges of `G` such that no two edges of `M` have a
common end.

In Lean: two edges of `M` with a common end are equal. -/
@[book "def:matching"]
def MatchIsMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- The subgraph of `G` with the edges of `M` and the vertices that `M` covers. -/
def matchSubgraph (G : SimpleGraph V) (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) : G.Subgraph where
  verts := {v | MatchCovers M v}
  Adj a b := s(a, b) ∈ M
  adj_sub h := hM h
  edge_vert h := ⟨_, h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun a b h => by rwa [Sym2.eq_swap]⟩

theorem matchSubgraph_edgeSet (G : SimpleGraph V) (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) :
    (matchSubgraph G M hM).edgeSet = M := by
  ext e
  refine Sym2.ind (fun a b => ?_) e
  exact Iff.rfl

/-- A matching is the edge set of a subgraph that is a matching in the sense of Mathlib. -/
theorem matchIsMatching_iff (G : SimpleGraph V) (M : Set (Sym2 V)) :
    MatchIsMatching G M ↔ ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet = M := by
  constructor
  · rintro ⟨hsub, hM⟩
    refine ⟨matchSubgraph G M hsub, fun v hv => ?_, matchSubgraph_edgeSet G M hsub⟩
    obtain ⟨e, he, hve⟩ := hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, he, fun w' hw' => ?_⟩
    have := hM _ hw' _ he v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.mp this
  · rintro ⟨M', hM', rfl⟩
    refine ⟨M'.edgeSet_subset, fun e he f hf v hve hvf => ?_⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    rw [Subgraph.mem_edgeSet] at he hf
    rw [hM'.eq_of_adj_left he hf]

/-- A matching `M` in a graph `G` is a perfect matching when it covers every vertex of `G`. -/
@[book "def:perfect-matching"]
def MatchIsPerfectMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  MatchIsMatching G M ∧ ∀ v, MatchCovers M v

/-- A perfect matching is the edge set of a perfect matching in the sense of Mathlib. -/
theorem matchIsPerfectMatching_iff (G : SimpleGraph V) (M : Set (Sym2 V)) :
    MatchIsPerfectMatching G M ↔ ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ M'.edgeSet = M := by
  constructor
  · rintro ⟨hm, hcov⟩
    obtain ⟨M', hM', rfl⟩ := (matchIsMatching_iff G M).mp hm
    refine ⟨M', ⟨hM', fun v => ?_⟩, rfl⟩
    obtain ⟨e, he, hv⟩ := hcov v
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact M'.edge_vert he
  · rintro ⟨M', ⟨hM', hsp⟩, rfl⟩
    refine ⟨(matchIsMatching_iff G _).mpr ⟨M', hM', rfl⟩, fun v => ?_⟩
    obtain ⟨w, hw, -⟩ := hM' (hsp v)
    exact ⟨s(v, w), hw, Sym2.mem_mk_left _ _⟩

/-- A vertex cover of a graph `G` is a set `C` of vertices of `G` such that each edge of `G` has
at least one end in `C`. -/
@[book "def:vertex-cover"]
def MatchIsVertexCover (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

theorem matchIsVertexCover_iff (G : SimpleGraph V) (C : Set V) :
    MatchIsVertexCover G C ↔ G.IsVertexCover C :=
  Iff.rfl

/-- Let `M` be a matching and `C` a vertex cover of a graph `G`. Then `|M| ≤ |C|`. So
`ν(G) ≤ β(G)`.

In Lean: the inequality for each matching and each cover, which gives `ν(G) ≤ β(G)`. -/
@[book "prop:match-weak-duality"]
theorem match_weak_duality [Finite V] {G : SimpleGraph V} {M : Set (Sym2 V)} {C : Set V}
    (hM : MatchIsMatching G M) (hC : MatchIsVertexCover G C) : M.ncard ≤ C.ncard := by
  classical
  have hs : ∀ e ∈ M, ∃ v ∈ C, v ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases hC a b (hM.1 he) with h | h
      · exact ⟨a, h, Sym2.mem_mk_left _ _⟩
      · exact ⟨b, h, Sym2.mem_mk_right _ _⟩
  let f : Sym2 V → V := fun e => if h : ∃ v ∈ C, v ∈ e then h.choose else (Quot.out e).1
  have hf : ∀ e ∈ M, f e ∈ C ∧ f e ∈ e := by
    intro e he
    have h := hs e he
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  refine Set.ncard_le_ncard_of_injOn f (fun e he => (hf e he).1)
    (fun e he e' he' hee => ?_) (Set.toFinite C)
  exact hM.2 e he e' he' _ (hf e he).2 (hee ▸ (hf e' he').2)

/-! ### Hall's theorem -/

/-- A bipartite graph with the sides `X` and `Y` has a matching that covers `X` if and only if
`|N(S)| ≥ |S|` for every `S ⊆ X`.

In Lean: the graph is given by the map `t` that sends each `x ∈ X` to its set of neighbours in
`Y`, and a matching that covers `X` is an injective map `f` with `f x ∈ t x`. The side `X` need
not be finite. This is Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`. -/
@[book "thm:hall"]
theorem match_hall {α β : Type*} [DecidableEq β] (t : α → Finset β) :
    (∃ f : α → β, Injective f ∧ ∀ x, f x ∈ t x) ↔ ∀ s : Finset α, #s ≤ #(s.biUnion t) :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective t).symm

/-- Let `k ≥ 1`. Every `k`-regular bipartite graph has a perfect matching.

In Lean: the graph is given as in `match_hall`; each `x ∈ X` has `k` neighbours and each `y ∈ Y`
has `k` neighbours, and a perfect matching is a bijection `f` with `f x ∈ t x`. -/
@[book "cor:match-regular"]
theorem match_regular {α β : Type*} [Fintype α] [Finite β] [DecidableEq β] (t : α → Finset β)
    {k : ℕ} (hk : 1 ≤ k) (hX : ∀ x, #(t x) = k) (hY : ∀ y, #{x | y ∈ t x} = k) :
    ∃ f : α → β, Bijective f ∧ ∀ x, f x ∈ t x := by
  classical
  have := Fintype.ofFinite β
  have hsum : ∀ (s : Finset α) (u : Finset β), (∀ x ∈ s, t x ⊆ u) →
      k * #s = ∑ y ∈ u, #{x ∈ s | y ∈ t x} := by
    intro s u hsu
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := u)
      (r := fun x y => y ∈ t x)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    have h2 : ∀ x ∈ s, #{y ∈ u | y ∈ t x} = k := fun x hx => by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsu x hx), hX]
    rw [← h, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨f, hf, hft⟩ := (match_hall t).mpr fun s => by
    have h3 := hsum s (s.biUnion t) fun x hx => Finset.subset_biUnion_of_mem t hx
    have h4 : ∑ y ∈ s.biUnion t, #{x ∈ s | y ∈ t x} ≤ ∑ _y ∈ s.biUnion t, k :=
      Finset.sum_le_sum fun y _ =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans
          (hY y).le
    rw [Finset.sum_const, smul_eq_mul] at h4
    exact Nat.le_of_mul_le_mul_left ((h3.trans_le h4).trans (mul_comm _ _).le) hk
  have hcard : Fintype.card α = Fintype.card β := by
    have h5 := hsum Finset.univ Finset.univ fun _ _ => Finset.subset_univ _
    rw [Finset.sum_congr rfl fun y _ => hY y, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Finset.card_univ, mul_comm (Fintype.card β)] at h5
    exact Nat.eq_of_mul_eq_mul_left hk h5
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩, hft⟩

/-! ### Tutte's theorem -/

/-- A graph `G` has a perfect matching if and only if `odd(G - S) ≤ |S|` for every set `S` of
vertices of `G`.

In Lean: `odd(G - S)` is the number of odd components of the graph that remains when `S` is
removed. The proof is Mathlib's `SimpleGraph.tutte`. -/
@[book "thm:tutte"]
theorem match_tutte [Finite V] (G : SimpleGraph V) :
    (∃ M, MatchIsPerfectMatching G M) ↔
      ∀ S : Set V, ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard := by
  simp only [matchIsPerfectMatching_iff]
  constructor
  · rintro ⟨M, M', hM', -⟩ S
    exact not_lt.mp (tutte.mp ⟨M', hM'⟩ S)
  · intro h
    obtain ⟨M', hM'⟩ := tutte.mpr fun S hS => (not_lt.mpr (h S)) hS
    exact ⟨_, M', hM', rfl⟩


/-! ### Augmenting paths -/

/-- The list `P` of vertices is a walk of `G` whose edges alternate: the first edge is in `M`
exactly when `b` is `true`, and then the edges are in `M` and outside `M` in turn. -/
def matchAlt (G : SimpleGraph V) (M : Set (Sym2 V)) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | b, x :: y :: rest => G.Adj x y ∧ (s(x, y) ∈ M ↔ b = true) ∧ matchAlt G M (!b) (y :: rest)

/-- The set of the edges of the walk with the list `P` of vertices. -/
def matchPathEdges : List V → Set (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest => insert s(x, y) (matchPathEdges (y :: rest))

/-- Let `M` be a matching in a graph `G`. An augmenting path for `M` is an alternating path with
at least one edge whose two ends are free.

In Lean: the path is the list `P` of its vertices, with no vertex twice. Since the first end is
free, the first edge is outside `M`, so the edges are outside `M` and in `M` in turn. -/
@[book "def:augmenting-path"]
def MatchIsAugmentingPath (G : SimpleGraph V) (M : Set (Sym2 V)) (P : List V) : Prop :=
  P.Nodup ∧ 2 ≤ P.length ∧ matchAlt G M false P ∧ (∀ v ∈ P.head?, ¬MatchCovers M v) ∧
    ∀ v ∈ P.getLast?, ¬MatchCovers M v

theorem matchPathEdges_mem : ∀ (P : List V) {e : Sym2 V}, e ∈ matchPathEdges P → ∀ v ∈ e, v ∈ P
  | [], e, h => by simp [matchPathEdges] at h
  | [_], e, h => by simp [matchPathEdges] at h
  | x :: y :: rest, e, h => by
    intro v hv
    rcases Set.mem_insert_iff.mp h with rfl | h
    · rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (matchPathEdges_mem (y :: rest) h v hv)

theorem matchAlt_congr (G : SimpleGraph V) {M M' : Set (Sym2 V)} :
    ∀ (b : Bool) (L : List V), (∀ x ∈ L, ∀ y ∈ L, (s(x, y) ∈ M ↔ s(x, y) ∈ M')) →
      matchAlt G M b L → matchAlt G M' b L
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | b, x :: y :: rest, hL, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, (hL x (by simp) y (by simp)).symm.trans h2, matchAlt_congr G (!b) (y :: rest)
      (fun u hu v hv => hL u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) h3⟩

theorem match_insert {G : SimpleGraph V} {N : Set (Sym2 V)} {a b : V} (hN : MatchIsMatching G N)
    (hab : G.Adj a b) (ha : ¬MatchCovers N a) (hb : ¬MatchCovers N b) :
    MatchIsMatching G (insert s(a, b) N) := by
  refine ⟨Set.insert_subset_iff.mpr ⟨hab, hN.1⟩, fun e he f hf v hve hvf => ?_⟩
  have key : ∀ g ∈ N, v ∈ s(a, b) → v ∈ g → False := fun g hg hv hvg => by
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ha ⟨g, hg, hvg⟩
    · exact hb ⟨g, hg, hvg⟩
  rcases Set.mem_insert_iff.mp he with rfl | he <;> rcases Set.mem_insert_iff.mp hf with rfl | hf
  · rfl
  · exact (key f hf hve hvf).elim
  · exact (key e he hvf hve).elim
  · exact hN.2 e he f hf v hve hvf

theorem match_switch_aux [Finite V] (G : SimpleGraph V) : ∀ (P : List V) (M : Set (Sym2 V)),
    MatchIsMatching G M → MatchIsAugmentingPath G M P →
      MatchIsMatching G (symmDiff M (matchPathEdges P)) ∧
        (symmDiff M (matchPathEdges P)).ncard = M.ncard + 1
  | [], _, _, hP => absurd hP.2.1 (by simp)
  | [_], _, _, hP => absurd hP.2.1 (by simp)
  | [a, b], M, hM, hP => by
    obtain ⟨-, -, halt, ha, hb⟩ := hP
    obtain ⟨hadj, hnot, -⟩ := halt
    have hnot' : s(a, b) ∉ M := fun h => Bool.false_ne_true (hnot.mp h)
    have heq : symmDiff M (matchPathEdges [a, b]) = insert s(a, b) M := by
      ext e
      simp only [matchPathEdges, Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_empty_iff_false,
        or_false]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, hnot'⟩
        · exact Or.inl ⟨h, fun he => hnot' (he ▸ h)⟩
    rw [heq]
    exact ⟨match_insert hM hadj (ha a rfl) (hb b rfl), Set.ncard_insert_of_notMem hnot'⟩
  | a :: b :: c :: rest, M, hM, hP => by
    obtain ⟨hnd, -, halt, ha, hlast⟩ := hP
    obtain ⟨hab, hab', hbc, hbc', halt⟩ := halt
    have hnab : s(a, b) ∉ M := fun h => Bool.false_ne_true (hab'.mp h)
    have hbcM : s(b, c) ∈ M := hbc'.mpr rfl
    rw [List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨ha_notin, hb_notin, hnd'⟩ := hnd
    have hcov : ∀ e ∈ M, b ∈ e ∨ c ∈ e → e = s(b, c) := fun e he h => by
      rcases h with h | h
      · exact hM.2 e he _ hbcM b h (Sym2.mem_mk_left _ _)
      · exact hM.2 e he _ hbcM c h (Sym2.mem_mk_right _ _)
    set M0 := M \ {s(b, c)} with hM0def
    have hM0 : MatchIsMatching G M0 :=
      ⟨Set.sdiff_subset.trans hM.1, fun e he f hf => hM.2 e he.1 f hf.1⟩
    simp only [List.getLast?_cons_cons] at hlast
    have hrest : rest ≠ [] := by
      rintro rfl
      exact hlast c rfl ⟨_, hbcM, Sym2.mem_mk_right _ _⟩
    have hP0 : MatchIsAugmentingPath G M0 (c :: rest) := by
      refine ⟨hnd', ?_, ?_, ?_, ?_⟩
      · cases rest with
        | nil => exact absurd rfl hrest
        | cons d r => simp
      · refine matchAlt_congr G false (c :: rest) (fun x hx y hy => ?_) halt
        refine ⟨fun h => ⟨h, fun h' => ?_⟩, fun h => h.1⟩
        have hb' : b ∈ s(x, y) := (Set.mem_singleton_iff.mp h') ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hb' with rfl | rfl
        · exact hb_notin hx
        · exact hb_notin hy
      · intro v hv
        rw [List.head?_cons, Option.mem_def, Option.some_inj] at hv
        subst hv
        rintro ⟨e, he, hce⟩
        exact he.2 (hcov e he.1 (Or.inr hce))
      · intro v hv ⟨e, he, hve⟩
        exact hlast v hv ⟨e, he.1, hve⟩
    obtain ⟨hN, hNcard⟩ := match_switch_aux G (c :: rest) M0 hM0 hP0
    set N := symmDiff M0 (matchPathEdges (c :: rest)) with hNdef
    have hbcE : s(b, c) ∉ matchPathEdges (c :: rest) := fun h =>
      hb_notin (matchPathEdges_mem _ h b (Sym2.mem_mk_left _ _))
    have habE : s(a, b) ∉ matchPathEdges (c :: rest) := fun h =>
      ha_notin (List.mem_cons_of_mem _ (matchPathEdges_mem _ h a (Sym2.mem_mk_left _ _)))
    have hne : s(a, b) ≠ s(b, c) := fun h => by
      have : a ∈ s(b, c) := h ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp this with rfl | rfl
      · exact ha_notin (List.mem_cons_self ..)
      · exact ha_notin (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have heq : symmDiff M (matchPathEdges (a :: b :: c :: rest)) = insert s(a, b) N := by
      ext e
      simp only [matchPathEdges, hNdef, hM0def, Set.mem_symmDiff, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases h1 : e = s(a, b)
      · subst h1
        simp [hnab, hne, habE]
      · by_cases h2 : e = s(b, c)
        · subst h2
          simp [hbcM, hbcE, Ne.symm hne]
        · simp [h1, h2]
    have hfa : ¬MatchCovers N a := by
      rintro ⟨e, he, hae⟩
      rcases he with ⟨he, -⟩ | ⟨he, -⟩
      · exact ha a rfl ⟨e, he.1, hae⟩
      · exact ha_notin (List.mem_cons_of_mem _ (matchPathEdges_mem _ he a hae))
    have hfb : ¬MatchCovers N b := by
      rintro ⟨e, he, hbe⟩
      rcases he with ⟨he, -⟩ | ⟨he, -⟩
      · exact he.2 (hcov e he.1 (Or.inl hbe))
      · exact hb_notin (matchPathEdges_mem _ he b hbe)
    have habN : s(a, b) ∉ N := fun h => hfa ⟨_, h, Sym2.mem_mk_left _ _⟩
    rw [heq, Set.ncard_insert_of_notMem habN, hNcard, hM0def,
      Set.ncard_sdiff_singleton_add_one hbcM]
    exact ⟨match_insert hN hab hfa hfb, rfl⟩

/-- If `P` is an augmenting path for a matching `M`, then `M △ E(P)` is a matching with
`|M| + 1` edges.

In Lean: the graph is finite, and `E(P)` is `matchPathEdges P`. -/
@[book "prop:match-switch"]
theorem match_switch [Finite V] {G : SimpleGraph V} {M : Set (Sym2 V)} {P : List V}
    (hM : MatchIsMatching G M) (hP : MatchIsAugmentingPath G M P) :
    MatchIsMatching G (symmDiff M (matchPathEdges P)) ∧
      (symmDiff M (matchPathEdges P)).ncard = M.ncard + 1 :=
  match_switch_aux G P M hM hP

/-- A matching `M` in a graph `G` is a maximum matching if and only if `G` has no augmenting
path for `M`.

In Lean: only the direction from a maximum matching to no augmenting path, from `match_switch`.

Partial: The converse direction, that a matching with no augmenting path is a maximum matching, is
left out. -/
theorem match_berge [Finite V] {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : MatchIsMatching G M)
    (hmax : ∀ M', MatchIsMatching G M' → M'.ncard ≤ M.ncard) (P : List V) :
    ¬MatchIsAugmentingPath G M P := by
  intro hP
  obtain ⟨h1, h2⟩ := match_switch hM hP
  have := hmax _ h1
  omega


/-! ### Maximum matching by augmenting paths -/

section Algorithm

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The test of `matchAlt` as a program. -/
def matchAltB (M : Finset (Sym2 (Fin n))) : Bool → List (Fin n) → Bool
  | _, [] => true
  | _, [_] => true
  | b, x :: y :: rest =>
    decide (G.Adj x y) && (decide (s(x, y) ∈ M) == b) && matchAltB M (!b) (y :: rest)

theorem matchAltB_spec (M : Finset (Sym2 (Fin n))) :
    ∀ (b : Bool) (L : List (Fin n)), matchAltB G M b L = true → matchAlt G (M : Set _) b L
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | b, x :: y :: rest, h => by
    simp only [matchAltB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, ?_, matchAltB_spec M (!b) (y :: rest) h3⟩
    rw [← h2, Finset.mem_coe, decide_eq_true_eq]

/-- The test of `MatchIsAugmentingPath` as a program. -/
def matchAugB (M : Finset (Sym2 (Fin n))) (P : List (Fin n)) : Bool :=
  decide P.Nodup && decide (2 ≤ P.length) && matchAltB G M false P &&
    (P.head?.all fun v => decide (∀ e ∈ M, v ∉ e)) &&
    (P.getLast?.all fun v => decide (∀ e ∈ M, v ∉ e))

theorem matchAugB_spec (M : Finset (Sym2 (Fin n))) (P : List (Fin n))
    (h : matchAugB G M P = true) : MatchIsAugmentingPath G (M : Set _) P := by
  simp only [matchAugB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, matchAltB_spec G M false P h3, fun v hv => ?_, fun v hv => ?_⟩
  · rw [Option.mem_def] at hv
    rw [hv] at h4
    simp only [Option.all_some, decide_eq_true_eq] at h4
    rintro ⟨e, he, hve⟩
    exact h4 e he hve
  · rw [Option.mem_def] at hv
    rw [hv] at h5
    simp only [Option.all_some, decide_eq_true_eq] at h5
    rintro ⟨e, he, hve⟩
    exact h5 e he hve

/-- The edges of a path as a finite set. -/
def matchPathEdgesF : List (Fin n) → Finset (Sym2 (Fin n))
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest => insert s(x, y) (matchPathEdgesF (y :: rest))

omit [DecidableRel G.Adj] in
theorem matchPathEdgesF_coe :
    ∀ P : List (Fin n), (matchPathEdgesF P : Set (Sym2 (Fin n))) = matchPathEdges P
  | [] => by simp [matchPathEdgesF, matchPathEdges]
  | [_] => by simp [matchPathEdgesF, matchPathEdges]
  | x :: y :: rest => by
    rw [matchPathEdgesF, Finset.coe_insert, matchPathEdgesF_coe (y :: rest)]
    rfl

/-- The partner of `y` in `M`, if there is one. -/
def matchMate (M : Finset (Sym2 (Fin n))) (y : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun x => decide (s(x, y) ∈ M)

/-- The search from `x` along edges outside `M` to the other side and along edges of `M` back,
with at most `k` levels. It returns a path to a free vertex, if it finds one, and the list of
the vertices of the other side that it visited. -/
def matchSearch (M : Finset (Sym2 (Fin n))) :
    ℕ → Fin n → List (Fin n) → Option (List (Fin n)) × List (Fin n)
  | 0, _, vis => (none, vis)
  | k + 1, x, vis =>
    (List.finRange n).foldl
      (fun acc y =>
        match acc with
        | (some P, vis') => (some P, vis')
        | (none, vis') =>
          if G.Adj x y ∧ s(x, y) ∉ M ∧ y ∉ vis' then
            match matchMate M y with
            | none => (some [x, y], y :: vis')
            | some x' =>
              match matchSearch M k x' (y :: vis') with
              | (some P, vis'') => (some (x :: y :: P), vis'')
              | (none, vis'') => (none, vis'')
          else (none, vis'))
      (none, vis)

/-- One round: search from `u`, and switch `M` along the path if it is an augmenting path. -/
def matchStep (M : Finset (Sym2 (Fin n))) (u : Fin n) : Finset (Sym2 (Fin n)) :=
  match (matchSearch G M n u []).1 with
  | some P => if matchAugB G M P then symmDiff M (matchPathEdgesF P) else M
  | none => M

/-- The loop over the vertices of `X`. -/
def matchBipartiteAux (M : Finset (Sym2 (Fin n))) : List (Fin n) → Finset (Sym2 (Fin n))
  | [] => M
  | u :: us => matchBipartiteAux (matchStep G M u) us

/-- Maximum matching by augmenting paths.

1. set `M = ∅`
2. for each vertex `u ∈ X`:
3. search from `u`, from `X` to `Y` along edges outside `M` and from `Y` to `X` along edges of
   `M`, and visit each vertex of `Y` at most once
4. if the search reaches a free vertex of `Y`, switch `M` along the path from `u` to it
5. return `M`

In Lean: the graph is on `Fin n`, `X` is a list, and `M` is a finite set of edges. Before the
switch, the program tests that the path it found is an augmenting path. We prove that the result
is a matching and that each switch adds one edge (`match_bipartite_isMatching` and
`matchStep_card`). We do not prove that the result is a maximum matching. -/
@[book "alg:bipartite-matching"]
def matchBipartite (X : List (Fin n)) : Finset (Sym2 (Fin n)) :=
  matchBipartiteAux G ∅ X

theorem matchStep_spec (M : Finset (Sym2 (Fin n))) (u : Fin n)
    (hM : MatchIsMatching G (M : Set _)) :
    MatchIsMatching G (matchStep G M u : Set _) ∧
      (matchStep G M u = M ∨ #(matchStep G M u) = #M + 1) := by
  unfold matchStep
  split
  · rename_i P _
    split_ifs with hc
    · have h := match_switch hM (matchAugB_spec G M P hc)
      rw [← matchPathEdgesF_coe, ← Finset.coe_symmDiff, Set.ncard_coe_finset,
        Set.ncard_coe_finset] at h
      exact ⟨h.1, Or.inr h.2⟩
    · exact ⟨hM, Or.inl rfl⟩
  · exact ⟨hM, Or.inl rfl⟩

theorem matchBipartiteAux_spec : ∀ (X : List (Fin n)) (M : Finset (Sym2 (Fin n))),
    MatchIsMatching G (M : Set _) → MatchIsMatching G (matchBipartiteAux G M X : Set _)
  | [], _, hM => hM
  | u :: us, M, hM => matchBipartiteAux_spec us _ (matchStep_spec G M u hM).1

/-- The result of `matchBipartite` is a matching. -/
theorem match_bipartite_isMatching (X : List (Fin n)) :
    MatchIsMatching G (matchBipartite G X : Set _) :=
  matchBipartiteAux_spec G X ∅ ⟨by simp, by simp⟩

/-- Each round keeps `M` or adds one edge to it. -/
theorem matchStep_card (M : Finset (Sym2 (Fin n))) (u : Fin n)
    (hM : MatchIsMatching G (M : Set _)) :
    matchStep G M u = M ∨ #(matchStep G M u) = #M + 1 :=
  (matchStep_spec G M u hM).2

end Algorithm

example : #(matchBipartite (treeListGraph [(0, 2), (0, 3), (1, 2)] : SimpleGraph (Fin 4))
    [0, 1]) = 2 := by
  decide


/-! ### Kőnig's theorem -/

/-- In a bipartite graph with the sides `X` and `Xᶜ`, a smallest vertex cover `C` has a matching
of `C ∩ X` into the vertices of `Xᶜ` outside `C`. This is one half of Kőnig's theorem, from
Hall's theorem. -/
theorem match_konig_side [Finite V] (G : SimpleGraph V) (X : Set V)
    (hX : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) (C : Set V) (hC : MatchIsVertexCover G C)
    (hmin : ∀ C', MatchIsVertexCover G C' → C.ncard ≤ C'.ncard) :
    ∃ f : ↥(C ∩ X) → V, Injective f ∧ ∀ a : ↥(C ∩ X), G.Adj a.1 (f a) ∧ f a ∉ C ∧ f a ∉ X := by
  classical
  have := Fintype.ofFinite V
  let t : ↥(C ∩ X) → Finset V := fun a => {v | G.Adj a v ∧ v ∉ C}
  obtain ⟨f, hf, hft⟩ := (match_hall t).mpr fun s => by
    by_contra hlt
    push Not at hlt
    let S : Set V := ↑(s.image Subtype.val)
    let N : Set V := ↑(s.biUnion t)
    have hS : ∀ v ∈ S, v ∈ C ∧ v ∈ X := by
      intro v hv
      simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
      obtain ⟨a, -, rfl⟩ := hv
      exact a.2
    have hside : ∀ u v, G.Adj u v → u ∈ C → u ∈ (C \ S) ∪ N ∨ v ∈ (C \ S) ∪ N := by
      intro u v huv hu
      by_cases huS : u ∈ S
      · have hvX : v ∉ X := (hX u v huv).mp (hS u huS).2
        by_cases hvC : v ∈ C
        · exact Or.inr (Or.inl ⟨hvC, fun h => hvX (hS v h).2⟩)
        · refine Or.inr (Or.inr ?_)
          simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at huS
          obtain ⟨a, ha, rfl⟩ := huS
          simp only [N, t, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨a, ha, huv, hvC⟩
      · exact Or.inl (Or.inl ⟨hu, huS⟩)
    have hC' : MatchIsVertexCover G ((C \ S) ∪ N) := by
      intro u v huv
      rcases hC u v huv with hu | hv
      · exact hside u v huv hu
      · exact (hside v u huv.symm hv).symm
    have h1 := hmin _ hC'
    have h2 := Set.ncard_union_le (C \ S) N
    have hSC : S ⊆ C := fun v hv => (hS v hv).1
    have h3 : (C \ S).ncard = C.ncard - S.ncard := Set.ncard_sdiff hSC
    have h4 : S.ncard = #s := by
      simp only [S, Set.ncard_coe_finset]
      exact Finset.card_image_of_injective _ Subtype.val_injective
    have h5 : S.ncard ≤ C.ncard := Set.ncard_le_ncard hSC
    have h6 : N.ncard = #(s.biUnion t) := Set.ncard_coe_finset _
    omega
  refine ⟨f, hf, fun a => ?_⟩
  have h := hft a
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact ⟨h.1, h.2, (hX a (f a) h.1).mp a.2.2⟩

/-- In a bipartite graph `G` the largest size of a matching equals the smallest size of a vertex
cover: `ν(G) = β(G)`.

In Lean: the graph is finite with the sides `X` and `Xᶜ`. We give a matching `M` and a vertex
cover `C` with `|M| = |C|`, such that no matching is larger than `M` and no cover is smaller
than `C`. -/
@[book "thm:konig"]
theorem match_konig [Finite V] (G : SimpleGraph V) (X : Set V)
    (hX : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) :
    ∃ M C, MatchIsMatching G M ∧ MatchIsVertexCover G C ∧ M.ncard = C.ncard ∧
      (∀ M', MatchIsMatching G M' → M'.ncard ≤ M.ncard) ∧
      ∀ C', MatchIsVertexCover G C' → C.ncard ≤ C'.ncard := by
  classical
  have hex : ∃ k, ∃ C, MatchIsVertexCover G C ∧ C.ncard = k :=
    ⟨_, Set.univ, fun _ _ _ => Or.inl trivial, rfl⟩
  obtain ⟨C, hC, hCk⟩ := Nat.find_spec hex
  have hmin : ∀ C', MatchIsVertexCover G C' → C.ncard ≤ C'.ncard := fun C' hC' => by
    rw [hCk]
    exact Nat.find_min' hex ⟨C', hC', rfl⟩
  have hX' : ∀ u v, G.Adj u v → (u ∈ Xᶜ ↔ v ∉ Xᶜ) := fun u v h => by
    rw [Set.mem_compl_iff, Set.mem_compl_iff, not_not]
    exact (not_congr (hX u v h)).trans not_not
  obtain ⟨f, hf, hfa⟩ := match_konig_side G X hX C hC hmin
  obtain ⟨g, hg, hgb⟩ := match_konig_side G Xᶜ hX' C hC hmin
  let F : ↥(C ∩ X) → Sym2 V := fun a => s(a.1, f a)
  let H : ↥(C ∩ Xᶜ) → Sym2 V := fun b => s(b.1, g b)
  have hF : Injective F := by
    intro a a' h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ a.2.1) (hfa a').2.1
  have hH : Injective H := by
    intro b b' h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ b.2.1) (hgb b').2.1
  have hFH : ∀ a b v, v ∈ F a → v ∈ H b → False := by
    intro a b v hva hvb
    rcases Sym2.mem_iff.mp hva with rfl | rfl <;> rcases Sym2.mem_iff.mp hvb with h | h
    · exact b.2.2 (h ▸ a.2.2)
    · exact (hgb b).2.1 (h ▸ a.2.1)
    · exact (hfa a).2.1 (h ▸ b.2.1)
    · exact (hgb b).2.2 (h ▸ (hfa a).2.2)
  have hdis : Disjoint (Set.range F) (Set.range H) := by
    rw [Set.disjoint_left]
    rintro e ⟨a, rfl⟩ ⟨b, hb⟩
    exact hFH a b a.1 (Sym2.mem_mk_left _ _) (hb ▸ Sym2.mem_mk_left _ _)
  have hcard : (Set.range F ∪ Set.range H).ncard = C.ncard := by
    rw [Set.ncard_union_eq hdis, Set.ncard_range_of_injective hF,
      Set.ncard_range_of_injective hH, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.sdiff_eq, Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  refine ⟨Set.range F ∪ Set.range H, C, ⟨?_, ?_⟩, hC, hcard, fun M' hM' => ?_, hmin⟩
  · rintro e (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact (hfa a).1
    · exact (hgb b).1
  · rintro e (⟨a, rfl⟩ | ⟨b, rfl⟩) e' (⟨a', rfl⟩ | ⟨b', rfl⟩) v hv hv'
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hv' with h | h
      · rw [Subtype.ext h]
      · exact absurd (h ▸ a.2.1) (hfa a').2.1
      · exact absurd (h ▸ a'.2.1) (hfa a).2.1
      · rw [hf h]
    · exact (hFH a b' v hv hv').elim
    · exact (hFH a' b v hv' hv).elim
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hv' with h | h
      · rw [Subtype.ext h]
      · exact absurd (h ▸ b.2.1) (hgb b').2.1
      · exact absurd (h ▸ b'.2.1) (hgb b).2.1
      · rw [hg h]
  · rw [hcard]
    exact match_weak_duality hM' hC

/-! ### Stable matchings and the algorithm of Gale and Shapley -/

/-- A perfect matching of the proposers with the receivers is a **stable matching** if it has
no blocking pair.

In Lean: the proposers are `α` and the receivers are `β`. The number `rp p r` is the rank of
`r` in the list of `p`, and `rr r p` is the rank of `p` in the list of `r`. A smaller rank is
better. The perfect matching is a bijection `μ : α → β`. A blocking pair is a proposer `p` and
the receiver `μ q` of another proposer `q`, such that `p` prefers `μ q` to `μ p` and `μ q`
prefers `p` to `q`. -/
@[book "def:stable-matching"]
def MatchIsStable {α β : Type*} (rp : α → β → ℕ) (rr : β → α → ℕ) (μ : α → β) : Prop :=
  Bijective μ ∧ ∀ p q, ¬(rp p (μ q) < rp p (μ p) ∧ rr (μ q) p < rr (μ q) q)

section GaleShapley

variable {n : ℕ} (prefP : Fin n → List (Fin n)) (rankR : Fin n → Fin n → ℕ)

/-- A free proposer that can still propose: no receiver holds it, and its list is not used up. -/
def matchGSFree (next : Fin n → ℕ) (holds : Fin n → Option (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? fun p =>
    decide (∀ r, holds r ≠ some p) && decide (next p < (prefP p).length)

/-- The loop of the algorithm of Gale and Shapley, with `fuel` proposals at most. The value
`next p` is the position in the list of `p` of the next receiver that `p` proposes to, and
`holds r` is the proposer that `r` holds. -/
def matchGSAux : ℕ → (Fin n → ℕ) → (Fin n → Option (Fin n)) → Fin n → Option (Fin n)
  | 0, _, holds => holds
  | fuel + 1, next, holds =>
    match matchGSFree prefP next holds with
    | none => holds
    | some p =>
      match (prefP p)[next p]? with
      | none => holds
      | some r =>
        match holds r with
        | none => matchGSAux fuel (update next p (next p + 1)) (update holds r (some p))
        | some q =>
          if rankR r p < rankR r q then
            matchGSAux fuel (update next p (next p + 1)) (update holds r (some p))
          else matchGSAux fuel (update next p (next p + 1)) holds

/-- 1. all proposers are free, and no receiver holds a proposal
2. while some proposer $p$ is free:
3. $p$ proposes to the best receiver $r$ on its list to which it has not yet proposed
4. if $r$ holds no proposal, $r$ holds $p$
5. else if $r$ prefers $p$ to the proposer $q$ it holds, $r$ holds $p$ and rejects $q$, and $q$
is free again
6. else $r$ rejects $p$
7. return the pairs $(p, r)$ such that $r$ holds $p$

In Lean: `prefP p` is the list of `p`, best first, and `rankR r p` is the rank of `p` for `r`,
smaller is better. The loop has the fuel `n * n + 1`, one more than the bound of the book on
the number of proposals. The result maps each receiver to the proposer it holds. We prove that
no proposer is held by two receivers (`match_galeShapley_injective`), so the result is a
matching. The theorem of Gale and Shapley (stability, and the bound on the number of
proposals) is not proved here. -/
@[book "alg:gale-shapley"]
def matchGaleShapley : Fin n → Option (Fin n) :=
  matchGSAux prefP rankR (n * n + 1) (fun _ => 0) (fun _ => none)

/-- The pairs `(p, r)` such that `r` holds `p` at the end of the algorithm. -/
def matchGaleShapleyPairs : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun r => (matchGaleShapley prefP rankR r).map fun p => (p, r)

theorem matchGSAux_spec (fuel : ℕ) (next : Fin n → ℕ) (holds : Fin n → Option (Fin n))
    (h : ∀ r r' p, holds r = some p → holds r' = some p → r = r') :
    ∀ r r' p, matchGSAux prefP rankR fuel next holds r = some p →
      matchGSAux prefP rankR fuel next holds r' = some p → r = r' := by
  induction fuel generalizing next holds with
  | zero => exact h
  | succ fuel ih =>
    have hup : ∀ r0 p0, (∀ r, holds r ≠ some p0) →
        ∀ r r' p, update holds r0 (some p0) r = some p →
          update holds r0 (some p0) r' = some p → r = r' := by
      intro r0 p0 hfree r r' p hr hr'
      by_cases h1 : r = r0 <;> by_cases h2 : r' = r0
      · rw [h1, h2]
      · rw [h1, update_self, Option.some_inj] at hr
        rw [update_of_ne h2] at hr'
        exact absurd (hr ▸ hr') (hfree r')
      · rw [h2, update_self, Option.some_inj] at hr'
        rw [update_of_ne h1] at hr
        exact absurd (hr' ▸ hr) (hfree r)
      · rw [update_of_ne h1] at hr
        rw [update_of_ne h2] at hr'
        exact h r r' p hr hr'
    simp only [matchGSAux]
    cases hf : matchGSFree prefP next holds with
    | none => exact h
    | some p =>
      have hfree : ∀ r, holds r ≠ some p := by
        have := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      simp only
      cases (prefP p)[next p]? with
      | none => exact h
      | some r =>
        simp only
        cases holds r with
        | none => exact ih _ _ (hup r p hfree)
        | some q =>
          simp only
          split
          · exact ih _ _ (hup r p hfree)
          · exact ih _ _ h

/-- No proposer is held by two receivers at the end of the algorithm of Gale and Shapley, so the
pairs it returns form a matching. -/
theorem match_galeShapley_injective (r r' p : Fin n)
    (hr : matchGaleShapley prefP rankR r = some p)
    (hr' : matchGaleShapley prefP rankR r' = some p) : r = r' :=
  matchGSAux_spec prefP rankR _ _ _ (fun _ _ _ h => by simp at h) r r' p hr hr'

end GaleShapley

/-- Three proposers and three receivers. The proposers `0` and `1` both like the receiver `0`
best, and the receiver `0` prefers `1`. So `0` gets its second choice, and `2` gets its
last choice. -/
example :
    matchGaleShapleyPairs (n := 3) ![[0, 1, 2], [0, 2, 1], [1, 0, 2]]
      (fun r p => (![[1, 0, 2], [0, 1, 2], [0, 1, 2]] r).idxOf p) =
      [(1, 0), (0, 1), (2, 2)] := by
  decide

end Math3.D1
