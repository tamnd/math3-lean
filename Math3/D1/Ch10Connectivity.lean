/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Trails
import Math3.D1.Ch09Graphs

/-!
# D1 Chapter 10: Walks, paths and connectivity

This module states and proves the results of Chapter 10 of the volume D1.

* Walks as lists of vertices and their match with Mathlib's `SimpleGraph.Walk`, trails, paths
  and cycles. Each walk contains a path, and each closed walk of odd length contains a cycle of
  odd length.
* Reachability, connected graphs and connected components, and the bound `c ≥ n - m` on the
  number of components.
* The distance, and breadth-first search as a program that runs, with the proof that it finds
  the distances and shortest paths.
* Depth-first search as a program that runs, with the proof that its tree has no cross edges.
  Bridges, and the theorem that an edge is a bridge exactly when no cycle contains it.
* Eulerian trails and Euler's theorem in both directions, and the algorithm of Hierholzer as a
  program that runs.
* Hamiltonian cycles, the bound on the components of `G - S`, and Dirac's theorem.
* A graph is bipartite exactly when it has no cycle of odd length.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset SimpleGraph Function

variable {V : Type*}

/-! ### Walks, trails, paths and cycles -/

/-- Let `G` be a graph and `k ≥ 0`. A walk of length `k` in `G` is a list `W = (v_0, ..., v_k)`
of vertices in which `v_{i-1} v_i` is an edge for each `i = 1, ..., k`. The walk is closed when
`v_k = v_0`.

In Lean: a list that is not empty and in which each two neighbours are adjacent.
`connIsWalk_iff` says that these lists are the supports of Mathlib's walks `G.Walk u v`, which
the rest of the module uses; the length of the walk is one less than the length of the list. -/
@[book "def:walk"]
def ConnIsWalk (G : SimpleGraph V) (W : List V) : Prop :=
  W ≠ [] ∧ W.IsChain G.Adj

theorem connIsWalk_iff (G : SimpleGraph V) (W : List V) :
    ConnIsWalk G W ↔ ∃ (u v : V) (p : G.Walk u v), p.support = W := by
  constructor
  · rintro ⟨hne, hc⟩
    exact ⟨_, _, Walk.ofSupport W hne hc, Walk.support_ofSupport hne hc⟩
  · rintro ⟨u, v, p, rfl⟩
    exact ⟨p.support_ne_nil, p.isChain_adj_support⟩

theorem conn_length_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 :=
  p.length_support

/-- A trail is a walk that uses no edge twice: the edges `v_{i-1} v_i` for `i = 1, ..., k` are
all different.

In Lean: this is Mathlib's `Walk.IsTrail`, see `connIsTrail_iff`. -/
@[book "def:trail"]
def ConnIsTrail {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.edges.Nodup

theorem connIsTrail_iff {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ConnIsTrail p ↔ p.IsTrail :=
  (Walk.isTrail_def p).symm

/-- A path is a walk whose vertices `v_0, v_1, ..., v_k` are all different.

In Lean: this is Mathlib's `Walk.IsPath`, see `connIsPath_iff`. -/
@[book "def:path"]
def ConnIsPath {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.support.Nodup

theorem connIsPath_iff {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ConnIsPath p ↔ p.IsPath :=
  (Walk.isPath_def p).symm

/-- A cycle of length `k ≥ 3` is a closed walk `(v_0, v_1, ..., v_k = v_0)` in which
`v_0, ..., v_{k-1}` are all different.

In Lean: the vertices `v_1, ..., v_k` are the tail of the support; they are all different
exactly when `v_0, ..., v_{k-1}` are. `connIsCycle_iff` says that this is Mathlib's
`Walk.IsCycle`, which also asks that no edge is used twice. -/
@[book "def:cycle"]
def ConnIsCycle {G : SimpleGraph V} {u : V} (p : G.Walk u u) : Prop :=
  3 ≤ p.length ∧ p.support.tail.Nodup

theorem connIsCycle_iff {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    ConnIsCycle p ↔ p.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def, ConnIsCycle]
  constructor
  · rintro ⟨h3, hn⟩
    have hnil : ¬ p.Nil := fun h => by rw [h.length_eq_zero] at h3; omega
    exact ⟨by rwa [p.support_tail_of_not_nil hnil], h3⟩
  · rintro ⟨hn, h3⟩
    have hnil : ¬ p.Nil := fun h => by rw [h.length_eq_zero] at h3; omega
    exact ⟨h3, by rwa [p.support_tail_of_not_nil hnil] at hn⟩

/-- If a graph has a walk from `u` to `v`, then it has a path from `u` to `v`, whose vertices and
edges are among those of the walk. The path has at most the length of the walk.

In Lean: the path is Mathlib's `Walk.bypass`, which cuts out each closed part of the walk. -/
@[book "prop:walk-contains-path"]
theorem conn_walk_contains_path {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges ∧
      q.length ≤ p.length := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, p.support_bypass_subset_support,
    p.edges_bypass_subset_edges, p.length_bypass_le_length⟩

/-- Each walk either contains a cycle of odd length, or contains a path with the same ends whose
length has the parity of the length of the walk. -/
theorem conn_path_or_odd_cycle {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧ c.support ⊆ p.support ∧
        c.edges ⊆ p.edges) ∨
      ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges ∧
        (Even q.length ↔ Even p.length)
  | _, _, .nil => Or.inr ⟨.nil, by simp, List.Subset.refl _, List.Subset.refl _, Iff.rfl⟩
  | u, _, .cons (v := w) h p' => by
    classical
    rcases conn_path_or_odd_cycle p' with ⟨x, c, hc, hodd, hs, he⟩ | ⟨q, hq, hs, he, hpar⟩
    · refine Or.inl ⟨x, c, hc, hodd, ?_, ?_⟩
      · rw [Walk.support_cons]; exact List.Subset.trans hs (List.subset_cons_self _ _)
      · rw [Walk.edges_cons]; exact List.Subset.trans he (List.subset_cons_self _ _)
    by_cases hu : u ∈ q.support
    · have hspec := q.take_spec hu
      have hq1 : (q.takeUntil u hu).IsPath := hq.takeUntil hu
      have hq2 : (q.dropUntil u hu).IsPath := hq.dropUntil hu
      have hlen : q.length = (q.takeUntil u hu).length + (q.dropUntil u hu).length := by
        conv_lhs => rw [← hspec]
        exact Walk.length_append _ _
      have hs1 := q.support_takeUntil_subset_support hu
      have he1 := q.edges_takeUntil_subset_edges hu
      by_cases hc : Even (q.takeUntil u hu).length
      · refine Or.inl ⟨u, .cons h (q.takeUntil u hu), ?_, ?_, ?_, ?_⟩
        · rw [Walk.cons_isCycle_iff]
          refine ⟨hq1, fun hmem => ?_⟩
          rw [hq1.mk_end_mem_edges_iff] at hmem
          obtain ⟨hw, hnil⟩ := hmem
          have h0 : (q.takeUntil u hu).getVert 0 = w := Walk.getVert_zero _
          have hinj := hq1.getVert_injOn (show 0 ∈ {i | i ≤ (q.takeUntil u hu).length} by simp)
            (show (q.takeUntil u hu).length - 1 ∈ {i | i ≤ (q.takeUntil u hu).length} by
              simp)
            (by rw [h0]; exact hw)
          have hpos : 0 < (q.takeUntil u hu).length := by
            rw [← Walk.not_nil_iff_lt_length]; exact hnil
          have h1 : (q.takeUntil u hu).length = 1 := by omega
          rw [h1] at hc
          exact Nat.not_even_one hc
        · rw [Walk.length_cons]; exact hc.add_one
        · rw [Walk.support_cons, Walk.support_cons]
          exact List.cons_subset_cons _ (List.Subset.trans hs1 hs)
        · rw [Walk.edges_cons, Walk.edges_cons]
          exact List.cons_subset_cons _ (List.Subset.trans he1 he)
      · refine Or.inr ⟨q.dropUntil u hu, hq2, ?_, ?_, ?_⟩
        · rw [Walk.support_cons]
          exact List.Subset.trans (q.support_dropUntil_subset_support hu)
            (List.Subset.trans hs (List.subset_cons_self _ _))
        · rw [Walk.edges_cons]
          exact List.Subset.trans (q.edges_dropUntil_subset_edges hu)
            (List.Subset.trans he (List.subset_cons_self _ _))
        · rw [Walk.length_cons]
          rw [hlen] at hpar
          rw [Nat.not_even_iff_odd] at hc
          rw [Nat.even_add_one, ← hpar, Nat.even_add]
          constructor
          · intro h2 h1; exact (Nat.not_even_iff_odd.mpr hc) (h1.mpr h2)
          · intro h2; by_contra h3; exact h2 ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hc),
              fun h => absurd h h3⟩
    · refine Or.inr ⟨.cons h q, ?_, ?_, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]; exact ⟨hq, hu⟩
      · rw [Walk.support_cons, Walk.support_cons]; exact List.cons_subset_cons _ hs
      · rw [Walk.edges_cons, Walk.edges_cons]; exact List.cons_subset_cons _ he
      · rw [Walk.length_cons, Walk.length_cons, Nat.even_add_one, Nat.even_add_one, hpar]

/-- Every closed walk of odd length contains a cycle of odd length: the vertices and edges of the
cycle are among those of the walk. -/
@[book "prop:conn-odd-closed-walk"]
theorem conn_odd_closed_walk {G : SimpleGraph V} {u : V} (p : G.Walk u u) (hp : Odd p.length) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧ c.support ⊆ p.support ∧
      c.edges ⊆ p.edges := by
  classical
  rcases conn_path_or_odd_cycle p with h | ⟨q, hq, -, -, hpar⟩
  · exact h
  · rw [Walk.isPath_iff_nil] at hq
    exact absurd (hpar.mp (by rw [hq.length_eq_zero]; exact Even.zero))
      (Nat.not_even_iff_odd.mpr hp)

/-! ### Connected graphs and components -/

/-- Let `G` be a graph. A vertex `v` is reachable from a vertex `u` when `G` has a walk from `u`
to `v`.

In Lean: this is Mathlib's `G.Reachable u v`, see `connReachable_iff`. -/
@[book "def:connected"]
def ConnReachable (G : SimpleGraph V) (u v : V) : Prop :=
  Nonempty (G.Walk u v)

/-- The graph `G` is connected when it has at least one vertex and each vertex is reachable
from each other vertex.

In Lean: this is Mathlib's `G.Connected`, see `connConnected_iff`. -/
@[book "def:connected"]
def ConnConnected (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ u v, ConnReachable G u v

theorem connReachable_iff (G : SimpleGraph V) (u v : V) :
    ConnReachable G u v ↔ G.Reachable u v :=
  Iff.rfl

theorem connConnected_iff (G : SimpleGraph V) : ConnConnected G ↔ G.Connected := by
  rw [connected_iff]
  exact ⟨fun ⟨hn, h⟩ => ⟨h, hn⟩, fun ⟨h, hn⟩ => ⟨hn, h⟩⟩

/-- In every graph `G = (V, E)`, the relation "`v` is reachable from `u`" is an equivalence
relation on `V`. -/
@[book "prop:conn-reachability"]
theorem conn_reachability (G : SimpleGraph V) : Equivalence (ConnReachable G) :=
  G.reachable_is_equivalence

/-- The equivalence classes of reachability are the vertex sets of the components of `G`. A
connected component of `G` is the induced subgraph `G[S]` for one such class `S`.

In Lean: the classes are the elements of Mathlib's `G.ConnectedComponent`, and the class `C` has
the vertex set `C.supp`. The component is the induced subgraph `gphInduced G C.supp` of
Chapter 9. `connComponent_verts` says that the class of `v` is the set of vertices reachable
from `v`. -/
@[book "def:connected-component"]
def connComponent (G : SimpleGraph V) (C : G.ConnectedComponent) : G.Subgraph :=
  gphInduced G C.supp

theorem connComponent_verts (G : SimpleGraph V) (v : V) :
    (connComponent G (G.connectedComponentMk v)).verts = {u | G.Reachable v u} := by
  ext u
  simp only [connComponent, gphInduced, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq, Set.mem_ofPred_eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Let `G` be a graph with `n` vertices, `m` edges and `c` components. Then `c ≥ n - m`. In
particular, a connected graph with `n` vertices has at least `n - 1` edges.

In Lean: `n ≤ m + c`, so that no subtraction of natural numbers is needed. The proof takes a
spanning forest `F` of `G` with the same components, for which Mathlib gives `m_F + c = n`. -/
@[book "prop:conn-edges-components"]
theorem conn_edges_components [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent ∧
      (G.Connected → Nat.card V ≤ G.edgeSet.ncard + 1) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨F, hFG, hF, hR⟩ := G.exists_isAcyclic_reachable_eq_le
    have h1 := hF.ncard_edgeSet_add_card_connectedComponent
    have h2 : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (edgeSet_mono hFG) (Set.toFinite _)
    have h3 : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
      unfold ConnectedComponent
      rw [hR]
    omega
  · have := h.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_coe_set_eq] at this

/-! ### Distance -/

/-- Let `u` and `v` be vertices of a graph `G`. The distance `d(u, v)` is the smallest length of
a walk from `u` to `v`. When `v` is not reachable from `u`, we set `d(u, v) = ∞`.

In Lean: the distance is the infimum in `ℕ∞` of the lengths of the walks, which is `⊤` exactly
when there is no walk (`connDist_eq_top_iff`). It is Mathlib's `G.edist u v`. -/
@[book "def:graph-distance"]
noncomputable def connDist (G : SimpleGraph V) (u v : V) : ℕ∞ :=
  ⨅ p : G.Walk u v, (p.length : ℕ∞)

theorem connDist_eq_edist (G : SimpleGraph V) (u v : V) : connDist G u v = G.edist u v :=
  rfl

theorem connDist_eq_top_iff (G : SimpleGraph V) (u v : V) :
    connDist G u v = ⊤ ↔ ¬ G.Reachable u v := by
  rw [connDist_eq_edist, ← edist_ne_top_iff_reachable, not_not]

theorem connDist_eq_dist {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    connDist G u v = G.dist u v := by
  rw [connDist_eq_edist]
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ edist_le p) (by
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_edist
    rw [← hq, ← hp]
    exact_mod_cast dist_le q |>.trans_eq' hp.symm |>.trans' le_rfl)

/-! ### Breadth-first search -/

section BFS

theorem conn_dist_adj_le {G : SimpleGraph V} {s u v : V} (hr : G.Reachable s u)
    (h : G.Adj u v) : G.dist s v ≤ G.dist s u + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have := dist_le (p.concat h)
  rwa [Walk.length_concat, hp] at this

theorem conn_exists_pred {G : SimpleGraph V} {s : V} : ∀ {v : V} (p : G.Walk v s) (m : ℕ),
    p.length = m + 1 → ∃ u, G.Adj v u ∧ ∃ q : G.Walk u s, q.length = m
  | _, .nil, _, h => by simp at h
  | _, .cons h p, _, hl => ⟨_, h, p, by simpa using hl⟩

theorem conn_exists_adj_of_dist {G : SimpleGraph V} {s v : V} (hr : G.Reachable s v) {m : ℕ}
    (hm : G.dist s v = m + 1) : ∃ u, G.Adj u v ∧ G.Reachable s u ∧ G.dist s u = m := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨u, hvu, q, hq⟩ := conn_exists_pred p.reverse m (by rw [Walk.length_reverse, hp, hm])
  refine ⟨u, hvu.symm, ⟨q.reverse⟩, le_antisymm ?_ ?_⟩
  · have := dist_le q.reverse
    rwa [Walk.length_reverse, hq] at this
  · have := conn_dist_adj_le ⟨q.reverse⟩ hvu.symm
    omega

theorem conn_dist_lt_card [Fintype V] {G : SimpleGraph V} {s v : V} (hr : G.Reachable s v) :
    G.dist s v < Fintype.card V := by
  obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist
  rw [← hl]
  exact hp.length_lt

variable {n : ℕ}

/-- One round of breadth-first search: each vertex not yet found that has a neighbour at
distance `k` gets the distance `k + 1`. -/
def connBfsRound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (d : Fin n → ℤ) :
    Fin n → ℤ :=
  fun v => if d v = -1 ∧ ∃ u, d u = k ∧ G.Adj u v then (k : ℤ) + 1 else d v

/-- The values of `dist` after `k` rounds of breadth-first search. -/
def connBfsAux (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) : ℕ → Fin n → ℤ
  | 0 => fun v => if v = s then 0 else -1
  | k + 1 => connBfsRound G k (connBfsAux G s k)

/-- Breadth-first search from `s`.

1. set `dist(s) = 0`, and `dist(v) = -1` for each other vertex `v`; put `s` in the queue
2. while the queue is not empty:
3. take the vertex `u` at the front of the queue
4. for each neighbour `v` of `u` with `dist(v) = -1`:
5. set `dist(v) = dist(u) + 1` and `parent(v) = u`, and put `v` at the back of the queue

In Lean: the vertices are `Fin n`. The queue holds the vertices at distance `k` before the
vertices at distance `k + 1`, so the search handles the queue one level at a time:
`connBfsRound` takes all vertices `u` with `dist(u) = k` together. There are at most `n`
levels, so `connBfsDist` makes `n` rounds. `connBfsParent` gives `parent(v)`, a neighbour `u`
of `v` with `dist(u) + 1 = dist(v)`, and `connBfsBack` gives the walk back along parents. -/
@[book "alg:bfs"]
def connBfsDist (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) : Fin n → ℤ :=
  connBfsAux G s n

/-- The parent of `v` in breadth-first search: the first neighbour `u` of `v` with
`dist(u) + 1 = dist(v)`, and nothing for `s`. -/
def connBfsParent (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s v : Fin n) :
    Option (Fin n) :=
  if v = s then none else
    (List.finRange n).find? fun u => G.Adj v u ∧ connBfsDist G s u + 1 = connBfsDist G s v

/-- The walk back along parents from `v`, with at most `k` steps. -/
def connBfsBackAux (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ℕ → Fin n → List (Fin n)
  | 0, v => [v]
  | k + 1, v =>
    match connBfsParent G s v with
    | none => [v]
    | some u => v :: connBfsBackAux G s k u

/-- The walk back along parents from `v`: `(v, parent(v), parent(parent(v)), ..., s)`. -/
def connBfsBack (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s v : Fin n) : List (Fin n) :=
  connBfsBackAux G s (connBfsDist G s v).toNat v

open scoped Classical in
theorem connBfsAux_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) (k : ℕ) :
    ∀ v, connBfsAux G s k v =
      if G.Reachable s v ∧ G.dist s v ≤ k then (G.dist s v : ℤ) else -1 := by
  induction k with
  | zero =>
    intro v
    simp only [connBfsAux]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · subst h1; exact absurd ⟨Reachable.refl _, by simp⟩ h2
    · exact absurd ((h2.1.dist_eq_zero_iff).mp (by omega)).symm h1
    · rfl
  | succ k ih =>
    intro v
    have hex : (∃ u, connBfsAux G s k u = k ∧ G.Adj u v) ↔
        ∃ u, G.Adj u v ∧ G.Reachable s u ∧ G.dist s u = k := by
      constructor
      · rintro ⟨u, hu, ha⟩
        rw [ih u] at hu
        split_ifs at hu with h
        exact ⟨u, ha, h.1, by exact_mod_cast hu⟩
      · rintro ⟨u, ha, hr, hd⟩
        refine ⟨u, ?_, ha⟩
        rw [ih u]
        simp [hr, hd]
    have e := ih v
    change connBfsRound G k (connBfsAux G s k) v = _
    unfold connBfsRound
    split_ifs with hc hd hd
    · obtain ⟨u, ha, hr, hdu⟩ := hex.mp hc.2
      have hle := conn_dist_adj_le hr ha
      have hnot : ¬ (G.Reachable s v ∧ G.dist s v ≤ k) := by
        intro h
        rw [e] at hc
        simp only [h, and_self, ite_true] at hc
        omega
      have : G.dist s v = k + 1 := by
        by_contra hne
        exact hnot ⟨hd.1, by omega⟩
      rw [this]
      push_cast
      rfl
    · obtain ⟨u, ha, hr, hdu⟩ := hex.mp hc.2
      have hle := conn_dist_adj_le hr ha
      exact absurd ⟨hr.trans ha.reachable, by omega⟩ hd
    · rw [e]
      split_ifs with h
      · rfl
      · exfalso
        have : G.dist s v = k + 1 := by
          by_contra hne
          exact h ⟨hd.1, by omega⟩
        obtain ⟨u, ha, hr, hdu⟩ := conn_exists_adj_of_dist hd.1 this
        refine hc ⟨?_, hex.mpr ⟨u, ha, hr, hdu⟩⟩
        rw [e]
        simp [h]
    · rw [e]
      split_ifs with h
      · exact absurd ⟨h.1, by omega⟩ hd
      · rfl

open scoped Classical in
theorem connBfsDist_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s v : Fin n) :
    connBfsDist G s v = if G.Reachable s v then (G.dist s v : ℤ) else -1 := by
  rw [connBfsDist, connBfsAux_eq]
  by_cases h : G.Reachable s v
  · have := conn_dist_lt_card h
    rw [Fintype.card_fin] at this
    simp [h, this.le]
  · simp [h]

theorem connBfsParent_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s v : Fin n}
    (hr : G.Reachable s v) {m : ℕ} (hm : G.dist s v = m + 1) :
    ∃ u, connBfsParent G s v = some u ∧ G.Adj v u ∧ G.Reachable s u ∧ G.dist s u = m := by
  have hvs : v ≠ s := by
    rintro rfl
    simp at hm
  obtain ⟨u0, hadj0, hr0, hd0⟩ := conn_exists_adj_of_dist hr hm
  have hdv : connBfsDist G s v = m + 1 := by
    rw [connBfsDist_eq]
    simp [hr, hm]
  have hd0' : connBfsDist G s u0 = m := by
    rw [connBfsDist_eq]
    simp [hr0, hd0]
  have hne : (List.finRange n).find?
      (fun u => decide (G.Adj v u ∧ connBfsDist G s u + 1 = connBfsDist G s v)) ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    have := hnone u0 (List.mem_finRange u0)
    simp only [decide_eq_true_eq, not_and] at this
    exact this hadj0.symm (by rw [hd0', hdv])
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  have hp := List.find?_some hu
  simp only [decide_eq_true_eq] at hp
  have hru : G.Reachable s u := hr.trans hp.1.reachable
  refine ⟨u, ?_, hp.1, hru, ?_⟩
  · unfold connBfsParent
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvs)]
    exact hu
  · have h2 := hp.2
    rw [hdv, connBfsDist_eq] at h2
    simp only [hru, ite_true] at h2
    omega

theorem connBfsBackAux_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ (m : ℕ) (v : Fin n), G.Reachable s v → G.dist s v = m →
      ∃ p : G.Walk v s, p.length = m ∧ p.support = connBfsBackAux G s m v
  | 0, v, hr, hm => by
    have : s = v := hr.dist_eq_zero_iff.mp hm
    subst this
    exact ⟨Walk.nil, rfl, rfl⟩
  | m + 1, v, hr, hm => by
    obtain ⟨u, hpu, hadj, hru, hdu⟩ := connBfsParent_spec G hr hm
    obtain ⟨q, hql, hqs⟩ := connBfsBackAux_spec G s m u hru hdu
    refine ⟨Walk.cons hadj q, by simp [hql], ?_⟩
    simp only [Walk.support_cons, hqs, connBfsBackAux, hpu]

/-- When breadth-first search stops, `dist(v) = d(s, v)` for every vertex `v` that is reachable
from `s`, and `dist(v) = -1` for the other vertices. For each `v ≠ s` with `dist(v) ≥ 0`, the
walk back along parents, `(v, parent(v), parent(parent(v)), ..., s)`, is a shortest path from
`v` to `s`.

In Lean: the search is `connBfsDist` of `alg:bfs`. The third part holds also for `v = s`, where
the walk back is `(s)`. The walk back is the list `connBfsBack G s v`, which is the support of a
path from `v` to `s` of length `d(s, v)`. -/
@[book "thm:bfs-distance"]
theorem conn_bfs_distance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    (∀ v, G.Reachable s v → connBfsDist G s v = G.dist s v) ∧
    (∀ v, ¬ G.Reachable s v → connBfsDist G s v = -1) ∧
    (∀ v, 0 ≤ connBfsDist G s v →
      ∃ p : G.Walk v s, p.IsPath ∧ p.length = G.dist s v ∧
        p.support = connBfsBack G s v) := by
  refine ⟨fun v h => by rw [connBfsDist_eq]; simp [h],
    fun v h => by rw [connBfsDist_eq]; simp [h], fun v hv => ?_⟩
  have hr : G.Reachable s v := by
    by_contra h
    rw [connBfsDist_eq] at hv
    simp [h] at hv
  have hd : connBfsDist G s v = G.dist s v := by
    rw [connBfsDist_eq]
    simp [hr]
  obtain ⟨p, hl, hs⟩ := connBfsBackAux_spec G s (G.dist s v) v hr rfl
  refine ⟨p, ?_, hl, ?_⟩
  · apply Walk.isPath_of_length_eq_dist
    rw [hl, dist_comm]
  · rw [hs, connBfsBack, hd, Int.toNat_natCast]

end BFS

/-! ### Depth-first search -/

section DFS

variable {n : ℕ}

/-- The state of depth-first search: the stack of open calls of `visit`, the set of seen
vertices and the parents. -/
structure ConnDfsState (n : ℕ) where
  /-- The stack of open calls, with the current vertex at the front. -/
  stack : List (Fin n)
  /-- The seen vertices. -/
  seen : Finset (Fin n)
  /-- The parent of each vertex, if it has one. -/
  parent : Fin n → Option (Fin n)

/-- One step of depth-first search: the call `visit(u)` at the top of the stack looks for the
first neighbour `v` of `u` that is not seen. If there is one, it sets `parent(v) = u` and calls
`visit(v)`; if not, the call `visit(u)` returns. -/
def connDfsStep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (st : ConnDfsState n) :
    ConnDfsState n :=
  match st.stack with
  | [] => st
  | u :: rest =>
    match (List.finRange n).find? (fun v => G.Adj u v ∧ v ∉ st.seen) with
    | some v => ⟨v :: u :: rest, insert v st.seen, Function.update st.parent v (some u)⟩
    | none => ⟨rest, st.seen, st.parent⟩

/-- `k` steps of depth-first search. -/
def connDfsIter (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → ConnDfsState n → ConnDfsState n
  | 0, st => st
  | k + 1, st => connDfsIter G k (connDfsStep G st)

/-- Depth-first search from `s`.

1. call `visit(s)`, where `visit(u)` does the following:
2. mark `u` as seen
3. for each neighbour `v` of `u` that is not seen:
4. set `parent(v) = u` and call `visit(v)`

In Lean: the vertices are `Fin n`, and the recursion runs on an explicit stack of the open calls
(`connDfsStep`). Each step either sees a new vertex or ends a call, so `2n` steps are enough. -/
@[book "alg:dfs"]
def connDfs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) : ConnDfsState n :=
  connDfsIter G (2 * n) ⟨[s], {s}, fun _ => none⟩

/-- `ConnAnc par x y` says that `x` is an ancestor of `y` in the tree with the parents `par`:
`x` is on the walk `(y, par(y), par(par(y)), ...)`. -/
inductive ConnAnc (par : Fin n → Option (Fin n)) : Fin n → Fin n → Prop
  | refl (x : Fin n) : ConnAnc par x x
  | step {x y z : Fin n} : par y = some z → ConnAnc par x z → ConnAnc par x y

/-- The invariants of depth-first search. A vertex is done when it is seen and its call has
returned, that is, it is not on the stack. -/
structure ConnDfsInv (G : SimpleGraph (Fin n)) (s : Fin n) (st : ConnDfsState n) : Prop where
  s_seen : s ∈ st.seen
  stack_seen : ∀ x ∈ st.stack, x ∈ st.seen
  chain : st.stack.IsChain (fun a b => st.parent a = some b)
  par_seen : ∀ y z, st.parent y = some z → y ∈ st.seen ∧ z ∈ st.seen ∧ G.Adj z y
  root : ∀ x ∈ st.seen, ConnAnc st.parent s x
  done_nbr : ∀ x ∈ st.seen, x ∉ st.stack → ∀ y, G.Adj x y → y ∈ st.seen
  done_anc : ∀ x ∈ st.seen, x ∉ st.stack → ∀ y, G.Adj x y →
    ConnAnc st.parent x y ∨ ConnAnc st.parent y x

theorem connAnc_mono {par par' : Fin n → Option (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ y z, par y = some z → z ∈ S) (hag : ∀ y ∈ S, par' y = par y) {x y : Fin n}
    (h : ConnAnc par x y) (hy : y ∈ S) : ConnAnc par' x y := by
  induction h with
  | refl => exact ConnAnc.refl _
  | step hyz _ ih =>
    exact ConnAnc.step (by rw [hag _ hy]; exact hyz) (ih (hS _ _ hyz))

theorem connAnc_of_chain {par : Fin n → Option (Fin n)} :
    ∀ (u : Fin n) (rest : List (Fin n)), (u :: rest).IsChain (fun a b => par a = some b) →
      ∀ y ∈ rest, ConnAnc par y u
  | _, [], _, y, hy => by simp at hy
  | u, b :: r, h, y, hy => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ConnAnc.step h.1 (ConnAnc.refl _)
    · exact ConnAnc.step h.1 (connAnc_of_chain b r h.2 y hy)

theorem conn_isChain_congr {par par' : Fin n → Option (Fin n)} :
    ∀ (l : List (Fin n)), (∀ a ∈ l, par' a = par a) →
      l.IsChain (fun a b => par a = some b) → l.IsChain (fun a b => par' a = some b)
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: r, hag, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨by rw [hag a (by simp)]; exact h.1, conn_isChain_congr (b :: r) ?_ h.2⟩
    intro x hx
    exact hag x (List.mem_cons_of_mem a hx)

theorem connDfsInv_step (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n)
    (st : ConnDfsState n) (hI : ConnDfsInv G s st) : ConnDfsInv G s (connDfsStep G st) := by
  obtain ⟨stack, seen, par⟩ := st
  cases stack with
  | nil => simpa [connDfsStep] using hI
  | cons u rest =>
    simp only [connDfsStep]
    split
    next v hv =>
      have hp := List.find?_some hv
      simp only [decide_eq_true_eq] at hp
      obtain ⟨huv, hvs⟩ := hp
      have hag : ∀ y ∈ seen, Function.update par v (some u) y = par y := by
        intro y hy
        rw [Function.update_of_ne]
        rintro rfl
        exact hvs hy
      have hS : ∀ y z, par y = some z → z ∈ seen := fun y z h => (hI.par_seen y z h).2.1
      have hu : u ∈ seen := hI.stack_seen u (by simp)
      constructor
      · exact Finset.mem_insert_of_mem hI.s_seen
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hI.stack_seen x hx)
      · simp only
        rw [List.isChain_cons_cons]
        refine ⟨by simp, conn_isChain_congr _ ?_ hI.chain⟩
        intro a ha
        exact hag a (hI.stack_seen a ha)
      · intro y z hyz
        dsimp only at hyz ⊢
        by_cases hy : y = v
        · subst hy
          simp only [Function.update_self, Option.some.injEq] at hyz
          subst hyz
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, huv⟩
        · rw [Function.update_of_ne hy] at hyz
          obtain ⟨h1, h2, h3⟩ := hI.par_seen y z hyz
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ConnAnc.step (by simp) (connAnc_mono hS hag (hI.root u hu) hu)
        · exact connAnc_mono hS hag (hI.root x hx) hx
      · intro x hx hxs y hxy
        have hxv : x ≠ v := by rintro rfl; simp at hxs
        have hx' : x ∈ seen := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h hxv
          · exact h
        exact Finset.mem_insert_of_mem
          (hI.done_nbr x hx' (fun h => hxs (List.mem_cons_of_mem v h)) y hxy)
      · intro x hx hxs y hxy
        have hxv : x ≠ v := by rintro rfl; simp at hxs
        have hx' : x ∈ seen := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h hxv
          · exact h
        have hxs' : x ∉ u :: rest := fun h => hxs (List.mem_cons_of_mem v h)
        have hy := hI.done_nbr x hx' hxs' y hxy
        rcases hI.done_anc x hx' hxs' y hxy with h | h
        · exact Or.inl (connAnc_mono hS hag h hy)
        · exact Or.inr (connAnc_mono hS hag h hx')
    next hnone =>
      rw [List.find?_eq_none] at hnone
      have hnb : ∀ y, G.Adj u y → y ∈ seen := by
        intro y hy
        have := hnone y (List.mem_finRange y)
        simp only [decide_eq_true_eq, not_and, not_not] at this
        exact this hy
      constructor
      · exact hI.s_seen
      · intro x hx
        exact hI.stack_seen x (List.mem_cons_of_mem u hx)
      · exact hI.chain.tail
      · exact hI.par_seen
      · exact hI.root
      · intro x hx hxs y hxy
        by_cases hxu : x = u
        · subst hxu
          exact hnb y hxy
        · exact hI.done_nbr x hx (by simp [hxu, hxs]) y hxy
      · intro x hx hxs y hxy
        by_cases hxu : x = u
        · subst hxu
          by_cases hyr : y ∈ rest
          · exact Or.inr (connAnc_of_chain x rest hI.chain y hyr)
          · have hyx : y ≠ x := (G.ne_of_adj hxy).symm
            have hy' : y ∉ x :: rest := by simp [hyx, hyr]
            exact (hI.done_anc y (hnb y hxy) hy' x hxy.symm).symm
        · exact hI.done_anc x hx (by simp [hxu, hxs]) y hxy

/-- The measure that decreases at each step of depth-first search. -/
def connDfsMeasure (st : ConnDfsState n) : ℕ :=
  2 * (n - st.seen.card) + st.stack.length

theorem connDfsMeasure_step (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (st : ConnDfsState n) (h : st.stack ≠ []) :
    connDfsMeasure (connDfsStep G st) < connDfsMeasure st := by
  obtain ⟨stack, seen, par⟩ := st
  cases stack with
  | nil => exact absurd rfl h
  | cons u rest =>
    simp only [connDfsStep]
    split
    next v hv =>
      have hp := List.find?_some hv
      simp only [decide_eq_true_eq] at hp
      have hc := Finset.card_insert_of_notMem hp.2
      have hle : (insert v seen).card ≤ n := by
        simpa using Finset.card_le_univ (insert v seen)
      simp only [connDfsMeasure, List.length_cons]
      omega
    next =>
      simp only [connDfsMeasure, List.length_cons]
      omega

theorem connDfsIter_nil (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (st : ConnDfsState n), st.stack = [] → connDfsIter G k st = st
  | 0, _, _ => rfl
  | k + 1, st, h => by
    have : connDfsStep G st = st := by
      unfold connDfsStep
      rw [h]
    rw [connDfsIter, this, connDfsIter_nil G k st h]

theorem connDfsIter_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ (k : ℕ) (st : ConnDfsState n), ConnDfsInv G s st → connDfsMeasure st ≤ k →
      (connDfsIter G k st).stack = [] ∧ ConnDfsInv G s (connDfsIter G k st)
  | 0, st, hI, hm => by
    have : st.stack = [] := by
      rw [← List.length_eq_zero_iff]
      simp only [connDfsMeasure] at hm
      omega
    exact ⟨this, hI⟩
  | k + 1, st, hI, hm => by
    by_cases h : st.stack = []
    · rw [connDfsIter_nil G _ st h]
      exact ⟨h, hI⟩
    · have := connDfsMeasure_step G st h
      exact connDfsIter_spec G s k _ (connDfsInv_step G s st hI) (by omega)

theorem conn_mem_of_closed {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) :
    ∀ {x v : Fin n} (_ : G.Walk x v), x ∈ S → v ∈ S
  | _, _, .nil, h => h
  | _, _, .cons ha p, h => conn_mem_of_closed hS p (hS _ h _ ha)

/-- Let `T` be the tree of a depth-first search of a connected graph `G`. For each edge `uv` of
`G`, one of `u` and `v` is an ancestor of the other.

In Lean: the search is `connDfs G s` of `alg:dfs`. The theorem also says that the search sees
every vertex, that each edge `parent(y) y` of `T` is an edge of `G`, and that `s` is an
ancestor of every vertex, so that `T` is a spanning tree with the root `s`. -/
@[book "prop:conn-dfs-ancestor"]
theorem conn_dfs_no_cross_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n)
    (hG : G.Connected) :
    (∀ v, v ∈ (connDfs G s).seen) ∧
    (∀ y z, (connDfs G s).parent y = some z → G.Adj z y) ∧
    (∀ v, ConnAnc (connDfs G s).parent s v) ∧
    ∀ u v, G.Adj u v →
      ConnAnc (connDfs G s).parent u v ∨ ConnAnc (connDfs G s).parent v u := by
  have hI0 : ConnDfsInv G s ⟨[s], {s}, fun _ => none⟩ := by
    constructor
    · simp
    · simp
    · exact List.IsChain.singleton s
    · simp
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ConnAnc.refl s
    · intro x hx hxs
      exact absurd (by simpa using hx) hxs
    · intro x hx hxs
      exact absurd (by simpa using hx) hxs
  have hm : connDfsMeasure (⟨[s], {s}, fun _ => none⟩ : ConnDfsState n) ≤ 2 * n := by
    simp only [connDfsMeasure, Finset.card_singleton, List.length_singleton]
    have := s.pos
    omega
  obtain ⟨hnil, hI⟩ := connDfsIter_spec G s (2 * n) _ hI0 hm
  have hall : ∀ v, v ∈ (connDfs G s).seen := by
    intro v
    refine conn_mem_of_closed (S := (connDfs G s).seen) ?_ (hG.preconnected s v).some hI.s_seen
    intro x hx y hxy
    exact hI.done_nbr x hx (by rw [hnil]; simp) y hxy
  refine ⟨hall, fun y z h => (hI.par_seen y z h).2.2, fun v => hI.root v (hall v), ?_⟩
  intro u v huv
  exact hI.done_anc u (hall u) (by rw [hnil]; simp) v huv

end DFS

/-! ### Bridges -/

/-- An edge `e` of a graph `G` is a bridge when `G - e` has more components than `G`.

In Lean: the graph has finitely many vertices so that the components can be counted, and `G - e`
is `G.deleteEdges {e}`. `connIsBridge_iff` says that for an edge this is Mathlib's `IsBridge`:
the ends of `e` are not reachable from each other in `G - e`. -/
@[book "def:bridge"]
def ConnIsBridge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧
    Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent

theorem connIsBridge_iff [Finite V] {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ConnIsBridge G e ↔ G.IsBridge e := by
  have hle : G.deleteEdges {e} ≤ G := G.deleteEdges_le _
  have hsurj := ConnectedComponent.surjective_map_ofLE hle
  have hcard := Nat.card_le_card_of_surjective _ hsurj
  constructor
  · rintro ⟨-, hlt⟩
    by_contra hb
    have hinj : Function.Injective (ConnectedComponent.map (Hom.ofLE hle)) := by
      intro c₁ c₂ hc
      induction c₁ using ConnectedComponent.ind with | h x =>
      induction c₂ using ConnectedComponent.ind with | h y =>
      rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hc
      exact ConnectedComponent.eq.2 (hc.reachable_deleteEdges_of_not_isBridge hb)
    have := Nat.card_le_card_of_injective _ hinj
    omega
  · intro hb
    refine ⟨he, lt_of_le_of_ne hcard fun heq => ?_⟩
    have hbij := hsurj.bijective_of_nat_card_le heq.ge
    induction e using Sym2.ind with | h u v =>
    have hadj : G.Adj u v := he
    apply hb
    have := hbij.1 (a₁ := (G.deleteEdges {s(u, v)}).connectedComponentMk u)
      (a₂ := (G.deleteEdges {s(u, v)}).connectedComponentMk v)
      (by rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq]
          exact hadj.reachable)
    exact ConnectedComponent.eq.1 this

/-- An edge `e = uv` is a bridge if and only if no cycle of `G` contains `e`.

In Lean: the graph has finitely many vertices, as in `ConnIsBridge`. -/
@[book "prop:conn-bridge-cycle"]
theorem conn_bridge_iff_no_cycle [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ConnIsBridge G s(u, v) ↔ ∀ (w : V) (p : G.Walk w w), p.IsCycle → s(u, v) ∉ p.edges := by
  rw [connIsBridge_iff h, isBridge_iff_forall_cycle_notMem h]

/-! ### Bipartite graphs and odd cycles -/

/-- A graph is bipartite if and only if it has no cycle of odd length.

In Lean: bipartite is `GphBipartite` of Chapter 9, a partition of the vertices into two sides
such that each edge joins the two sides. The proof uses Mathlib's result that a graph is
bipartite exactly when each closed walk has even length, and `conn_odd_closed_walk`. -/
@[book "thm:bipartite-odd-cycle"]
theorem conn_bipartite_iff_no_odd_cycle (G : SimpleGraph V) :
    GphBipartite G ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ Odd p.length := by
  rw [gphBipartite_iff, isBipartite_iff_forall_walk_even_length]
  constructor
  · intro h u p _ ho
    exact Nat.not_even_iff_odd.mpr ho (h u p)
  · intro h u p
    by_contra hne
    rw [Nat.not_even_iff_odd] at hne
    obtain ⟨w, c, hc, hco, -, -⟩ := conn_odd_closed_walk p hne
    exact h w c hc hco

/-! ### Eulerian trails and Hamiltonian cycles: the definitions -/

/-- An Eulerian trail in a multigraph `G` is a trail that uses each edge of `G` exactly once. A
closed Eulerian trail is an Eulerian circuit.

In Lean: the graph is a simple graph. `connIsEulerian_iff` says that this is Mathlib's
`Walk.IsEulerian`. A closed Eulerian trail is an Eulerian trail `p : G.Walk u u`. -/
@[book "def:eulerian-trail"]
def ConnIsEulerian {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ ∀ e ∈ G.edgeSet, e ∈ p.edges

theorem connIsEulerian_iff [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ConnIsEulerian p ↔ p.IsEulerian :=
  (Walk.isEulerian_iff p).symm

/-- A Hamiltonian cycle of a graph `G` is a cycle that contains every vertex of `G`. A
Hamiltonian path is a path that contains every vertex. A graph with a Hamiltonian cycle is
Hamiltonian.

In Lean: `connIsHamiltonianCycle_iff` and `connIsHamiltonianPath_iff` say that these are
Mathlib's `Walk.IsHamiltonianCycle` and `Walk.IsHamiltonian`. -/
@[book "def:hamiltonian-cycle"]
def ConnIsHamiltonianCycle {G : SimpleGraph V} {u : V} (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ ∀ v, v ∈ p.support

/-- A Hamiltonian path: a path that contains every vertex. -/
def ConnIsHamiltonianPath {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ w, w ∈ p.support

/-- A graph with a Hamiltonian cycle. -/
def ConnHamiltonian (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), ConnIsHamiltonianCycle p

theorem connIsHamiltonianCycle_iff [DecidableEq V] {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    ConnIsHamiltonianCycle p ↔ p.IsHamiltonianCycle :=
  Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.symm

theorem connIsHamiltonianPath_iff [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ConnIsHamiltonianPath p ↔ p.IsHamiltonian :=
  Walk.isHamiltonian_iff_isPath_and_forall_mem_support.symm

/-! ### Hamiltonian cycles and components -/

section HamComp

variable [DecidableEq V]

/-- The component of `G - S` of a vertex `x`, when `x` is not in `S`. -/
def connCompOf (G : SimpleGraph V) (S : Finset V) (x : V) :
    Option (G.induce ((S : Set V)ᶜ)).ConnectedComponent :=
  if h : x ∈ S then none else
    some ((G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨x, by simpa using h⟩)

theorem connCompOf_eq_of_adj {G : SimpleGraph V} {S : Finset V} {x y : V} (hxy : G.Adj x y)
    (hx : x ∉ S) (hy : y ∉ S) : connCompOf G S x = connCompOf G S y := by
  unfold connCompOf
  simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
  exact ConnectedComponent.connectedComponentMk_eq_of_adj (by simpa using hxy)

open scoped Classical in
theorem conn_card_comps_le {G : SimpleGraph V} {S : Finset V} :
    ∀ l : List V, l.IsChain G.Adj → (∀ x, l.getLast? = some x → x ∈ S) →
      (l.filterMap (connCompOf G S)).toFinset.card ≤ (l.filter (· ∈ S)).length ∧
      ∀ x t, l = x :: t → x ∈ S →
        (l.filterMap (connCompOf G S)).toFinset.card + 1 ≤ (l.filter (· ∈ S)).length
  | [], _, _ => ⟨by simp, fun _ _ h => by simp at h⟩
  | x :: t, hc, hl => by
    have hct : t.IsChain G.Adj := hc.tail
    have hlt : ∀ y, t.getLast? = some y → y ∈ S := by
      intro y hy
      apply hl y
      rw [List.getLast?_cons, hy]
      rfl
    by_cases hx : x ∈ S
    · have hf : (x :: t).filterMap (connCompOf G S) = t.filterMap (connCompOf G S) := by
        rw [List.filterMap_cons]
        simp [connCompOf, hx]
      have hg : ((x :: t).filter (· ∈ S)).length = (t.filter (· ∈ S)).length + 1 := by
        simp [hx]
      have ih := (conn_card_comps_le t hct hlt).1
      rw [hf, hg]
      exact ⟨by omega, fun _ _ _ _ => by omega⟩
    · refine ⟨?_, fun y t' h hy => ?_⟩
      swap
      · obtain ⟨rfl, -⟩ := List.cons.inj h
        exact absurd hy hx
      have hg : ((x :: t).filter (· ∈ S)).length = (t.filter (· ∈ S)).length := by
        simp [hx]
      rw [hg]
      cases t with
      | nil => exact absurd (hl x rfl) hx
      | cons y t' =>
        have hf : (x :: y :: t').filterMap (connCompOf G S) =
            (connCompOf G S x).toList ++ (y :: t').filterMap (connCompOf G S) := by
          rw [List.filterMap_cons]
          cases connCompOf G S x <;> rfl
        have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
        have ih := conn_card_comps_le (y :: t') hct hlt
        rw [hf, List.toFinset_append]
        by_cases hy : y ∈ S
        · have h2 := ih.2 y t' rfl hy
          have := Finset.card_union_le (connCompOf G S x).toList.toFinset
            ((y :: t').filterMap (connCompOf G S)).toFinset
          have h3 : (connCompOf G S x).toList.toFinset.card ≤ 1 := by
            cases connCompOf G S x <;> simp
          omega
        · have hsub : (connCompOf G S x).toList.toFinset ⊆
              ((y :: t').filterMap (connCompOf G S)).toFinset := by
            intro c hc'
            rw [List.mem_toFinset, Option.mem_toList] at hc'
            rw [List.mem_toFinset, List.mem_filterMap]
            exact ⟨y, by simp, by rw [← connCompOf_eq_of_adj hxy hx hy]; exact hc'⟩
          rw [Finset.union_eq_right.mpr hsub]
          exact ih.1

omit [DecidableEq V] in
theorem conn_getLast?_support {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    r.support.getLast? = some y := by
  rw [List.getLast?_eq_some_getLast r.support_ne_nil, Walk.getLast_support]

omit [DecidableEq V] in
/-- Let `G` be a Hamiltonian graph and `S` a nonempty set of `k` vertices. Then `G - S`, the
graph without the vertices of `S` and their edges, has at most `k` components.

In Lean: `G - S` is the induced graph `G.induce (↑S)ᶜ` on the vertices outside `S`. -/
@[book "prop:conn-hamilton-components"]
theorem conn_hamilton_components {G : SimpleGraph V} (hG : ConnHamiltonian G) (S : Finset V)
    (hS : S.Nonempty) : Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ S.card := by
  classical
  obtain ⟨a, p, hp⟩ := hG
  rw [connIsHamiltonianCycle_iff] at hp
  obtain ⟨s0, hs0⟩ := hS
  have hq := (Walk.isHamiltonianCycle_rotate (hp.mem_support s0)).mpr hp
  set q := p.rotate s0 (hp.mem_support s0)
  have hnil : ¬ q.Nil := hq.isCycle.not_nil
  set l := q.tail.support with hl
  have hlt : l = q.support.tail := q.support_tail_of_not_nil hnil
  have hnd : l.Nodup := by rw [hlt]; exact hq.isCycle.support_nodup
  have hmem : ∀ v, v ∈ l := by
    intro v
    rw [hlt]
    by_cases hv : v = s0
    · subst hv
      exact Walk.end_mem_tail_support hnil
    · have := hq.mem_support v
      rw [← q.cons_tail_support] at this
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hv
      · exact h
  have key := (conn_card_comps_le (G := G) (S := S) l q.tail.isChain_adj_support (by
    intro x hx
    rw [conn_getLast?_support] at hx
    cases hx
    exact hs0)).1
  have hcount : (l.filter (· ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext x
    simp [hmem x]
  rw [hcount] at key
  refine le_trans ?_ key
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_surjective (fun c => c.1) ?_
  intro C
  refine ConnectedComponent.ind (fun x => ?_) C
  refine ⟨⟨_, ?_⟩, rfl⟩
  change (G.induce ((S : Set V)ᶜ)).connectedComponentMk x ∈ _
  rw [List.mem_toFinset, List.mem_filterMap]
  refine ⟨x.1, hmem x.1, ?_⟩
  have hx : x.1 ∉ S := by
    have := x.2
    rwa [Set.mem_compl_iff, Finset.mem_coe] at this
  simp [connCompOf, hx]

end HamComp

/-! ### Dirac's theorem -/

theorem conn_exists_max {α : Type*} (P : α → Prop) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x, P x → f x ≤ B) (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  classical
  obtain ⟨x, hx, hfx⟩ : ∃ x, P x ∧ f x = Nat.findGreatest (fun m => ∃ x, P x ∧ f x = m) B := by
    obtain ⟨x0, hx0⟩ := h
    exact Nat.findGreatest_spec (P := fun m => ∃ x, P x ∧ f x = m) (hB x0 hx0) ⟨x0, hx0, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hfx]
  exact Nat.le_findGreatest (hB y hy) ⟨y, hy, rfl⟩

theorem conn_path_length_one {G : SimpleGraph V} {w u : V} {p : G.Walk w u} (hp : p.IsPath)
    (h : s(u, w) ∈ p.edges) : p.length = 1 := by
  rw [hp.mk_end_mem_edges_iff] at h
  obtain ⟨hw, hnil⟩ := h
  have h0 : p.getVert 0 = w := Walk.getVert_zero _
  have hinj := hp.getVert_injOn (show 0 ∈ {i | i ≤ p.length} by simp)
    (show p.length - 1 ∈ {i | i ≤ p.length} by simp) (by rw [h0]; exact hw)
  have hpos : 0 < p.length := by
    rw [← Walk.not_nil_iff_lt_length]
    exact hnil
  omega

section Dirac

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If two vertices `x ≠ y` have degrees with sum at least `n`, then they are adjacent or have a
common neighbour. -/
theorem conn_adj_or_common {x y : V} (hxy : x ≠ y)
    (hd : Fintype.card V ≤ G.degree x + G.degree y) :
    G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj y z := by
  classical
  by_cases h : G.Adj x y
  · exact Or.inl h
  right
  have hx : G.neighborFinset x ⊆ (univ.erase x).erase y := by
    intro z hz
    rw [mem_neighborFinset] at hz
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun h' => h (h' ▸ hz), G.ne_of_adj hz |>.symm⟩
  have hy : G.neighborFinset y ⊆ (univ.erase x).erase y := by
    intro z hz
    rw [mem_neighborFinset] at hz
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨G.ne_of_adj hz |>.symm, fun h' => h (h' ▸ hz.symm)⟩
  have hc : ((univ.erase x).erase y).card < (G.neighborFinset x).card +
      (G.neighborFinset y).card := by
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (by simp [hxy.symm]), Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hx hy hc
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
  exact ⟨z, hz⟩

/-- Let `G` be a graph with `n ≥ 3` vertices and `δ(G) ≥ n/2`. Then `G` is Hamiltonian.

In Lean: `δ(G)` is Mathlib's `G.minDegree`, and the condition `δ(G) ≥ n/2` is written
`n ≤ 2 δ(G)`. The proof takes a longest path, closes it to a cycle through all its vertices,
and shows that the cycle meets every vertex. -/
@[book "thm:dirac"]
theorem conn_dirac (h3 : 3 ≤ Fintype.card V) (hδ : Fintype.card V ≤ 2 * G.minDegree) :
    ConnHamiltonian G := by
  classical
  set N := Fintype.card V with hN
  have hdeg : ∀ v, N ≤ 2 * G.degree v := fun v => by
    have := G.minDegree_le_degree v
    omega
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, ⟨hl0, hlnd, hlc⟩, hmax⟩ := conn_exists_max
    (fun l : List V => l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj) List.length N
    (fun l hl => hl.2.1.length_le_card) ⟨[v0], by simp, by simp, List.isChain_singleton v0⟩
  -- the neighbours of the first vertex of a longest path lie on it
  have hhead : ∀ x t, (x :: t).Nodup → (x :: t).IsChain G.Adj →
      l.length ≤ (x :: t).length → ∀ y, G.Adj x y → y ∈ x :: t := by
    intro x t hnd hc hlen y hy
    by_contra hyn
    have := hmax (y :: x :: t) ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hyn, hnd⟩,
      List.isChain_cons_cons.mpr ⟨hy.symm, hc⟩⟩
    simp only [List.length_cons] at this hlen
    omega
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl0
  set l := x :: t with hl
  set k := t.length with hk
  have hlen : l.length = k + 1 := rfl
  have hkN : k + 1 ≤ N := hlnd.length_le_card
  have hchain : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i + 1] :=
    List.isChain_iff_getElem.mp hlc
  have hN0 : ∀ y, G.Adj l[0] y → y ∈ l := fun y hy =>
    hhead x t hlnd hlc le_rfl y hy
  have hNk : ∀ y, G.Adj l[k] y → y ∈ l := by
    intro y hy
    obtain ⟨x', t', hr⟩ := List.exists_cons_of_ne_nil (by simp : l.reverse ≠ [])
    have hx' : l[k] = x' := by
      have h1 : l.reverse.head? = some x' := by rw [hr]; rfl
      rw [List.head?_reverse, List.getLast?_eq_getElem?] at h1
      simp only [hlen, Nat.add_sub_cancel, List.getElem?_eq_some_iff] at h1
      obtain ⟨_, h2⟩ := h1
      exact h2
    have hrc : l.reverse.IsChain G.Adj := by
      rw [List.isChain_reverse]
      exact hlc.imp fun a b h => h.symm
    rw [← List.mem_reverse, hr]
    rw [hx'] at hy
    exact hhead x' t' (hr ▸ List.nodup_reverse.mpr hlnd) (hr ▸ hrc)
      (by rw [← hr, List.length_reverse]) y hy
  set f : ℕ → V := fun i => l[i]?.getD x with hfdef
  have hf : ∀ i (h : i < l.length), f i = l[i] := fun i h => by
    simp only [hfdef, List.getElem?_eq_getElem h, Option.getD_some]
  have hf0 : f 0 = l[0] := hf 0 (by rw [hlen]; omega)
  have hfk : f k = l[k] := hf k (by omega)
  have hA : G.degree (f 0) ≤ ((range k).filter fun i => G.Adj (f 0) (f (i + 1))).card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card (t := ((range k).filter
      fun i => G.Adj (f 0) (f (i + 1))).image fun i => f (i + 1)) ?_) Finset.card_image_le
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hN0 _ (hf0 ▸ hy))
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hf0] at hy
      exact G.irrefl hy
    rw [Finset.mem_image]
    refine ⟨j - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (by omega), hf j hj]
      exact ⟨by omega, hy⟩
    · rw [Nat.sub_add_cancel (by omega), hf j hj]
  have hB : G.degree (f k) ≤ ((range k).filter fun i => G.Adj (f i) (f k)).card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card (t := ((range k).filter
      fun i => G.Adj (f i) (f k)).image f) ?_) Finset.card_image_le
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hNk _ (hfk ▸ hy))
    have hjk : j ≠ k := by
      rintro rfl
      rw [hfk] at hy
      exact G.irrefl hy
    rw [Finset.mem_image]
    refine ⟨j, ?_, hf j hj⟩
    rw [Finset.mem_filter, Finset.mem_range, hf j hj]
    exact ⟨by omega, hy.symm⟩
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := range k) (t := (range k).filter fun i => G.Adj (f 0) (f (i + 1)))
    (u := (range k).filter fun i => G.Adj (f i) (f k)) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (by
      rw [Finset.card_range]
      have := hdeg (f 0)
      have := hdeg (f k)
      omega)
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨⟨hik, hi1⟩, -, hi2⟩ := hi
  have hlast1 : (l.take (i + 1)).getLast? = some (f i) := by
    rw [List.getLast?_eq_getElem?, hf i (by omega)]
    simp only [List.length_take, List.getElem?_take]
    rw [show min (i + 1) l.length - 1 = i by omega]
    simp [show i < i + 1 by omega]
  have hhead2 : (l.drop (i + 1)).reverse.head? = some (f k) := by
    rw [List.head?_reverse, List.getLast?_eq_getElem?, hfk]
    simp only [List.length_drop, List.getElem?_drop]
    rw [show i + 1 + (l.length - (i + 1) - 1) = k by omega]
    simp
  -- the cycle through the vertices of the path
  set c := l.take (i + 1) ++ (l.drop (i + 1)).reverse with hc
  have hperm : c.Perm l := by
    have := (List.reverse_perm (l.drop (i + 1))).append_left (l.take (i + 1))
    rwa [List.take_append_drop] at this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hclen : c.length = k + 1 := hperm.length_eq
  have hcc : c.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hlc.take _, ?_, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlc.drop _).imp fun a b h => h.symm
    · intro a ha b hb
      rw [hlast1, Option.mem_def, Option.some.injEq] at ha
      rw [hhead2, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb]
      exact hi2
  have hchead : c.head? = some (f 0) := by
    rw [hc, List.head?_append, List.head?_take, hf0]
    simp [hl]
  have hclast : c.getLast? = some (f (i + 1)) := by
    rw [hc, List.getLast?_append, List.getLast?_reverse, List.head?_drop, hf (i + 1) (by omega)]
    simp
  have hc0 : c ≠ [] := by
    intro h
    rw [h] at hclen
    simp at hclen
  have hcl : ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b := by
    intro a ha b hb
    rw [hclast, Option.mem_def, Option.some.injEq] at ha
    rw [hchead, Option.mem_def, Option.some.injEq] at hb
    rw [← ha, ← hb]
    exact hi1.symm
  have hcN : N ≤ c.length := by
    by_contra hlt
    rw [not_le] at hlt
    -- a vertex outside the cycle with a neighbour on the cycle
    obtain ⟨z, hz⟩ : ∃ z, z ∉ c := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have : (univ : Finset V) ⊆ c.toFinset := fun v _ => List.mem_toFinset.mpr (hall v)
      have := (Finset.card_le_card this).trans (List.toFinset_card_le c)
      rw [Finset.card_univ] at this
      omega
    have hy0 : f 0 ∈ c := List.mem_of_mem_head? hchead
    obtain ⟨x1, hx1, y1, hy1, hxy1⟩ : ∃ x1, x1 ∉ c ∧ ∃ y1, y1 ∈ c ∧ G.Adj x1 y1 := by
      have hzy : z ≠ f 0 := fun h => hz (h ▸ hy0)
      rcases conn_adj_or_common (G := G) hzy (by have := hdeg z; have := hdeg (f 0); omega) with
        h | ⟨w, hzw, hyw⟩
      · exact ⟨z, hz, f 0, hy0, h⟩
      · by_cases hw : w ∈ c
        · exact ⟨z, hz, w, hw, hzw⟩
        · exact ⟨w, hw, f 0, hy0, hyw.symm⟩
    obtain ⟨s', t', hst⟩ := List.append_of_mem hy1
    have hp2 : ((y1 :: t') ++ s').Perm c := by
      rw [hst]
      exact List.perm_append_comm
    have hc' := hcc
    rw [hst, List.isChain_append] at hc'
    obtain ⟨hcs, hct, -⟩ := hc'
    have hnew : (x1 :: ((y1 :: t') ++ s')).IsChain G.Adj := by
      rw [List.cons_append, List.isChain_cons_cons, ← List.cons_append]
      refine ⟨hxy1, ?_⟩
      rw [List.isChain_append]
      refine ⟨hct, hcs, ?_⟩
      intro a ha b hb
      apply hcl
      · rw [hst, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        exact ha
      · rw [hst, List.head?_append]
        rw [Option.mem_def] at hb ⊢
        rw [hb]
        rfl
    have := hmax _ ⟨List.cons_ne_nil _ _,
      List.nodup_cons.mpr ⟨fun h => hx1 (hp2.mem_iff.mp h), hp2.nodup_iff.mpr hcnd⟩, hnew⟩
    rw [List.length_cons, hp2.length_eq, hclen, hlen] at this
    omega
  have hcN' : c.length = N := le_antisymm (hcnd.length_le_card) hcN
  have hall : ∀ v, v ∈ c := by
    intro v
    have : c.toFinset = univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hcnd]; exact hcN')
    rw [← List.mem_toFinset, this]
    exact mem_univ v
  -- the Hamiltonian cycle as a walk
  have hadj : G.Adj (c.head hc0) (c.getLast hc0) :=
    (hcl _ (List.getLast?_eq_some_getLast hc0) _ (List.head?_eq_some_head hc0)).symm
  let w := Walk.ofSupport c hc0 hcc
  have hws : w.support = c := Walk.support_ofSupport hc0 hcc
  have hwp : w.reverse.IsPath := by
    rw [Walk.isPath_reverse_iff, Walk.isPath_def, hws]
    exact hcnd
  refine ⟨c.head hc0, Walk.cons hadj w.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hwp, fun hm => ?_⟩
    have := conn_path_length_one hwp hm
    rw [Walk.length_reverse, Walk.length_ofSupport] at this
    omega
  · intro v
    rw [Walk.support_cons, Walk.support_reverse, hws]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (hall v))

end Dirac


/-! ### Euler's theorem -/

theorem conn_free_edge_aux {G : SimpleGraph V} {a v : V} (p : G.Walk a v) {x y : V}
    (hxy : G.Adj x y) (hne : s(x, y) ∉ p.edges) :
    ∀ {z : V} (_ : G.Walk z x), z ∈ p.support →
      ∃ w ∈ p.support, ∃ y', G.Adj w y' ∧ s(w, y') ∉ p.edges
  | _, .nil, hz => ⟨_, hz, y, hxy, hne⟩
  | z, .cons (v := z') h q, hz => by
    by_cases hm : s(z, z') ∈ p.edges
    · exact conn_free_edge_aux p hxy hne q (p.snd_mem_support_of_mem_edges hm)
    · exact ⟨_, hz, _, h, hm⟩

theorem conn_splice_trail [DecidableEq V] {G : SimpleGraph V} {a v w : V} (p : G.Walk a v)
    (hp : p.IsTrail) (hw : w ∈ p.support) (c : G.Walk w w) (hc : c.IsTrail)
    (hdis : ∀ e ∈ c.edges, e ∉ p.edges) :
    ((p.takeUntil w hw).append (c.append (p.dropUntil w hw))).IsTrail ∧
      ((p.takeUntil w hw).append (c.append (p.dropUntil w hw))).length =
        p.length + c.length := by
  have hpe : p.edges = (p.takeUntil w hw).edges ++ (p.dropUntil w hw).edges := by
    rw [← Walk.edges_append, Walk.take_spec]
  have hpl : p.length = (p.takeUntil w hw).length + (p.dropUntil w hw).length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hnd := hp.edges_nodup
  rw [hpe, List.nodup_append] at hnd
  obtain ⟨h1, h2, h3⟩ := hnd
  have hcn := hc.edges_nodup
  refine ⟨?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_append, List.nodup_append,
      List.nodup_append]
    refine ⟨h1, ⟨hcn, h2, ?_⟩, ?_⟩
    · intro e he e' he' hee
      subst hee
      exact hdis e he (by rw [hpe]; exact List.mem_append_right _ he')
    · intro e he e' he' hee
      subst hee
      rcases List.mem_append.mp he' with h | h
      · exact hdis e h (by rw [hpe]; exact List.mem_append_left _ he)
      · exact h3 e he e h rfl
  · rw [Walk.length_append, Walk.length_append, hpl]
    omega

section Euler

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of edges at `x` that are not in `F`. -/
def connFreeDeg (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) (x : V) : ℕ :=
  #{e ∈ G.edgeFinset | x ∈ e ∧ e ∉ F}

omit [Fintype V] [DecidableRel G.Adj] in
theorem conn_countP_eq {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    p.edges.countP (fun e => x ∈ e) = #{e ∈ p.edges.toFinset | x ∈ e} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
  congr 1
  ext e
  simp

theorem conn_degree_eq {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    G.degree x = p.edges.countP (fun e => x ∈ e) + connFreeDeg G p.edges.toFinset x := by
  rw [conn_countP_eq p hp, connFreeDeg, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter]
  conv_lhs => rw [← card_filter_add_card_filter_not (s := {e ∈ G.edgeFinset | x ∈ e})
    (fun e => e ∈ p.edges.toFinset), filter_filter, filter_filter]
  congr 1
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_edgeFinset, List.mem_toFinset]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨p.edges_subset_edgeSet h2, h1, h2⟩

theorem conn_countP_eq_free {w v : V} (F : Finset (Sym2 V)) (q : G.Walk w v) (hq : q.IsTrail)
    (hF : ∀ e ∈ q.edges, e ∉ F) (x : V)
    (hx : ∀ y, G.Adj x y → s(x, y) ∈ q.edges ∨ s(x, y) ∈ F) :
    q.edges.countP (fun e => x ∈ e) = connFreeDeg G F x := by
  rw [conn_countP_eq q hq, connFreeDeg]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_edgeFinset, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.edges_subset_edgeSet h1, h2, hF e h1⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h2
    rcases hx y h1 with h | h
    · exact ⟨h, h2⟩
    · exact absurd h h3

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A longest trail from `w` that uses no edge of `F`: each edge at its end that is not in `F`
is on the trail. -/
theorem conn_exists_max_trail [Finite V] (F : Finset (Sym2 V)) (w : V) :
    ∃ (v : V) (p : G.Walk w v), p.IsTrail ∧ (∀ e ∈ p.edges, e ∉ F) ∧
      (∀ (v' : V) (q : G.Walk w v'), q.IsTrail → (∀ e ∈ q.edges, e ∉ F) →
        q.length ≤ p.length) ∧
      ∀ y, G.Adj v y → s(v, y) ∈ p.edges ∨ s(v, y) ∈ F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨v, p⟩, ⟨hp, hF⟩, hmax⟩ := conn_exists_max
    (fun q : Σ v, G.Walk w v => q.2.IsTrail ∧ ∀ e ∈ q.2.edges, e ∉ F)
    (fun q => q.2.length) G.edgeFinset.card (fun q hq => hq.1.length_le_card_edgeFinset)
    ⟨⟨w, Walk.nil⟩, by simp, by simp⟩
  refine ⟨v, p, hp, hF, fun v' q hq hqF => hmax ⟨v', q⟩ ⟨hq, hqF⟩, fun y hy => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have := hmax ⟨y, p.concat hy⟩ ⟨hp.concat hy hc.1, by
    intro e he
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append] at he
    rcases he with he | he
    · exact hF e he
    · rw [List.mem_singleton] at he
      rw [he]
      exact hc.2⟩
  simp only [Walk.length_concat] at this
  omega

/-- If each vertex has an even number of edges outside `F`, and `w` has an edge outside `F`,
then there is a closed trail at `w` of positive length that uses no edge of `F`. -/
theorem conn_closed_trail (F : Finset (Sym2 V)) (heven : ∀ x, Even (connFreeDeg G F x))
    {w y0 : V} (hy0 : G.Adj w y0) (hF0 : s(w, y0) ∉ F) :
    ∃ c : G.Walk w w, c.IsTrail ∧ (∀ e ∈ c.edges, e ∉ F) ∧ 0 < c.length := by
  obtain ⟨v, q, hq, hqF, -, hsat⟩ := conn_exists_max_trail (G := G) F w
  by_cases hvw : v = w
  · subst hvw
    refine ⟨q, hq, hqF, ?_⟩
    rcases hsat y0 hy0 with h | h
    · rw [← Walk.length_edges]
      exact List.length_pos_of_mem h
    · exact absurd h hF0
  · exfalso
    have hc := conn_countP_eq_free F q hq hqF v hsat
    have hodd := (hq.even_countP_edges_iff v).not.mpr (by
      intro h
      exact (h (Ne.symm hvw)).2 rfl)
    rw [hc] at hodd
    exact hodd (heven v)

/-- A longest trail from `a` whose unused edges have even degrees at every vertex is an
Eulerian trail, when `G` is connected. -/
theorem conn_max_trail_isEulerian (hG : G.Connected) {a v : V} (p : G.Walk a v)
    (hp : p.IsTrail)
    (hmax : ∀ (v' : V) (q : G.Walk a v'), q.IsTrail → q.length ≤ p.length)
    (heven : ∀ x, Even (connFreeDeg G p.edges.toFinset x)) : p.IsEulerian := by
  rw [Walk.isEulerian_iff]
  refine ⟨hp, ?_⟩
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨e, he, hnot⟩ := hne
  induction e using Sym2.ind with
  | h x y =>
  obtain ⟨w, hw, y', hwy, hwn⟩ :=
    conn_free_edge_aux p (x := x) (y := y) he hnot (hG.preconnected a x).some p.start_mem_support
  obtain ⟨c, hc, hcF, hcpos⟩ := conn_closed_trail (G := G) p.edges.toFinset heven hwy
    (by rw [List.mem_toFinset]; exact hwn)
  obtain ⟨ht, hl⟩ := conn_splice_trail p hp hw c hc (fun e he' h => hcF e he' (by
    rw [List.mem_toFinset]; exact h))
  have := hmax v _ ht
  omega

/-- Let `G` be a connected multigraph with at least one edge.

1. `G` has an Eulerian circuit if and only if every vertex of `G` has an even degree.
2. `G` has an Eulerian trail that is not closed if and only if exactly two vertices of `G`
have an odd degree. Each such trail starts at one of the two and ends at the other.

In Lean: `G` is a simple graph with finitely many vertices. The theorem also holds without an edge,
so the hypothesis "at least one edge" is not used. An Eulerian trail is Mathlib's `Walk.IsEulerian`.
The third part says that the vertices of odd degree are exactly the two ends of an Eulerian trail
that is not closed.

Partial: The case of a multigraph, which is the case of the chapter, is left out. -/
theorem conn_euler (hG : G.Connected) :
    ((∃ (u : V) (p : G.Walk u u), p.IsEulerian) ↔ ∀ v, Even (G.degree v)) ∧
    ((∃ (u v : V) (p : G.Walk u v), u ≠ v ∧ p.IsEulerian) ↔
      #{v | Odd (G.degree v)} = 2) ∧
    ∀ (u v : V) (p : G.Walk u v), u ≠ v → p.IsEulerian →
      ({v' | Odd (G.degree v')} : Finset V) = {u, v} := by
  have hends : ∀ (u v : V) (p : G.Walk u v), u ≠ v → p.IsEulerian →
      ({v' | Odd (G.degree v')} : Finset V) = {u, v} := by
    intro u v p huv hp
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← Nat.not_even_iff_odd, hp.even_degree_iff]
    constructor
    · intro h
      by_contra hx
      rw [not_or] at hx
      exact h fun _ => hx
    · rintro (rfl | rfl) h
      · exact (h huv).1 rfl
      · exact (h huv).2 rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hends⟩
  · rintro ⟨u, p, hp⟩ v
    rw [hp.even_degree_iff]
    intro h
    exact absurd rfl h
  · intro heven
    obtain ⟨a⟩ := hG.nonempty
    obtain ⟨v, p, hp, -, hmax, hsat⟩ := conn_exists_max_trail (G := G) ∅ a
    have hsat' : ∀ y, G.Adj v y → s(v, y) ∈ p.edges ∨ s(v, y) ∈ (∅ : Finset (Sym2 V)) :=
      hsat
    by_cases hva : v = a
    · subst hva
      refine ⟨v, p, conn_max_trail_isEulerian hG p hp
        (fun v' q hq => hmax v' q hq (by simp)) fun x => ?_⟩
      have h1 := conn_degree_eq p hp x
      have h2 := (hp.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
      have h3 := heven x
      rw [h1, Nat.even_add] at h3
      exact h3.mp h2
    · exfalso
      have hc := conn_countP_eq_free ∅ p hp (by simp) v hsat'
      have hd : connFreeDeg G ∅ v = G.degree v := by
        rw [connFreeDeg, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
        simp
      have hodd := (hp.even_countP_edges_iff v).not.mpr (fun h => (h (Ne.symm hva)).2 rfl)
      rw [hc, hd] at hodd
      exact hodd (heven v)
  · rintro ⟨u, v, p, huv, hp⟩
    rw [hends u v p huv hp]
    exact Finset.card_pair huv
  · intro h2
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp h2
    have hodd : ∀ x, Odd (G.degree x) ↔ x = a ∨ x = b := by
      intro x
      have := congrArg (x ∈ ·) hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, eq_iff_iff] at this
      exact this
    obtain ⟨v, p, hp, -, hmax, hsat⟩ := conn_exists_max_trail (G := G) ∅ a
    have hsat' : ∀ y, G.Adj v y → s(v, y) ∈ p.edges ∨ s(v, y) ∈ (∅ : Finset (Sym2 V)) :=
      hsat
    have hc := conn_countP_eq_free ∅ p hp (by simp) v hsat'
    have hd : connFreeDeg G ∅ v = G.degree v := by
      rw [connFreeDeg, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
      simp
    have hva : a ≠ v := by
      rintro rfl
      have h1 := (hp.even_countP_edges_iff a).mpr (fun h => absurd rfl h)
      rw [hc, hd] at h1
      exact Nat.not_even_iff_odd.mpr ((hodd a).mpr (Or.inl rfl)) h1
    have hvodd : Odd (G.degree v) := by
      have h1 := (hp.even_countP_edges_iff v).not.mpr (fun h => (h hva).2 rfl)
      rw [hc, hd, Nat.not_even_iff_odd] at h1
      exact h1
    have hvb : v = b := by
      rcases (hodd v).mp hvodd with h | h
      · exact absurd h.symm hva
      · exact h
    refine ⟨a, v, p, hva, conn_max_trail_isEulerian hG p hp
      (fun v' q hq => hmax v' q hq (by simp)) fun x => ?_⟩
    have h1 := conn_degree_eq p hp x
    have h2 := hp.even_countP_edges_iff x
    by_cases hx : x = a ∨ x = v
    · have hxo : Odd (G.degree x) := by
        rw [hodd]
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (h.trans hvb)
      have hce : ¬ Even (p.edges.countP fun e => x ∈ e) := by
        rw [h2]
        intro h
        rcases hx with rfl | rfl
        · exact (h hva).1 rfl
        · exact (h hva).2 rfl
      rw [← Nat.not_even_iff_odd, h1, Nat.even_add] at hxo
      by_contra hf
      exact hxo ⟨fun h => absurd h hce, fun h => absurd h hf⟩
    · have hxe : Even (G.degree x) := by
        rw [← Nat.not_odd_iff_even, hodd]
        rw [not_or] at hx ⊢
        exact ⟨hx.1, fun h => hx.2 (h.trans hvb.symm)⟩
      have hce : Even (p.edges.countP fun e => x ∈ e) := by
        rw [h2]
        intro _
        rw [not_or] at hx
        exact hx
      rw [h1, Nat.even_add] at hxe
      exact hxe.mp hce

end Euler

/-! ### Hierholzer's algorithm -/

/-- One step of Hierholzer's algorithm. The state is a stack of vertices, the circuit built so
far, and the set of used edges. If the top `u` of the stack has an unused edge `uv`, then `v` is
pushed and `uv` is marked as used. Otherwise `u` is moved from the stack to the circuit. -/
def connHierStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) × List (Fin n) × Finset (Sym2 (Fin n)) →
      List (Fin n) × List (Fin n) × Finset (Sym2 (Fin n))
  | ([], c, used) => ([], c, used)
  | (u :: rest, c, used) =>
    match (List.finRange n).find? (fun v => decide (G.Adj u v ∧ s(u, v) ∉ used)) with
    | some v => (v :: u :: rest, c, insert s(u, v) used)
    | none => (rest, u :: c, used)

/-- Run `k` steps of Hierholzer's algorithm. -/
def connHierIter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List (Fin n) × List (Fin n) × Finset (Sym2 (Fin n)) →
      List (Fin n) × List (Fin n) × Finset (Sym2 (Fin n))
  | 0, st => st
  | k + 1, st => connHierIter G k (connHierStep G st)

/-- Hierholzer's algorithm. Input: a connected multigraph `G` in which every vertex has an
even degree, and a start vertex `v`. Push `v` on a stack. While the stack is not empty, let `u`
be the top. If `u` has an unused edge `uw`, mark it as used and push `w`. Otherwise pop `u` and
put it at the front of the circuit. Output the circuit.

In Lean: `G` is a simple graph on `Fin n`, and the algorithm is a function that runs with a
fixed number of steps. Each edge is pushed once and each vertex on the stack is popped once, so
`2 * n * n + 2` steps are sufficient. This tie gives the algorithm only. Its correctness is the
theorem `conn_euler` (`thm:euler-trail`); the example below checks it on a triangle. -/
@[book "alg:hierholzer"]
def connHierholzer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    List (Fin n) :=
  (connHierIter G (2 * n * n + 2) ([v], [], ∅)).2.1

example : connHierholzer (⊤ : SimpleGraph (Fin 3)) 0 = [0, 1, 2, 0] := by
  decide

end Math3.D1
