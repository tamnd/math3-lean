/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D12 Chapter 6: graph algorithms

This module states and proves results of Chapter 6 of the volume D12.

* Directed graphs as Mathlib's `Digraph`, out-degrees and in-degrees, and reachability.
* Acyclic graphs and topological orders, and the theorem that a finite graph has a
  topological order exactly when it is acyclic.
* Strong components as the classes of mutual reachability, and the component graph, which is
  acyclic.
* Walks with weights, the shortest-path weight `δ(u, v)` and negative cycles.
* Relaxation, and the invariant that each finite estimate is the weight of a walk.
* Reweighting by a potential, as in Johnson's algorithm.
* Difference constraints: a system with a solution has no negative cycle.

Not stated here: depth-first search with its discovery and finish times, the parenthesis
lemma, the white-path theorem, back arcs and cycles, Kahn's algorithm, the algorithm of
Kosaraju and Sharir, and the algorithms of Bellman and Ford and of Floyd and Warshall.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset

variable {V : Type*}

/-! ### Directed graphs -/

/-- A directed graph `G = (V, E)` is a finite set `V` of vertices and a set `E` of ordered
pairs `(u, v)` of different vertices, the arcs. The arc `(u, v)` leaves its tail `u` and
enters its head `v`. The out-degree `d⁺(u)` is the number of arcs that leave `u`, and the
in-degree `d⁻(v)` is the number of arcs that enter `v`. A directed walk from `u` to `v` is a
sequence of vertices `u = v_0, v_1, ..., v_k = v` in which each `(v_{i-1}, v_i)` is an arc.
The vertex `v` is reachable from `u` if there is a directed walk from `u` to `v`.

In Lean: a graph is Mathlib's `Digraph V` on a finite type `V`, with no arc from a vertex to
itself (`GraIsDigraph`). `graOutDeg` and `graInDeg` are the degrees, and `GraReach` is
reachability, the reflexive transitive closure of the arcs. -/
@[book "def:gra-digraph"]
def GraIsDigraph (G : Digraph V) : Prop := ∀ v, ¬ G.Adj v v

/-- The out-degree `d⁺(u)`: the number of arcs that leave `u`. -/
@[book "def:gra-digraph"]
def graOutDeg [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  #{v | G.Adj u v}

/-- The in-degree `d⁻(v)`: the number of arcs that enter `v`. -/
@[book "def:gra-digraph"]
def graInDeg [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  #{u | G.Adj u v}

/-- `v` is reachable from `u`: there is a directed walk from `u` to `v`, of length `0` or
more. -/
@[book "def:gra-digraph"]
def GraReach (G : Digraph V) (u v : V) : Prop := Relation.ReflTransGen G.Adj u v

/-! ### Topological orders -/

/-- A directed graph is acyclic if it has no directed cycle. A topological order of a
directed graph is a list `v_1, v_2, ..., v_n` of all its vertices, each once, such that every
arc `(v_i, v_j)` has `i < j`.

In Lean: `GraAcyclic G` says that there is no closed directed walk of length at least `1`;
each such walk contains a directed cycle, so this is the same as no directed cycle. A
topological order is a bijection `σ` from the vertices to `{0, 1, ..., n - 1}`, with `σ v`
the place of `v` in the list (`GraIsTopOrder`). -/
@[book "def:gra-topological"]
def GraAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- A topological order: each arc `(u, v)` has `σ u < σ v`. -/
@[book "def:gra-topological"]
def GraIsTopOrder [Fintype V] (G : Digraph V) (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ u v, G.Adj u v → σ u < σ v

/-- A directed graph has a topological order exactly when it is acyclic. In a depth-first
search of an acyclic graph, every arc `(u, v)` has `f(v) < f(u)`. So the vertices in
decreasing order of finish time form a topological order, and it is found in `O(n + m)`
steps.

In Lean: the first sentence. The order of the proof puts the vertices by the number of
vertices that reach them, and not by finish times.

Partial: The order of a depth-first search by finish times, and the bound of `O(n + m)` steps, are
left out. -/
theorem gra_topological_sort [Fintype V] (G : Digraph V) :
    (∃ σ, GraIsTopOrder G σ) ↔ GraAcyclic G := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ v hv
    have key : ∀ a b, Relation.TransGen G.Adj a b → σ a < σ b := by
      intro a b hab
      induction hab with
      | single h => exact hσ _ _ h
      | tail _ hbc ih => exact ih.trans (hσ _ _ hbc)
    exact lt_irrefl _ (key v v hv)
  · intro hacyc
    set n := Fintype.card V
    let e := Fintype.equivFin V
    let h : V → ℕ := fun v => #{u | Relation.TransGen G.Adj u v}
    let f : V → ℕ := fun v => h v * n + (e v : ℕ)
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hu : f u % n = e u := by
        change (h u * n + (e u : ℕ)) % n = e u
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e u).isLt]
      have hv : f v % n = e v := by
        change (h v * n + (e v : ℕ)) % n = e v
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e v).isLt]
      exact e.injective (Fin.ext (by rw [← hu, ← hv, huv]))
    have hf_arc : ∀ u v, G.Adj u v → f u < f v := by
      intro u v huv
      have hsub : (Finset.univ.filter fun w => Relation.TransGen G.Adj w u) ⊂
          Finset.univ.filter fun w => Relation.TransGen G.Adj w v := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨u, by simpa using Relation.TransGen.single huv, by simpa using hacyc u⟩
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hw.tail huv
      have hlt : h u + 1 ≤ h v := Finset.card_lt_card hsub
      have hm := Nat.mul_le_mul_right n hlt
      rw [add_mul, one_mul] at hm
      have := (e u).isLt
      change h u * n + (e u : ℕ) < h v * n + (e v : ℕ)
      omega
    let rank : V → ℕ := fun v => #{w | f w < f v}
    have hrank_lt : ∀ u v, f u < f v → rank u < rank v := by
      intro u v huv
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u, by simpa using huv, by simp⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.trans huv
    have hrank_n : ∀ v, rank v < n := by
      intro v
      calc rank v < #(Finset.univ : Finset V) := by
            apply Finset.card_lt_card
            rw [Finset.filter_ssubset]
            exact ⟨v, Finset.mem_univ v, lt_irrefl _⟩
        _ = n := Finset.card_univ
    let σf : V → Fin n := fun v => ⟨rank v, hrank_n v⟩
    have hσ_inj : Function.Injective σf := by
      intro u v huv
      have huv' : rank u = rank v := congrArg Fin.val huv
      by_contra hne
      rcases lt_or_gt_of_ne (hf_inj.ne hne) with hlt | hlt
      · exact absurd huv' (hrank_lt u v hlt).ne
      · exact absurd huv' (hrank_lt v u hlt).ne'
    have hbij : Function.Bijective σf :=
      (Fintype.bijective_iff_injective_and_card σf).2 ⟨hσ_inj, by simp [n]⟩
    refine ⟨Equiv.ofBijective σf hbij, fun u v huv => ?_⟩
    change σf u < σf v
    exact hrank_lt u v (hf_arc u v huv)

/-! ### Strong components -/

/-- Two vertices `u` and `v` of a directed graph are mutually reachable, written `u ↔ v`, if
`u` reaches `v` and `v` reaches `u`. The strong components of the graph are the classes of
the relation `↔`. The graph is strongly connected if it has only one strong component.

In Lean: `GraMutual`, the setoid `graStrongSetoid` whose classes are the strong components,
and `GraStronglyConnected`. -/
@[book "def:gra-strong-component"]
def GraMutual (G : Digraph V) (u v : V) : Prop := GraReach G u v ∧ GraReach G v u

theorem graMutual_equivalence (G : Digraph V) : Equivalence (GraMutual G) where
  refl _ := ⟨.refl, .refl⟩
  symm h := ⟨h.2, h.1⟩
  trans h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

/-- The setoid of mutual reachability. Its classes are the strong components. -/
@[book "def:gra-strong-component"]
def graStrongSetoid (G : Digraph V) : Setoid V := ⟨GraMutual G, graMutual_equivalence G⟩

/-- A graph is strongly connected when any two vertices are mutually reachable. -/
@[book "def:gra-strong-component"]
def GraStronglyConnected (G : Digraph V) : Prop := ∀ u v, GraMutual G u v

/-- The arcs of the component graph: an arc `(C, C')` when `C ≠ C'` and some arc of `G` goes
from `C` to `C'`. -/
def GraCompArc (G : Digraph V) (C D : Quotient (graStrongSetoid G)) : Prop :=
  C ≠ D ∧ ∃ u v, (⟦u⟧ : Quotient (graStrongSetoid G)) = C ∧ ⟦v⟧ = D ∧ G.Adj u v

theorem gra_compArc_reach {G : Digraph V} {C D : Quotient (graStrongSetoid G)}
    (h : GraCompArc G C D) {x y : V} (hx : (⟦x⟧ : Quotient (graStrongSetoid G)) = C)
    (hy : (⟦y⟧ : Quotient (graStrongSetoid G)) = D) : GraReach G x y := by
  obtain ⟨-, u, v, hu, hv, huv⟩ := h
  have hux : GraMutual G u x := Quotient.exact (hu.trans hx.symm)
  have hvy : GraMutual G v y := Quotient.exact (hv.trans hy.symm)
  exact hux.2.trans (Relation.ReflTransGen.head huv hvy.1)

theorem gra_compArc_transGen_reach {G : Digraph V} {C D : Quotient (graStrongSetoid G)}
    (h : Relation.TransGen (GraCompArc G) C D) {x y : V}
    (hx : (⟦x⟧ : Quotient (graStrongSetoid G)) = C)
    (hy : (⟦y⟧ : Quotient (graStrongSetoid G)) = D) : GraReach G x y := by
  induction h generalizing y with
  | single h => exact gra_compArc_reach h hx hy
  | @tail D' E _ hDE ih =>
    exact (ih (Quotient.out_eq D')).trans (gra_compArc_reach hDE (Quotient.out_eq D') hy)

/-- Let `G` be a directed graph. The component graph has one vertex for each strong component
of `G`, and an arc `(C, C')` when `C ≠ C'` and some arc of `G` goes from `C` to `C'`. It is
acyclic. In a depth-first search of `G`, let `f(C)` be the largest finish time of a vertex of
`C`. Then each arc `(C, C')` of the component graph has `f(C) > f(C')`.

In Lean: the component graph is acyclic.

Partial: The part on finish times is left out. -/
@[book "prop:gra-component-graph"]
theorem gra_component_graph (G : Digraph V) (C : Quotient (graStrongSetoid G)) :
    ¬ Relation.TransGen (GraCompArc G) C C := by
  intro hC
  obtain ⟨D, hCD, hDC⟩ := Relation.TransGen.head'_iff.1 hC
  have hne := hCD.1
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hDC with h | h
  · exact hne h
  · apply hne
    rw [← Quotient.out_eq C, ← Quotient.out_eq D]
    exact Quotient.sound ⟨gra_compArc_reach hCD (Quotient.out_eq C) (Quotient.out_eq D),
      gra_compArc_transGen_reach h (Quotient.out_eq D) (Quotient.out_eq C)⟩

/-! ### Shortest-path weights -/

/-- `GraWalkW G w s v d`: there is a directed walk from `s` to `v` of weight `d`, the sum of
the weights `w` of its arcs. -/
inductive GraWalkW (G : Digraph V) (w : V → V → ℝ) (s : V) : V → ℝ → Prop
  | nil : GraWalkW G w s s 0
  | snoc {u v : V} {d : ℝ} : GraWalkW G w s u d → G.Adj u v → GraWalkW G w s v (d + w u v)

/-- In a directed graph with weights, the **shortest-path weight** `δ(u, v)` is the infimum
of the weights of the walks from `u` to `v`. It is `∞` if `v` is not reachable from `u`, and
`-∞` if there are walks of arbitrarily small weight. A **negative cycle** is a cycle whose
weight is negative. A walk from `u` to `v` of weight `δ(u, v)` is a shortest path.

In Lean: `graDelta` is the infimum in the extended reals, which is `⊤` for no walk and `⊥`
for walks of weights with no lower bound. `GraNegCycle` says that there is a closed walk of
negative weight; such a walk contains a cycle of negative weight. -/
@[book "def:gra-shortest-weight"]
noncomputable def graDelta (G : Digraph V) (w : V → V → ℝ) (u v : V) : EReal :=
  ⨅ (d : ℝ) (_ : GraWalkW G w u v d), (d : EReal)

/-- There is a closed walk of negative weight. -/
@[book "def:gra-shortest-weight"]
def GraNegCycle (G : Digraph V) (w : V → V → ℝ) : Prop :=
  ∃ v d, GraWalkW G w v v d ∧ d < 0

theorem graDelta_le {G : Digraph V} {w : V → V → ℝ} {u v : V} {d : ℝ}
    (h : GraWalkW G w u v d) : graDelta G w u v ≤ d :=
  iInf₂_le d h

theorem graDelta_eq_top {G : Digraph V} {w : V → V → ℝ} {u v : V}
    (h : ∀ d, ¬ GraWalkW G w u v d) : graDelta G w u v = ⊤ := by
  simp [graDelta, h]

/-! ### Relaxation -/

/-- The **relaxation** of the arc `(u, v)` is the step: if `D(u) + w(u, v) < D(v)`, set
`D(v) = D(u) + w(u, v)` and `P(v) = u`.

In Lean: the estimates `D` take values in `WithTop ℝ`, with `⊤` for `∞`.

Partial: The parents `P` are left out. -/
@[book "def:gra-relax"]
noncomputable def graRelax [DecidableEq V] (w : V → V → ℝ) (D : V → WithTop ℝ) (u v : V) :
    V → WithTop ℝ :=
  if D u + (w u v : WithTop ℝ) < D v then Function.update D v (D u + (w u v : WithTop ℝ))
  else D

/-- The start estimates: `D(s) = 0` and `D(v) = ∞` for `v ≠ s`. -/
def graInitD [DecidableEq V] (s : V) : V → WithTop ℝ := Function.update (fun _ => ⊤) s 0

/-- The invariant of relaxation: each finite `D(v)` is the weight of a walk from `s` to
`v`. -/
def GraRelaxInv (G : Digraph V) (w : V → V → ℝ) (s : V) (D : V → WithTop ℝ) : Prop :=
  ∀ v (d : ℝ), D v = d → GraWalkW G w s v d

theorem graRelax_le [DecidableEq V] (w : V → V → ℝ) (D : V → WithTop ℝ) (u v x : V) :
    graRelax w D u v x ≤ D x := by
  unfold graRelax
  split_ifs with h
  · rcases eq_or_ne x v with rfl | hx
    · rw [Function.update_self]; exact h.le
    · rw [Function.update_of_ne hx]
  · exact le_rfl

theorem graRelax_cases [DecidableEq V] (w : V → V → ℝ) (D : V → WithTop ℝ) (u v x : V) :
    graRelax w D u v x = D x ∨
      (x = v ∧ ∃ du : ℝ, D u = du ∧ graRelax w D u v x = ((du + w u v : ℝ) : WithTop ℝ) ∧
        ((du + w u v : ℝ) : WithTop ℝ) < D v) := by
  unfold graRelax
  split_ifs with h
  · rcases eq_or_ne x v with rfl | hx
    · right
      refine ⟨rfl, ?_⟩
      induction hD : D u using WithTop.recTopCoe with
      | top => rw [hD, WithTop.top_add] at h; exact absurd h (not_top_lt)
      | coe du =>
        rw [hD] at h
        refine ⟨du, rfl, ?_, ?_⟩
        · rw [Function.update_self, WithTop.coe_add]
        · rwa [WithTop.coe_add]
    · left; rw [Function.update_of_ne hx]
  · left; rfl

/-- Start with the estimates above and relax arcs in any order. Then:

1. each finite `D(v)` is the weight of a walk from `s` to `v`, so `D(v) ≥ δ(s, v)` at all
   times, and once `D(v) = δ(s, v)` it does not change;
2. let no negative cycle be reachable from `s`, and let `s = v_0, v_1, ..., v_k` be a shortest
   path; if the arcs `(v_0, v_1), ..., (v_{k-1}, v_k)` are relaxed in this order, perhaps
   with other relaxations between them, then `D(v_k) = δ(s, v_k)` afterwards.

In Lean: part 1. The start estimates have the invariant, a relaxation of an arc keeps it and makes
no estimate larger, the invariant gives `D(v) ≥ δ(s, v)`, and an estimate that is the least weight
of a walk does not change.

Partial: Part 2, on relaxing the arcs of a shortest path in order, is left out. -/
theorem gra_relaxation [DecidableEq V] (G : Digraph V) (w : V → V → ℝ) (s : V) :
    GraRelaxInv G w s (graInitD s) ∧
    (∀ D u v, GraRelaxInv G w s D → G.Adj u v → GraRelaxInv G w s (graRelax w D u v)) ∧
    (∀ D u v x, graRelax w D u v x ≤ D x) ∧
    (∀ D v (d : ℝ), GraRelaxInv G w s D → D v = d → graDelta G w s v ≤ d) ∧
    (∀ D u v x (d : ℝ), GraRelaxInv G w s D → G.Adj u v → D x = d →
      (∀ d', GraWalkW G w s x d' → d ≤ d') → graRelax w D u v x = D x) := by
  refine ⟨?_, ?_, graRelax_le w, fun D v d hD hv => graDelta_le (hD v d hv), ?_⟩
  · intro v d hv
    rcases eq_or_ne v s with rfl | hne
    · simp only [graInitD, Function.update_self] at hv
      have : d = 0 := by exact_mod_cast hv.symm
      subst this
      exact GraWalkW.nil
    · simp [graInitD, Function.update_of_ne hne] at hv
  · intro D u v hD huv x d hx
    rcases graRelax_cases w D u v x with h | ⟨rfl, du, hdu, hval, -⟩
    · rw [h] at hx; exact hD x d hx
    · rw [hval] at hx
      have : d = du + w u x := by exact_mod_cast hx.symm
      subst this
      exact (hD u du hdu).snoc huv
  · intro D u v x d hD huv hx hmin
    rcases graRelax_cases w D u v x with h | ⟨rfl, du, hdu, -, hlt⟩
    · exact h
    · exfalso
      have hw := hmin _ ((hD u du hdu).snoc huv)
      rw [hx] at hlt
      have : du + w u x < d := by exact_mod_cast hlt
      linarith

/-! ### Reweighting -/

theorem gra_walk_reweight {G : Digraph V} {w : V → V → ℝ} (h : V → ℝ) {u v : V} {d : ℝ}
    (hw : GraWalkW G w u v d) :
    GraWalkW G (fun a b => w a b + h a - h b) u v (d + h u - h v) := by
  induction hw with
  | nil => simpa using (GraWalkW.nil : GraWalkW G (fun a b => w a b + h a - h b) u u 0)
  | @snoc a b d _ hab ih =>
    have := ih.snoc hab
    convert this using 1
    ring

/-- Let `h` be any function from the vertices to the real numbers, and put
`w_h(u, v) = w(u, v) + h(u) - h(v)`. Then each walk `p` from `u` to `v` has
`w_h(p) = w(p) + h(u) - h(v)`. So the two weights have the same shortest paths and the same
negative cycles. Now add a new vertex `q` with an arc of weight 0 to each vertex, and let
`h(v) = δ(q, v)`. If `G` has no negative cycle, then `w_h(u, v) ≥ 0` for every arc.

In Lean: the walks of weight `d` for `w` are the walks of weight `d + h(u) - h(v)` for `w_h`,
the two weights have the same negative cycles, and `w_h(u, v) ≥ 0` for each arc when
`h(v) ≤ h(u) + w(u, v)`, the triangle inequality that `h(v) = δ(q, v)` satisfies.

Partial: The new vertex `q` and the weights `h(v) = δ(q, v)` are not built. The last claim is
proved for each `h` with `h(v) ≤ h(u) + w(u, v)` on each arc, and the proof that `δ(q, ·)` is
finite and has this property when `G` has no negative cycle is left out. -/
@[book "prop:gra-johnson"]
theorem gra_johnson (G : Digraph V) (w : V → V → ℝ) (h : V → ℝ) :
    (∀ u v d, GraWalkW G w u v d ↔
      GraWalkW G (fun a b => w a b + h a - h b) u v (d + h u - h v)) ∧
    (GraNegCycle G w ↔ GraNegCycle G (fun a b => w a b + h a - h b)) ∧
    ∀ u v, h v ≤ h u + w u v → 0 ≤ w u v + h u - h v := by
  have back : ∀ u v d, GraWalkW G (fun a b => w a b + h a - h b) u v (d + h u - h v) →
      GraWalkW G w u v d := by
    intro u v d hw
    have := gra_walk_reweight (fun a => -h a) hw
    have e : (fun a b => w a b + h a - h b + -h a - -h b) = w := by
      funext a b; ring
    rw [e, show d + h u - h v + -h u - -h v = d by ring] at this
    exact this
  refine ⟨fun u v d => ⟨gra_walk_reweight h, back u v d⟩, ⟨?_, ?_⟩, fun u v huv => by linarith⟩
  · rintro ⟨v, d, hw, hd⟩
    exact ⟨v, d + h v - h v, gra_walk_reweight h hw, by linarith⟩
  · rintro ⟨v, d, hw, hd⟩
    refine ⟨v, d, back v v d ?_, hd⟩
    rwa [show d + h v - h v = d by ring]

/-! ### Difference constraints -/

theorem gra_constraint_walk {G : Digraph V} {b : V → V → ℝ} {x : V → ℝ}
    (hx : ∀ i j, G.Adj i j → x j - x i ≤ b i j) {u v : V} {d : ℝ} (hw : GraWalkW G b u v d) :
    x v - x u ≤ d := by
  induction hw with
  | nil => simp
  | @snoc a c d _ hac ih => have := hx a c hac; linarith

/-- A system of difference constraints has a solution exactly when its constraint graph has
no negative cycle. Then `x_i = δ(v_0, v_i)` is a solution, and the Bellman-Ford algorithm
from `v_0` finds it, or reports that there is none, in `O(n(n + m))` steps for `m`
constraints.

In Lean: the constraints `x_j - x_i ≤ b(i, j)` are given by the arcs `(i, j)` of `G` with the
weights `b`. A solution makes `x_v - x_u` at most the weight of each walk from `u` to `v`, and so
there is no negative cycle.

Partial: The other direction, that a system without a negative cycle has a solution, and the
algorithm are left out. -/
theorem gra_difference_constraints (G : Digraph V) (b : V → V → ℝ) (x : V → ℝ)
    (hx : ∀ i j, G.Adj i j → x j - x i ≤ b i j) :
    (∀ u v d, GraWalkW G b u v d → x v - x u ≤ d) ∧ ¬ GraNegCycle G b := by
  refine ⟨fun u v d hw => gra_constraint_walk hx hw, ?_⟩
  rintro ⟨v, d, hw, hd⟩
  have := gra_constraint_walk hx hw
  linarith

end Math3.D12
