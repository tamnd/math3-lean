/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.ENNReal.Inv
import Math3.D1.Ch10Connectivity
import Math3.D3.Ch03Factors

/-!
# D3 Chapter 4: Hamiltonicity

The statements of Chapter 4 of D3 Graph Theory. A Hamiltonian path is Mathlib's
`SimpleGraph.Walk.IsHamiltonian`, and a Hamiltonian cycle is `Walk.IsHamiltonianCycle`. For a
set `S` of vertices, `c(G - S)` is the number of components of `G.induce Sᶜ`.

These statements are not stated here: `prop:ham-traceable`, the crossing lemma
`lem:ham-crossing`, Ore's theorem `thm:ham-ore`, the theorem of Bondy and Chvátal
`thm:ham-closure`, `prop:ham-closure-unique`, `cor:ham-dirac-again`, Chvátal's theorem
`thm:ham-chvatal-degree`, Pósa's theorem `cor:ham-posa`, `thm:ham-chvatal-erdos`,
`cor:ham-path-chvatal-erdos`, the bound for traceable graphs in `thm:ham-tough-necessary`,
`thm:ham-bauer`, `prop:ham-bipartite-count`, `thm:ham-petersen`, Grinberg's theorem
`thm:ham-grinberg` and the test of Bellman, Held and Karp `thm:ham-held-karp`.
-/

namespace Math3.D3

open Finset SimpleGraph
open scoped ENNReal

variable {V : Type*}

/-! ### Hamiltonian paths and graphs -/

/-- A Hamiltonian path of `G` is a path that contains every vertex of `G`.

In Lean: Mathlib's `SimpleGraph.Walk.IsHamiltonian`, a walk that visits each vertex exactly
once. -/
@[book "def:ham-hamiltonian-path"]
abbrev IsHamiltonianPathBook [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    Prop :=
  p.IsHamiltonian

/-- A Hamiltonian graph is a graph with a Hamiltonian cycle. -/
@[book "def:ham-hamiltonian-path"]
def IsHamiltonianGraphBook [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle

/-- A traceable graph is a graph with a Hamiltonian path. -/
@[book "def:ham-hamiltonian-path"]
def IsTraceableBook [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), IsHamiltonianPathBook p

/-! ### Toughness -/

/-- The number `c(G - S)` of components of `G - S`. -/
noncomputable def componentsBook (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- The toughness `t(G)` is the least value of `|S|/c(G - S)` over the sets `S` of vertices with
`c(G - S) ≥ 2`. A complete graph has no such set, and its toughness is `∞`. -/
@[book "def:ham-toughness"]
noncomputable def toughnessBook (G : SimpleGraph V) : ℝ≥0∞ :=
  ⨅ (S : Finset V) (_ : 2 ≤ componentsBook G S), (#S : ℝ≥0∞) / componentsBook G S

/-- A graph is `t`-tough when `t(G) ≥ t`. -/
@[book "def:ham-toughness"]
def IsToughBook (G : SimpleGraph V) (t : ℝ≥0∞) : Prop :=
  t ≤ toughnessBook G

/-- **Theorem (Hamiltonian graphs are 1-tough), in part.** In a Hamiltonian graph,
`c(G - S) ≤ |S|` for each nonempty set `S` of vertices.

In Lean: the theorem `conn_hamilton_components` of D1. The bound `c(G - S) ≤ |S| + 1` for
traceable graphs is not stated here. -/
@[book "thm:ham-tough-necessary"]
theorem hamiltonian_components [DecidableEq V] {G : SimpleGraph V}
    (hG : IsHamiltonianGraphBook G) (S : Finset V) (hS : S.Nonempty) :
    componentsBook G S ≤ #S := by
  obtain ⟨u, c, hc⟩ := hG
  exact Math3.D1.conn_hamilton_components
    ⟨u, c, (Math3.D1.connIsHamiltonianCycle_iff c).mpr hc⟩ S hS

/-! ### The closure -/

/-- A graph `H` on `n` vertices is closed when each two vertices `u` and `v` that are not
adjacent have `deg(u) + deg(v) < n`. -/
def IsDegreeClosedBook (H : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ H.Adj u v → (H.neighborSet u).ncard + (H.neighborSet v).ncard < n

/-- The closure `cl(G)` of a graph `G` with `n` vertices: add an edge `uv` between two vertices
that are not adjacent with `deg(u) + deg(v) ≥ n`, as long as such a pair exists.

In Lean: the least closed graph that contains `G`. A meet of closed graphs that contain `G` is
closed, and the graph of the book is this least one. -/
@[book "def:ham-closure"]
noncomputable def closureBook (G : SimpleGraph V) : SimpleGraph V :=
  sInf {H | G ≤ H ∧ IsDegreeClosedBook H (Nat.card V)}

end Math3.D3
