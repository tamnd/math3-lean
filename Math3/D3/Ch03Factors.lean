/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Math3.D3.Ch02Matchings

/-!
# D3 Chapter 3: Factors

The statements of Chapter 3 of D3 Graph Theory. A factor of `G` is a spanning subgraph, Mathlib's
`SimpleGraph.Subgraph.IsSpanning`, and the degree of a vertex `v` in a subgraph `H` is the number
of neighbours of `v` in `H`.

These statements are not stated here: `thm:fctr-complete-one-factorization`, Kőnig's theorem
`thm:fctr-regular-bipartite`, `thm:fctr-regular-edge-connected`, `thm:fctr-schonberger`,
`thm:fctr-every-edge`, `prop:fctr-bridge-no-matching`, Petersen's theorem
`thm:fctr-petersen-two-factor` with `cor:fctr-two-factorable`, Walecki's theorem
`thm:fctr-walecki`, `thm:fctr-sumner`, Tutte's gadget `thm:fctr-gadget`, Tutte's `f`-factor
theorem `thm:fctr-f-factor` and the theorem of Erdős and Gallai `thm:fctr-erdos-gallai`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-- A factor of `G` is a spanning subgraph of `G`, a subgraph `H` with `V(H) = V(G)`. -/
@[book "def:fctr-factor"]
def IsFactorBook {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  H.IsSpanning

/-- Let `k ≥ 0`. A `k`-factor of `G` is a factor of `G` in which every vertex has degree `k`. -/
@[book "def:fctr-k-factor"]
def IsKFactorBook {G : SimpleGraph V} (H : G.Subgraph) (k : ℕ) : Prop :=
  IsFactorBook H ∧ ∀ v : V, (H.neighborSet v).ncard = k

/-- A factorization of `G` is a set of factors of `G` whose edge sets partition `E(G)`. -/
@[book "def:fctr-factorization"]
def IsFactorizationBook {G : SimpleGraph V} (F : Set G.Subgraph) : Prop :=
  (∀ H ∈ F, IsFactorBook H) ∧ ∀ e ∈ G.edgeSet, ∃! H, H ∈ F ∧ e ∈ H.edgeSet

/-- A `k`-factorization is a factorization into `k`-factors; for `k = 1` and `k = 2` these are
the 1-factorizations and the 2-factorizations. -/
@[book "def:fctr-factorization"]
def IsKFactorizationBook {G : SimpleGraph V} (F : Set G.Subgraph) (k : ℕ) : Prop :=
  IsFactorizationBook F ∧ ∀ H ∈ F, IsKFactorBook H k

/-- A graph is `k`-factorable when it has a `k`-factorization. -/
@[book "def:fctr-factorization"]
def IsKFactorableBook (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Set G.Subgraph, IsKFactorizationBook F k

/-- A Hamiltonian decomposition of `G` is a 2-factorization in which each 2-factor is a
Hamiltonian cycle. -/
@[book "def:fctr-hamiltonian-decomposition"]
def IsHamiltonianDecompositionBook [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : Set G.Subgraph) : Prop :=
  IsKFactorizationBook F 2 ∧
    ∀ H ∈ F, ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧ H = c.toSubgraph

/-- A graph is claw-free when no induced subgraph is a claw: no vertex has three neighbours
that are pairwise not adjacent. -/
@[book "def:fctr-claw-free"]
def IsClawFreeBook (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Let `f` be a function from `V(G)` to the nonnegative integers. An `f`-factor of `G` is a
factor `H` of `G` with `deg_H(v) = f(v)` for every vertex `v`. -/
@[book "def:fctr-f-factor"]
def IsFFactorBook {G : SimpleGraph V} (H : G.Subgraph) (f : V → ℕ) : Prop :=
  IsFactorBook H ∧ ∀ v : V, (H.neighborSet v).ncard = f v

/-- A perfect matching is the same as a 1-factor. -/
theorem isPerfectMatching_iff_isKFactor_one {G : SimpleGraph V} (M : G.Subgraph) :
    M.IsPerfectMatching ↔ IsKFactorBook M 1 := by
  rw [Subgraph.isPerfectMatching_iff, IsKFactorBook, IsFactorBook, Subgraph.IsSpanning]
  refine ⟨fun h => ⟨fun v => ?_, fun v => ?_⟩, fun ⟨hs, hd⟩ v => ?_⟩
  · obtain ⟨w, hw, -⟩ := h v
    exact M.edge_vert hw
  · obtain ⟨w, hw⟩ := h v
    rw [Set.ncard_eq_one]
    refine ⟨w, Set.ext fun x => ⟨fun hx => hw.2 x hx, fun hx => ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact hw.1
  · obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hd v)
    refine ⟨w, ?_, fun y hy => ?_⟩
    · change w ∈ M.neighborSet v
      rw [hw]
      exact Set.mem_singleton w
    · have : y ∈ M.neighborSet v := hy
      rw [hw] at this
      exact this

end Math3.D3
