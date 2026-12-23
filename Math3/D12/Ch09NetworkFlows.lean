/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D12 Chapter 9: network flows

This module states and proves results of Chapter 9 of the volume D12.

* Flow networks, flows and their value, cuts and their capacity.
* The net flow across a cut is the value of the flow.
* Each flow is at most each cut, and a flow and a cut of the same value are both optimal,
  with the forward arcs full and the backward arcs empty.
* The residual network and augmenting paths.
* The max-flow min-cut theorem: a flow has no augmenting path exactly when its value is the
  capacity of a cut, and then it is a maximum flow.
* Hall's theorem, from Mathlib.
* Circulations with demands, and the condition on the demands that each circulation meets.

Not stated here: augmenting along a path, the integer case of the Ford-Fulkerson method,
integral flows, the distances and the bound of Edmonds and Karp, matchings as flows, Kőnig's
theorem, Menger's theorem for arcs, and project selection.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset

/-! ### Networks, flows and cuts -/

/-- A **flow network** `N = (V, E, c, s, t)` is a directed graph `(V, E)` with a capacity
`c(u, v) ≥ 0` for each arc `(u, v) ∈ E` and two different vertices, the source `s` and the
sink `t`. We set `c(u, v) = 0` for each pair `(u, v)` that is not an arc. -/
@[book "def:flw-network"]
structure FlwNetwork (V : Type*) where
  /-- The arcs. -/
  arcs : Digraph V
  /-- The capacities. -/
  cap : V → V → ℝ
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  cap_eq_zero : ∀ u v, ¬ arcs.Adj u v → cap u v = 0
  /-- The source. -/
  s : V
  /-- The sink. -/
  t : V
  s_ne_t : s ≠ t

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum `f(A, B) = ∑_{u ∈ A} ∑_{v ∈ B} f(u, v)`. -/
def flwSum (f : V → V → ℝ) (A B : Finset V) : ℝ := ∑ u ∈ A, ∑ v ∈ B, f u v

/-- A **flow** in `N` is a function `f` on the pairs of vertices with these two properties.

1. Capacity: `0 ≤ f(u, v) ≤ c(u, v)` for all `u, v`.
2. Conservation: `f(V, v) = f(v, V)` for each vertex `v ≠ s, t`.

The **value of the flow** is `|f| = f(s, V) - f(V, s)`, the flow out of `s` minus the flow
into `s`. -/
@[book "def:flw-flow"]
def FlwIsFlow (N : FlwNetwork V) (f : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v ∧ f u v ≤ N.cap u v) ∧
    ∀ v, v ≠ N.s → v ≠ N.t → ∑ u, f u v = ∑ w, f v w

/-- The value `|f| = f(s, V) - f(V, s)`. -/
@[book "def:flw-flow"]
def flwValue (N : FlwNetwork V) (f : V → V → ℝ) : ℝ := ∑ v, f N.s v - ∑ v, f v N.s

/-- An **s-t cut** of `N` is a partition `(S, T)` of `V` with `s ∈ S` and `t ∈ T`. Its
capacity is `c(S, T) = ∑_{u ∈ S} ∑_{v ∈ T} c(u, v)`, the sum of the capacities of the arcs
from `S` to `T`.

In Lean: a cut is the finite set `S`, and `T` is its complement `Sᶜ`. -/
@[book "def:flw-cut"]
def FlwIsCut (N : FlwNetwork V) (S : Finset V) : Prop := N.s ∈ S ∧ N.t ∉ S

/-- The capacity `c(S, T)` of a cut. -/
@[book "def:flw-cut"]
def flwCutCap (N : FlwNetwork V) (S : Finset V) : ℝ := flwSum N.cap S Sᶜ

/-- For any function `g` on pairs and any set `S`, the sum over `S` of the flow out minus the
flow in is `g(S, Sᶜ) - g(Sᶜ, S)`. -/
theorem flw_net_out (g : V → V → ℝ) (S : Finset V) :
    ∑ u ∈ S, (∑ v, g u v - ∑ v, g v u) = flwSum g S Sᶜ - flwSum g Sᶜ S := by
  have key : ∀ u, (∑ v, g u v - ∑ v, g v u) =
      (∑ v ∈ S, g u v - ∑ v ∈ S, g v u) + (∑ v ∈ Sᶜ, g u v - ∑ v ∈ Sᶜ, g v u) := by
    intro u
    rw [← Finset.sum_add_sum_compl S (g u), ← Finset.sum_add_sum_compl S (fun v => g v u)]
    ring
  have e1 : ∑ u ∈ S, ∑ v ∈ S, g v u = ∑ u ∈ S, ∑ v ∈ S, g u v := Finset.sum_comm
  have e2 : ∑ u ∈ S, ∑ v ∈ Sᶜ, g v u = ∑ u ∈ Sᶜ, ∑ v ∈ S, g u v := Finset.sum_comm
  rw [Finset.sum_congr rfl fun u _ => key u]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold flwSum
  linarith [e1, e2]

omit [DecidableEq V] in
theorem flw_sum_out_in {N : FlwNetwork V} {f : V → V → ℝ} (hf : FlwIsFlow N f)
    {S : Finset V} (hS : FlwIsCut N S) :
    ∑ u ∈ S, (∑ v, f u v - ∑ v, f v u) = flwValue N f := by
  classical
  rw [← Finset.add_sum_erase S _ hS.1, Finset.sum_eq_zero (s := S.erase N.s), add_zero]
  · rfl
  · intro u hu
    obtain ⟨hus, huS⟩ := Finset.mem_erase.1 hu
    have hut : u ≠ N.t := fun h => hS.2 (h ▸ huS)
    rw [hf.2 u hus hut, sub_self]

/-- For each flow `f` and each cut `(S, T)`, `|f| = f(S, T) - f(T, S)`. -/
@[book "lem:flw-cut-flow"]
theorem flw_cut_flow {N : FlwNetwork V} {f : V → V → ℝ} (hf : FlwIsFlow N f)
    {S : Finset V} (hS : FlwIsCut N S) : flwValue N f = flwSum f S Sᶜ - flwSum f Sᶜ S := by
  rw [← flw_sum_out_in hf hS, flw_net_out]

theorem flw_le_cap {N : FlwNetwork V} {f : V → V → ℝ} (hf : FlwIsFlow N f)
    {S : Finset V} (hS : FlwIsCut N S) : flwValue N f ≤ flwCutCap N S := by
  have hE : 0 ≤ flwSum f Sᶜ S :=
    by unfold flwSum; exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hf.1 u v).1
  have hle : flwSum f S Sᶜ ≤ flwCutCap N S := by
    unfold flwCutCap flwSum
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hf.1 u v).2
  rw [flw_cut_flow hf hS]
  linarith

omit [Fintype V] [DecidableEq V] in
theorem flw_double_sum_zero {A B : Finset V} {g : V → V → ℝ} (hg : ∀ u v, 0 ≤ g u v)
    (h : ∑ u ∈ A, ∑ v ∈ B, g u v = 0) : ∀ u ∈ A, ∀ v ∈ B, g u v = 0 := by
  intro u hu v hv
  have hrow : ∀ u ∈ A, 0 ≤ ∑ v ∈ B, g u v := fun u _ => Finset.sum_nonneg fun v _ => hg u v
  have h1 : ∑ v ∈ B, g u v = 0 := (Finset.sum_eq_zero_iff_of_nonneg hrow).1 h u hu
  exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hg u v).1 h1 v hv

/-- For each flow `f` and each cut `(S, T)`, `|f| ≤ c(S, T)`. If `|f| = c(S, T)`, then `f` is
a maximum flow and `(S, T)` is a minimum cut. In this case each forward arc of the cut is
full, with `f(u, v) = c(u, v)`, and each backward arc is empty, with `f(v, u) = 0`. -/
@[book "prop:flw-weak-duality"]
theorem flw_weak_duality {N : FlwNetwork V} {f : V → V → ℝ} (hf : FlwIsFlow N f)
    {S : Finset V} (hS : FlwIsCut N S) :
    flwValue N f ≤ flwCutCap N S ∧
    (flwValue N f = flwCutCap N S →
      (∀ g, FlwIsFlow N g → flwValue N g ≤ flwValue N f) ∧
      (∀ S', FlwIsCut N S' → flwCutCap N S ≤ flwCutCap N S') ∧
      ∀ u ∈ S, ∀ v ∉ S, f u v = N.cap u v ∧ f v u = 0) := by
  refine ⟨flw_le_cap hf hS, fun heq => ⟨fun g hg => ?_, fun S' hS' => ?_, ?_⟩⟩
  · rw [heq]
    exact flw_le_cap hg hS
  · rw [← heq]
    exact flw_le_cap hf hS'
  · intro u hu v hv
    have hv' : v ∈ Sᶜ := Finset.mem_compl.2 hv
    have hval := flw_cut_flow hf hS
    have hE : 0 ≤ flwSum f Sᶜ S :=
      by unfold flwSum; exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hf.1 u v).1
    have hD : flwCutCap N S - flwSum f S Sᶜ = ∑ u ∈ S, ∑ v ∈ Sᶜ, (N.cap u v - f u v) := by
      simp only [flwCutCap, flwSum, Finset.sum_sub_distrib]
    have hD0 : 0 ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (N.cap u v - f u v) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sub_nonneg.2 (hf.1 u v).2
    have h0 : ∑ u ∈ S, ∑ v ∈ Sᶜ, (N.cap u v - f u v) = 0 := by linarith
    have hE0 : flwSum f Sᶜ S = 0 := by linarith
    have h1 : N.cap u v - f u v = 0 :=
      flw_double_sum_zero (g := fun a b => N.cap a b - f a b)
        (fun a b => sub_nonneg.2 (hf.1 a b).2) h0 u hu v hv'
    have h2 : f v u = 0 := flw_double_sum_zero (g := f) (fun a b => (hf.1 a b).1) hE0 v hv' u hu
    exact ⟨by linarith, h2⟩

/-! ### The residual network -/

/-- Let `f` be a flow in `N`. The residual capacity of a pair of vertices is
`c_f(u, v) = c(u, v) - f(u, v) + f(v, u)`. The **residual network** `N_f` has the vertices `V`
and an arc `(u, v)` for each pair with `c_f(u, v) > 0`, with the capacity `c_f(u, v)`. An
augmenting path for `f` is a path from `s` to `t` in `N_f`. -/
@[book "def:flw-residual"]
def flwRes (N : FlwNetwork V) (f : V → V → ℝ) (u v : V) : ℝ := N.cap u v - f u v + f v u

/-- The arcs `(u, v)` of the residual network, with `c_f(u, v) > 0`. -/
@[book "def:flw-residual"]
def FlwResAdj (N : FlwNetwork V) (f : V → V → ℝ) (u v : V) : Prop := 0 < flwRes N f u v

/-- An augmenting path: a path from `s` to `t` in the residual network. -/
@[book "def:flw-residual"]
def FlwHasAugPath (N : FlwNetwork V) (f : V → V → ℝ) : Prop :=
  Relation.TransGen (FlwResAdj N f) N.s N.t

omit [Fintype V] [DecidableEq V] in
theorem flw_reach_stays {N : FlwNetwork V} {f : V → V → ℝ} {S : Finset V} (hs : N.s ∈ S)
    (hclosed : ∀ u ∈ S, ∀ v, FlwResAdj N f u v → v ∈ S) :
    ∀ v, Relation.ReflTransGen (FlwResAdj N f) N.s v → v ∈ S := by
  intro v h
  induction h with
  | refl => exact hs
  | tail _ hbc ih => exact hclosed _ ih _ hbc

/-- For a flow `f` in a network `N`, the following three conditions are equivalent.

1. `f` is a maximum flow.
2. The residual network `N_f` has no path from `s` to `t`.
3. `|f| = c(S, T)` for some cut `(S, T)`.

In particular, the largest value of a flow equals the least capacity of a cut.

In Lean: the conditions 2 and 3 are equivalent, and 3 implies 1.

Partial: That 1 implies 2, which needs augmenting along a path, is left out, and with it the
equality of the largest flow and the least cut. -/
theorem flw_max_flow_min_cut {N : FlwNetwork V} {f : V → V → ℝ} (hf : FlwIsFlow N f) :
    (¬ FlwHasAugPath N f ↔ ∃ S, FlwIsCut N S ∧ flwValue N f = flwCutCap N S) ∧
    ((∃ S, FlwIsCut N S ∧ flwValue N f = flwCutCap N S) →
      ∀ g, FlwIsFlow N g → flwValue N g ≤ flwValue N f) := by
  classical
  refine ⟨⟨fun hno => ?_, fun ⟨S, hS, heq⟩ hpath => ?_⟩,
    fun ⟨S, hS, heq⟩ => ((flw_weak_duality hf hS).2 heq).1⟩
  · let S := Finset.univ.filter fun v => Relation.ReflTransGen (FlwResAdj N f) N.s v
    have hsS : N.s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have htS : N.t ∉ S := by
      intro h
      obtain ⟨-, h⟩ := Finset.mem_filter.1 h
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
      · exact N.s_ne_t h.symm
      · exact hno h
    have harc : ∀ u ∈ S, ∀ v ∉ S, f u v = N.cap u v ∧ f v u = 0 := by
      intro u hu v hv
      have hnot : ¬ FlwResAdj N f u v := fun hadj =>
        hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.tail hadj⟩)
      unfold FlwResAdj flwRes at hnot
      have h1 := hf.1 u v
      have h2 := hf.1 v u
      constructor <;> linarith
    refine ⟨S, ⟨hsS, htS⟩, ?_⟩
    have hfw : flwSum f S Sᶜ = flwCutCap N S := by
      unfold flwCutCap flwSum
      exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
        (harc u hu v (Finset.mem_compl.1 hv)).1
    have hbw : flwSum f Sᶜ S = 0 := by
      unfold flwSum
      exact Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu =>
        (harc u hu v (Finset.mem_compl.1 hv)).2
    rw [flw_cut_flow hf ⟨hsS, htS⟩, hfw, hbw, sub_zero]
  · have harc := ((flw_weak_duality hf hS).2 heq).2.2
    have hclosed : ∀ u ∈ S, ∀ v, FlwResAdj N f u v → v ∈ S := by
      intro u hu v hadj
      by_contra hv
      obtain ⟨h1, h2⟩ := harc u hu v hv
      unfold FlwResAdj flwRes at hadj
      linarith
    exact hS.2 (flw_reach_stays hS.1 hclosed _ hpath.to_reflTransGen)

/-! ### Hall's theorem -/

/-- A bipartite graph with the parts `U` and `W` has a matching that covers `U` exactly when
`|N(X)| ≥ |X|` for each `X ⊆ U`.

In Lean: the graph is given by the neighbourhoods `N x` of the vertices `x ∈ U`, and a
matching that covers `U` is a one-to-one map `m` with `m x ∈ N x`. This is Mathlib's
`Finset.all_card_le_biUnion_card_iff_exists_injective`. -/
@[book "prop:flw-hall"]
theorem flw_hall {U W : Type*} [DecidableEq W] (N : U → Finset W) :
    (∃ m : U → W, Function.Injective m ∧ ∀ x, m x ∈ N x) ↔
      ∀ X : Finset U, #X ≤ #(X.biUnion N) :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective N).symm

/-! ### Circulations -/

/-- Let `G = (V, E)` be a directed graph with capacities `c`, and give each vertex `v` a
demand `d(v)`, a real number. A **circulation with demands** is a function `f` on the pairs of
vertices with `0 ≤ f(u, v) ≤ c(u, v)` for all pairs and `f(V, v) - f(v, V) = d(v)` for each
`v ∈ V`. -/
@[book "def:flw-circulation"]
def FlwIsCirculation (c : V → V → ℝ) (d : V → ℝ) (f : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v ∧ f u v ≤ c u v) ∧ ∀ v, ∑ u, f u v - ∑ w, f v w = d v

/-- Let `∑_v d(v) = 0`. Add to `G` a source `s*` with an arc `(s*, v)` of capacity `-d(v)`
for each `v` with `d(v) < 0`, and a sink `t*` with an arc `(v, t*)` of capacity `d(v)` for
each `v` with `d(v) > 0`. Then a circulation with demands exists exactly when the maximum
flow from `s*` to `t*` has the value `D`. This happens exactly when
`∑_{v ∈ A} d(v) ≤ c(V \ A, A)` for each set `A ⊆ V`. If all capacities and demands are
integers and a circulation exists, then an integral circulation exists.

In Lean: a circulation exists only if `∑_v d(v) = 0` and `∑_{v ∈ A} d(v) ≤ c(V \ A, A)` for each set
`A`.

Partial: The converse, the flow network with `s*` and `t*`, and the integral circulation are left
out. -/
theorem flw_circulation {c : V → V → ℝ} {d : V → ℝ} {f : V → V → ℝ}
    (hf : FlwIsCirculation c d f) :
    ∑ v, d v = 0 ∧ ∀ A : Finset V, ∑ v ∈ A, d v ≤ flwSum c Aᶜ A := by
  have hA : ∀ A : Finset V, ∑ v ∈ A, d v = flwSum f Aᶜ A - flwSum f A Aᶜ := by
    intro A
    have h := flw_net_out f A
    have h' : ∑ v ∈ A, d v = -∑ u ∈ A, (∑ v, f u v - ∑ v, f v u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hf.2 v]
      ring
    rw [h', h]
    ring
  refine ⟨?_, fun A => ?_⟩
  · have := hA Finset.univ
    simp only [Finset.compl_univ, flwSum, Finset.sum_empty, Finset.sum_const_zero,
      sub_zero] at this
    exact this
  · rw [hA A]
    have hE : 0 ≤ flwSum f A Aᶜ :=
      by unfold flwSum; exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hf.1 u v).1
    have hle : flwSum f Aᶜ A ≤ flwSum c Aᶜ A := by
      unfold flwSum
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hf.1 u v).2
    linarith

end Math3.D12
