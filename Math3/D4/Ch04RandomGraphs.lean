/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.MeasureTheory.Constructions.SimpleGraph
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.UniformOn
import Mathlib.Topology.Instances.Real.Lemmas
import Math3.Core

/-!
# D4 Chapter 4: random graphs

This module states the definitions of Chapter 4 of the volume D4.

* The binomial random graph `G(n, p)`, the uniform random graph `G(n, m)`, and the probability
  `P_p(Q)` of a property `Q`.
* Increasing, decreasing, monotone and nontrivial properties, for one `n` and for sequences.
* Threshold functions and sharp thresholds.
* The density and the maximum density of a graph, and balanced and strictly balanced graphs.
* The extension property and Rado graphs.

The binomial random graph is the measure `SimpleGraph.binomialRandom` of Mathlib, on the graphs
with the vertex set `Fin n`.

Not stated here: the theorems of the chapter. They need the coupling of all `G(n, p)`, factorial
moments and Poisson limits, the branching process of the giant component and the back and forth
argument for Rado graphs.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The two models -/

/-- Book: the **binomial random graph** `G(n, p)` is the random graph on `[n]` in which each of
the `N = C(n, 2)` pairs is an edge with probability `p`, independently of the other pairs.
Here it is the law `SimpleGraph.binomialRandom` of Mathlib on the graphs on `Fin n`, and `p` is
a point of the unit interval. -/
@[book "def:gnp-model"]
noncomputable def gnpBook (n : ℕ) (p : unitInterval) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) p

/-- Book: the **uniform random graph** `G(n, m)` is a graph chosen uniformly from the
`C(N, m)` graphs on `[n]` with `m` edges. -/
@[book "def:gnp-model"]
noncomputable def gnmBook (n m : ℕ) : Measure (SimpleGraph (Fin n)) :=
  uniformOn {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m}

/-- Book: a property of graphs on `[n]` is a set `Q` of graphs with the vertex set `[n]`, and
`P_p(Q) = P(G(n, p) ∈ Q)`. -/
@[book "def:gnp-model"]
noncomputable def probBook (n : ℕ) (p : unitInterval) (Q : Set (SimpleGraph (Fin n))) : ℝ :=
  (gnpBook n p).real Q

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (gnpBook n p) := by
  unfold gnpBook
  infer_instance

/-! ## Monotone properties -/

/-- A property of graphs on `[n]` is closed under isomorphism: when `G ∈ Q`, each graph that is
`G` with its vertices renamed is in `Q`. -/
def IsIsoClosedBook {n : ℕ} (Q : Set (SimpleGraph (Fin n))) : Prop :=
  ∀ G ∈ Q, ∀ σ : Equiv.Perm (Fin n), G.map σ.toEmbedding ∈ Q

/-- Book: let `Q` be a property of graphs on `[n]` that is closed under isomorphism. `Q` is
*increasing* if `G ∈ Q` and `G ⊆ G'` give `G' ∈ Q`. -/
@[book "def:gnp-monotone"]
def IsIncreasingBook {n : ℕ} (Q : Set (SimpleGraph (Fin n))) : Prop :=
  IsIsoClosedBook Q ∧ ∀ G G', G ∈ Q → G ≤ G' → G' ∈ Q

/-- Book: `Q` is *decreasing* if `G ∈ Q` and `G' ⊆ G` give `G' ∈ Q`. -/
@[book "def:gnp-monotone"]
def IsDecreasingBook {n : ℕ} (Q : Set (SimpleGraph (Fin n))) : Prop :=
  IsIsoClosedBook Q ∧ ∀ G G', G ∈ Q → G' ≤ G → G' ∈ Q

/-- Book: `Q` is a **monotone graph property** if it is increasing or decreasing. -/
@[book "def:gnp-monotone"]
def IsMonotonePropertyBook {n : ℕ} (Q : Set (SimpleGraph (Fin n))) : Prop :=
  IsIncreasingBook Q ∨ IsDecreasingBook Q

/-- Book: `Q` is *nontrivial* if it contains some graph on `[n]` but not all of them. -/
@[book "def:gnp-monotone"]
def IsNontrivialBook {n : ℕ} (Q : Set (SimpleGraph (Fin n))) : Prop :=
  Q.Nonempty ∧ Q ≠ Set.univ

/-- Book: a sequence `Q = (Q_n)` is increasing when `Q_n` is, for all large `n`. -/
@[book "def:gnp-monotone"]
def SeqIncreasingBook (Q : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ᶠ n in atTop, IsIncreasingBook (Q n)

/-- Book: a sequence `Q = (Q_n)` is decreasing when `Q_n` is, for all large `n`. -/
@[book "def:gnp-monotone"]
def SeqDecreasingBook (Q : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ᶠ n in atTop, IsDecreasingBook (Q n)

/-- Book: a sequence `Q = (Q_n)` is nontrivial when `Q_n` is, for all large `n`. -/
@[book "def:gnp-monotone"]
def SeqNontrivialBook (Q : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ᶠ n in atTop, IsNontrivialBook (Q n)

/-! ## Thresholds -/

/-- Book: let `Q = (Q_n)` be a nontrivial increasing property. A function `p^*` with values in
`(0, 1)` is a **threshold function** for `Q` if for every sequence `p` in `[0, 1]`:
1. if `p / p^* → 0`, then `P_p(Q_n) → 0`;
2. if `p / p^* → ∞`, then `P_p(Q_n) → 1`.
The hypotheses on `Q` and on the values of `p^*` are part of the definition here. -/
@[book "def:gnp-threshold"]
def IsThresholdBook (Q : ∀ n, Set (SimpleGraph (Fin n))) (pstar : ℕ → ℝ) : Prop :=
  SeqIncreasingBook Q ∧ SeqNontrivialBook Q ∧ (∀ n, pstar n ∈ Set.Ioo 0 1) ∧
    ∀ p : ℕ → unitInterval,
      (Tendsto (fun n => (p n : ℝ) / pstar n) atTop (𝓝 0) →
        Tendsto (fun n => probBook n (p n) (Q n)) atTop (𝓝 0)) ∧
      (Tendsto (fun n => (p n : ℝ) / pstar n) atTop atTop →
        Tendsto (fun n => probBook n (p n) (Q n)) atTop (𝓝 1))

/-- Book: let `Q = (Q_n)` be a nontrivial increasing property. A function `p^*` with values in
`(0, 1)` is a **sharp threshold** for `Q` if for every `ε > 0`:
1. if `p ≤ (1 - ε) p^*`, then `P_p(Q_n) → 0`;
2. if `p ≥ (1 + ε) p^*`, then `P_p(Q_n) → 1`.
Here `p` is a sequence in `[0, 1]`, and the inequality on `p` holds for all large `n`. -/
@[book "def:gnp-sharp-threshold"]
def IsSharpThresholdBook (Q : ∀ n, Set (SimpleGraph (Fin n))) (pstar : ℕ → ℝ) : Prop :=
  SeqIncreasingBook Q ∧ SeqNontrivialBook Q ∧ (∀ n, pstar n ∈ Set.Ioo 0 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ → unitInterval,
      ((∀ᶠ n in atTop, (p n : ℝ) ≤ (1 - ε) * pstar n) →
        Tendsto (fun n => probBook n (p n) (Q n)) atTop (𝓝 0)) ∧
      ((∀ᶠ n in atTop, (1 + ε) * pstar n ≤ p n) →
        Tendsto (fun n => probBook n (p n) (Q n)) atTop (𝓝 1))

/-- Book: a threshold function that is not, up to a constant factor, a sharp threshold is
called a coarse threshold. -/
@[book "def:gnp-sharp-threshold"]
def IsCoarseThresholdBook (Q : ∀ n, Set (SimpleGraph (Fin n))) (pstar : ℕ → ℝ) : Prop :=
  IsThresholdBook Q pstar ∧ ∀ c : ℝ, 0 < c → ¬ IsSharpThresholdBook Q (fun n => c * pstar n)

/-! ## Density -/

section Density

variable {V : Type*}

/-- The density `e_H / v_H` of a graph `H` with a finite vertex set. -/
@[book "def:gnp-max-density"]
noncomputable def densityBook (H : SimpleGraph V) : ℝ :=
  (H.edgeSet.ncard : ℝ) / Nat.card V

/-- The density `e_{H'} / v_{H'}` of a subgraph `H'`. -/
@[book "def:gnp-max-density"]
noncomputable def subgraphDensityBook {H : SimpleGraph V} (H' : H.Subgraph) : ℝ :=
  (H'.edgeSet.ncard : ℝ) / H'.verts.ncard

/-- Book: let `H` be a graph with `v_H ≥ 1`. Its *maximum density* is
`m(H) = max { e_{H'} / v_{H'} : H' ⊆ H, v_{H'} ≥ 1 }`.
It is the supremum here, which is a maximum for a finite graph. -/
@[book "def:gnp-max-density"]
noncomputable def maxDensityBook (H : SimpleGraph V) : ℝ :=
  sSup {x | ∃ H' : H.Subgraph, H'.verts.Nonempty ∧ x = subgraphDensityBook H'}

/-- Book: a graph `H` with at least one edge is a **balanced graph** if `m(H) = d(H)`, that is,
no subgraph is denser than `H`. -/
@[book "def:gnp-balanced"]
def IsBalancedBook (H : SimpleGraph V) : Prop :=
  H.edgeSet.Nonempty ∧ maxDensityBook H = densityBook H

/-- Book: a graph `H` with at least one edge is a **strictly balanced graph** if
`d(H') < d(H)` for every subgraph `H' ≠ H` with `v_{H'} ≥ 1`. -/
@[book "def:gnp-balanced"]
def IsStrictlyBalancedBook (H : SimpleGraph V) : Prop :=
  H.edgeSet.Nonempty ∧
    ∀ H' : H.Subgraph, H' ≠ ⊤ → H'.verts.Nonempty → subgraphDensityBook H' < densityBook H

end Density

/-! ## Rado graphs -/

/-- Book: a countable graph `R` has the *extension property* when for every two disjoint finite
sets `U` and `W` of vertices there is a vertex `z ∉ U ∪ W` that is adjacent to every vertex of
`U` and to no vertex of `W`. -/
@[book "def:gnp-rado"]
def HasExtensionPropertyBook {V : Type*} (R : SimpleGraph V) : Prop :=
  ∀ U W : Finset V, Disjoint U W →
    ∃ z, z ∉ U ∧ z ∉ W ∧ (∀ u ∈ U, R.Adj z u) ∧ ∀ w ∈ W, ¬ R.Adj z w

/-- Book: a **Rado graph** is a countable graph with the extension property. -/
@[book "def:gnp-rado"]
def IsRadoBook {V : Type*} (R : SimpleGraph V) : Prop :=
  Countable V ∧ HasExtensionPropertyBook R

end Math3.D4
