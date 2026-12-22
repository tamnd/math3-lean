/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Probability.Independence.Basic
import Math3.Core

/-!
# D4 Chapter 5: the local lemma

This module states the dependency graph of a family of events, from Chapter 5 of the volume D4,
and checks that the complete graph is a dependency graph of every family.

Not stated here: the symmetric and the general local lemma, the lopsided form, the algorithm of
Moser and Tardos and the applications. They need conditional probabilities of intersections over
the neighbours of a vertex, which this module leaves for later.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Book: let `A_1, …, A_n` be events of a probability space. A graph `D` on the vertex set
`[n]` is a **dependency graph of events** for `A_1, …, A_n` when each `A_i` is mutually
independent of the family `(A_j)_{j ∈ J_i}`, where `J_i` is the set of the `j ≠ i` that are not
adjacent to `i` in `D`. Mutual independence of `A_i` and the family is the independence of the
σ-algebras that they generate. -/
@[book "def:lll-dependency-graph"]
def IsDependencyGraphBook (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (D : SimpleGraph (Fin n)) : Prop :=
  ∀ i, Indep (MeasurableSpace.generateFrom {A i})
    (MeasurableSpace.generateFrom {s | ∃ j, j ≠ i ∧ ¬ D.Adj i j ∧ A j = s}) P

/-- The complete graph is a dependency graph of every family of events, since each `J_i` is
empty. -/
theorem isDependencyGraphBook_top (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (A : Fin n → Set Ω) : IsDependencyGraphBook P A ⊤ := by
  intro i
  have h : {s | ∃ j, j ≠ i ∧ ¬ (⊤ : SimpleGraph (Fin n)).Adj i j ∧ A j = s} = ∅ := by
    ext s
    simp only [SimpleGraph.top_adj, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, hij, -⟩
    exact hij (Ne.symm hj)
  rw [h, MeasurableSpace.generateFrom_empty]
  exact indep_bot_right _

end Math3.D4
