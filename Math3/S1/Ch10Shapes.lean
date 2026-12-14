/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Math3.Core

/-!
# S1 Chapter 10: Shapes all around us

A flat shape with straight sides is a closed path of corners: each corner joins the next one by
a side, and the last corner joins the first. Mathlib calls this graph on `k` corners
`SimpleGraph.cycleGraph k`. A shape has at least three corners.
-/

namespace Math3.S1

open SimpleGraph in
/-- **Proposition (Sides and corners).** A flat shape with straight sides has as many corners as
sides. For a shape with `n + 3` corners (so at least three), the sides are the edges of the cycle
graph on the corners, and there are as many of them as corners. -/
@[book "prop:sides-corners"]
theorem sides_corners (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = Fintype.card (Fin (n + 3)) := by
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

end Math3.S1
