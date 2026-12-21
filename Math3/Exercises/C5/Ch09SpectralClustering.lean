/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Math3.Core

/-!
# C5 Data Analysis, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch09SpectralClustering`.
-/

namespace Math3.Exercises.C5

open Matrix

/-- **Exercise (the constant vector in Lean).** In Lean with Mathlib, `SimpleGraph.lapMatrix` is the
Laplacian of a simple graph, and the lemma `SimpleGraph.lapMatrix_mulVec_apply'` says that row `i`
of `L f` is `∑_{j ∼ i} (f_i - f_j)`. Prove part 3 of the theorem on the three Laplacians for these
graphs: `L 1 = 0`. Mathlib has the result as `SimpleGraph.lapMatrix_mulVec_one_eq_zero`; prove it
from the row formula. -/
@[book "exr:spc-lean-ones"]
def SpcLeanOnes : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.lapMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = 0

/-- Replace `sorry` by your proof. -/
theorem spcLeanOnes : SpcLeanOnes := by
  sorry

end Math3.Exercises.C5
