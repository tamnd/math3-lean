/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Irrational
import Math3.Exercises.N3.Ch09Baire

/-!
# N3 Real Analysis, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch09Baire`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:baire-lean`. A complete metric space is a Baire space by an
instance of Mathlib. The parts are `dense_iInter_of_isOpen_nat`, `IsGδ.setOfPred_irrational`,
`IsGδ.setOfPred_continuousAt` and `banach_steinhaus`. -/
@[book "exr:baire-lean"]
theorem baireLean : BaireLean :=
  ⟨fun _ _ _ _ ho hd => dense_iInter_of_isOpen_nat ho hd, IsGδ.setOfPred_irrational,
    fun f => IsGδ.setOfPred_continuousAt f, fun _ _ _ _ _ _ _ _ _ h => banach_steinhaus h⟩

end Math3.Solutions.N3
