/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch08Contractions

/-!
# N3 Real Analysis, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch08Contractions`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:cmap-lean`. The set `[0, 1]` is closed in `ℝ`, so the subtype
is complete, and it is nonempty. -/
@[book "exr:cmap-lean"]
theorem cmapLean : CmapLean := by
  refine ⟨fun _ _ _ _ _ _ hf => ⟨hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩,
    fun _ _ _ _ _ _ hf x n => hf.apriori_dist_iterate_fixedPoint_le x n, fun K g hg hc => ?_,
    fun _ _ _ x h => mul_neg_geom_series x h⟩
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ⟨ContractingWith.fixedPoint g hc, ?_,
    fun q hq => hc.fixedPoint_unique (Subtype.ext ((hg q).trans hq))⟩
  change Real.cos _ = _
  rw [← hg]
  exact congrArg Subtype.val hc.fixedPoint_isFixedPt

end Math3.Solutions.N3
