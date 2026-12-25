/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch05BaireAtWork

/-!
# N7 Functional Analysis, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch05BaireAtWork`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:omap-lean`.
`ContinuousLinearMap.isOpenMap` is the open mapping theorem, and `ContinuousLinearEquiv.ofBijective`
turns a bounded bijection into an isomorphism with a bounded inverse. -/
@[book "exr:omap-lean"]
theorem omapLean : OmapLean := by
  delta OmapLean
  intro E F _ _ _ _ _ _ T hsurj
  exact ⟨T.isOpenMap hsurj, fun hinj =>
    ⟨(ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
        (LinearMap.range_eq_top.mpr hsurj)).symm.toContinuousLinearMap,
      fun y => ContinuousLinearEquiv.ofBijective_apply_symm_apply T _ _ y⟩⟩

end Math3.Solutions.N7
