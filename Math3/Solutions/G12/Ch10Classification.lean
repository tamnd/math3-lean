/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Math3.Exercises.G12.Ch10Classification

/-!
# G12 Lie Groups, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch10Classification`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

open Quaternion

/-- Solution of the exercise `exr:ccls-lean`.
We write the norm as a sum of four squares, and `ring` checks the identity of polynomials.
Mathlib defines `normSq` as a multiplicative map, so `map_mul normSq a b` is also a proof. -/
@[book "exr:ccls-lean"]
theorem cclsLean : CclsLean := by
  delta CclsLean
  intro a b
  simp only [normSq_def', re_mul, imI_mul, imJ_mul, imK_mul]
  ring

end Math3.Solutions.G12
