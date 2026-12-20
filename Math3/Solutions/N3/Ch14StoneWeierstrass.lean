/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.Exercises.N3.Ch14StoneWeierstrass

/-!
# N3 Real Analysis, Chapter 14: solutions

The solution of the Lean exercise of Chapter 14 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch14StoneWeierstrass`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Set Math3.Exercises.N3

/-- Solution of the exercise `exr:sw-lean`. The first part is
`exists_polynomial_near_of_continuousOn` for the continuous function `|x|`. The second part is the
Stone-Weierstrass theorem `ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints`,
since the polynomials separate points (`polynomialFunctions_separatesPoints`). -/
@[book "exr:sw-lean"]
theorem swLean : SwLean :=
  ⟨exists_polynomial_near_of_continuousOn (-1) 1 (fun x => |x|) continuous_abs.continuousOn
      (1 / 100) (by norm_num),
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (polynomialFunctions (Icc (0 : ℝ) 1)) (polynomialFunctions_separatesPoints (Icc (0 : ℝ) 1))⟩

end Math3.Solutions.N3
