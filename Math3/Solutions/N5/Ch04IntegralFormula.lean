/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Math3.Exercises.N5.Ch04IntegralFormula

/-!
# N5 Complex Analysis, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch04IntegralFormula`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:cif-lean`. The range of `f` is in the closed ball of radius
`M`, so it is bounded, and `Differentiable.apply_eq_apply_of_bounded` gives Liouville's theorem.
The second part is `Complex.exists_root`. -/
@[book "exr:cif-lean"]
theorem cifLean : CifLean :=
  ⟨fun _ hf M hM z w => hf.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩) z w,
    fun _ hp => Complex.exists_root hp⟩

end Math3.Solutions.N5
