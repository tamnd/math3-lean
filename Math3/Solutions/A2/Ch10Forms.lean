/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.A2.Ch10Forms

/-!
# A2 Advanced Linear Algebra, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch10Forms`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Module
open Math3.Exercises.A2

/-- Solution of the exercise `exr:form-perp-dim`: a symmetric or alternating form is reflexive,
and Mathlib's `finrank_orthogonal` and `orthogonal_orthogonal` give the two claims for a
nondegenerate reflexive form. -/
@[book "exr:form-perp-dim"]
theorem formPerpDim : FormPerpDim := by
  intro F V _ _ _ _ B hB hSA W
  have hR : B.IsRefl := hSA.elim (fun h => h.isRefl) (fun h => h.isRefl)
  refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal hB hR W⟩
  rw [LinearMap.BilinForm.finrank_orthogonal hB W]
  have := Submodule.finrank_le W
  omega

/-- Solution of the exercise `exr:form-odd-skew`: `det A = det Aᵀ = det (-A) = (-1)^n det A`,
which is `-det A` for `n` odd. So `2 det A = 0`, and `det A = 0` as `2 ≠ 0`. -/
@[book "exr:form-odd-skew"]
theorem formOddSkew : FormOddSkew := by
  intro F _ h2 n A hA hn
  have h : A.det = -A.det := by
    conv_lhs => rw [← Matrix.det_transpose, hA]
    rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  have h' : (2 : F) * A.det = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left h2

end Math3.Solutions.A2
