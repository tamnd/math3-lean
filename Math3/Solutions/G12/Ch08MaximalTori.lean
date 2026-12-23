/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Transfer
import Math3.Exercises.G12.Ch08MaximalTori

/-!
# G12 Lie Groups, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch08MaximalTori`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:mtor-lean`.
Let `C` be the centralizer of `s`. As `P` is abelian, both `P` and `g⁻¹Pg` lie in `C`, and they
are Sylow subgroups of `C`. Sylow's theorem in `C` gives the element `n`. Mathlib has this result
as `Sylow.conj_eq_normalizer_conj_of_mem`, for `g⁻¹sg` in the place of `gsg⁻¹`. -/
@[book "exr:mtor-lean"]
theorem mtorLean : MtorLean.{u} := by
  delta MtorLean
  intro G _ _ p _ P hP s t g hs ht h
  have hC : IsMulCommutative (P : Subgroup G) :=
    ⟨⟨fun a b => Subtype.ext (hP a a.2 b b.2)⟩⟩
  obtain ⟨n, hn, e⟩ := P.conj_eq_normalizer_conj_of_mem s g⁻¹ hs (by simpa [← h] using ht)
  exact ⟨n⁻¹, inv_mem hn, by simpa [h] using e⟩

end Math3.Solutions.G12
