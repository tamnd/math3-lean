/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch10Orthogonality

/-!
# A1 Linear Algebra, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of A1 Linear Algebra. Each proof here is
complete.
-/

open Matrix Module
open scoped InnerProductSpace

namespace Math3.Solutions.A1

open Math3.A1

/-- Solution of the exercise `exr:orth-complement-proof`. A vector `v` of `W^⊥` is
`∑ i, ⟨v, q i⟩ q i`, and the terms with `i < k` vanish since `q i` lies in `W`; each `q i` with
`i ≥ k` is orthogonal to the basis of `W`. The three claims are `orth_complement_any`. For the
last part, `(U + W)^⊥ = U^⊥ ∩ W^⊥` is Mathlib's `Submodule.inf_orthogonal`, and the second
equation follows from the first for `U^⊥` and `W^⊥` with `(X^⊥)^⊥ = X`. -/
@[book "exr:orth-complement-proof"]
theorem orthComplementProof : Math3.Exercises.A1.OrthComplementProof := by
  refine ⟨?_, fun V _ _ _ W => (orth_complement_any W).2, fun V _ _ _ U W => ⟨?_, ?_⟩⟩
  · intro V _ _ _ W k n hk q hq hW
    apply le_antisymm
    · intro v hv
      rw [(orth_coordinates.2 q hq v)]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : k ≤ i.val
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hqi : q i ∈ W := by
          rw [← hW]
          exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
        rw [(Submodule.mem_orthogonal' W v).mp hv _ hqi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : k ≤ i.val := hi
      rw [← hW, SetLike.mem_coe, mem_orthogonal_span_range_iff]
      intro j
      have hne : i ≠ Fin.castLE hk j := fun h => by
        have h' : i.val = j.val := congrArg Fin.val h
        have := j.2
        omega
      rw [hq.1 i, ite_eq_right hne]
  · exact (Submodule.inf_orthogonal U W).symm
  · rw [← Submodule.orthogonal_orthogonal (Uᗮ ⊔ Wᗮ), ← Submodule.inf_orthogonal]
    simp only [Submodule.orthogonal_orthogonal]

/-- Solution of the exercise `exr:orth-group`. Parts 1 and 2 are `orth_matrix_group` and
`eq_diagonal_of_orthogonal_upperTriangular`. For part 3, `isQR_unique` shows that
`D = R₂ R₁⁻¹` is upper triangular with `Dᵀ D = I`, so `D` is diagonal with entries `1` or `-1`
by part 2, and the positive diagonals of `R₁` and `R₂` force `D = I`. -/
@[book "exr:orth-group"]
theorem orthGroup : Math3.Exercises.A1.OrthGroup :=
  ⟨fun _ _ _ h₁ h₂ => (orth_matrix_group h₁ h₁ h₂).1,
    fun _ _ hQ => (orth_matrix_group hQ hQ hQ).2.2.2,
    fun _ _ hQ hU => eq_diagonal_of_orthogonal_upperTriangular hQ hU,
    fun _ _ _ _ _ _ h₁ h₂ hp₁ hp₂ => isQR_unique h₁ h₂ hp₁ hp₂⟩

end Math3.Solutions.A1
