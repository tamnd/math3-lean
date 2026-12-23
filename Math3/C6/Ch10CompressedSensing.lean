/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.C6.Ch09Sparse

/-!
# C6 Chapter 10: Compressed sensing

The statements of Chapter 10 of C6 Signal Processing, with the vectors, norms and matrices of
Chapter 9: `x : Fin N → 𝕜`, `sprsNorm1`, `sprsNorm2`, `sprsL0` and `A : Matrix (Fin m) (Fin N) 𝕜`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- The null space property of order `k`: every `h ≠ 0` with `A h = 0` has
`‖h_S‖₁ < ‖h‖₁ / 2` for each set `S` of at most `k` indices. -/
@[book "def:cpsr-null-space-property"]
def CpsrNullSpaceProperty (A : Matrix (Fin m) (Fin N) 𝕜) (k : ℕ) : Prop :=
  ∀ h : Fin N → 𝕜, h ≠ 0 → A *ᵥ h = 0 → ∀ S : Finset (Fin N), S.card ≤ k →
    ∑ j ∈ S, ‖h j‖ < 1 / 2 * sprsNorm1 h

/-- Under the null space property, a `k`-sparse `x` has a smaller 1-norm than each other `z`
with `A z = A x`. -/
theorem cpsr_norm1_lt (A : Matrix (Fin m) (Fin N) 𝕜) {k : ℕ} (hA : CpsrNullSpaceProperty A k)
    {x z : Fin N → 𝕜} (hx : sprsL0 x ≤ k) (hz : A *ᵥ z = A *ᵥ x) (hzx : z ≠ x) :
    sprsNorm1 x < sprsNorm1 z := by
  set h := z - x with hh_def
  have hh : h ≠ 0 := sub_ne_zero.2 hzx
  have hAh : A *ᵥ h = 0 := by rw [hh_def, Matrix.mulVec_sub, hz, sub_self]
  set S := sprsSupport x
  have hS := hA h hh hAh S hx
  have hj : ∀ j, ‖x j‖ + ‖h j‖ - 2 * (if j ∈ S then ‖h j‖ else 0) ≤ ‖z j‖ := by
    intro j
    have e : h j = z j - x j := rfl
    by_cases hjS : j ∈ S
    · rw [ite_eq_left hjS, e]
      have := norm_sub_norm_le (x j) (z j)
      rw [norm_sub_rev] at this
      linarith
    · have hx0 : x j = 0 := by
        by_contra hne
        exact hjS (mem_sprsSupport.2 hne)
      rw [ite_eq_right hjS, e, hx0, sub_zero, norm_zero]
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter] at hsum
  unfold sprsNorm1 at hS ⊢
  linarith

/-- Recovery and the null space: `A` has the null space property of order `k` if and only if
each `k`-sparse `x` is the only solution of basis pursuit for `y = A x`. -/
@[book "thm:cpsr-null-space"]
theorem cpsr_null_space (A : Matrix (Fin m) (Fin N) 𝕜) (k : ℕ) :
    CpsrNullSpaceProperty A k ↔
      ∀ x : Fin N → 𝕜, sprsL0 x ≤ k → ∀ z, SprsBasisPursuit A (A *ᵥ x) z ↔ z = x := by
  constructor
  · intro hA x hx z
    constructor
    · rintro ⟨hz, hmin⟩
      by_contra hzx
      have h1 := cpsr_norm1_lt A hA hx hz hzx
      have h2 := hmin x rfl
      linarith
    · intro e
      rw [e]
      refine ⟨rfl, fun w hw => ?_⟩
      by_cases hwx : w = x
      · rw [hwx]
      · exact (cpsr_norm1_lt A hA hx hw hwx).le
  · intro H h hh hAh S hS
    set x : Fin N → 𝕜 := fun j => if j ∈ S then h j else 0 with hx_def
    set z : Fin N → 𝕜 := fun j => if j ∈ S then 0 else -h j with hz_def
    have hxz : x - z = h := by
      funext j
      by_cases hj : j ∈ S <;> simp [x, z, hj]
    have hx : sprsL0 x ≤ k := by
      refine (Finset.card_le_card fun j hj => ?_).trans hS
      rw [mem_sprsSupport] at hj
      by_contra hjS
      exact hj (by simp [x, hjS])
    have hz : A *ᵥ z = A *ᵥ x := by
      have : A *ᵥ x - A *ᵥ z = 0 := by rw [← Matrix.mulVec_sub, hxz, hAh]
      exact (sub_eq_zero.1 this).symm
    have hzx : z ≠ x := by
      intro e
      apply hh
      rw [← hxz, e, sub_self]
    have hxbp := (H x hx x).2 rfl
    have hzbp : ¬SprsBasisPursuit A (A *ᵥ x) z := fun hb => hzx ((H x hx z).1 hb)
    have hlt : sprsNorm1 x < sprsNorm1 z := by
      rcases (hxbp.2 z hz).lt_or_eq with h1 | h1
      · exact h1
      · exact absurd ⟨hz, fun w hw => by rw [← h1]; exact hxbp.2 w hw⟩ hzbp
    have e1 : sprsNorm1 x = ∑ j ∈ S, ‖h j‖ := by
      rw [sprsNorm1_eq_sum_of_subset (S := S) fun j hj => by simp [x, hj]]
      exact Finset.sum_congr rfl fun j hj => by simp [x, hj]
    have e2 : sprsNorm1 h = sprsNorm1 x + sprsNorm1 z := by
      unfold sprsNorm1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [x, z, hj]
    rw [← e1]
    linarith

/-- The restricted isometry constant `δ_k` of `A`, the least `δ ≥ 0` with
`(1 - δ) ‖x‖² ≤ ‖A x‖² ≤ (1 + δ) ‖x‖²` for all `k`-sparse `x`. -/
@[book "def:cpsr-isometry"]
noncomputable def cpsrIsometry (A : Matrix (Fin m) (Fin N) 𝕜) (k : ℕ) : ℝ :=
  sInf {δ : ℝ | 0 ≤ δ ∧ ∀ x : Fin N → 𝕜, sprsL0 x ≤ k →
    (1 - δ) * sprsNorm2 x ^ 2 ≤ sprsNorm2 (A *ᵥ x) ^ 2 ∧
      sprsNorm2 (A *ᵥ x) ^ 2 ≤ (1 + δ) * sprsNorm2 x ^ 2}

end Math3.C6
