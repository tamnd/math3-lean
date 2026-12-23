/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# C6 Chapter 9: Sparse representations

The statements of Chapter 9 of C6 Signal Processing. A vector of `𝕂^N` is a function
`Fin N → 𝕜` for `𝕜 = ℝ` or `ℂ` (`RCLike 𝕜`), with the norms `sprsNorm1` and `sprsNorm2` and the
number `sprsL0` of its nonzero entries. A dictionary is a matrix `A : Matrix (Fin m) (Fin N) 𝕜`,
its columns are `fun i => A i j`, and `A *ᵥ x` is the product with a vector.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open ComplexConjugate Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

open scoped Classical in
/-- The support of `x`, the set of the indices `j` with `x j ≠ 0`. -/
noncomputable def sprsSupport (x : Fin N → 𝕜) : Finset (Fin N) :=
  Finset.univ.filter fun j => x j ≠ 0

theorem mem_sprsSupport {x : Fin N → 𝕜} {j : Fin N} : j ∈ sprsSupport x ↔ x j ≠ 0 := by
  simp [sprsSupport]

/-- The number `‖x‖₀` of the nonzero entries of `x`, the size of its support. -/
noncomputable def sprsL0 (x : Fin N → 𝕜) : ℕ :=
  (sprsSupport x).card

/-- The norm `‖x‖₁ = ∑ j, |x j|`. -/
noncomputable def sprsNorm1 (x : Fin N → 𝕜) : ℝ :=
  ∑ j, ‖x j‖

/-- The 1-norm of a vector that vanishes off `S` is a sum over `S`. -/
theorem sprsNorm1_eq_sum_of_subset {x : Fin N → 𝕜} {S : Finset (Fin N)}
    (h : ∀ j ∉ S, x j = 0) : sprsNorm1 x = ∑ j ∈ S, ‖x j‖ := by
  rw [sprsNorm1]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [h j hj, norm_zero]

theorem sprsNorm1_eq_sum_support (x : Fin N → 𝕜) :
    sprsNorm1 x = ∑ j ∈ sprsSupport x, ‖x j‖ :=
  sprsNorm1_eq_sum_of_subset fun j hj => by
    by_contra hne
    exact hj (mem_sprsSupport.2 hne)

/-- The norm `‖x‖ = √(∑ j, |x j|²)`. -/
noncomputable def sprsNorm2 (x : Fin N → 𝕜) : ℝ :=
  √(∑ j, ‖x j‖ ^ 2)

/-- The error `σ_k x` of a best `k`-term approximation, the least `‖x - z‖` over the vectors `z`
with at most `k` nonzero entries, that is the `k`-sparse vectors. The error in the 1-norm is
`sprsSigma1`. -/
@[book "def:sprs-sparse"]
noncomputable def sprsSigma (k : ℕ) (x : Fin N → 𝕜) : ℝ :=
  ⨅ z : {z : Fin N → 𝕜 // sprsL0 z ≤ k}, sprsNorm2 (x - z.1)

/-- The error `σ_k (x)₁` of a best `k`-term approximation in the 1-norm. -/
noncomputable def sprsSigma1 (k : ℕ) (x : Fin N → 𝕜) : ℝ :=
  ⨅ z : {z : Fin N → 𝕜 // sprsL0 z ≤ k}, sprsNorm1 (x - z.1)

/-- A dictionary of `𝕂^m`: a matrix whose columns have norm `1` and span `𝕂^m`. It is redundant if
`N > m`, and the sparsest representations of `y` are `SprsSparsest A y`. -/
@[book "def:sprs-dictionary"]
def SprsDictionary (A : Matrix (Fin m) (Fin N) 𝕜) : Prop :=
  (∀ j, sprsNorm2 (fun i => A i j) = 1) ∧
    Submodule.span 𝕜 (Set.range fun j i => A i j) = ⊤

/-- `x` is a sparsest representation of `y`: `A x = y`, and `‖x‖₀ ≤ ‖z‖₀` whenever `A z = y`. -/
def SprsSparsest (A : Matrix (Fin m) (Fin N) 𝕜) (y : Fin m → 𝕜) (x : Fin N → 𝕜) : Prop :=
  A *ᵥ x = y ∧ ∀ z, A *ᵥ z = y → sprsL0 x ≤ sprsL0 z

/-- The spark of `A`, the smallest `‖v‖₀` of a vector `v ≠ 0` with `A v = 0`. -/
@[book "def:sprs-spark"]
noncomputable def sprsSpark (A : Matrix (Fin m) (Fin N) 𝕜) : ℕ :=
  sInf {n | ∃ v : Fin N → 𝕜, v ≠ 0 ∧ A *ᵥ v = 0 ∧ sprsL0 v = n}

/-- The inner product `⟨a_i, a_j⟩ = ∑ r, conj (A r i) A r j` of two columns. -/
def sprsInner (A : Matrix (Fin m) (Fin N) 𝕜) (i j : Fin N) : 𝕜 :=
  ∑ r, conj (A r i) * A r j

/-- The mutual coherence `μ A = max_{i ≠ j} |⟨a_i, a_j⟩|` of a dictionary. -/
@[book "def:sprs-coherence"]
noncomputable def sprsCoherence (A : Matrix (Fin m) (Fin N) 𝕜) : ℝ :=
  ⨆ i, ⨆ j, if i = j then 0 else ‖sprsInner A i j‖

theorem sprsInner_le_coherence (A : Matrix (Fin m) (Fin N) 𝕜) {i j : Fin N} (h : i ≠ j) :
    ‖sprsInner A i j‖ ≤ sprsCoherence A := by
  have h2 : ∀ i : Fin N, BddAbove (Set.range fun j => if i = j then 0 else ‖sprsInner A i j‖) :=
    fun i => (Set.finite_range _).bddAbove
  have h1 : BddAbove (Set.range fun i => ⨆ j, if i = j then 0 else ‖sprsInner A i j‖) :=
    (Set.finite_range _).bddAbove
  refine le_ciSup_of_le h1 i (le_ciSup_of_le (h2 i) j ?_)
  rw [ite_eq_right h]

theorem sprsCoherence_nonneg (A : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N) :
    0 ≤ sprsCoherence A := by
  have h2 : ∀ i : Fin N, BddAbove (Set.range fun j => if i = j then 0 else ‖sprsInner A i j‖) :=
    fun i => (Set.finite_range _).bddAbove
  have h1 : BddAbove (Set.range fun i => ⨆ j, if i = j then 0 else ‖sprsInner A i j‖) :=
    (Set.finite_range _).bddAbove
  exact le_ciSup_of_le h1 i (le_ciSup_of_le (h2 i) i (by rw [ite_eq_left rfl]))

/-- A column of norm `1` has `⟨a_i, a_i⟩ = 1`. -/
theorem sprsInner_self (A : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N)
    (h : sprsNorm2 (fun r => A r i) = 1) : sprsInner A i i = 1 := by
  rw [sprsNorm2, Real.sqrt_eq_one] at h
  rw [sprsInner]
  simp only [RCLike.conj_mul]
  exact_mod_cast h

/-- Vectors of the null space are spread out: `|v i| ≤ μ / (1 + μ) ‖v‖₁` when `A v = 0`. -/
@[book "lem:sprs-null-vector"]
theorem sprs_null_vector (A : Matrix (Fin m) (Fin N) 𝕜) (hA : SprsDictionary A)
    (v : Fin N → 𝕜) (hv : A *ᵥ v = 0) (i : Fin N) :
    ‖v i‖ ≤ sprsCoherence A / (1 + sprsCoherence A) * sprsNorm1 v := by
  set μ := sprsCoherence A
  have hμ := sprsCoherence_nonneg A i
  have h1 : ∑ j, sprsInner A i j * v j = 0 := by
    have : ∑ r, conj (A r i) * (A *ᵥ v) r = 0 := by simp [hv]
    rw [← this]
    simp only [sprsInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sprsInner_self A i (hA.1 i), one_mul,
    add_eq_zero_iff_eq_neg] at h1
  have h2 : ‖v i‖ ≤ μ * (sprsNorm1 v - ‖v i‖) := by
    rw [sprsNorm1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left,
      Finset.mul_sum, h1, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (sprsInner_le_coherence A (Finset.ne_of_mem_erase hj).symm) (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- Unique sparse representations: if `‖x‖₀ < spark A / 2` and `A z = A x` with `z ≠ x`, then
`‖z‖₀ > ‖x‖₀`; and `spark A ≥ 1 + 1/μ`.

In Lean: parts 1 and 3, with part 3 for a redundant dictionary with `μ > 0`.

Partial: Part 2, the two `k`-sparse vectors with the same image, and the last sentence are left
out. -/
@[book "thm:sprs-uniqueness"]
theorem sprs_uniqueness (A : Matrix (Fin m) (Fin N) 𝕜) :
    (∀ x z : Fin N → 𝕜, 2 * sprsL0 x < sprsSpark A → A *ᵥ z = A *ᵥ x → z ≠ x →
      sprsL0 x < sprsL0 z) ∧
    (SprsDictionary A → m < N → 0 < sprsCoherence A →
      1 + 1 / sprsCoherence A ≤ sprsSpark A) := by
  refine ⟨fun x z hx hz hzx => ?_, fun hA hmN hμ => ?_⟩
  · have hv : z - x ≠ 0 := sub_ne_zero.2 hzx
    have hAv : A *ᵥ (z - x) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have h1 : sprsSpark A ≤ sprsL0 (z - x) := Nat.sInf_le ⟨z - x, hv, hAv, rfl⟩
    have h2 : sprsL0 (z - x) ≤ sprsL0 z + sprsL0 x := by
      unfold sprsL0
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_union, mem_sprsSupport, mem_sprsSupport]
      rw [mem_sprsSupport, Pi.sub_apply] at hj
      by_contra! h
      exact hj (by rw [h.1, h.2, sub_zero])
    omega
  · set μ := sprsCoherence A
    have hne : {n | ∃ v : Fin N → 𝕜, v ≠ 0 ∧ A *ᵥ v = 0 ∧ sprsL0 v = n}.Nonempty := by
      have hk : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ :=
        LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hmN)
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
      exact ⟨_, v, hv0, hv, rfl⟩
    obtain ⟨v, hv0, hAv, hvs⟩ := Nat.sInf_mem hne
    rw [sprsSpark, ← hvs]
    have hpos : 0 < sprsNorm1 v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
      exact lt_of_lt_of_le (norm_pos_iff.2 hj)
        (Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ j))
    have hsum : sprsNorm1 v ≤ sprsL0 v * (μ / (1 + μ) * sprsNorm1 v) := by
      have := Finset.sum_le_card_nsmul (sprsSupport v) (fun j => ‖v j‖)
        (μ / (1 + μ) * sprsNorm1 v) fun j _ => sprs_null_vector A hA v hAv j
      rw [← sprsNorm1_eq_sum_support, nsmul_eq_mul] at this
      exact this
    have h3 : 1 ≤ sprsL0 v * (μ / (1 + μ)) := by
      have := hsum
      rw [← mul_assoc] at this
      exact (le_mul_iff_one_le_left hpos).1 this
    have h4 : 1 + μ ≤ sprsL0 v * μ := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith), one_mul] at h3
      exact h3
    rw [← sub_nonneg]
    have : (sprsL0 v : ℝ) - (1 + 1 / μ) = (sprsL0 v * μ - (1 + μ)) / μ := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) hμ.le

/-- `x` is a solution of basis pursuit for `y`: `A x = y`, and `‖x‖₁ ≤ ‖z‖₁` whenever
`A z = y`. -/
@[book "def:sprs-basis-pursuit"]
def SprsBasisPursuit (A : Matrix (Fin m) (Fin N) 𝕜) (y : Fin m → 𝕜) (x : Fin N → 𝕜) : Prop :=
  A *ᵥ x = y ∧ ∀ z, A *ᵥ z = y → sprsNorm1 x ≤ sprsNorm1 z

end Math3.C6
