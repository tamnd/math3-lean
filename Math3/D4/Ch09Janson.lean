/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D4.Ch08CorrelationInequalities

/-!
# D4 Chapter 9: the setting of Janson's inequality

This module states the setting of Chapter 9 of the volume D4: a random subset `R` of a finite set
`Ω` that holds each point `x` with probability `p_x`, independently, sets `B_1, …, B_m` and the
events `A_i = {B_i ⊆ R}`, and the two sums `μ` and `Δ` of Janson's inequality. The law of `R` is
the product measure `μ_p` of Chapter 8. The module proves that `ℙ(A_i) = ∏_{x ∈ B_i} p_x` and
that `ℙ(A_i ∩ A_j)` is the probability of the event `B_i ∪ B_j ⊆ R`.

Not stated here: Janson's inequality, its extended form, Brun's sieve and their applications.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The probability `ℙ(B ⊆ R)` of the event that the random set `R` holds the set `B`, when `R`
holds each `x` with probability `p_x`, independently. -/
def probEventBook (p : Ω → ℝ) (B : Finset Ω) : ℝ :=
  prodMeasureBook p (univ.filter fun R => B ⊆ R)

/-- The event `B ⊆ R` has probability `∏_{x ∈ B} p_x`. -/
theorem probEventBook_eq_prod (p : Ω → ℝ) (B : Finset Ω) : probEventBook p B = ∏ x ∈ B, p x := by
  unfold probEventBook prodMeasureBook prodWeightBook
  rw [sum_filter]
  have h : ∀ R : Finset Ω, (if B ⊆ R then ∏ x, (if x ∈ R then p x else 1 - p x) else 0) =
      ∏ x, (if x ∈ R then p x else if x ∈ B then 0 else 1 - p x) := by
    intro R
    split_ifs with hBR
    · refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ R
      · simp [hx]
      · simp [hx, show x ∉ B from fun h => hx (hBR h)]
    · obtain ⟨x, hxB, hxR⟩ := not_subset.1 hBR
      exact (prod_eq_zero (mem_univ x) (by simp [hxB, hxR])).symm
  rw [sum_congr rfl fun R _ => h R, sum_prod_ite]
  calc ∏ x, (p x + if x ∈ B then 0 else 1 - p x) = ∏ x, (if x ∈ B then p x else 1) :=
        prod_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [hx]
    _ = ∏ x ∈ B, p x := by rw [prod_ite_mem, univ_inter]

theorem probEventBook_empty (p : Ω → ℝ) : probEventBook p ∅ = 1 := by
  simp [probEventBook_eq_prod]

theorem probEventBook_nonneg {p : Ω → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (B : Finset Ω) :
    0 ≤ probEventBook p B :=
  prodMeasureBook_nonneg hp _

/-- The event `A_i ∩ A_j = {B_i ⊆ R} ∩ {B_j ⊆ R}` is the event `B_i ∪ B_j ⊆ R`. -/
theorem prodMeasureBook_and (p : Ω → ℝ) (B C : Finset Ω) :
    prodMeasureBook p (univ.filter fun R => B ⊆ R ∧ C ⊆ R) = probEventBook p (B ∪ C) := by
  unfold probEventBook
  congr 1
  ext R
  simp [union_subset_iff]

variable {m : ℕ}

/-- Book: let `Ω` be a finite set, and let `p_x ∈ [0, 1]` for each `x ∈ Ω`. Let `R` be the random
subset of `Ω` that holds each `x` with probability `p_x`, independently. Let `B_1, …, B_m` be
subsets of `Ω`, with `m ≥ 0`, and let `A_i` be the event `B_i ⊆ R`. Put
`μ = ∑_{i=1}^m ℙ(A_i)`.

The probabilities are those of the product measure `μ_p` of Chapter 8; the bound `p_x ∈ [0, 1]`
is a hypothesis of the lemmas that use it. -/
@[book "def:jsn-setting"]
def jansonMuBook (p : Ω → ℝ) (B : Fin m → Finset Ω) : ℝ :=
  ∑ i, probEventBook p (B i)

/-- Book: for `i ≠ j` write `i ∼ j` when `B_i ∩ B_j ≠ ∅`. Put
`Δ = ∑_{(i, j) : i ∼ j} ℙ(A_i ∩ A_j)`, where `Δ` is a sum over the ordered pairs. -/
@[book "def:jsn-setting"]
def jansonDeltaBook (p : Ω → ℝ) (B : Fin m → Finset Ω) : ℝ :=
  ∑ ij ∈ univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2 ∧ (B ij.1 ∩ B ij.2).Nonempty),
    prodMeasureBook p (univ.filter fun R => B ij.1 ⊆ R ∧ B ij.2 ⊆ R)

/-- The sum `μ` is `∑_i ∏_{x ∈ B_i} p_x`. -/
theorem jansonMuBook_eq (p : Ω → ℝ) (B : Fin m → Finset Ω) :
    jansonMuBook p B = ∑ i, ∏ x ∈ B i, p x := by
  simp [jansonMuBook, probEventBook_eq_prod]

/-- The sum `Δ` is `∑_{(i, j) : i ∼ j} ∏_{x ∈ B_i ∪ B_j} p_x`. -/
theorem jansonDeltaBook_eq (p : Ω → ℝ) (B : Fin m → Finset Ω) :
    jansonDeltaBook p B =
      ∑ ij ∈ univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2 ∧ (B ij.1 ∩ B ij.2).Nonempty),
        ∏ x ∈ B ij.1 ∪ B ij.2, p x := by
  unfold jansonDeltaBook
  exact sum_congr rfl fun ij _ => by rw [prodMeasureBook_and, probEventBook_eq_prod]

theorem jansonMuBook_nonneg {p : Ω → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (B : Fin m → Finset Ω) : 0 ≤ jansonMuBook p B :=
  sum_nonneg fun i _ => probEventBook_nonneg hp (B i)

theorem jansonDeltaBook_nonneg {p : Ω → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (B : Fin m → Finset Ω) : 0 ≤ jansonDeltaBook p B :=
  sum_nonneg fun _ _ => prodMeasureBook_nonneg hp _

end Math3.D4
