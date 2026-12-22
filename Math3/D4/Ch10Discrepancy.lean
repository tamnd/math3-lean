/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Math3.Core

/-!
# D4 Chapter 10: discrepancy

This module states definitions and a lemma of Chapter 10 of the volume D4: colorings and the
discrepancy of a set system, Hadamard matrices, partial colorings, the bound
`∑_{i ≤ α n} C(n, i) ≤ 2^{h(α) n}` on sums of binomial coefficients, and the hereditary and the
linear discrepancy.

A set system `(S_1, …, S_m)` on a finite type `X` is a map `S : Fin m → Finset X`. A coloring is a
map `χ : X → ℤ` with values `±1`.

Not stated here: the bounds on the discrepancy (random colorings, Hadamard sets, the partial
coloring lemma, Spencer's theorem, the theorem of Beck and Fiala, the bound on the linear
discrepancy, arithmetic progressions) and the algorithms.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

section Discrepancy

variable {X : Type*} {m : ℕ}

/-- Book: a coloring is a map `χ : X → {-1, 1}`. -/
@[book "def:dsc-discrepancy"]
def IsColoringBook (χ : X → ℤ) : Prop :=
  ∀ j, χ j = 1 ∨ χ j = -1

/-- Book: for a set `S ⊆ X` let `χ(S) = ∑_{j ∈ S} χ(j)`, with `χ(∅) = 0`. -/
@[book "def:dsc-discrepancy"]
def setSumBook (χ : X → ℤ) (S : Finset X) : ℤ :=
  ∑ j ∈ S, χ j

theorem setSumBook_empty (χ : X → ℤ) : setSumBook χ ∅ = 0 := sum_empty

/-- Book: the discrepancy of `χ` on `𝒮` is `disc(𝒮, χ) = max_i |χ(S_i)|`.

For `m = 0` the maximum over the empty family is `0`; the book has `m ≥ 1`. -/
@[book "def:dsc-discrepancy"]
def discColBook (S : Fin m → Finset X) (χ : X → ℤ) : ℕ :=
  univ.sup fun i => (setSumBook χ (S i)).natAbs

/-- Book: the discrepancy of `𝒮` is `disc(𝒮) = min_χ disc(𝒮, χ)`, the minimum over all
`2^{|X|}` colorings.

The minimum is written as an infimum of natural numbers; `discBook_spec` shows that a coloring
attains it. The book has `X` nonempty and `m ≥ 1`; the definition does not need them. -/
@[book "def:dsc-discrepancy"]
noncomputable def discBook (S : Fin m → Finset X) : ℕ :=
  sInf (discColBook S '' {χ | IsColoringBook χ})

theorem isColoringBook_one : IsColoringBook (fun _ : X => (1 : ℤ)) := fun _ => Or.inl rfl

theorem discBook_le (S : Fin m → Finset X) {χ : X → ℤ} (hχ : IsColoringBook χ) :
    discBook S ≤ discColBook S χ :=
  Nat.sInf_le ⟨χ, hχ, rfl⟩

/-- Some coloring attains the minimum in the discrepancy. -/
theorem discBook_spec (S : Fin m → Finset X) :
    ∃ χ, IsColoringBook χ ∧ discColBook S χ = discBook S := by
  obtain ⟨χ, hχ, h⟩ := Nat.sInf_mem (s := discColBook S '' {χ | IsColoringBook χ})
    ⟨_, (fun _ : X => (1 : ℤ)), isColoringBook_one, rfl⟩
  exact ⟨χ, hχ, h⟩

/-- Book: a partial coloring of a finite set `X` is a map `y : X → {-1, 0, 1}`. -/
@[book "def:dsc-partial-coloring"]
def IsPartialColoringBook (y : X → ℤ) : Prop :=
  ∀ j, y j = -1 ∨ y j = 0 ∨ y j = 1

/-- Book: the points `j` with `y(j) ≠ 0` are colored, and the points with `y(j) = 0` are not. For
`S ⊆ X` the sum `y(S) = ∑_{j ∈ S} y(j)` is `setSumBook y S`. -/
@[book "def:dsc-partial-coloring"]
def coloredBook [Fintype X] (y : X → ℤ) : Finset X :=
  univ.filter fun j => y j ≠ 0

theorem IsColoringBook.isPartialColoringBook {χ : X → ℤ} (hχ : IsColoringBook χ) :
    IsPartialColoringBook χ := fun j => (hχ j).elim (fun h => Or.inr (Or.inr h)) Or.inl

/-- A coloring colors every point. -/
theorem IsColoringBook.coloredBook_eq [Fintype X] {χ : X → ℤ} (hχ : IsColoringBook χ) :
    coloredBook χ = univ := by
  ext j
  simp only [coloredBook, mem_filter, mem_univ, true_and, iff_true]
  rcases hχ j with h | h <;> simp [h]


/-- Book: the hereditary discrepancy of `𝒮` is `herdisc(𝒮) = max_J disc(𝒮|_J)`, the maximum over
all nonempty sets `J ⊆ [n]`.

The system `𝒮|_J` is `(S_1 ∩ J, …, S_m ∩ J)`. Its colorings here are colorings of all of `X`;
the points outside `J` do not count, so the discrepancy is that of `𝒮|_J` on `J`. -/
@[book "def:dsc-hereditary"]
noncomputable def herdiscBook [Fintype X] [DecidableEq X] (S : Fin m → Finset X) : ℕ :=
  (univ.filter fun J : Finset X => J.Nonempty).sup fun J => discBook fun i => S i ∩ J

/-- Book: the linear discrepancy of `𝒮` is
`lindisc(𝒮) = max_{w ∈ [-1, 1]^n} min_{x ∈ {-1, 1}^n} max_i |∑_{j ∈ S_i} (x_j - w_j)|`.

The outer maximum is written as a supremum and the minimum as an infimum. -/
@[book "def:dsc-hereditary"]
noncomputable def lindiscBook (S : Fin m → Finset X) : ℝ :=
  sSup ((fun w : X → ℝ =>
      sInf ((fun x : X → ℤ => ⨆ i, |∑ j ∈ S i, ((x j : ℝ) - w j)|) '' {x | IsColoringBook x})) ''
    {w | ∀ j, w j ∈ Set.Icc (-1 : ℝ) 1})

/-- The discrepancy is at most the hereditary discrepancy. -/
theorem discBook_le_herdiscBook [Fintype X] [DecidableEq X] [Nonempty X] (S : Fin m → Finset X) :
    discBook S ≤ herdiscBook S := by
  have h := le_sup (f := fun J : Finset X => discBook fun i => S i ∩ J)
    (mem_filter.2 ⟨mem_univ univ, univ_nonempty⟩)
  simpa [herdiscBook] using h

end Discrepancy

section Hadamard

/-- Book: let `n ≥ 1`. A Hadamard matrix of order `n` is an `n × n` matrix `H` with entries in
`{-1, 1}` such that `Hᵀ H = n I`.

The order `n = 0` is allowed here; the empty matrix is a Hadamard matrix of order `0`. -/
@[book "def:dsc-hadamard"]
def IsHadamardBook {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H.transpose * H = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- The `1 × 1` matrix `(1)` is a Hadamard matrix of order `1`. -/
theorem isHadamardBook_one : IsHadamardBook (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  refine ⟨fun i j => Or.inl ?_, by simp⟩
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]

end Hadamard

section BinomialSum

/-- The binary entropy `h(α) = -α log₂ α - (1 - α) log₂ (1 - α)`. -/
noncomputable def binEntropyBook (α : ℝ) : ℝ :=
  -α * Real.logb 2 α - (1 - α) * Real.logb 2 (1 - α)

/-- Book: let `n ≥ 1` and `0 < α ≤ 1/2`, and let
`h(α) = -α log₂ α - (1 - α) log₂ (1 - α)`. Then `∑_{0 ≤ i ≤ α n} C(n, i) ≤ 2^{h(α) n}`.

The bound holds for `n = 0` too, so the hypothesis `n ≥ 1` is dropped. -/
@[book "prop:dsc-binomial-sum"]
theorem binomial_sum_book {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1 / 2) :
    ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ α * n), (n.choose i : ℝ) ≤
      (2 : ℝ) ^ (binEntropyBook α * n) := by
  have hβ0 : 0 < 1 - α := by linarith
  have hαβ : α ≤ 1 - α := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2 : (2 : ℝ) ^ (binEntropyBook α * n) =
      Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α)))) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    simp only [binEntropyBook, Real.logb]
    field_simp
    ring
  have key : ∀ i : ℕ, i ∈ range (n + 1) → (i : ℝ) ≤ α * n →
      1 ≤ α ^ i * (1 - α) ^ (n - i) *
        Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α)))) := by
    intro i hi hiα
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hpos : 0 < α ^ i * (1 - α) ^ (n - i) := mul_pos (pow_pos h0 i) (pow_pos hβ0 _)
    rw [← Real.exp_log hpos, ← Real.exp_add]
    apply Real.one_le_exp
    rw [Real.log_mul (pow_pos h0 i).ne' (pow_pos hβ0 _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hin]
    have hlog : Real.log α ≤ Real.log (1 - α) := Real.log_le_log h0 hαβ
    nlinarith [mul_nonneg (sub_nonneg.2 hiα) (sub_nonneg.2 hlog)]
  have hterm : ∀ i : ℕ, i ∈ range (n + 1) → 0 ≤ (n.choose i : ℝ) * (α ^ i * (1 - α) ^ (n - i) *
      Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α))))) := fun i _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg h0.le _) (pow_nonneg hβ0.le _)) (Real.exp_pos _).le)
  calc ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ α * n), (n.choose i : ℝ)
      ≤ ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ α * n), (n.choose i : ℝ) *
          (α ^ i * (1 - α) ^ (n - i) *
            Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α))))) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_filter] at hi
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (key i hi.1 hi.2)
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (α ^ i * (1 - α) ^ (n - i) *
          Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α))))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hterm i hi
    _ = Real.exp (-(n * (α * Real.log α + (1 - α) * Real.log (1 - α)))) *
          (α + (1 - α)) ^ n := by
        rw [add_pow, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ = (2 : ℝ) ^ (binEntropyBook α * n) := by
        rw [h2, show α + (1 - α) = 1 by ring, one_pow, mul_one]

end BinomialSum

end Math3.D4
