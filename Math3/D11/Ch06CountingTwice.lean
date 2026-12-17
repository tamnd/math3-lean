/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 6: counting twice

This module states and proves the results of Chapter 6 of the volume D11.

* The three counts of a regular system of sets.
* The sum of `x (x - 1) / 2` over a list of real numbers and its least value at the mean.
* The sum of the numbers of fixed points of the permutations of `n` letters (IMO 1987).
* The LYM inequality and the Erdős-Ko-Rado theorem, from Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-! ### Regular systems of sets -/

lemma dbc_two_mul_choose_two (t : ℕ) : 2 * t.choose 2 = t * (t - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd

/-- **Proposition (The counts of a regular system).** Let `m` sets of `k` points each lie in a
set of `n` points, with `k ≥ 2`. Suppose that each point lies in exactly `r` of the sets, and
that each pair of different points lies in exactly `λ` of them. Then
`n r = m k`, `λ C(n, 2) = m C(k, 2)` and `λ (n - 1) = r (k - 1)`.

In Lean: the points are `Fin n` with `n ≥ 1`, and the sets are `B j` for `j : Fin m`. The
counts hold for every `k`. -/
@[book "prop:dbc-design"]
theorem dbc_design {n m k r l : ℕ} (hn : 0 < n) (B : Fin m → Finset (Fin n))
    (hk : ∀ j, #(B j) = k) (hr : ∀ x, #{j | x ∈ B j} = r)
    (hl : ∀ x y, x ≠ y → #{j | x ∈ B j ∧ y ∈ B j} = l) :
    n * r = m * k ∧ l * n.choose 2 = m * k.choose 2 ∧ l * (n - 1) = r * (k - 1) := by
  classical
  -- the pairs `(x, j)` with `x ∈ B j`
  have h1 : n * r = m * k := by
    have : ∑ x : Fin n, #{j | x ∈ B j} = ∑ j : Fin m, #(B j) := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    simpa [hr, hk] using this
  -- the pairs `(y, j)` with `y ≠ x` and `x, y ∈ B j`, for one point `x`
  have h3 : l * (n - 1) = r * (k - 1) := by
    let x : Fin n := ⟨0, hn⟩
    have hcount : ∑ y ∈ univ.erase x, #{j | x ∈ B j ∧ y ∈ B j} =
        ∑ j : Fin m, #{y ∈ univ.erase x | x ∈ B j ∧ y ∈ B j} := by
      simp only [card_filter]
      exact sum_comm
    have hleft : ∑ y ∈ univ.erase x, #{j | x ∈ B j ∧ y ∈ B j} = (n - 1) * l := by
      rw [sum_congr rfl fun y hy => hl x y (ne_of_mem_erase hy).symm, sum_const,
        card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, smul_eq_mul]
    have hright : ∀ j, #{y ∈ univ.erase x | x ∈ B j ∧ y ∈ B j} =
        if x ∈ B j then k - 1 else 0 := by
      intro j
      split_ifs with h
      · rw [show ({y ∈ univ.erase x | x ∈ B j ∧ y ∈ B j} : Finset (Fin n)) = (B j).erase x by
          ext y; simp [h], card_erase_of_mem h, hk]
      · simp [h]
    rw [hleft, sum_congr rfl fun j _ => hright j, ← sum_filter, sum_const, hr, smul_eq_mul]
      at hcount
    rw [mul_comm, hcount]
  refine ⟨h1, ?_, h3⟩
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  calc 2 * (l * n.choose 2) = l * (2 * n.choose 2) := by ring
    _ = n * (l * (n - 1)) := by rw [dbc_two_mul_choose_two]; ring
    _ = (n * r) * (k - 1) := by rw [h3]; ring
    _ = k * (k - 1) * m := by rw [h1]; ring
    _ = 2 * (m * k.choose 2) := by rw [← dbc_two_mul_choose_two]; ring

/-! ### The sum of `x (x - 1) / 2` -/

/-- The number `x (x - 1) / 2`, the binomial coefficient `C(x, 2)` for a real number `x`. -/
noncomputable def dbcChoose2 (x : ℝ) : ℝ := x * (x - 1) / 2

/-- **Lemma (The sum of `C(x, 2)`).** Let `x₁, …, x_n` be real numbers with mean
`x̄ = (x₁ + ⋯ + x_n) / n`, and write `C(x, 2) = x (x - 1) / 2`. Then
`∑ C(xᵢ, 2) ≥ n C(x̄, 2)`, with equality exactly when all the `xᵢ` are equal.

In Lean: the numbers are `x i` for `i : Fin n` with `n ≥ 1`, and all are equal when all are equal
to the mean. -/
@[book "lem:dbc-convex"]
theorem dbc_convex {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    n * dbcChoose2 ((∑ i, x i) / n) ≤ ∑ i, dbcChoose2 (x i) ∧
      (∑ i, dbcChoose2 (x i) = n * dbcChoose2 ((∑ i, x i) / n) ↔
        ∀ i, x i = (∑ i, x i) / n) := by
  set m := (∑ i, x i) / n with hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum : ∑ i, x i = n * m := by rw [hm]; field_simp
  have hterm : ∀ i, dbcChoose2 (x i) =
      1 / 2 * (x i - m) ^ 2 + (2 * m - 1) / 2 * x i - m ^ 2 / 2 := by
    intro i; unfold dbcChoose2; ring
  have key : ∑ i, dbcChoose2 (x i) = n * dbcChoose2 m + 1 / 2 * ∑ i, (x i - m) ^ 2 := by
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum]
    unfold dbcChoose2
    ring
  have hnn : 0 ≤ ∑ i, (x i - m) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [key]
    linarith
  rw [key]
  constructor
  · intro h
    have h0 : ∑ i, (x i - m) ^ 2 = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h0
    intro i
    have := h0 i (mem_univ i)
    rw [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  · intro h
    simp [h]

/-! ### Fixed points of permutations -/

lemma dbc_card_perm_apply (n : ℕ) (i j : Fin n) :
    #{σ : Equiv.Perm (Fin n) | σ i = j} = #{σ : Equiv.Perm (Fin n) | σ i = i} := by
  refine card_nbij' (fun σ => Equiv.swap i j * σ) (fun σ => Equiv.swap i j * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ]
  · intro σ _
    simp [← mul_assoc]
  · intro σ _
    simp [← mul_assoc]

lemma dbc_sum_fixed (n : ℕ) (hn : 0 < n) :
    ∑ σ : Equiv.Perm (Fin n), #{i | σ i = i} = n.factorial := by
  classical
  have hswap : ∑ σ : Equiv.Perm (Fin n), #{i | σ i = i} =
      ∑ i : Fin n, #{σ : Equiv.Perm (Fin n) | σ i = i} := by
    simp only [card_filter]
    exact sum_comm
  have hone : ∀ i : Fin n, n * #{σ : Equiv.Perm (Fin n) | σ i = i} = n.factorial := by
    intro i
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
      (t := univ) (f := fun σ => σ i) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
    have hj : ∀ j, #{σ ∈ (univ : Finset (Equiv.Perm (Fin n))) | σ i = j} =
        #{σ : Equiv.Perm (Fin n) | σ i = i} := fun j => dbc_card_perm_apply n i j
    rw [h, sum_congr rfl fun j _ => hj j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hnn : n * ∑ i : Fin n, #{σ : Equiv.Perm (Fin n) | σ i = i} = n * n.factorial := by
    rw [mul_sum, sum_congr rfl fun i _ => hone i, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hswap]
  exact Nat.eq_of_mul_eq_mul_left hn hnn

/-- **Proposition (IMO 1987, Problem 1).** For `n ≥ 1`, `∑_{k=0}^{n} k p_n(k) = n!`, where
`p_n(k)` is the number of permutations of `n` letters with exactly `k` fixed points. -/
@[book "prop:dbc-fixed-points"]
theorem dbc_fixed_points (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ range (n + 1), k * #{σ : Equiv.Perm (Fin n) | #{i | σ i = i} = k} = n.factorial := by
  classical
  rw [← dbc_sum_fixed n hn]
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), #{i | σ i = i} ∈ range (n + 1) := by
    intro σ _
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_filter_le _ _).trans (by simp)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun σ hσ => (mem_filter.1 hσ).2, sum_const, smul_eq_mul, mul_comm]

/-! ### Families of sets -/

/-- **Theorem (The LYM inequality).** Let `𝓕` be an antichain of subsets of `{1, …, n}`. Then
`∑_{A ∈ 𝓕} 1 / C(n, |A|) ≤ 1`.

In Lean: the set `{1, …, n}` is `Fin n`, and the statement is
`Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose` of Mathlib. -/
@[book "thm:dbc-lym"]
theorem dbc_lym {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    ∑ A ∈ F, 1 / (n.choose #A : ℝ) ≤ 1 := by
  simpa [one_div] using lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) hF

/-- **Theorem (The Erdős-Ko-Rado theorem).** Let `n ≥ 2 k`, and let `𝓕` be an intersecting
family of `k`-element subsets of `{1, …, n}`. Then `|𝓕| ≤ C(n - 1, k - 1)`.

In Lean: the set `{1, …, n}` is `Fin n`, and the statement is `Finset.erdos_ko_rado` of
Mathlib. -/
@[book "thm:dbc-ekr"]
theorem dbc_ekr {n k : ℕ} (hnk : 2 * k ≤ n) {F : Finset (Finset (Fin n))}
    (hF : (F : Set (Finset (Fin n))).Intersecting) (hk : ∀ A ∈ F, #A = k) :
    #F ≤ (n - 1).choose (k - 1) :=
  erdos_ko_rado hF (fun A hA => hk A hA) (by omega)

end Math3.D11
