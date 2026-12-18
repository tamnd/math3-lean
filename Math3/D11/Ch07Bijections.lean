/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D11 Chapter 7: bijections

This module states and proves the results of Chapter 7 of the volume D11.

* Sign-reversing involutions and the sum of the signs.
* The recurrence `D_n = (n - 1) (D_{n-1} + D_{n-2})` for derangements, from Mathlib.
* Glaisher's theorem on partitions, from Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

open Finset

/-- **Lemma (Sign-reversing involutions).** Let `φ` be an involution of a finite signed set `X`
such that `ε(φ(x)) = -ε(x)` whenever `φ(x) ≠ x`. Then
`∑_{x ∈ X} ε(x) = ∑_{x ∈ X, φ(x) = x} ε(x)`.

In Lean: the signs `ε x` are integers, and `φ` maps `X` to itself. -/
@[book "lem:bij-involution"]
theorem bij_involution {α : Type*} [DecidableEq α] (X : Finset α) (ε : α → ℤ) (φ : α → α)
    (hmem : ∀ x ∈ X, φ x ∈ X) (hinv : ∀ x ∈ X, φ (φ x) = x)
    (hsign : ∀ x ∈ X, φ x ≠ x → ε (φ x) = -ε x) :
    ∑ x ∈ X, ε x = ∑ x ∈ X with φ x = x, ε x := by
  rw [← sum_filter_add_sum_filter_not X (fun x => φ x = x), add_eq_left]
  refine sum_involution (fun x _ => φ x) (fun x hx => ?_) (fun x hx _ => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · rw [mem_filter] at hx
    rw [hsign x hx.1 hx.2, add_neg_cancel]
  · exact (mem_filter.1 hx).2
  · rw [mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, fun h => hx.2 (h.symm.trans (hinv x hx.1))⟩
  · exact hinv x (mem_filter.1 hx).1

/-- **Proposition (A recurrence for derangements).** For `n ≥ 2`,
`D_n = (n - 1) (D_{n-1} + D_{n-2})`.

In Lean: `D_n` is the number of derangements of `Fin n`, and `n = m + 2`. The recurrence is
`numDerangements_add_two` of Mathlib. -/
@[book "prop:bij-derangement-recurrence"]
theorem bij_derangement_recurrence (m : ℕ) :
    Fintype.card (derangements (Fin (m + 2))) =
      (m + 1) * (Fintype.card (derangements (Fin (m + 1))) +
        Fintype.card (derangements (Fin m))) := by
  simp only [card_derangements_eq_numDerangements, Fintype.card_fin, numDerangements_add_two]
  ring

/-- **Theorem (Glaisher's theorem).** Let `k ≥ 2` and `n ≥ 0`. The partitions of `n` with no
part divisible by `k` are as many as the partitions of `n` in which no part occurs `k` or more
times.

In Lean: the statement is `Nat.Partition.card_restricted_eq_card_countRestricted` of Mathlib, and
it holds for `k = 1` too. -/
@[book "thm:bij-glaisher"]
theorem bij_glaisher (n : ℕ) {k : ℕ} (hk : 0 < k) :
    #(Nat.Partition.restricted n (¬ k ∣ ·)) = #(Nat.Partition.countRestricted n k) :=
  Nat.Partition.card_restricted_eq_card_countRestricted n hk

end Math3.D11
