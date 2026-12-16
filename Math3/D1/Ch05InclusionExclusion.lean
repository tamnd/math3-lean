/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.D1.Ch03Binomial

/-!
# D1 Chapter 5: Inclusion and exclusion

This module states and proves the results of Chapter 5 of the volume D1.

* The size of a union of two and of three finite sets.
* The principle of inclusion and exclusion for finsets `A i` inside a finset `U`, indexed by a
  finite type `ι`. The set `A_J` of the book is `ieInter U A J`, the elements of `U` that lie in
  each `A i` with `i ∈ J`. The proof counts each element by its set of properties `ieProps A x`.
  Mathlib's own form is `Finset.inclusion_exclusion_card_biUnion`.
* Derangements: the number `D_n` is `ieNumDerangements n`, equal to Mathlib's `numDerangements n`.
  The formula `D_n = n! ∑ (-1) ^ k / k!`, the recurrence `D_n = n D_{n-1} + (-1) ^ n`, the bound
  `|D_n / n! - 1/e| ≤ 1/(n+1)!`, and `D_n` is the integer nearest to `n!/e`.
* Surjections: the number `Sur(n, k)` is `ieSur n k`. Its formula by inclusion and exclusion, two
  identities, and `Sur(n, k) = k! S(n, k)` with Mathlib's `Nat.stirlingSecond`.
* Euler's totient: the product formula from Mathlib's `Nat.totient_eq_mul_prod_factors`, and the
  totient sieve as a function that runs.
* The Bonferroni inequalities, from the partial alternating sums of Chapter 3.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Nat

/-! ### Two and three sets -/

/-- **Two sets.** Let `A` and `B` be finite sets. Then `|A ∪ B| = |A| + |B| - |A ∩ B|`.

In Lean: the sets are finsets. The subtraction is in `ℕ`, where it is exact since
`|A ∩ B| ≤ |A|`. Mathlib's form is `Finset.card_union_add_card_inter`. -/
@[book "prop:ie-two-sets"]
theorem ie_two_sets {α : Type*} [DecidableEq α] (A B : Finset α) :
    #(A ∪ B) = #A + #B - #(A ∩ B) := by
  have h := card_union_add_card_inter A B
  omega

/-- The rule for two sets, with the subtraction in `ℤ`. -/
theorem ie_two_sets_int {α : Type*} [DecidableEq α] (A B : Finset α) :
    (#(A ∪ B) : ℤ) = #A + #B - #(A ∩ B) := by
  have h := card_union_add_card_inter A B
  omega

/-- **Three sets.** Let `A`, `B` and `C` be finite sets. Then
`|A ∪ B ∪ C| = |A| + |B| + |C| - |A ∩ B| - |A ∩ C| - |B ∩ C| + |A ∩ B ∩ C|`.

In Lean: the sizes are cast to `ℤ`. -/
@[book "prop:ie-three-sets"]
theorem ie_three_sets {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (#(A ∪ B ∪ C) : ℤ) =
      #A + #B + #C - #(A ∩ B) - #(A ∩ C) - #(B ∩ C) + #(A ∩ B ∩ C) := by
  have h : (A ∪ B) ∩ C = A ∩ C ∪ B ∩ C := union_inter_distrib_right A B C
  have h' : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [mem_inter]
    tauto
  rw [ie_two_sets_int (A ∪ B) C, ie_two_sets_int A B, h, ie_two_sets_int, h']
  ring

/-! ### The general principle -/

section General

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The set `A_J` of the book: the elements of `U` that lie in each `A i` with `i ∈ J`. So
`A_∅ = U`, and `A_J` is the intersection of the `A i` with `i ∈ J` when each `A i ⊆ U`. -/
def ieInter (U : Finset α) (A : ι → Finset α) (J : Finset ι) : Finset α :=
  U.filter fun x => ∀ i ∈ J, x ∈ A i

/-- The set `M(x)` of the properties of `x`: the indices `i` with `x ∈ A i`. -/
def ieProps (A : ι → Finset α) (x : α) : Finset ι :=
  univ.filter fun i => x ∈ A i

theorem ieInter_empty (U : Finset α) (A : ι → Finset α) : ieInter U A ∅ = U := by
  simp [ieInter]

/-- An element lies in `A_J` exactly when `J ⊆ M(x)`, so `|A_J|` counts the `x ∈ U` with
`J ⊆ M(x)`. -/
theorem ie_card_inter (U : Finset α) (A : ι → Finset α) (J : Finset ι) :
    (#(ieInter U A J) : ℤ) = ∑ x ∈ U, if J ⊆ ieProps A x then 1 else 0 := by
  have h : ∀ x, (∀ i ∈ J, x ∈ A i) ↔ J ⊆ ieProps A x := fun x => by
    simp [ieProps, subset_iff]
  rw [ieInter, card_filter]
  push_cast
  simp only [h]

/-- The elements with none of the properties are those with `M(x) = ∅`. -/
theorem ie_sdiff_eq_filter (U : Finset α) (A : ι → Finset α) :
    U \ univ.biUnion A = U.filter fun x => ieProps A x = ∅ := by
  ext x
  simp [ieProps, filter_eq_empty_iff]

/-- The alternating sum of the `|A_J|` counts the elements with no property. -/
theorem ie_sum_neg_one_pow (U : Finset α) (A : ι → Finset α) :
    ∑ J : Finset ι, (-1 : ℤ) ^ #J * #(ieInter U A J) = #(U \ univ.biUnion A) := by
  simp_rw [ie_card_inter, mul_sum]
  rw [sum_comm]
  have hx : ∀ x, ∑ J : Finset ι, (-1 : ℤ) ^ #J * (if J ⊆ ieProps A x then 1 else 0) =
      if ieProps A x = ∅ then 1 else 0 := by
    intro x
    rw [← sum_powerset_neg_one_pow_card]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext J
    simp
  rw [sum_congr rfl fun x _ => hx x, sum_boole, ie_sdiff_eq_filter]

/-- **Inclusion and exclusion.** Let `A_1, ..., A_n` be subsets of a finite set `U`. The number of
elements of `U` that lie in none of the `A_i` is
`|U \ (A_1 ∪ ... ∪ A_n)| = ∑_{J ⊆ [n]} (-1) ^ |J| |A_J|`.
Equivalently, `|A_1 ∪ ... ∪ A_n| = ∑_{∅ ≠ J ⊆ [n]} (-1) ^ (|J| - 1) |A_J|`.

In Lean: the index set `[n]` is any finite type `ι`, and `A_J` is `ieInter U A J`. The sizes are
cast to `ℤ`. Mathlib's form of the second statement is `Finset.inclusion_exclusion_card_biUnion`. -/
@[book "thm:inclusion-exclusion"]
theorem ie_inclusion_exclusion (U : Finset α) (A : ι → Finset α) (hA : ∀ i, A i ⊆ U) :
    (#(U \ univ.biUnion A) : ℤ) = ∑ J : Finset ι, (-1 : ℤ) ^ #J * #(ieInter U A J) ∧
      (#(univ.biUnion A) : ℤ) =
        ∑ J ∈ (univ : Finset (Finset ι)).filter Finset.Nonempty,
          (-1 : ℤ) ^ (#J - 1) * #(ieInter U A J) := by
  refine ⟨(ie_sum_neg_one_pow U A).symm, ?_⟩
  have h1 := ie_sum_neg_one_pow U A
  have hsub : univ.biUnion A ⊆ U := biUnion_subset.2 fun i _ => hA i
  have hcard := card_sdiff_add_card_eq_card hsub
  have hnot : (univ : Finset (Finset ι)).filter (fun J => ¬ J.Nonempty) = {∅} := by
    ext J
    simp [not_nonempty_iff_eq_empty]
  rw [← sum_filter_add_sum_filter_not univ Finset.Nonempty, hnot, sum_singleton,
    ieInter_empty, card_empty, pow_zero, one_mul] at h1
  have hneg : ∑ J ∈ (univ : Finset (Finset ι)).filter Finset.Nonempty,
      (-1 : ℤ) ^ (#J - 1) * #(ieInter U A J) =
      -∑ J ∈ (univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℤ) ^ #J * #(ieInter U A J) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have hpos := (mem_filter.1 hJ).2.card_pos
    obtain ⟨m, hm⟩ : ∃ m, #J = m + 1 := ⟨#J - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring
  rw [hneg]
  have hcard' : (#(U \ univ.biUnion A) : ℤ) + #(univ.biUnion A) = #U := by exact_mod_cast hcard
  linarith

/-- **The symmetric case.** If there are numbers `a_0, a_1, ..., a_n` with `|A_J| = a_{|J|}` for
each `J ⊆ [n]`, then the number of elements with none of the properties is
`∑_{j=0}^{n} (-1) ^ j binom(n, j) a_j`.

In Lean: `n` is the number of elements of the index type `ι`. The statement does not need the
sets `A i` to lie in `U`. -/
@[book "cor:ie-symmetric"]
theorem ie_symmetric (U : Finset α) (A : ι → Finset α) (a : ℕ → ℕ)
    (ha : ∀ J, #(ieInter U A J) = a #J) :
    (#(U \ univ.biUnion A) : ℤ) =
      ∑ j ∈ range (Fintype.card ι + 1), (-1 : ℤ) ^ j * (Fintype.card ι).choose j * a j := by
  rw [← ie_sum_neg_one_pow U A]
  simp only [ha]
  rw [← powerset_univ]
  refine (sum_powerset_apply_card (fun m => (-1 : ℤ) ^ m * (a m : ℤ))).trans ?_
  rw [Finset.card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

end General

/-! ### Derangements -/

/-- **Derangement.** Let `σ` be a permutation of a finite set `A`. A fixed point of `σ` is an
element `a ∈ A` with `σ(a) = a`. A derangement of `A` is a permutation of `A` with no fixed point.
We write `D_n` for the number of derangements of `[n]`.

In Lean: `IeIsDerangement σ` says that `σ` has no fixed point; it is membership in Mathlib's
`derangements α`. -/
@[book "def:derangement"]
def IeIsDerangement {α : Type*} (σ : Equiv.Perm α) : Prop :=
  ∀ a, σ a ≠ a

instance {α : Type*} [Fintype α] [DecidableEq α] : DecidablePred (@IeIsDerangement α) :=
  fun σ => inferInstanceAs (Decidable (∀ a, σ a ≠ a))

theorem ieIsDerangement_iff {α : Type*} (σ : Equiv.Perm α) :
    IeIsDerangement σ ↔ σ ∈ derangements α :=
  Iff.rfl

/-- The number `D_n` of derangements of `[n]`, here of `Fin n`. -/
@[book "def:derangement"]
def ieNumDerangements (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // IeIsDerangement σ}

/-- `D_n` is Mathlib's `numDerangements n`. -/
theorem ieNumDerangements_eq (n : ℕ) : ieNumDerangements n = numDerangements n := by
  rw [ieNumDerangements, ← card_derangements_fin_eq_numDerangements]
  exact Fintype.card_congr (Equiv.refl _)

/-- **Counting derangements.** For each `n ≥ 0`,
`D_n = n! ∑_{k=0}^{n} (-1) ^ k / k! = n! (1 - 1/1! + 1/2! - 1/3! + ... + (-1) ^ n / n!)`.

In Lean: the equation is in `ℝ`. -/
@[book "thm:derangement-count"]
theorem ie_derangement_count (n : ℕ) :
    (ieNumDerangements n : ℝ) = n ! * ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k ! := by
  rw [ieNumDerangements_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (numDerangements (n + 1) : ℝ) = (n + 1) * numDerangements n - (-1) ^ n := by
      exact_mod_cast numDerangements_succ n
    have hf : (n ! : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_range_succ _ (n + 1), h, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **A first recurrence.** For `n ≥ 1`, `D_n = n D_{n-1} + (-1) ^ n`.

In Lean: the equation is in `ℤ`. -/
@[book "prop:ie-derangement-step"]
theorem ie_derangement_step {n : ℕ} (hn : 1 ≤ n) :
    (ieNumDerangements n : ℤ) = n * ieNumDerangements (n - 1) + (-1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ieNumDerangements_eq, ieNumDerangements_eq, numDerangements_succ,
    pow_succ]
  push_cast
  ring

/-- The strict form of the bound: `|D_n / n! - 1/e| < 1/(n+1)!` for each `n`. -/
theorem ie_derangement_close (n : ℕ) :
    |(ieNumDerangements n : ℝ) / (n ! : ℝ) - 1 / Real.exp 1| < 1 / (n + 1)! := by
  have hD : (ieNumDerangements n : ℝ) / n ! = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k ! := by
    rw [ie_derangement_count]
    field_simp
  have hb := Real.exp_bound (x := -1) (by simp) (n := n + 3) (by omega)
  rw [abs_neg, abs_one, one_pow, one_mul, sum_range_succ, sum_range_succ] at hb
  rw [hD, one_div (Real.exp 1), ← Real.exp_neg]
  have hf1 : (0 : ℝ) < (n + 1)! := by positivity
  have hf2 : ((n + 2)! : ℝ) = (n + 2) * (n + 1)! := by
    rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    ring
  have hf3 : ((n + 3)! : ℝ) = (n + 3) * ((n + 2) * (n + 1)!) := by
    rw [show n + 3 = (n + 2) + 1 by ring, Nat.factorial_succ, ← hf2]
    push_cast
    ring
  have hc : (((n + 3).succ : ℕ) : ℝ) / ((n + 3)! * ((n + 3 : ℕ) : ℝ)) < 1 / (n + 2)! := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hf3, hf2]
    push_cast
    have h0 : (0 : ℝ) < ((n : ℝ) + 2) * (n + 1)! := by positivity
    nlinarith [mul_pos h0 (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 5 * n + 5)]
  have hb2 : (0 : ℝ) < 1 / (n + 2)! := by positivity
  have hab : (1 : ℝ) / (n + 2)! < 1 / (n + 1)! := by
    rw [hf2, div_lt_div_iff₀ (by positivity) hf1]
    nlinarith
  rw [abs_le] at hb
  have e1 : (n + 1 + 1 : ℕ) = n + 2 := rfl
  rw [e1] at hb
  rw [abs_sub_lt_iff]
  rcases neg_one_pow_eq_or ℝ (n + 1) with h | h
  · have h' : (-1 : ℝ) ^ (n + 2) = -1 := by rw [pow_succ, h]; ring
    rw [h, h', neg_div] at hb
    constructor <;> linarith [hb.1, hb.2]
  · have h' : (-1 : ℝ) ^ (n + 2) = 1 := by rw [pow_succ, h]; ring
    rw [h, h', neg_div] at hb
    constructor <;> linarith [hb.1, hb.2]

/-- **Derangements and `1/e`.** For each `n ≥ 1`, `|D_n / n! - 1/e| ≤ 1/(n+1)!`, and `D_n` is the
integer nearest to `n!/e`.

In Lean: "nearest" says that each other integer `m` is farther from `n!/e` than `D_n`. -/
@[book "prop:ie-derangement-limit"]
theorem ie_derangement_limit {n : ℕ} (hn : 1 ≤ n) :
    |(ieNumDerangements n : ℝ) / (n ! : ℝ) - 1 / Real.exp 1| ≤ 1 / (n + 1)! ∧
      ∀ m : ℤ, m ≠ ieNumDerangements n →
        |(ieNumDerangements n : ℝ) - n ! / Real.exp 1| < |(m : ℝ) - n ! / Real.exp 1| := by
  have h1 := ie_derangement_close n
  refine ⟨h1.le, fun m hm => ?_⟩
  have hf : (0 : ℝ) < n ! := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hclose : |(ieNumDerangements n : ℝ) - n ! / Real.exp 1| < 1 / 2 := by
    have e : (ieNumDerangements n : ℝ) - n ! / Real.exp 1 =
        n ! * ((ieNumDerangements n : ℝ) / (n ! : ℝ) - 1 / Real.exp 1) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hf]
    calc (n ! : ℝ) * |(ieNumDerangements n : ℝ) / (n ! : ℝ) - 1 / Real.exp 1|
        < n ! * (1 / (n + 1)!) := mul_lt_mul_of_pos_left h1 hf
      _ = 1 / (n + 1) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      _ ≤ 1 / 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  have hint : (1 : ℝ) ≤ |(m : ℝ) - ((ieNumDerangements n : ℤ) : ℝ)| := by
    have := Int.one_le_abs (sub_ne_zero.2 hm)
    exact_mod_cast this
  have htri := abs_sub_le (m : ℝ) (n ! / Real.exp 1) ((ieNumDerangements n : ℤ) : ℝ)
  rw [abs_sub_comm (n ! / Real.exp 1)] at htri
  push_cast at hint htri
  linarith

/-! ### Surjections -/

/-- **Surjection number.** For integers `n, k ≥ 0`, the surjection number `Sur(n, k)` is the
number of surjective functions from `[n]` onto `[k]`.

In Lean: `[n]` and `[k]` are `Fin n` and `Fin k`. -/
@[book "def:surjection-count"]
def ieSur (n k : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin k // Function.Surjective f}

/-- **Counting surjections.** For integers `n, k ≥ 0`,
`Sur(n, k) = ∑_{j=0}^{k} (-1) ^ j binom(k, j) (k - j) ^ n`.

In Lean: the sum is in `ℤ`; `k - j` is the subtraction in `ℕ`, exact since `j ≤ k`. The proof is
inclusion and exclusion with `A_i` the functions that miss `i`. -/
@[book "thm:surjection-count"]
theorem ie_surjection_count (n k : ℕ) :
    (ieSur n k : ℤ) = ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * k.choose j * ((k - j : ℕ) : ℤ) ^ n := by
  set A : Fin k → Finset (Fin n → Fin k) := fun i => univ.filter fun f => ∀ x, f x ≠ i
  have h1 : ieSur n k = #((univ : Finset (Fin n → Fin k)) \ univ.biUnion A) := by
    rw [ieSur, Fintype.card_subtype]
    congr 1
    ext f
    rw [mem_filter, mem_sdiff]
    simp [A, Function.Surjective]
  have h2 : ∀ J, #(ieInter univ A J) = (k - #J) ^ n := by
    intro J
    have e : ieInter univ A J = Fintype.piFinset fun _ => Jᶜ := by
      ext f
      simp only [ieInter, A, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
      exact ⟨fun h x hx => h _ hx x rfl, fun h i hi x hx => h x (hx ▸ hi)⟩
    rw [e, Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin, card_compl,
      Fintype.card_fin]
  rw [h1, ie_symmetric univ A (fun j => (k - j) ^ n) h2, Fintype.card_fin]
  simp only [Nat.cast_pow]

/-- There is no surjection from `[n]` onto `[k]` when `n < k`. -/
theorem ieSur_eq_zero {n k : ℕ} (h : n < k) : ieSur n k = 0 := by
  rw [ieSur, Fintype.card_eq_zero_iff]
  refine ⟨fun f => ?_⟩
  have := Fintype.card_le_of_surjective f.1 f.2
  simp only [Fintype.card_fin] at this
  omega

/-- The surjections from `[k]` onto `[k]` are the permutations of `[k]`, so there are `k!`. -/
theorem ieSur_self (k : ℕ) : ieSur k k = k ! := by
  let e : {f : Fin k → Fin k // Function.Surjective f} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun f => Equiv.ofBijective f.1 ⟨Finite.injective_iff_surjective.2 f.2, f.2⟩
      invFun := fun σ => ⟨σ, σ.surjective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  rw [ieSur, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- **Two identities.** For integers `k ≥ 1` and `0 ≤ n < k`,
`∑_{j=0}^{k} (-1) ^ j binom(k, j) (k - j) ^ n = 0` and
`∑_{j=0}^{k} (-1) ^ j binom(k, j) (k - j) ^ k = k!`.

In Lean: the sums are in `ℤ`. Both identities hold for `k = 0` too, so there is no hypothesis
`k ≥ 1`. -/
@[book "cor:ie-surjection-identities"]
theorem ie_surjection_identities (k : ℕ) :
    (∀ n < k, ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * k.choose j * ((k - j : ℕ) : ℤ) ^ n = 0) ∧
      ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * k.choose j * ((k - j : ℕ) : ℤ) ^ k = k ! := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [← ie_surjection_count, ieSur_eq_zero hn, Nat.cast_zero]
  · rw [← ie_surjection_count, ieSur_self]

/-- The alternating sum `∑_{j=0}^{k} (-1) ^ j binom(k, j) (k - j) ^ n` of the surjection formula. -/
def ieSurSum (n k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * k.choose j * ((k - j : ℕ) : ℤ) ^ n

/-- The alternating sum obeys the recurrence of `k! S(n, k)`. -/
theorem ieSurSum_succ (n k : ℕ) :
    ieSurSum (n + 1) (k + 1) = (k + 1) * (ieSurSum n (k + 1) + ieSurSum n k) := by
  have hterm : ∀ j, (-1 : ℤ) ^ j * (k + 1).choose j * ((k + 1 - j : ℕ) : ℤ) ^ (n + 1) =
      (k + 1) * ((-1 : ℤ) ^ j * k.choose j * ((k + 1 - j : ℕ) : ℤ) ^ n) := by
    intro j
    have e : ((k.choose j * (k + 1) : ℕ) : ℤ) = (((k + 1).choose j * (k + 1 - j) : ℕ) : ℤ) := by
      rw [Nat.choose_mul_succ_eq]
    push_cast [Nat.cast_mul] at e
    rw [pow_succ]
    linear_combination (-(-1 : ℤ) ^ j * ((k + 1 - j : ℕ) : ℤ) ^ n) * e
  have eH : ieSurSum (n + 1) (k + 1) = (k + 1) * (((k + 1 : ℕ) : ℤ) ^ n +
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (i + 1) * k.choose (i + 1) * ((k - i : ℕ) : ℤ) ^ n) := by
    rw [ieSurSum, sum_congr rfl fun j _ => hterm j, ← mul_sum,
      sum_range_succ' (fun j => (-1 : ℤ) ^ j * k.choose j * ((k + 1 - j : ℕ) : ℤ) ^ n) (k + 1)]
    simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one]
    ring
  have eG : ieSurSum n (k + 1) = ((k + 1 : ℕ) : ℤ) ^ n +
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (i + 1) * k.choose (i + 1) * ((k - i : ℕ) : ℤ) ^ n -
      ieSurSum n k := by
    unfold ieSurSum
    rw [sum_range_succ' (fun j => (-1 : ℤ) ^ j * ((k + 1).choose j : ℤ) *
      ((k + 1 - j : ℕ) : ℤ) ^ n) (k + 1)]
    have hs : ∀ i ∈ range (k + 1), (-1 : ℤ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℤ) *
        ((k + 1 - (i + 1) : ℕ) : ℤ) ^ n =
        (-1 : ℤ) ^ (i + 1) * k.choose (i + 1) * ((k - i : ℕ) : ℤ) ^ n -
          (-1) ^ i * k.choose i * ((k - i : ℕ) : ℤ) ^ n := by
      intro i _
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
      push_cast
      ring
    rw [sum_congr rfl hs, sum_sub_distrib]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one]
    ring
  rw [eH, eG]
  ring

/-- `k! S(n, k)` is the alternating sum of the surjection formula. -/
theorem ie_factorial_mul_stirlingSecond (n k : ℕ) :
    ((k ! * Nat.stirlingSecond n k : ℕ) : ℤ) = ieSurSum n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [ieSurSum]
    | succ k =>
      have := Int.alternating_sum_range_choose (n := k + 1)
      simp only [ieSurSum, pow_zero, mul_one]
      rw [this]
      simp
  | succ n ih =>
    cases k with
    | zero => simp [ieSurSum]
    | succ k =>
      rw [ieSurSum_succ, ← ih (k + 1), ← ih k, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring

/-- **A formula for `S(n, k)`.** For integers `n, k ≥ 0`, `Sur(n, k) = k! S(n, k)`, and so
`S(n, k) = (1/k!) ∑_{j=0}^{k} (-1) ^ j binom(k, j) (k - j) ^ n`.

In Lean: `S(n, k)` is Mathlib's `Nat.stirlingSecond n k`, defined by its recurrence; Chapter 8
shows that it counts the partitions of `[n]` into `k` blocks. The formula is in `ℚ`. -/
@[book "prop:ie-stirling-formula"]
theorem ie_stirling_formula (n k : ℕ) :
    ieSur n k = k ! * Nat.stirlingSecond n k ∧
      (Nat.stirlingSecond n k : ℚ) =
        1 / k ! * ∑ j ∈ range (k + 1), (-1 : ℚ) ^ j * k.choose j * ((k - j : ℕ) : ℚ) ^ n := by
  have h := ie_factorial_mul_stirlingSecond n k
  refine ⟨?_, ?_⟩
  · have h' := (ie_surjection_count n k).trans h.symm
    exact_mod_cast h'
  · have h' : ((k ! * Nat.stirlingSecond n k : ℕ) : ℚ) =
        ∑ j ∈ range (k + 1), (-1 : ℚ) ^ j * k.choose j * ((k - j : ℕ) : ℚ) ^ n := by
      have := congrArg (Int.cast : ℤ → ℚ) h
      push_cast [ieSurSum] at this
      exact_mod_cast this
    rw [← h']
    have hk : (k ! : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

/-! ### Euler's totient -/

/-- **The product formula.** Let `n ≥ 1`, and let `p_1, ..., p_r` be the different primes that
divide `n`. Then `φ(n) = n ∏_{i=1}^{r} (1 - 1/p_i)`.

In Lean: `φ` is Mathlib's `Nat.totient`, the primes are the finset `n.primeFactors`, and the
equation is in `ℚ`. It holds for `n = 0` too (both sides are 0), so there is no hypothesis
`n ≥ 1`. Mathlib's form is `Nat.totient_eq_mul_prod_factors`. -/
@[book "thm:totient-formula"]
theorem ie_totient_formula (n : ℕ) :
    (Nat.totient n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ)) := by
  simpa only [one_div] using Nat.totient_eq_mul_prod_factors n

/-- One pass of the totient sieve for `p`: if `t(p) = p`, replace `t(m)` by `t(m) - t(m)/p` for
each multiple `m` of `p` in the list. -/
def ieSieveStep (t : List ℕ) (p : ℕ) : List ℕ :=
  if t.getD p 0 = p then t.mapIdx fun m v => if p ∣ m then v - v / p else v else t

/-- **The totient sieve.** Input: an integer `n ≥ 1`. Output: `φ(m)` for `1 ≤ m ≤ n`.

1. For each `m ≤ n` set `t(m) = m`.
2. For `p = 2, 3, ..., n`: if `t(p) = p`, then for each multiple `m` of `p` with `m ≤ n`, replace
   `t(m)` by `t(m) - t(m)/p`.
3. Return `t`.

In Lean: `t` is the list `[t(0), ..., t(n)]`, and the output is the list `[t(1), ..., t(n)]`. -/
@[book "alg:totient-sieve"]
def ieTotientSieve (n : ℕ) : List ℕ :=
  ((List.range' 2 (n - 1)).foldl ieSieveStep (List.range (n + 1))).tail

/-- The sieve for `n = 12` gives `φ(1), ..., φ(12)`. -/
theorem ieTotientSieve_twelve :
    ieTotientSieve 12 = [1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4] := by
  decide

/-! ### Bonferroni inequalities -/

/-- **Partial alternating sums.** Let `m ≥ 1` and `t ≥ 0` be integers. Then
`∑_{j=0}^{t} (-1) ^ j binom(m, j) = (-1) ^ t binom(m - 1, t)`.

In Lean: this is `bin_partial_alternating` of Chapter 3; the sum is in `ℤ`. -/
@[book "lem:ie-partial-binomial"]
theorem ie_partial_binomial {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * m.choose j = (-1) ^ t * (m - 1).choose t :=
  bin_partial_alternating hm t

section Bonferroni

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The sum `S_j` of the sizes `|A_J|` over the sets `J` of `j` indices. -/
def ieS (U : Finset α) (A : ι → Finset α) (j : ℕ) : ℕ :=
  ∑ J ∈ powersetCard j (univ : Finset ι), #(ieInter U A J)

/-- Each `x ∈ U` with `m` properties lies in `binom(m, j)` of the sets `A_J` with `|J| = j`. -/
theorem ieS_eq (U : Finset α) (A : ι → Finset α) (j : ℕ) :
    ieS U A j = ∑ x ∈ U, (#(ieProps A x)).choose j := by
  simp only [ieS, ieInter, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext J
  simp only [mem_filter, mem_powersetCard, true_and, ieProps, subset_iff, mem_univ]
  tauto

/-- **Bonferroni inequalities.** Let `A_1, ..., A_n` be subsets of a finite set `U`, and let
`0 ≤ t ≤ n`. Then `N_0 ≤ ∑_{j=0}^{t} (-1) ^ j S_j` if `t` is even, and
`N_0 ≥ ∑_{j=0}^{t} (-1) ^ j S_j` if `t` is odd.

In Lean: `N_0` is `|U \ (A_1 ∪ ... ∪ A_n)|` and `S_j` is `ieS U A j`. The inequalities hold for
each `t ≥ 0`, so there is no hypothesis `t ≤ n`, and they do not need the sets `A i` to lie
in `U`. -/
@[book "thm:bonferroni"]
theorem ie_bonferroni (U : Finset α) (A : ι → Finset α) (t : ℕ) :
    (Even t → (#(U \ univ.biUnion A) : ℤ) ≤ ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * ieS U A j) ∧
      (Odd t → ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * ieS U A j ≤ (#(U \ univ.biUnion A) : ℤ)) := by
  have hN : (#(U \ univ.biUnion A) : ℤ) = ∑ x ∈ U, if #(ieProps A x) = 0 then 1 else 0 := by
    rw [sum_boole, ie_sdiff_eq_filter]
    simp only [Finset.card_eq_zero]
  have hS : ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * ieS U A j =
      ∑ x ∈ U, ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * (#(ieProps A x)).choose j := by
    simp only [ieS_eq, Nat.cast_sum, mul_sum]
    rw [sum_comm]
  have hx : ∀ m : ℕ, ∑ j ∈ range (t + 1), (-1 : ℤ) ^ j * m.choose j -
      (if m = 0 then 1 else 0) = if m = 0 then 0 else (-1 : ℤ) ^ t * (m - 1).choose t := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [sum_range_succ']
    · simp only [hm.ne', ↓reduceIte, sub_zero]
      exact bin_partial_alternating hm t
  rw [hN, hS]
  refine ⟨fun ht => sum_le_sum fun x _ => ?_, fun ht => sum_le_sum fun x _ => ?_⟩
  · have h := hx #(ieProps A x)
    rw [ht.neg_one_pow, one_mul] at h
    split_ifs at h ⊢ <;> linarith [(Nat.cast_nonneg _ : (0 : ℤ) ≤ ((#(ieProps A x) - 1).choose t))]
  · have h := hx #(ieProps A x)
    rw [ht.neg_one_pow, neg_one_mul] at h
    split_ifs at h ⊢ <;> linarith [(Nat.cast_nonneg _ : (0 : ℤ) ≤ ((#(ieProps A x) - 1).choose t))]

end Bonferroni

end Math3.D1
