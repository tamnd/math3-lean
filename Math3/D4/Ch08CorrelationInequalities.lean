/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Combinatorics.SetFamily.Kleitman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# D4 Chapter 8: correlation inequalities

This module states and proves results of Chapter 8 of the volume D4: up-sets, down-sets and
increasing functions, the product measure `μ_p`, the inequality of Harris and its forms for an
increasing and a decreasing function and for many up-sets, the case of one point of the four
functions theorem, the four functions theorem, log-supermodular functions, Daykin's inequality,
the FKG inequality, Holley's inequality, Kleitman's bound for intersecting families, and the
disjoint occurrence of two families.

The families are families of subsets of a finite type `X`, in place of the set `[n]` of the book.
The four functions theorem, Daykin's inequality, the FKG and the Holley inequality, the bound of
Harris and Kleitman on sizes and Kleitman's bound come from Mathlib; this module derives the forms
of the book, with real functions of any sign and probability measures.

Not stated here: the applications to random graphs and the inequality of van den Berg and Kesten.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset
open scoped FinsetFamily

variable {X : Type*}

section UpSets

/-- Book: a family `𝒜` of subsets of `[n]` is an **up-set** when `S ∈ 𝒜` and `S ⊆ T ⊆ [n]`
imply `T ∈ 𝒜`. -/
@[book "def:corr-up-set"]
def IsUpSetBook (A : Finset (Finset X)) : Prop :=
  ∀ S ∈ A, ∀ T, S ⊆ T → T ∈ A

/-- Book: `𝒜` is a **down-set** when `S ∈ 𝒜` and `T ⊆ S` imply `T ∈ 𝒜`. -/
@[book "def:corr-up-set"]
def IsDownSetBook (A : Finset (Finset X)) : Prop :=
  ∀ S ∈ A, ∀ T, T ⊆ S → T ∈ A

/-- Book: a function `f : 𝒫([n]) → ℝ` is *increasing* when `S ⊆ T` implies `f(S) ≤ f(T)`. -/
@[book "def:corr-up-set"]
def IsIncreasingFnBook (f : Finset X → ℝ) : Prop :=
  ∀ S T, S ⊆ T → f S ≤ f T

/-- Book: `f` is *decreasing* when `S ⊆ T` implies `f(S) ≥ f(T)`. -/
@[book "def:corr-up-set"]
def IsDecreasingFnBook (f : Finset X → ℝ) : Prop :=
  ∀ S T, S ⊆ T → f T ≤ f S

theorem isUpSetBook_iff {A : Finset (Finset X)} :
    IsUpSetBook A ↔ IsUpperSet (A : Set (Finset X)) :=
  ⟨fun h _ T hST hS => mem_coe.2 (h _ (mem_coe.1 hS) T hST),
    fun h _ hS _ hST => mem_coe.1 (h hST (mem_coe.2 hS))⟩

theorem isDownSetBook_iff {A : Finset (Finset X)} :
    IsDownSetBook A ↔ IsLowerSet (A : Set (Finset X)) :=
  ⟨fun h _ T hST hS => mem_coe.2 (h _ (mem_coe.1 hS) T hST),
    fun h _ hS _ hST => mem_coe.1 (h hST (mem_coe.2 hS))⟩

theorem isIncreasingFnBook_iff {f : Finset X → ℝ} : IsIncreasingFnBook f ↔ Monotone f :=
  ⟨fun h S T hST => h S T hST, fun h _ _ hST => h hST⟩

theorem isDecreasingFnBook_iff {f : Finset X → ℝ} : IsDecreasingFnBook f ↔ Antitone f :=
  ⟨fun h S T hST => h S T hST, fun h _ _ hST => h hST⟩

variable [DecidableEq X]

/-- The complement of an up-set is a down-set. -/
theorem IsUpSetBook.compl [Fintype X] {A : Finset (Finset X)} (hA : IsUpSetBook A) :
    IsDownSetBook (univ \ A) := by
  intro S hS T hTS
  simp only [mem_sdiff, mem_univ, true_and] at hS ⊢
  exact fun hT => hS (hA T hT S hTS)

theorem IsUpSetBook.inter {A B : Finset (Finset X)} (hA : IsUpSetBook A) (hB : IsUpSetBook B) :
    IsUpSetBook (A ∩ B) := by
  intro S hS T hST
  rw [mem_inter] at hS ⊢
  exact ⟨hA S hS.1 T hST, hB S hS.2 T hST⟩

theorem IsDownSetBook.inter {A B : Finset (Finset X)} (hA : IsDownSetBook A)
    (hB : IsDownSetBook B) : IsDownSetBook (A ∩ B) := by
  intro S hS T hST
  rw [mem_inter] at hS ⊢
  exact ⟨hA S hS.1 T hST, hB S hS.2 T hST⟩

/-- The indicator function of a family. -/
def indBook (A : Finset (Finset X)) (S : Finset X) : ℝ := if S ∈ A then 1 else 0

theorem indBook_mul (A B : Finset (Finset X)) : indBook A * indBook B = indBook (A ∩ B) := by
  funext S
  by_cases hA : S ∈ A <;> by_cases hB : S ∈ B <;> simp [indBook, hA, hB]

theorem IsUpSetBook.monotone_indBook {A : Finset (Finset X)} (hA : IsUpSetBook A) :
    Monotone (indBook A) := by
  intro S T hST
  by_cases hS : S ∈ A
  · simp [indBook, hS, hA S hS T hST]
  · by_cases hT : T ∈ A <;> simp [indBook, hS, hT]

theorem IsDownSetBook.antitone_indBook {A : Finset (Finset X)} (hA : IsDownSetBook A) :
    Antitone (indBook A) := by
  intro S T hST
  by_cases hT : T ∈ A
  · simp [indBook, hT, hA T hT S hST]
  · by_cases hS : S ∈ A <;> simp [indBook, hS, hT]

end UpSets

variable [Fintype X] [DecidableEq X]

section Product

/-- The mean `∑_S μ(S) f(S)` of `f` under the weights `μ`. -/
def meanBook (μ f : Finset X → ℝ) : ℝ := ∑ S, μ S * f S

/-- The product measure `μ_p(S) = ∏_{i ∈ S} p_i ∏_{i ∉ S} (1 - p_i)` of a set. -/
def prodWeightBook (p : X → ℝ) (S : Finset X) : ℝ :=
  ∏ i, if i ∈ S then p i else 1 - p i

/-- The measure `μ_p(𝒜) = ∑_{S ∈ 𝒜} μ_p(S)` of a family. -/
def prodMeasureBook (p : X → ℝ) (A : Finset (Finset X)) : ℝ :=
  ∑ S ∈ A, prodWeightBook p S

/-- A sum over all sets of a product of two choices is the product of the sums. -/
theorem sum_prod_ite (a b : X → ℝ) :
    ∑ R : Finset X, ∏ x, (if x ∈ R then a x else b x) = ∏ x, (a x + b x) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun R _ => ?_
  rw [prod_ite]
  congr 1
  · congr 1
    ext x
    simp
  · congr 1
    ext x
    simp

theorem sum_prodWeightBook (p : X → ℝ) : ∑ S, prodWeightBook p S = 1 := by
  simp [prodWeightBook, sum_prod_ite]

theorem prodMeasureBook_univ (p : X → ℝ) : prodMeasureBook p univ = 1 :=
  sum_prodWeightBook p

theorem prodWeightBook_nonneg {p : X → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset X) :
    0 ≤ prodWeightBook p S :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact (hp i).1
    · exact sub_nonneg.2 (hp i).2

theorem prodMeasureBook_nonneg {p : X → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset (Finset X)) : 0 ≤ prodMeasureBook p A :=
  sum_nonneg fun S _ => prodWeightBook_nonneg hp S

/-- The product measure satisfies `μ_p(S) μ_p(T) = μ_p(S ∪ T) μ_p(S ∩ T)`. -/
theorem prodWeightBook_mul (p : X → ℝ) (S T : Finset X) :
    prodWeightBook p S * prodWeightBook p T =
      prodWeightBook p (S ∪ T) * prodWeightBook p (S ∩ T) := by
  simp only [prodWeightBook, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, mul_comm]

theorem meanBook_indBook (μ : Finset X → ℝ) (A : Finset (Finset X)) :
    meanBook μ (indBook A) = ∑ S ∈ A, μ S := by
  simp [meanBook, indBook, mul_ite, sum_ite_mem]

omit [DecidableEq X] in
theorem meanBook_neg (μ f : Finset X → ℝ) : meanBook μ (-f) = -meanBook μ f := by
  simp [meanBook, sum_neg_distrib]

omit [DecidableEq X] in
/-- The mean of `f - c` under weights of sum `1`. -/
theorem meanBook_sub_const {μ : Finset X → ℝ} (hμ1 : ∑ S, μ S = 1) (f : Finset X → ℝ) (c : ℝ) :
    ∑ S, μ S * (f S - c) = meanBook μ f - c := by
  simp only [meanBook, mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul]

end Product

section FKG

/-- The FKG inequality for monotone real functions of any sign, under a log-supermodular weight
function of sum `1`, from the inequality `fkg` of Mathlib for nonnegative functions. -/
theorem fkg_real {μ : Finset X → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S = 1)
    (hμ : ∀ S T, μ S * μ T ≤ μ (S ∪ T) * μ (S ∩ T)) {f g : Finset X → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    meanBook μ f * meanBook μ g ≤ meanBook μ (f * g) := by
  set a := f ∅
  set b := g ∅
  have hf0 : ∀ S, 0 ≤ f S - a := fun S => sub_nonneg.2 (hf (empty_subset S))
  have hg0 : ∀ S, 0 ≤ g S - b := fun S => sub_nonneg.2 (hg (empty_subset S))
  have key := fkg (μ := μ) (f := fun S => f S - a) (g := fun S => g S - b) (fun S => hμ0 S) hf0 hg0
    (fun S T h => sub_le_sub_right (hf h) a) (fun S T h => sub_le_sub_right (hg h) b)
    (fun S T => (hμ S T).trans_eq (mul_comm _ _))
  have hC : ∑ S, μ S * ((f S - a) * (g S - b)) =
      meanBook μ (f * g) - a * meanBook μ g - b * meanBook μ f + a * b := by
    have e : ∀ S, μ S * ((f S - a) * (g S - b)) =
        μ S * (f S * g S) - a * (μ S * g S) - b * (μ S * f S) + μ S * (a * b) := fun S => by
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hμ1, one_mul,
      meanBook, Pi.mul_apply]
  simp only [meanBook_sub_const hμ1, hμ1, one_mul] at key
  rw [hC] at key
  nlinarith [key]

/-- The FKG inequality for two decreasing functions. -/
theorem fkg_real_antitone {μ : Finset X → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S = 1)
    (hμ : ∀ S T, μ S * μ T ≤ μ (S ∪ T) * μ (S ∩ T)) {f g : Finset X → ℝ}
    (hf : Antitone f) (hg : Antitone g) :
    meanBook μ f * meanBook μ g ≤ meanBook μ (f * g) := by
  have h := fkg_real (f := -f) (g := -g) hμ0 hμ1 hμ hf.neg hg.neg
  simp only [meanBook_neg, neg_mul_neg] at h
  exact h

/-- Book: let `n ≥ 0`. A function `φ : 𝒫([n]) → [0, ∞)` is a **log-supermodular function** when
`φ(S) φ(T) ≤ φ(S ∪ T) φ(S ∩ T)` for all `S, T ⊆ [n]`. A measure on `𝒫([n])` is
log-supermodular when it is a log-supermodular function. -/
@[book "def:corr-log-supermodular"]
def IsLogSupermodularBook (φ : Finset X → ℝ) : Prop :=
  (∀ S, 0 ≤ φ S) ∧ ∀ S T, φ S * φ T ≤ φ (S ∪ T) * φ (S ∩ T)

/-- Book (the FKG inequality): let `n ≥ 0`, let `μ` be a log-supermodular probability measure
on `𝒫([n])`, and let `𝔼` be the mean under `μ`. Let `f, g : 𝒫([n]) → ℝ` be both increasing or
both decreasing. Then `𝔼[fg] ≥ 𝔼[f] 𝔼[g]`. -/
@[book "thm:corr-fkg"]
theorem fkg_book {μ : Finset X → ℝ} (hμ : IsLogSupermodularBook μ) (hμ1 : ∑ S, μ S = 1)
    {f g : Finset X → ℝ}
    (hfg : (IsIncreasingFnBook f ∧ IsIncreasingFnBook g) ∨
      (IsDecreasingFnBook f ∧ IsDecreasingFnBook g)) :
    meanBook μ f * meanBook μ g ≤ meanBook μ (f * g) := by
  rcases hfg with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · exact fkg_real hμ.1 hμ1 hμ.2 (isIncreasingFnBook_iff.1 hf) (isIncreasingFnBook_iff.1 hg)
  · exact fkg_real_antitone hμ.1 hμ1 hμ.2 (isDecreasingFnBook_iff.1 hf)
      (isDecreasingFnBook_iff.1 hg)

end FKG

section Harris

variable {p : X → ℝ}

theorem isLogSupermodularBook_prodWeight (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    IsLogSupermodularBook (prodWeightBook p) :=
  ⟨prodWeightBook_nonneg hp, fun S T => (prodWeightBook_mul p S T).le⟩

/-- Harris for two families that are both up-sets or both down-sets. -/
theorem harris_families (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {A B : Finset (Finset X)}
    (h : (IsUpSetBook A ∧ IsUpSetBook B) ∨ (IsDownSetBook A ∧ IsDownSetBook B)) :
    prodMeasureBook p A * prodMeasureBook p B ≤ prodMeasureBook p (A ∩ B) := by
  have h1 := sum_prodWeightBook p
  have hμ := isLogSupermodularBook_prodWeight hp
  have key : meanBook (prodWeightBook p) (indBook A) * meanBook (prodWeightBook p) (indBook B) ≤
      meanBook (prodWeightBook p) (indBook A * indBook B) := by
    rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact fkg_real hμ.1 h1 hμ.2 hA.monotone_indBook hB.monotone_indBook
    · exact fkg_real_antitone hμ.1 h1 hμ.2 hA.antitone_indBook hB.antitone_indBook
  rw [indBook_mul, meanBook_indBook, meanBook_indBook, meanBook_indBook] at key
  exact key

/-- Book (Harris's inequality): let `n ≥ 0`, let `p = (p_1, …, p_n)` with each `p_i` in
`[0, 1]`, and let `𝔼` be the mean under the product measure `μ_p`. Let `f, g : 𝒫([n]) → ℝ` be
both increasing or both decreasing. Then `𝔼[fg] ≥ 𝔼[f] 𝔼[g]`. In particular
`μ_p(𝒜 ∩ ℬ) ≥ μ_p(𝒜) μ_p(ℬ)` for two up-sets or two down-sets `𝒜, ℬ` of subsets of `[n]`, and
then `2^n |𝒜 ∩ ℬ| ≥ |𝒜| |ℬ|`. -/
@[book "thm:corr-harris"]
theorem harris_book (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ f g : Finset X → ℝ, (IsIncreasingFnBook f ∧ IsIncreasingFnBook g) ∨
        (IsDecreasingFnBook f ∧ IsDecreasingFnBook g) →
      meanBook (prodWeightBook p) f * meanBook (prodWeightBook p) g ≤
        meanBook (prodWeightBook p) (f * g)) ∧
    ∀ A B : Finset (Finset X), (IsUpSetBook A ∧ IsUpSetBook B) ∨
        (IsDownSetBook A ∧ IsDownSetBook B) →
      prodMeasureBook p A * prodMeasureBook p B ≤ prodMeasureBook p (A ∩ B) ∧
        #A * #B ≤ 2 ^ Fintype.card X * #(A ∩ B) := by
  refine ⟨fun f g hfg =>
    fkg_book (isLogSupermodularBook_prodWeight hp) (sum_prodWeightBook p) hfg,
    fun A B h => ⟨harris_families hp h, ?_⟩⟩
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact (isUpSetBook_iff.1 hA).le_card_inter_finset (isUpSetBook_iff.1 hB)
  · exact (isDownSetBook_iff.1 hA).le_card_inter_finset (isDownSetBook_iff.1 hB)

/-- Book: let `μ_p` be as in Harris's inequality, let `f` be increasing and let `g` be
decreasing. Then `𝔼[fg] ≤ 𝔼[f] 𝔼[g]`. In particular an up-set `𝒜` and a down-set `𝒟` have
`μ_p(𝒜 ∩ 𝒟) ≤ μ_p(𝒜) μ_p(𝒟)`. -/
@[book "prop:corr-decreasing"]
theorem harris_decreasing_book (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ f g : Finset X → ℝ, IsIncreasingFnBook f → IsDecreasingFnBook g →
      meanBook (prodWeightBook p) (f * g) ≤
        meanBook (prodWeightBook p) f * meanBook (prodWeightBook p) g) ∧
    ∀ A D : Finset (Finset X), IsUpSetBook A → IsDownSetBook D →
      prodMeasureBook p (A ∩ D) ≤ prodMeasureBook p A * prodMeasureBook p D := by
  have hμ := isLogSupermodularBook_prodWeight hp
  have h1 := sum_prodWeightBook p
  have main : ∀ f g : Finset X → ℝ, Monotone f → Antitone g →
      meanBook (prodWeightBook p) (f * g) ≤
        meanBook (prodWeightBook p) f * meanBook (prodWeightBook p) g := by
    intro f g hf hg
    have h := fkg_real (f := f) (g := -g) hμ.1 h1 hμ.2 hf hg.neg
    simp only [meanBook_neg, mul_neg] at h
    linarith
  refine ⟨fun f g hf hg => main f g (isIncreasingFnBook_iff.1 hf) (isDecreasingFnBook_iff.1 hg),
    fun A D hA hD => ?_⟩
  have h := main _ _ hA.monotone_indBook hD.antitone_indBook
  rw [indBook_mul, meanBook_indBook, meanBook_indBook, meanBook_indBook] at h
  exact h

/-- The product of the measures of families in a class closed under intersections, in which two
members correlate, is at most the measure of their intersection. -/
theorem prod_le_prodMeasure_inter (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (Finset X) → Prop) (hU : P univ) (hI : ∀ A B, P A → P B → P (A ∩ B))
    (hH : ∀ A B, P A → P B → prodMeasureBook p A * prodMeasureBook p B ≤ prodMeasureBook p (A ∩ B))
    {ι : Type*} (s : Finset ι) (A : ι → Finset (Finset X))
    (hA : ∀ i ∈ s, P (A i)) :
    P (univ.filter fun S => ∀ i ∈ s, S ∈ A i) ∧
      ∏ i ∈ s, prodMeasureBook p (A i) ≤
        prodMeasureBook p (univ.filter fun S => ∀ i ∈ s, S ∈ A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [prodMeasureBook_univ] using hU
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hA i (mem_insert_of_mem hi)
    have hj' := hA j (mem_insert_self j s)
    have heq : (univ.filter fun S => ∀ i ∈ insert j s, S ∈ A i) =
        A j ∩ univ.filter fun S => ∀ i ∈ s, S ∈ A i := by
      ext S
      simp [forall_eq_or_imp]
    rw [heq, prod_insert hj]
    refine ⟨hI _ _ hj' h1, ?_⟩
    calc prodMeasureBook p (A j) * ∏ i ∈ s, prodMeasureBook p (A i)
        ≤ prodMeasureBook p (A j) * prodMeasureBook p (univ.filter fun S => ∀ i ∈ s, S ∈ A i) :=
          mul_le_mul_of_nonneg_left h2 (prodMeasureBook_nonneg hp _)
      _ ≤ _ := hH _ _ hj' h1

theorem prodMeasureBook_compl (p : X → ℝ) (A : Finset (Finset X)) :
    prodMeasureBook p (univ \ A) = 1 - prodMeasureBook p A := by
  have h := prodMeasureBook_univ p
  simp only [prodMeasureBook] at h ⊢
  rw [sum_sdiff_eq_sub (subset_univ A), h]

/-- Book: let `μ_p` be as in Harris's inequality, let `k ≥ 1`, and let `𝒜_1, …, 𝒜_k` be up-sets
of subsets of `[n]`. Then `μ_p(⋂ 𝒜_i) ≥ ∏ μ_p(𝒜_i)` and `μ_p(⋂ 𝒜_iᶜ) ≥ ∏ (1 - μ_p(𝒜_i))`,
where `𝒜_iᶜ = 𝒫([n]) \ 𝒜_i`. The first inequality holds for down-sets too.

In Lean: the bounds hold for every `k`, also `k = 0`. -/
@[book "cor:corr-harris-product"]
theorem harris_product_book (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (A : Fin k → Finset (Finset X)) :
    ((∀ i, IsUpSetBook (A i)) →
      ∏ i, prodMeasureBook p (A i) ≤ prodMeasureBook p (univ.filter fun S => ∀ i, S ∈ A i) ∧
      ∏ i, (1 - prodMeasureBook p (A i)) ≤
        prodMeasureBook p (univ.filter fun S => ∀ i, S ∉ A i)) ∧
    ((∀ i, IsDownSetBook (A i)) →
      ∏ i, prodMeasureBook p (A i) ≤ prodMeasureBook p (univ.filter fun S => ∀ i, S ∈ A i)) := by
  have hUp := prod_le_prodMeasure_inter (ι := Fin k) hp IsUpSetBook (fun _ _ _ _ => mem_univ _)
    (fun _ _ hA hB => hA.inter hB) (fun _ _ hA hB => harris_families hp (Or.inl ⟨hA, hB⟩))
  have hDown := prod_le_prodMeasure_inter (ι := Fin k) hp IsDownSetBook (fun _ _ _ _ => mem_univ _)
    (fun _ _ hA hB => hA.inter hB) (fun _ _ hA hB => harris_families hp (Or.inr ⟨hA, hB⟩))
  refine ⟨fun hA => ⟨?_, ?_⟩, fun hA => ?_⟩
  · simpa using (hUp univ A fun i _ => hA i).2
  · have h := (hDown univ (fun i => univ \ A i) fun i _ => (hA i).compl).2
    simpa [prodMeasureBook_compl] using h
  · simpa using (hDown univ A fun i _ => hA i).2

end Harris

section FourFunctions

/-- Book: let `α_j, β_j, γ_j, δ_j ≥ 0` for `j = 0, 1`, with `α_0 β_0 ≤ γ_0 δ_0`,
`α_0 β_1 ≤ γ_1 δ_0`, `α_1 β_0 ≤ γ_1 δ_0` and `α_1 β_1 ≤ γ_1 δ_1`. Then
`(α_0 + α_1)(β_0 + β_1) ≤ (γ_0 + γ_1)(δ_0 + δ_1)`. -/
@[book "lem:corr-four-one"]
theorem four_one_book {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (h₀₀ : a₀ * b₀ ≤ c₀ * d₀) (h₀₁ : a₀ * b₁ ≤ c₁ * d₀) (h₁₀ : a₁ * b₀ ≤ c₁ * d₀)
    (h₁₁ : a₁ * b₁ ≤ c₁ * d₁) :
    (a₀ + a₁) * (b₀ + b₁) ≤ (c₀ + c₁) * (d₀ + d₁) := by
  rcases (mul_nonneg hc₁ hd₀).eq_or_lt with h | h
  · have e₁ : a₀ * b₁ = 0 := le_antisymm (h₀₁.trans_eq h.symm) (mul_nonneg ha₀ hb₁)
    have e₂ : a₁ * b₀ = 0 := le_antisymm (h₁₀.trans_eq h.symm) (mul_nonneg ha₁ hb₀)
    nlinarith [mul_nonneg hc₀ hd₁]
  · have e₁ : c₁ * d₀ * ((a₀ + a₁) * (b₀ + b₁)) + (c₁ * d₀ - a₀ * b₁) * (c₁ * d₀ - a₁ * b₀) =
        (a₀ * b₀ + c₁ * d₀) * (c₁ * d₀ + a₁ * b₁) := by ring
    have e₂ : (c₀ * d₀ + c₁ * d₀) * (c₁ * d₀ + c₁ * d₁) = c₁ * d₀ * ((c₀ + c₁) * (d₀ + d₁)) := by
      ring
    have i₁ : 0 ≤ (c₁ * d₀ - a₀ * b₁) * (c₁ * d₀ - a₁ * b₀) :=
      mul_nonneg (sub_nonneg.2 h₀₁) (sub_nonneg.2 h₁₀)
    have i₂ : (a₀ * b₀ + c₁ * d₀) * (c₁ * d₀ + a₁ * b₁) ≤
        (c₀ * d₀ + c₁ * d₀) * (c₁ * d₀ + c₁ * d₁) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg h.le (mul_nonneg ha₁ hb₁))
        (add_nonneg (mul_nonneg hc₀ hd₀) h.le)
    have key : c₁ * d₀ * ((a₀ + a₁) * (b₀ + b₁)) ≤ c₁ * d₀ * ((c₀ + c₁) * (d₀ + d₁)) := by
      linarith
    exact le_of_mul_le_mul_left key h

omit [Fintype X] in
/-- Book (the four functions theorem): let `n ≥ 0`, and let `α, β, γ, δ : 𝒫([n]) → [0, ∞)`
satisfy `α(S) β(T) ≤ γ(S ∪ T) δ(S ∩ T)` for all `S, T ⊆ [n]`. Then for all families `𝒜, ℬ` of
subsets of `[n]`, `α(𝒜) β(ℬ) ≤ γ(𝒜 ∨ ℬ) δ(𝒜 ∧ ℬ)`. Here `φ(𝒜) = ∑_{S ∈ 𝒜} φ(S)`, and
`𝒜 ∨ ℬ` and `𝒜 ∧ ℬ` are the families `𝒜 ⊻ ℬ` of the unions and `𝒜 ⊼ ℬ` of the intersections. -/
@[book "thm:corr-four-functions"]
theorem four_functions_book (α β γ δ : Finset X → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (h : ∀ S T, α S * β T ≤ γ (S ∪ T) * δ (S ∩ T)) (A B : Finset (Finset X)) :
    (∑ S ∈ A, α S) * ∑ S ∈ B, β S ≤ (∑ S ∈ A ⊻ B, γ S) * ∑ S ∈ A ⊼ B, δ S :=
  (four_functions_theorem α β δ γ hα hβ hδ hγ
    (fun S T => (h S T).trans_eq (mul_comm _ _)) A B).trans_eq (mul_comm _ _)

omit [Fintype X] in
/-- Book (Daykin's inequality): let `n ≥ 0`. For all families `𝒜, ℬ` of subsets of `[n]`,
`|𝒜| |ℬ| ≤ |𝒜 ∨ ℬ| |𝒜 ∧ ℬ|`. -/
@[book "cor:corr-daykin"]
theorem daykin_book (A B : Finset (Finset X)) : #A * #B ≤ #(A ⊻ B) * #(A ⊼ B) :=
  (Finset.le_card_infs_mul_card_sups A B).trans_eq (mul_comm _ _)

end FourFunctions

section Holley

/-- Book (Holley's inequality): let `n ≥ 0`, and let `μ_1, μ_2` be probability measures on
`𝒫([n])` with `μ_1(S) μ_2(T) ≤ μ_1(S ∩ T) μ_2(S ∪ T)` for all `S, T ⊆ [n]`. Then
`μ_1(𝒰) ≤ μ_2(𝒰)` for each up-set `𝒰`, and `∑_S μ_1(S) f(S) ≤ ∑_S μ_2(S) f(S)` for each
increasing `f`. -/
@[book "thm:corr-holley"]
theorem holley_book {μ₁ μ₂ : Finset X → ℝ} (h₁ : ∀ S, 0 ≤ μ₁ S) (h₂ : ∀ S, 0 ≤ μ₂ S)
    (hs₁ : ∑ S, μ₁ S = 1) (hs₂ : ∑ S, μ₂ S = 1)
    (h : ∀ S T, μ₁ S * μ₂ T ≤ μ₁ (S ∩ T) * μ₂ (S ∪ T)) :
    (∀ f : Finset X → ℝ, IsIncreasingFnBook f → meanBook μ₁ f ≤ meanBook μ₂ f) ∧
    ∀ U : Finset (Finset X), IsUpSetBook U → ∑ S ∈ U, μ₁ S ≤ ∑ S ∈ U, μ₂ S := by
  have main : ∀ f : Finset X → ℝ, Monotone f → meanBook μ₁ f ≤ meanBook μ₂ f := by
    intro f hf
    have key := holley (μ := fun S => f S - f ∅) (f := μ₁) (g := μ₂)
      (fun S => sub_nonneg.2 (hf (empty_subset S)))
      h₁ h₂ (fun S T hST => sub_le_sub_right (hf hST) _) (hs₁.trans hs₂.symm) h
    have e₁ : ∑ S, (f S - f ∅) * μ₁ S = meanBook μ₁ f - f ∅ := by
      rw [← meanBook_sub_const hs₁]
      exact sum_congr rfl fun S _ => mul_comm _ _
    have e₂ : ∑ S, (f S - f ∅) * μ₂ S = meanBook μ₂ f - f ∅ := by
      rw [← meanBook_sub_const hs₂]
      exact sum_congr rfl fun S _ => mul_comm _ _
    have key' : ∑ S, (f S - f ∅) * μ₁ S ≤ ∑ S, (f S - f ∅) * μ₂ S := key
    linarith
  refine ⟨fun f hf => main f (isIncreasingFnBook_iff.1 hf), fun U hU => ?_⟩
  have := main _ hU.monotone_indBook
  rwa [meanBook_indBook, meanBook_indBook] at this

end Holley

section Kleitman

/-- A family is intersecting when any two members meet, a member with itself too, so that the
empty set is not a member. -/
def IsIntersectingBook (A : Finset (Finset X)) : Prop :=
  ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty

/-- Book (Kleitman's bound for intersecting families): let `n ≥ 1` and `k ≥ 1`, and let
`𝒜_1, …, 𝒜_k` be intersecting families of subsets of `[n]`. Then
`|⋃ 𝒜_i| ≤ 2^n - 2^{n-k}`.

In Lean: the bound holds for every `k`, also `k = 0`. -/
@[book "prop:corr-kleitman-union"]
theorem kleitman_union_book {n k : ℕ} (hn : 1 ≤ n) (A : Fin k → Finset (Finset (Fin n)))
    (hA : ∀ i, IsIntersectingBook (A i)) :
    #(univ.biUnion A) ≤ 2 ^ n - 2 ^ (n - k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Finset.card_biUnion_le_of_intersecting univ A fun i _ S hS T hT =>
    Finset.not_disjoint_iff_nonempty_inter.2 (hA i S hS T hT)
  simpa using h

end Kleitman

section DisjointOccurrence

open Classical in
/-- Book: let `n ≥ 0`, and let `𝒜, ℬ` be families of subsets of `[n]`. A set `S ⊆ [n]` lies in
`𝒜 □ ℬ` when there are disjoint sets `K, L ⊆ [n]` such that every `T` with `T ∩ K = S ∩ K` lies
in `𝒜`, and every `T` with `T ∩ L = S ∩ L` lies in `ℬ`. The family `𝒜 □ ℬ` is the *disjoint
occurrence* of `𝒜` and `ℬ`. -/
@[book "def:corr-disjoint-occurrence"]
noncomputable def disjointOccBook (A B : Finset (Finset X)) : Finset (Finset X) :=
  univ.filter fun S => ∃ K L : Finset X, Disjoint K L ∧
    (∀ T, T ∩ K = S ∩ K → T ∈ A) ∧ ∀ T, T ∩ L = S ∩ L → T ∈ B

/-- The disjoint occurrence lies in the intersection. -/
theorem disjointOccBook_subset (A B : Finset (Finset X)) : disjointOccBook A B ⊆ A ∩ B := by
  intro S hS
  classical
  simp only [disjointOccBook, mem_filter, mem_univ, true_and] at hS
  obtain ⟨K, L, -, hK, hL⟩ := hS
  exact mem_inter.2 ⟨hK S rfl, hL S rfl⟩

end DisjointOccurrence

end Math3.D4
