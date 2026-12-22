/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Math3.D4.Ch09Janson

/-!
# D4 Chapter 12: thresholds, spread families and sunflowers

This module states definitions and results of Chapter 12 of the volume D4: nontrivial up-sets and
the measure `μ_p`, the critical probability, covers and the expectation threshold, the bound
`q(𝓕) ≤ p_c(𝓕)`, weak covers and the fractional expectation threshold, spread measures, the lower
bound `(m/e)^s` on falling factorials, sunflowers and the theorem of Erdős and Rado.

The up-sets are families of subsets of a finite type `X`. The measure `μ_p` is the product measure
`prodMeasureBook` of Chapter 8 with all `p_i = p`.

Not stated here: the bounds for the grid, the bound of a spread measure on the thresholds, the
theorem of Park and Pham with its lemmas, its consequences for Hamilton cycles, matchings and
trees, and the bound of Alweiss, Lovett, Wu and Zhang.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset
open scoped Nat

section Thresholds

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The measure `μ_p(𝓕)` of a family, for the random set `X_p` that holds each point with
probability `p`, independently. -/
def muPBook (p : ℝ) (F : Finset (Finset X)) : ℝ :=
  prodMeasureBook (fun _ => p) F

/-- An up-set is nontrivial when it is not empty and does not hold the empty set. -/
def IsNontrivialUpSetBook (F : Finset (Finset X)) : Prop :=
  IsUpSetBook F ∧ F.Nonempty ∧ ∅ ∉ F

/-- A set `S` has `μ_p(S) = p^{|S|} (1 - p)^{N - |S|}`, with `N = |X|`. -/
theorem muPBook_eq (p : ℝ) (F : Finset (Finset X)) :
    muPBook p F = ∑ S ∈ F, p ^ #S * (1 - p) ^ (Fintype.card X - #S) := by
  unfold muPBook prodMeasureBook prodWeightBook
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite, prod_const, prod_const, ← card_compl]
  congr 2
  · simp
  · congr 1
    ext x
    simp

theorem muPBook_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (F : Finset (Finset X)) :
    0 ≤ muPBook p F :=
  prodMeasureBook_nonneg (fun _ => hp) F

theorem continuous_muPBook (F : Finset (Finset X)) : Continuous fun p : ℝ => muPBook p F := by
  unfold muPBook prodMeasureBook prodWeightBook
  refine continuous_finsetSum _ fun S _ => continuous_finsetProd _ fun x _ => ?_
  by_cases h : x ∈ S <;> simp only [h, ↓reduceIte] <;> fun_prop

theorem muPBook_zero {F : Finset (Finset X)} (hF : IsNontrivialUpSetBook F) : muPBook 0 F = 0 := by
  unfold muPBook prodMeasureBook
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 fun h => hF.2.2 (h ▸ hS)
  exact prod_eq_zero (mem_univ x) (by simp [hx])

theorem muPBook_one {F : Finset (Finset X)} (hF : IsNontrivialUpSetBook F) : muPBook 1 F = 1 := by
  unfold muPBook prodMeasureBook
  obtain ⟨S₀, hS₀⟩ := hF.2.1
  rw [sum_eq_single_of_mem univ (hF.1 S₀ hS₀ univ (subset_univ _))]
  · simp [prodWeightBook]
  · intro S _ hS
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra h
      exact hS (eq_univ_iff_forall.2 fun x => not_not.1 fun hx => h ⟨x, hx⟩)
    exact prod_eq_zero (mem_univ x) (by simp [hx])

/-- Book: let `𝓕` be a nontrivial up-set of subsets of a finite set `X`. The critical
probability `p_c(𝓕)` is the unique `p ∈ (0, 1)` with `μ_p(𝓕) = 1/2`.

`IsCriticalProbBook F p` says that `p ∈ (0, 1)` and `μ_p(𝓕) = 1/2`; `exists_isCriticalProbBook`
shows that such a `p` exists. The uniqueness is not proved here, so `critProbBook` is the
supremum of these `p`; it is the unique one when it is unique. -/
@[book "def:kkc-critical"]
def IsCriticalProbBook (F : Finset (Finset X)) (p : ℝ) : Prop :=
  p ∈ Set.Ioo (0 : ℝ) 1 ∧ muPBook p F = 1 / 2

/-- Book: the critical probability `p_c(𝓕)`, as the supremum of the `p ∈ (0, 1)` with
`μ_p(𝓕) = 1/2`. -/
@[book "def:kkc-critical"]
noncomputable def critProbBook (F : Finset (Finset X)) : ℝ :=
  sSup {p | IsCriticalProbBook F p}

/-- If `μ_p(𝓕) ≤ 1/2`, then some `p' ∈ [p, 1]` has `μ_{p'}(𝓕) = 1/2`. -/
theorem exists_isCriticalProbBook_ge {F : Finset (Finset X)} (hF : IsNontrivialUpSetBook F)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : muPBook p F ≤ 1 / 2) :
    ∃ p' ∈ Set.Icc p 1, IsCriticalProbBook F p' := by
  have h1 : (1 : ℝ) / 2 ≤ muPBook 1 F := by rw [muPBook_one hF]; norm_num
  obtain ⟨p', hp', hval⟩ :=
    intermediate_value_Icc hp.2 (continuous_muPBook F).continuousOn ⟨hμ, h1⟩
  have hval' : muPBook p' F = 1 / 2 := hval
  refine ⟨p', hp', ⟨⟨?_, ?_⟩, hval'⟩⟩
  · rcases (hp.1.trans hp'.1).lt_or_eq with h | h
    · exact h
    · rw [← h, muPBook_zero hF] at hval'
      norm_num at hval'
  · rcases hp'.2.lt_or_eq with h | h
    · exact h
    · rw [h, muPBook_one hF] at hval'
      norm_num at hval'

/-- A nontrivial up-set has a critical probability. -/
theorem exists_isCriticalProbBook {F : Finset (Finset X)} (hF : IsNontrivialUpSetBook F) :
    ∃ p, IsCriticalProbBook F p := by
  obtain ⟨p, -, hp⟩ := exists_isCriticalProbBook_ge hF (p := 0) ⟨le_rfl, zero_le_one⟩
    (by rw [muPBook_zero hF]; norm_num)
  exact ⟨p, hp⟩

/-- The minimal elements of a family: the members that contain no other member. -/
def minimalsBook (F : Finset (Finset X)) : Finset (Finset X) :=
  F.filter fun S => ∀ T ∈ F, T ⊆ S → T = S

/-- Each member of a family contains a minimal element. -/
theorem exists_minimalsBook_subset {F : Finset (Finset X)} {S : Finset X} (hS : S ∈ F) :
    ∃ S' ∈ minimalsBook F, S' ⊆ S := by
  obtain ⟨S', hS', hmin⟩ :=
    exists_min_image (F.filter (· ⊆ S)) card ⟨S, mem_filter.2 ⟨hS, subset_refl S⟩⟩
  rw [mem_filter] at hS'
  refine ⟨S', mem_filter.2 ⟨hS'.1, fun T hT hTS' => ?_⟩, hS'.2⟩
  exact eq_of_subset_of_card_le hTS' (hmin T (mem_filter.2 ⟨hT, hTS'.trans hS'.2⟩))

/-- Book: a cover of `𝓕` is a family `𝓖` of subsets of `X` such that each `S ∈ 𝓗` contains a
member of `𝓖`, where `𝓗` is the family of minimal elements of `𝓕`. -/
@[book "def:kkc-cover"]
def IsCoverBook (F G : Finset (Finset X)) : Prop :=
  ∀ S ∈ minimalsBook F, ∃ T ∈ G, T ⊆ S

/-- Book: the cost of a cover `𝓖` at `p` is `∑_{T ∈ 𝓖} p^{|T|}`. -/
@[book "def:kkc-cover"]
def coverCostBook (p : ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ T ∈ G, p ^ #T

/-- Book: the up-set is `p`-small when it has a cover of cost at most `1/2` at `p`. -/
@[book "def:kkc-cover"]
def IsPSmallBook (p : ℝ) (F : Finset (Finset X)) : Prop :=
  ∃ G, IsCoverBook F G ∧ coverCostBook p G ≤ 1 / 2

/-- Book: the expectation threshold `q(𝓕)` is the largest `p ∈ [0, 1]` at which `𝓕` is
`p`-small.

The largest value is written as a supremum. -/
@[book "def:kkc-cover"]
noncomputable def expThresholdBook (F : Finset (Finset X)) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsPSmallBook p F}

/-- The union bound: `μ_p(𝓕)` is at most the cost of a cover at `p`. -/
theorem muPBook_le_coverCostBook {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {F G : Finset (Finset X)}
    (hG : IsCoverBook F G) : muPBook p F ≤ coverCostBook p G := by
  have hw : ∀ S : Finset X, 0 ≤ prodWeightBook (fun _ => p) S := prodWeightBook_nonneg fun _ => hp
  have hw' : ∀ T S : Finset X, 0 ≤ if T ⊆ S then prodWeightBook (fun _ => p) S else 0 := by
    intro T S
    split_ifs
    exacts [hw S, le_rfl]
  unfold muPBook prodMeasureBook coverCostBook
  calc ∑ S ∈ F, prodWeightBook (fun _ => p) S
      ≤ ∑ S ∈ F, ∑ T ∈ G, if T ⊆ S then prodWeightBook (fun _ => p) S else 0 := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨S', hS'H, hS'S⟩ := exists_minimalsBook_subset hS
        obtain ⟨T, hTG, hTS'⟩ := hG S' hS'H
        calc prodWeightBook (fun _ => p) S
            = if T ⊆ S then prodWeightBook (fun _ => p) S else 0 := by
              simp [hTS'.trans hS'S]
          _ ≤ _ := single_le_sum (f := fun T => if T ⊆ S then prodWeightBook (fun _ => p) S else 0)
              (fun T _ => hw' T S) hTG
    _ = ∑ T ∈ G, ∑ S ∈ F, if T ⊆ S then prodWeightBook (fun _ => p) S else 0 := sum_comm
    _ ≤ ∑ T ∈ G, ∑ S, if T ⊆ S then prodWeightBook (fun _ => p) S else 0 :=
        sum_le_sum fun T _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ F) fun S _ _ => hw' T S
    _ = ∑ T ∈ G, p ^ #T := sum_congr rfl fun T _ => by
        rw [← sum_filter, ← prod_const, ← probEventBook_eq_prod]
        rfl

/-- Book: let `𝓕` be a nontrivial up-set. If `𝓕` is `p`-small, then `μ_p(𝓕) ≤ 1/2`.

The bound holds for every family `𝓕` and every `p ∈ [0, 1]`. -/
@[book "thm:kkc-q-le-pc"]
theorem muPBook_le_half_of_isPSmallBook {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {F : Finset (Finset X)} (h : IsPSmallBook p F) : muPBook p F ≤ 1 / 2 :=
  let ⟨_, hG, hc⟩ := h
  (muPBook_le_coverCostBook hp hG).trans hc

/-- Book: in particular `q(𝓕) ≤ p_c(𝓕)`. -/
@[book "thm:kkc-q-le-pc"]
theorem expThresholdBook_le_critProbBook {F : Finset (Finset X)} (hF : IsNontrivialUpSetBook F) :
    expThresholdBook F ≤ critProbBook F := by
  have hbdd : BddAbove {p | IsCriticalProbBook F p} := ⟨1, fun _ hp => hp.1.2.le⟩
  refine Real.sSup_le (fun p hp => ?_) (Real.sSup_nonneg fun _ hp => hp.1.1.le)
  obtain ⟨p', hp', hcrit⟩ :=
    exists_isCriticalProbBook_ge hF hp.1 (muPBook_le_half_of_isPSmallBook hp.1 hp.2)
  exact hp'.1.trans (le_csSup hbdd hcrit)

/-- Book: a weak cover of `𝓕` is a function `g` from the subsets of `X` to `[0, ∞)` with
`∑_{T ⊆ S} g(T) ≥ 1` for each `S ∈ 𝓗`. -/
@[book "def:kkc-fractional"]
def IsWeakCoverBook (F : Finset (Finset X)) (g : Finset X → ℝ) : Prop :=
  (∀ T, 0 ≤ g T) ∧ ∀ S ∈ minimalsBook F, 1 ≤ ∑ T ∈ S.powerset, g T

/-- Book: the cost of a weak cover `g` at `p` is `∑_{T ⊆ X} g(T) p^{|T|}`. -/
@[book "def:kkc-fractional"]
def weakCostBook (p : ℝ) (g : Finset X → ℝ) : ℝ :=
  ∑ T, g T * p ^ #T

/-- Book: the up-set is weakly `p`-small when it has a weak cover of cost at most `1/2` at `p`. -/
@[book "def:kkc-fractional"]
def IsWeaklyPSmallBook (p : ℝ) (F : Finset (Finset X)) : Prop :=
  ∃ g, IsWeakCoverBook F g ∧ weakCostBook p g ≤ 1 / 2

/-- Book: the fractional expectation threshold `q_f(𝓕)` is the supremum of the `p ∈ [0, 1]` at
which `𝓕` is weakly `p`-small. -/
@[book "def:kkc-fractional"]
noncomputable def fracThresholdBook (F : Finset (Finset X)) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsWeaklyPSmallBook p F}

/-- A `p`-small up-set is weakly `p`-small: the indicator of a cover is a weak cover of the same
cost. -/
theorem IsPSmallBook.isWeaklyPSmallBook {p : ℝ} {F : Finset (Finset X)} (h : IsPSmallBook p F) :
    IsWeaklyPSmallBook p F := by
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨fun T => if T ∈ G then 1 else 0, ⟨fun _ => ite_nonneg zero_le_one le_rfl, fun S hS => ?_⟩,
    ?_⟩
  · obtain ⟨T, hTG, hTS⟩ := hG S hS
    calc (1 : ℝ) = if T ∈ G then 1 else 0 := by simp [hTG]
      _ ≤ ∑ T ∈ S.powerset, if T ∈ G then (1 : ℝ) else 0 :=
        single_le_sum (f := fun T => if T ∈ G then (1 : ℝ) else 0)
          (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_powerset.2 hTS)
  · refine le_trans (le_of_eq ?_) hc
    simp [weakCostBook, coverCostBook, ite_mul, sum_ite_mem]

/-- Book: let `𝓗` be a nonempty family of subsets of `X`, and let `τ > 0`. A probability measure
`ν` on `𝓗` is a spread measure with parameter `τ`, or `τ`-spread, when
`ν({S ∈ 𝓗 : T ⊆ S}) ≤ τ^{|T|}` for each `T ⊆ X`.

The measure `ν` is a function on the subsets of `X` that is `0` off `𝓗`, with sum `1` on `𝓗`.
The conditions `𝓗 ≠ ∅` and `τ > 0` are not needed for the definition. -/
@[book "def:kkc-spread"]
def IsSpreadMeasureBook (H : Finset (Finset X)) (τ : ℝ) (ν : Finset X → ℝ) : Prop :=
  (∀ S, 0 ≤ ν S) ∧ (∀ S ∉ H, ν S = 0) ∧ ∑ S ∈ H, ν S = 1 ∧
    ∀ T : Finset X, ∑ S ∈ H.filter (T ⊆ ·), ν S ≤ τ ^ #T

/-- Book: the family `𝓗` is `τ`-spread when the uniform measure on `𝓗` is `τ`-spread. -/
@[book "def:kkc-spread"]
def IsSpreadBook (H : Finset (Finset X)) (τ : ℝ) : Prop :=
  IsSpreadMeasureBook H τ fun S => if S ∈ H then 1 / (#H : ℝ) else 0

end Thresholds

section FallingFactorial

/-- Book: for integers `0 ≤ s ≤ m` with `m ≥ 1`, we have
`m^{(s)} = m (m - 1) ⋯ (m - s + 1) ≥ (m/e)^s`.

The bound holds for `m = 0` too, so the hypothesis `m ≥ 1` is dropped. -/
@[book "lem:kkc-falling"]
theorem descFactorial_ge_book {m s : ℕ} (hsm : s ≤ m) :
    ((m : ℝ) / Real.exp 1) ^ s ≤ m.descFactorial s := by
  have hnat : m ^ s * s ! ≤ s ^ s * m.descFactorial s := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have h1 : m ^ s * ∏ i ∈ range s, (s - i) = ∏ i ∈ range s, m * (s - i) := by
      rw [prod_mul_distrib, prod_const, card_range]
    have h2 : s ^ s * ∏ i ∈ range s, (m - i) = ∏ i ∈ range s, s * (m - i) := by
      rw [prod_mul_distrib, prod_const, card_range]
    rw [h1, h2]
    refine prod_le_prod fun i hi => ?_
    have his : i < s := mem_range.1 hi
    have him : i ≤ m := (his.trans_le hsm).le
    zify [his.le, him]
    have : (s : ℤ) * i ≤ m * i := mul_le_mul_of_nonneg_right (by exact_mod_cast hsm) (by positivity)
    nlinarith
  have hfac : (s : ℝ) ^ s ≤ Real.exp s * s ! := by
    have h := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg s) s
    rwa [div_le_iff₀ (by positivity)] at h
  have hreal : (m : ℝ) ^ s * s ! ≤ (Real.exp s * m.descFactorial s) * s ! := by
    calc (m : ℝ) ^ s * s ! ≤ (s : ℝ) ^ s * m.descFactorial s := by exact_mod_cast hnat
      _ ≤ (Real.exp s * s !) * m.descFactorial s :=
        mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
      _ = (Real.exp s * m.descFactorial s) * s ! := by ring
  have hm : (m : ℝ) ^ s ≤ Real.exp s * m.descFactorial s :=
    le_of_mul_le_mul_right hreal (by positivity)
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (by positivity)]
  linarith

end FallingFactorial

section Sunflower

variable {α : Type*} [DecidableEq α]

/-- Book: let `r ≥ 1`. A family of `r` distinct sets `S_1, …, S_r` is a sunflower with `r` petals
when all the pairwise intersections `S_i ∩ S_j` with `i ≠ j` are the same set `K`, the kernel.

The family is a `Finset`, so its sets are distinct; `r = 0` is allowed. -/
@[book "def:kkc-sunflower"]
def IsSunflowerBook (P : Finset (Finset α)) (r : ℕ) : Prop :=
  #P = r ∧ ∃ K : Finset α, ∀ S ∈ P, ∀ T ∈ P, S ≠ T → S ∩ T = K

/-- `r` pairwise disjoint sets form a sunflower with the empty kernel. -/
theorem isSunflowerBook_of_disjoint {P : Finset (Finset α)} {r : ℕ} (hP : #P = r)
    (hd : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T) : IsSunflowerBook P r :=
  ⟨hP, ∅, fun S hS T hT hST => disjoint_iff_inter_eq_empty.1 (hd S hS T hT hST)⟩

/-- Adding a point `x` outside the sets of a sunflower to each set gives a sunflower. -/
theorem IsSunflowerBook.image_insert {P : Finset (Finset α)} {r : ℕ} {x : α}
    (hP : IsSunflowerBook P r) (hx : ∀ T ∈ P, x ∉ T) :
    IsSunflowerBook (P.image (insert x)) r := by
  obtain ⟨hcard, K, hK⟩ := hP
  refine ⟨?_, insert x K, ?_⟩
  · rw [card_image_of_injOn, hcard]
    intro A hA B hB hAB
    have h : (insert x A).erase x = (insert x B).erase x := congrArg (Finset.erase · x) hAB
    rwa [erase_insert (hx A hA), erase_insert (hx B hB)] at h
  · simp only [mem_image]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hAB
    rw [← insert_inter_distrib, hK A hA B hB fun h => hAB (by rw [h])]

/-- Book: let `w ≥ 0` and `r ≥ 1`. A family of more than `w! (r - 1)^w` distinct sets, each of
size `w`, holds a sunflower with `r` petals.

The statement holds for `r = 0` too, with the empty family, so the hypothesis `r ≥ 1` is
dropped. -/
@[book "thm:kkc-erdos-rado"]
theorem erdos_rado_book {r : ℕ} : ∀ (w : ℕ) (F : Finset (Finset α)),
    (∀ S ∈ F, #S = w) → w ! * (r - 1) ^ w < #F → ∃ P ⊆ F, IsSunflowerBook P r := by
  intro w
  induction w with
  | zero =>
    intro F hF hcard
    exfalso
    have hsub : F ⊆ {∅} := fun S hS => mem_singleton.2 (card_eq_zero.1 (hF S hS))
    have h1 := card_le_card hsub
    simp only [Nat.factorial_zero, pow_zero, mul_one, card_singleton] at hcard h1
    omega
  | succ w ih =>
    intro F hF hcard
    set D := F.powerset.filter (fun M => ∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T) with hD
    have hDne : D.Nonempty := ⟨∅, by simp [hD]⟩
    obtain ⟨M, hMD, hMmax⟩ := exists_max_image D card hDne
    rw [hD, mem_filter, mem_powerset] at hMD
    obtain ⟨hMF, hMdisj⟩ := hMD
    by_cases hMr : r ≤ #M
    · obtain ⟨P, hPM, hPr⟩ := exists_subset_card_eq hMr
      exact ⟨P, hPM.trans hMF, isSunflowerBook_of_disjoint hPr
        fun S hS T hT hST => hMdisj S (hPM hS) T (hPM hT) hST⟩
    have hMr' : #M ≤ r - 1 := by omega
    -- each member of `F` meets the union of the maximal disjoint subfamily `M`
    have hmeet : ∀ S ∈ F, ∃ x ∈ M.biUnion id, x ∈ S := by
      intro S hS
      by_contra hno
      have hSM : S ∉ M := by
        intro hSM
        obtain ⟨y, hy⟩ := card_pos.1 (by rw [hF S hS]; omega : 0 < #S)
        exact hno ⟨y, mem_biUnion.2 ⟨S, hSM, hy⟩, hy⟩
      have hins : insert S M ∈ D := by
        rw [hD, mem_filter, mem_powerset]
        refine ⟨insert_subset hS hMF, fun A hA B hB hAB => ?_⟩
        rw [mem_insert] at hA hB
        rcases hA with rfl | hA <;> rcases hB with rfl | hB
        · exact absurd rfl hAB
        · exact disjoint_left.2 fun y hyA hyB => hno ⟨y, mem_biUnion.2 ⟨B, hB, hyB⟩, hyA⟩
        · exact disjoint_left.2 fun y hyA hyB => hno ⟨y, mem_biUnion.2 ⟨A, hA, hyA⟩, hyB⟩
        · exact hMdisj A hA B hB hAB
      have h := hMmax _ hins
      rw [card_insert_of_notMem hSM] at h
      omega
    have hU : #(M.biUnion id) ≤ (r - 1) * (w + 1) :=
      calc #(M.biUnion id) ≤ ∑ S ∈ M, #(id S) := card_biUnion_le
        _ = ∑ _S ∈ M, (w + 1) := sum_congr rfl fun S hS => hF S (hMF hS)
        _ = #M * (w + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ (r - 1) * (w + 1) := Nat.mul_le_mul_right _ hMr'
    -- some point lies in more than `w! (r - 1)^w` members of `F`
    have hx : ∃ x ∈ M.biUnion id, w ! * (r - 1) ^ w < #(F.filter (x ∈ ·)) := by
      by_contra hno
      have hle : ∀ x ∈ M.biUnion id, #(F.filter (x ∈ ·)) ≤ w ! * (r - 1) ^ w :=
        fun x hx => not_lt.1 fun h => hno ⟨x, hx, h⟩
      have hsub : F ⊆ (M.biUnion id).biUnion fun x => F.filter (x ∈ ·) := by
        intro S hS
        obtain ⟨x, hxU, hxS⟩ := hmeet S hS
        exact mem_biUnion.2 ⟨x, hxU, mem_filter.2 ⟨hS, hxS⟩⟩
      have hF' : #F ≤ (w + 1)! * (r - 1) ^ (w + 1) :=
        calc #F ≤ #((M.biUnion id).biUnion fun x => F.filter (x ∈ ·)) := card_le_card hsub
          _ ≤ ∑ x ∈ M.biUnion id, #(F.filter (x ∈ ·)) := card_biUnion_le
          _ ≤ ∑ _x ∈ M.biUnion id, w ! * (r - 1) ^ w := sum_le_sum hle
          _ = #(M.biUnion id) * (w ! * (r - 1) ^ w) := by rw [sum_const, smul_eq_mul]
          _ ≤ (r - 1) * (w + 1) * (w ! * (r - 1) ^ w) := Nat.mul_le_mul_right _ hU
          _ = (w + 1)! * (r - 1) ^ (w + 1) := by rw [Nat.factorial_succ]; ring
      omega
    obtain ⟨x, -, hxF⟩ := hx
    have hinj : Set.InjOn (fun S : Finset α => S.erase x) (F.filter (x ∈ ·)) := by
      intro A hA B hB hAB
      have hAB' : A.erase x = B.erase x := hAB
      calc A = insert x (A.erase x) := (insert_erase (mem_filter.1 hA).2).symm
        _ = insert x (B.erase x) := by rw [hAB']
        _ = B := insert_erase (mem_filter.1 hB).2
    obtain ⟨P', hP'sub, hP'⟩ := ih ((F.filter (x ∈ ·)).image fun S => S.erase x)
      (fun T hT => by
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
        simp [card_erase_of_mem (mem_filter.1 hA).2, hF A (mem_filter.1 hA).1])
      (by rwa [card_image_of_injOn hinj])
    refine ⟨P'.image (insert x), fun S hS => ?_, hP'.image_insert fun T hT => ?_⟩
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
      obtain ⟨A, hA, rfl⟩ := mem_image.1 (hP'sub hT)
      rw [insert_erase (mem_filter.1 hA).2]
      exact (mem_filter.1 hA).1
    · obtain ⟨A, -, rfl⟩ := mem_image.1 (hP'sub hT)
      exact notMem_erase x A

end Sunflower

end Math3.D4
