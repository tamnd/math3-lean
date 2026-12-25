/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Math3.A3.Ch08AbelianGroups

/-!
# A3 Chapter 9: Composition Series and the Jordan-Hölder Theorem

This module states and proves the results of Chapter 9 of the volume A3 Groups. Mathlib has the
Jordan-Hölder theorem only for abstract lattices (`JordanHolderLattice`), and it has no instance
for the subgroups of a group. So the module defines a subnormal series of a group, its factors,
composition series, equivalent series and refinements by itself.

A subnormal series is a sequence `G_0 ⊇ G_1 ⊇ ...` of subgroups with `G_0 = G` and `G_n = {e}`,
indexed by all of `ℕ`, in which each `G_{i+1}` is a normal subgroup of `G_i`. The terms after
`G_n` are all `{e}`, so the factors after the length are trivial groups.

The module proves the characterization of simple factors by maximal normal subgroups, unique
factorization in the form of the book, and the series of normal subgroups of a `p`-group. It does
not state `thm:jh-jordan-holder`, `lem:jh-zassenhaus`, `thm:jh-schreier`,
`cor:jh-any-group`, `prop:jh-existence`, `prop:jh-z-no-series`, `prop:jh-normal-factors` or
`cor:jh-product-factors`, which need the transfer of a series along a subgroup or a quotient.
Of `prop:jh-p-group-series` it proves the series, and not the remark on the composition factors.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

/-- **Definition (Subnormal series).** A subnormal series of a group `G` is a chain of subgroups
`G = G_0 ⊇ G_1 ⊇ ... ⊇ G_n = {e}` in which each `G_{i+1}` is a normal subgroup of `G_i`. The
number `n` is the length of the series. The terms are indexed by all of `ℕ`, and the terms after
`G_n` are `{e}`. -/
@[book "def:jh-subnormal-series"]
structure SubnormalSeries (G : Type*) [Group G] where
  /-- The length `n` of the series. -/
  length : ℕ
  /-- The term `G_i` of the series. -/
  term : ℕ → Subgroup G
  /-- The first term is `G`. -/
  term_zero : term 0 = ⊤
  /-- The term `G_n` is `{e}`. -/
  term_length : term length = ⊥
  /-- The terms decrease. -/
  term_succ_le : ∀ i, term (i + 1) ≤ term i
  /-- Each term is a normal subgroup of the term before it. -/
  normal : ∀ i, ((term (i + 1)).subgroupOf (term i)).Normal

namespace SubnormalSeries

variable {G : Type*} [Group G]

/-- **Definition (Factors of a series).** The factor `G_i / G_{i+1}` of a subnormal series. -/
@[book "def:jh-factors"]
def factor (s : SubnormalSeries G) (i : ℕ) : Type _ :=
  s.term i ⧸ (s.term (i + 1)).subgroupOf (s.term i)

/-- **Definition (Factors of a series).** The factor `G_i / G_{i+1}` is a quotient group. -/
@[book "def:jh-factors"]
instance instGroupFactor (s : SubnormalSeries G) (i : ℕ) : Group (s.factor i) :=
  @QuotientGroup.Quotient.group _ _ _ (s.normal i)

/-- **Definition (Composition series).** A composition series of a group `G` is a subnormal
series whose factors are all simple groups. -/
@[book "def:jh-composition-series"]
def IsComposition (s : SubnormalSeries G) : Prop :=
  ∀ i < s.length, IsSimpleGroup (s.factor i)

/-- **Definition (Equivalent series).** Two subnormal series `G_0 ⊇ ... ⊇ G_m` and
`H_0 ⊇ ... ⊇ H_n` of `G` are equivalent if `m = n` and there is a bijection `σ` of
`{0, 1, ..., n - 1}` with `G_i / G_{i+1} ≅ H_{σ(i)} / H_{σ(i)+1}` for each `i`. -/
@[book "def:jh-equivalent-series"]
def Equivalent (s t : SubnormalSeries G) : Prop :=
  s.length = t.length ∧ ∃ σ : Equiv.Perm (Fin s.length),
    ∀ i : Fin s.length, Nonempty (s.factor i ≃* t.factor (σ i))

/-- **Definition (Refinement).** A subnormal series `t` is a refinement of `s` if it contains all
the terms of `s`, in the same order: the term `i` of `s` is the term `f i` of `t` for a strictly
increasing map `f`. -/
@[book "def:jh-refinement"]
def IsRefinement (t s : SubnormalSeries G) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ f s.length ≤ t.length ∧ ∀ i ≤ s.length, t.term (f i) = s.term i

end SubnormalSeries

section Maximal

variable {G : Type*} [Group G]

/-- A maximal normal subgroup of `G`: a normal subgroup `N ≠ G` such that no normal subgroup lies
strictly between `N` and `G`. -/
def IsMaximalNormal (N : Subgroup G) : Prop :=
  N ≠ ⊤ ∧ ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤

/-- **Lemma (Simple factors).** Let `N` be a normal subgroup of `G` with `N ≠ G`. The quotient
`G/N` is simple exactly when no normal subgroup `M` of `G` satisfies `N ⊊ M ⊊ G`. -/
@[book "lem:jh-maximal-simple"]
theorem quotient_isSimpleGroup_iff (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) :
    IsSimpleGroup (G ⧸ N) ↔ ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤ := by
  constructor
  · intro h M hM hNM
    have hmap : (M.map (QuotientGroup.mk' N)).Normal :=
      hM.map _ (QuotientGroup.mk'_surjective N)
    rcases h.eq_bot_or_eq_top_of_normal (M.map (QuotientGroup.mk' N)) with h1 | h1
    · left
      refine le_antisymm (fun x hx => ?_) hNM
      have hx' : (x : G ⧸ N) ∈ M.map (QuotientGroup.mk' N) := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      rw [h1, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hx'
      exact hx'
    · right
      rw [eq_top_iff]
      intro x _
      have hx : (x : G ⧸ N) ∈ M.map (QuotientGroup.mk' N) := by
        rw [h1]
        exact Subgroup.mem_top _
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hx
      have hxy' : (y : G ⧸ N) = x := hxy
      have hyx : y⁻¹ * x ∈ N := QuotientGroup.eq.mp hxy'
      simpa using M.mul_mem hy (hNM hyx)
  · intro h
    have hnt : Nontrivial (G ⧸ N) := by rwa [QuotientGroup.nontrivial_iff]
    refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
    have hle : N ≤ H.comap (QuotientGroup.mk' N) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact H.one_mem
    rcases h _ (hH.comap _) hle with h1 | h1
    · left
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx : x ∈ H.comap (QuotientGroup.mk' N) := hq
      rw [h1] at hx
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
    · right
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx : x ∈ H.comap (QuotientGroup.mk' N) := by
        rw [h1]
        exact Subgroup.mem_top x
      exact hx

/-- **Lemma (Simple factors).** For a normal subgroup `N` of `G`, the quotient `G/N` is simple
exactly when `N` is a maximal normal subgroup of `G`. -/
@[book "lem:jh-maximal-simple"]
theorem quotient_isSimpleGroup_iff_isMaximalNormal (N : Subgroup G) [N.Normal] :
    IsSimpleGroup (G ⧸ N) ↔ IsMaximalNormal N := by
  constructor
  · intro h
    have hN : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp h.toNontrivial
    exact ⟨hN, (quotient_isSimpleGroup_iff N hN).mp h⟩
  · intro h
    exact (quotient_isSimpleGroup_iff N h.1).mpr h.2

end Maximal

/-- **Corollary (Unique factorization).** If `n = p_1 p_2 ⋯ p_k = q_1 q_2 ⋯ q_l` with primes
`p_i` and `q_j`, then `k = l`, and the `q_j` are the `p_i` in some order: the two lists are
permutations of each other. -/
@[book "cor:jh-fta"]
theorem unique_factorization {l l' : List ℕ} (hl : ∀ p ∈ l, p.Prime) (hl' : ∀ p ∈ l', p.Prime)
    (h : l.prod = l'.prod) : l.Perm l' :=
  (Nat.primeFactorsList_unique h hl).trans (Nat.primeFactorsList_unique rfl hl').symm

section PGroup

variable {G : Type*} [Group G]

/-- A chain of normal subgroups from `G` down to a normal subgroup `H` of index `p^m`, with the
term `i` of index `p^i`. -/
private theorem p_group_chain [Finite G] {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ H : Subgroup G, H.Normal → H.index = p ^ m →
      ∃ s : ℕ → Subgroup G, s 0 = ⊤ ∧ Antitone s ∧ (∀ i, (s i).Normal) ∧
        (∀ i, m ≤ i → s i = H) ∧ ∀ i ≤ m, (s i).index = p ^ i := by
  induction m with
  | zero =>
    intro H hHn hH
    refine ⟨fun _ => H, Subgroup.index_eq_one.mp (by rw [hH, pow_zero]), fun _ _ _ => le_rfl,
      fun _ => hHn, fun _ _ => rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hH
  | succ m ih =>
    intro H hHn hH
    have hQ : Nat.card (G ⧸ H) = p ^ (m + 1) := by rw [← Subgroup.index_eq_card, hH]
    have hnil : Group.IsNilpotent (G ⧸ H) := (IsPGroup.of_card hQ).isNilpotent
    have hdvd : p ∣ Nat.card (G ⧸ H) := by
      rw [hQ]
      exact dvd_pow_self p m.succ_ne_zero
    obtain ⟨L, hLcard, hLn⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hdvd
    have hKi : (L.comap (QuotientGroup.mk' H)).index = p ^ m := by
      have h1 := L.card_mul_index
      rw [hLcard, hQ, pow_succ'] at h1
      rw [L.index_comap_of_surjective (QuotientGroup.mk'_surjective H)]
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h1
    have hHK : H ≤ L.comap (QuotientGroup.mk' H) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact L.one_mem
    obtain ⟨s, hs0, hsa, hsn, hsm, hsi⟩ := ih _ (hLn.comap _) hKi
    refine ⟨fun i => if i ≤ m then s i else H, by simp [hs0], ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ m
      · have hi : i ≤ m := hij.trans hj
        simp only [hj, hi, ↓reduceIte]
        exact hsa hij
      · by_cases hi : i ≤ m
        · simp only [hj, hi, ↓reduceIte]
          exact hHK.trans ((hsm m le_rfl).ge.trans (hsa hi))
        · simp only [hj, hi, ↓reduceIte, le_refl]
    · intro i
      by_cases hi : i ≤ m
      · simp only [hi, ↓reduceIte]
        exact hsn i
      · simp only [hi, ↓reduceIte]
        exact hHn
    · intro i hi
      have hi' : ¬i ≤ m := by omega
      simp only [hi', ↓reduceIte]
    · intro i hi
      by_cases hi' : i ≤ m
      · simp only [hi', ↓reduceIte]
        exact hsi i hi'
      · simp only [hi', ↓reduceIte]
        obtain rfl : i = m + 1 := by omega
        exact hH

/-- **Proposition (Series of a p-group).** Let `G` be a group of order `p^n` with `p` prime.
There are normal subgroups `G = G_0 ⊇ G_1 ⊇ ... ⊇ G_n = {e}` of `G` with `|G_i| = p^{n-i}`. In
particular, every composition factor of `G` is `ℤ/p`.

Partial: The series of normal subgroups with the orders `p^{n-i}` is proved. The closing
sentence, that every composition factor of `G` is `ℤ/p`, is left out. -/
@[book "prop:jh-p-group-series"]
theorem p_group_series [Finite G] {p n : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ n) :
    ∃ s : ℕ → Subgroup G, s 0 = ⊤ ∧ s n = ⊥ ∧ Antitone s ∧ (∀ i, (s i).Normal) ∧
      ∀ i ≤ n, Nat.card (s i) = p ^ (n - i) := by
  obtain ⟨s, hs0, hsa, hsn, hsm, hsi⟩ :=
    p_group_chain n (⊥ : Subgroup G) inferInstance (by rw [Subgroup.index_bot, h])
  refine ⟨s, hs0, hsm n le_rfl, hsa, hsn, fun i hi => ?_⟩
  have h1 := (s i).card_mul_index
  rw [hsi i hi, h, ← Nat.sub_add_cancel hi, pow_add] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos i) h1

end PGroup

end Math3.A3
