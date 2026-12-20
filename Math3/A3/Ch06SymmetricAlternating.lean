/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Math3.A3.Ch05Sylow

/-!
# A3 Chapter 6: Symmetric and Alternating Groups

This module states and proves the results of Chapter 6 of the volume A3 Groups. It uses the
names of Mathlib: `List.formPerm` for a cycle, `Equiv.Perm.cycleFactorsFinset` for the cycle
decomposition, `Equiv.Perm.partition` for the cycle type, `Equiv.Perm.IsSwap` for a
transposition, `Equiv.Perm.sign` for the sign, `alternatingGroup` for `A_n`, `IsSimpleGroup`
for a simple group, `alternatingGroup.isSimpleGroup` for the simplicity of `A_n`, and
`Subgroup.closure_mul_image_eq` for Schreier's lemma.

Two results are not stated: `prop:alt-fifteen-puzzle` and `prop:alt-rubik-parity` are about
the moves of two puzzles, and the module has no model of the puzzles.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

open Equiv Equiv.Perm Finset
open scoped Pointwise

section Cycles

variable {α : Type*} [DecidableEq α]

/-- **Definition (Cycle).** Let `a_1, ..., a_k` be `k ≥ 2` distinct points. The cycle
`(a_1 a_2 ... a_k)` sends `a_i` to `a_{i+1}` for `i < k`, sends `a_k` to `a_1`, and fixes every
other point. In Mathlib it is `List.formPerm` of the list `[a_1, ..., a_k]`. -/
@[book "def:alt-cycle"]
def cycle (l : List α) : Perm α :=
  l.formPerm

/-- The cycle of a list of `k ≥ 2` distinct points is a cycle in the sense of Mathlib. -/
theorem cycle_isCycle {l : List α} (hl : l.Nodup) (hn : 2 ≤ l.length) : (cycle l).IsCycle :=
  List.isCycle_formPerm hl hn

/-- The support of the cycle of a list of `k ≥ 2` distinct points is the set of these points. -/
theorem support_cycle [Fintype α] {l : List α} (hl : l.Nodup) (hn : 2 ≤ l.length) :
    (cycle l).support = l.toFinset := by
  refine List.support_formPerm_of_nodup l hl ?_
  rintro x rfl
  simp at hn

variable [Fintype α]

/-- **Theorem (Cycle decomposition).** Every permutation `σ` is the product of the disjoint
cycles of `σ.cycleFactorsFinset`. Each of these cycles agrees with `σ` on its support. -/
@[book "thm:alt-cycle-decomposition"]
theorem cycle_decomposition (σ : Perm α) :
    (∀ c ∈ σ.cycleFactorsFinset, c.IsCycle ∧ ∀ a ∈ c.support, c a = σ a) ∧
      (σ.cycleFactorsFinset : Set (Perm α)).Pairwise Disjoint ∧
      σ.cycleFactorsFinset.noncommProd id (cycleFactorsFinset_mem_commute σ) = σ :=
  ⟨fun _ hc => mem_cycleFactorsFinset_iff.mp hc, cycleFactorsFinset_pairwise_disjoint σ,
    cycleFactorsFinset_noncommProd σ⟩

/-- **Theorem (Cycle decomposition), uniqueness.** If `σ` is the product of a set `s` of
disjoint cycles, then `s` is the set of the cycles of `σ`. -/
@[book "thm:alt-cycle-decomposition"]
theorem cycle_decomposition_unique {σ : Perm α} {s : Finset (Perm α)} (hs : ∀ c ∈ s, c.IsCycle)
    (hd : (s : Set (Perm α)).Pairwise Disjoint)
    (hp : s.noncommProd id (hd.mono' fun _ _ => Disjoint.commute) = σ) :
    s = σ.cycleFactorsFinset :=
  (cycleFactorsFinset_eq_finset.mpr ⟨hs, hd, hp⟩).symm

/-- **Definition (Cycle type).** The cycle type of `σ ∈ S_n` is the list of the lengths of the
cycles of `σ`, with each fixed point as a cycle of length 1. It is a partition of `n`. In
Mathlib it is `Equiv.Perm.partition`. -/
@[book "def:alt-cycle-type"]
abbrev cycleTypePartition (σ : Perm α) : (Fintype.card α).Partition :=
  σ.partition

/-- **Theorem (Conjugacy in `S_n`).** Two permutations are conjugate exactly when they have the
same cycle type. -/
@[book "thm:alt-conjugacy"]
theorem isConj_iff_cycleTypePartition {σ τ : Perm α} :
    IsConj σ τ ↔ cycleTypePartition σ = cycleTypePartition τ :=
  partition_eq_of_isConj

/-- **Proposition (The size of a class).** Let `σ` have `m_k` cycles of length `k ≥ 2` and
`m_1` fixed points. Then the class of `σ` times `∏_k k^{m_k} m_k!` is `n!`, and the centralizer
of `σ` has `∏_k k^{m_k} m_k!` elements. In Mathlib `σ.cycleType` lists the lengths `k ≥ 2`, so the
factor for the fixed points is `(n - σ.cycleType.sum)!`. -/
@[book "prop:alt-class-size"]
theorem perm_class_size (σ : Perm α) :
    Nat.card {τ : Perm α | IsConj σ τ} *
        ((Fintype.card α - σ.cycleType.sum).factorial * σ.cycleType.prod *
          ∏ n ∈ σ.cycleType.toFinset, (σ.cycleType.count n).factorial) =
      (Fintype.card α).factorial ∧
    Nat.card (Subgroup.centralizer {σ}) =
      (Fintype.card α - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ n ∈ σ.cycleType.toFinset, (σ.cycleType.count n).factorial :=
  ⟨card_isConj_mul_eq σ, nat_card_centralizer σ⟩

end Cycles

section Sign

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Definition (Transposition).** A transposition `(a b)` exchanges two points `a ≠ b` and
fixes all other points. In Mathlib it is `Equiv.Perm.IsSwap`. -/
@[book "def:alt-transposition"]
abbrev IsTransposition (σ : Perm α) : Prop :=
  σ.IsSwap

omit [Fintype α] in
/-- **Proposition (Transpositions generate).** The transpositions generate `S_n`, and every
permutation of `{0, ..., n}` is a product of the adjacent transpositions `(i i+1)`. -/
@[book "prop:alt-transpositions-generate"]
theorem transpositions_generate [Finite α] :
    Subgroup.closure {σ : Perm α | IsTransposition σ} = ⊤ ∧
      ∀ n : ℕ, Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) = ⊤ :=
  ⟨closure_isSwap, mclosure_swap_castSucc_succ⟩

/-- **Proposition (The sign of a product).** The sign is a homomorphism. A transposition has
sign `-1`, a product of `m` transpositions has sign `(-1)^m`, and a `k`-cycle has sign
`(-1)^(k-1)`. -/
@[book "prop:alt-sign-hom"]
theorem sign_hom (σ τ : Perm α) :
    sign (σ * τ) = sign σ * sign τ ∧ (∀ {a b : α}, a ≠ b → sign (swap a b) = -1) ∧
      (∀ l : List (Perm α), (∀ g ∈ l, g.IsSwap) → sign l.prod = (-1) ^ l.length) ∧
      ∀ c : Perm α, c.IsCycle → sign c = (-1) ^ (#c.support - 1) := by
  refine ⟨Perm.sign_mul σ τ, fun h => sign_swap h, fun l hl => sign_prod_list_swap hl, ?_⟩
  intro c hc
  obtain ⟨k, hk⟩ : ∃ k, #c.support = k + 1 :=
    ⟨#c.support - 1, by have := hc.two_le_card_support; omega⟩
  rw [hc.sign, hk, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_neg]

variable (α) in
/-- **Definition (Alternating group).** The alternating group `A_n` is the kernel of the sign
`S_n → {1, -1}`, the group of the even permutations. In Mathlib it is `alternatingGroup`. -/
@[book "def:alt-alternating-group"]
abbrev altGroup : Subgroup (Perm α) :=
  alternatingGroup α

/-- A permutation is in `A_n` exactly when its sign is `1`. -/
theorem mem_altGroup_iff {σ : Perm α} : σ ∈ altGroup α ↔ sign σ = 1 :=
  mem_alternatingGroup

/-- **Proposition (Three-cycles generate).** The 3-cycles generate `A_n`. -/
@[book "prop:alt-three-cycles-generate"]
theorem three_cycles_generate :
    Subgroup.closure {σ : Perm α | σ.IsThreeCycle} = altGroup α :=
  closure_three_cycles_eq_alternating

/-- **Proposition (Classes that split), part 1.** If the centralizer of `σ` in `S_n` contains
an odd permutation `g`, then every conjugate `τ` of `σ` in `S_n` is a conjugate of `σ` by an
element of `A_n`. -/
@[book "prop:alt-class-split"]
theorem class_split_of_odd {σ g : Perm α} (hg : g ∈ Subgroup.centralizer {σ})
    (hodd : sign g = -1) {τ : Perm α} (hτ : IsConj σ τ) :
    ∃ a ∈ altGroup α, a * σ * a⁻¹ = τ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hτ
  have hc : Commute g σ := Subgroup.mem_centralizer_singleton_iff.mp hg
  rcases Int.units_eq_one_or (sign c) with h | h
  · exact ⟨c, h, rfl⟩
  · refine ⟨c * g, ?_, ?_⟩
    · rw [mem_altGroup_iff, Perm.sign_mul, h, hodd, neg_one_mul, neg_neg]
    · calc c * g * σ * (c * g)⁻¹ = c * (g * σ) * g⁻¹ * c⁻¹ := by group
        _ = c * σ * c⁻¹ := by rw [hc.eq]; group

/-- If the centralizer of `σ` lies in `A_n`, then the centralizer of `σ` in `A_n` and the
centralizer of `σ` in `S_n` have the same elements. -/
def centralizerEquivOfLe {σ : Perm α} (hσ : σ ∈ altGroup α)
    (h : Subgroup.centralizer {σ} ≤ altGroup α) :
    Subgroup.centralizer {(⟨σ, hσ⟩ : altGroup α)} ≃ Subgroup.centralizer {σ} where
  toFun x := ⟨x.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp x.2))⟩
  invFun y := ⟨⟨y.1, h y.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
    (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Proposition (Classes that split), part 2.** Let `σ ∈ A_n`. If the centralizer of `σ` in
`S_n` lies in `A_n`, then the class of `σ` in `A_n` has half as many elements as the class of
`σ` in `S_n`. -/
@[book "prop:alt-class-split"]
theorem class_split_of_le [Nontrivial α] {σ : Perm α} (hσ : σ ∈ altGroup α)
    (h : Subgroup.centralizer {σ} ≤ altGroup α) :
    2 * (conjugatesOf (⟨σ, hσ⟩ : altGroup α)).ncard = (conjugatesOf σ).ncard := by
  have e1 := Subgroup.card_mul_index (Subgroup.centralizer {σ})
  have e2 := Subgroup.card_mul_index (Subgroup.centralizer {(⟨σ, hσ⟩ : altGroup α)})
  have e3 := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_congr (centralizerEquivOfLe hσ h)] at e2
  rw [← Subgroup.index_centralizer_eq_ncard, ← Subgroup.index_centralizer_eq_ncard]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos : 0 < Nat.card (Subgroup.centralizer {σ}))
  rw [e1, ← e3, ← e2]
  ring

end Sign

section Simple

/-- **Definition (Simple group).** A group `G ≠ {e}` is simple if its only normal subgroups are
`{e}` and `G`. In Mathlib it is `IsSimpleGroup`. -/
@[book "def:alt-simple-group"]
abbrev IsSimple (G : Type*) [Group G] : Prop :=
  IsSimpleGroup G

/-- **Theorem (`A_5` is simple).** The alternating group `A_5` of order 60 is simple. -/
@[book "thm:alt-a5-simple"]
theorem a5_simple : IsSimple (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Lemma (Three-cycles are conjugate).** For `n ≥ 5`, any two 3-cycles are conjugate in
`A_n`. -/
@[book "lem:alt-three-cycles-conjugate"]
theorem three_cycles_conjugate (h5 : 5 ≤ Nat.card α) {σ τ : alternatingGroup α}
    (hσ : (σ : Perm α).IsThreeCycle) (hτ : (τ : Perm α).IsThreeCycle) : IsConj σ τ :=
  alternatingGroup.isThreeCycle_isConj h5 hσ hτ

/-- **Theorem (`A_n` is simple).** For `n ≥ 5`, the alternating group `A_n` is simple. -/
@[book "thm:alt-an-simple"]
theorem an_simple (h5 : 5 ≤ Nat.card α) : IsSimple (alternatingGroup α) :=
  alternatingGroup.isSimpleGroup h5

/-- **Corollary (Normal subgroups of `S_n`).** For `n ≥ 5`, the only normal subgroups of `S_n`
are `{e}`, `A_n` and `S_n`. -/
@[book "cor:alt-normal-sn"]
theorem normal_subgroups_perm (h5 : 5 ≤ Nat.card α) (N : Subgroup (Perm α)) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  rcases N.bot_or_nontrivial with hN | hN
  · exact Or.inl hN
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hdvd : N.index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := α)]
    exact Subgroup.index_dvd_of_le (alternatingGroup_le_of_normal h5 hN)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inr (Or.inr (Subgroup.index_eq_one.mp h1))
  · exact Or.inr (Or.inl (eq_alternatingGroup_of_index_eq_two h2))

end Simple

section SchreierSims

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Definition (Stabilizer chain).** For a group `H` of permutations of `X` and a list
`b_1, ..., b_i` of points, `stabilizerChain H [b_1, ..., b_i]` is the group `H_i` of the
elements of `H` that fix `b_1, ..., b_i`. So `H_i` is the stabilizer of `b_i` in `H_{i-1}`. The
list is a base when `H_k = {e}`. -/
@[book "def:alt-stabilizer-chain"]
def stabilizerChain : Subgroup G → List X → Subgroup G
  | H, [] => H
  | H, b :: bs => stabilizerChain (H ⊓ MulAction.stabilizer G b) bs

/-- **Definition (Stabilizer chain), basic orbits.** The list of the sizes of the basic orbits:
the `i`-th entry is the size of the orbit of `b_i` under `H_{i-1}`. -/
@[book "def:alt-stabilizer-chain"]
noncomputable def basicOrbitSizes : Subgroup G → List X → List ℕ
  | _, [] => []
  | H, b :: bs =>
    (MulAction.orbit H b).ncard :: basicOrbitSizes (H ⊓ MulAction.stabilizer G b) bs

/-- The stabilizer of a point in a subgroup `H` has the elements of `H ⊓ G_b`. -/
def subgroupOfEquivInf (H K : Subgroup G) : K.subgroupOf H ≃ (H ⊓ K : Subgroup G) where
  toFun x := ⟨x.1.1, Subgroup.mem_inf.mpr ⟨x.1.2, Subgroup.mem_subgroupOf.mp x.2⟩⟩
  invFun y := ⟨⟨y.1, (Subgroup.mem_inf.mp y.2).1⟩,
    Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The order of `H` is the product of the sizes of the basic orbits times the order of the
last group of the chain. -/
theorem card_eq_prod_basicOrbitSizes (H : Subgroup G) (bs : List X) :
    Nat.card H = (basicOrbitSizes H bs).prod * Nat.card (stabilizerChain H bs) := by
  induction bs generalizing H with
  | nil => simp [basicOrbitSizes, stabilizerChain]
  | cons b bs ih =>
    rw [basicOrbitSizes, stabilizerChain, List.prod_cons, mul_assoc, ← ih,
      ← Subgroup.card_mul_index (MulAction.stabilizer H b), MulAction.index_stabilizer,
      ← MulAction.stabilizer_subgroupOf, Nat.card_congr (subgroupOfEquivInf H _), mul_comm]

/-- **Proposition (Order from a chain).** If `b_1, ..., b_k` is a base of `H`, then
`|H| = |O_1| |O_2| ... |O_k|`. -/
@[book "prop:alt-chain-order"]
theorem card_eq_prod_of_base (H : Subgroup G) (bs : List X) (hbase : stabilizerChain H bs = ⊥) :
    Nat.card H = (basicOrbitSizes H bs).prod := by
  rw [card_eq_prod_basicOrbitSizes H bs, hbase, Subgroup.card_bot, mul_one]

/-- **Lemma (Schreier's lemma).** Let `H` be a subgroup of `G = ⟨S⟩` and `R` a right transversal
of `H` with `1 ∈ R`, and write `ū(g)` for the element of `R` in the coset `H g`. Then `H` is
generated by the Schreier generators `r s ū(r s)⁻¹` for `r ∈ R` and `s ∈ S`. For a stabilizer
`H = G_b`, the elements `u_y` of the book form such a transversal. -/
@[book "lem:alt-schreier"]
theorem schreier_lemma {H : Subgroup G} {R S : Set G} (hR : Subgroup.IsComplement H R)
    (hR1 : (1 : G) ∈ R) (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure ((R * S).image fun g => g * (hR.toRightFun g : G)⁻¹) = H :=
  Subgroup.closure_mul_image_eq hR hR1 hS

end SchreierSims

end Math3.A3
