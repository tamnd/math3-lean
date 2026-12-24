/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.GroupTheory.Perm.Centralizer
import Math3.A8.Ch01RepresentationsModules
import Math3.A8.Ch05InductionReciprocity
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 8: the symmetric group

This file states the chapter on the characters of the symmetric group. It covers:

* the order of a centralizer in `S_n`;
* Young diagrams, Young subgroups, tabloids and the Young permutation modules;
* the dominance order.

Not stated here: the number of the irreducible characters of `S_n`, dominance and conjugation, the
lemma on rows and columns, the double cosets of Young subgroups, the common constituent of
`ξ^λ` and `εξ^{λ'}`, the list of the irreducible characters, the trivial, sign and standard
characters, the triangular form of the permutation characters, their inner products, the
integrality of the characters and the characters of `A_n`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Nat

namespace Math3.A8

/-- The number $z_\lambda = \prod_i i^{m_i} m_i!$ for a partition $\lambda$, where $m_i$ is the
number of the parts of $\lambda$ equal to $i$. -/
def zBook {m : ℕ} (lam : m.Partition) : ℕ :=
  ∏ i ∈ lam.parts.toFinset, i ^ lam.parts.count i * (lam.parts.count i)!

/-- The number $z_\lambda$ for the cycle type of `σ` is the formula of Mathlib for the order of
the centralizer of `σ`. -/
theorem zBook_partition {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    zBook σ.partition = (Fintype.card α - σ.cycleType.sum)! * σ.cycleType.prod *
      ∏ i ∈ σ.cycleType.toFinset, (σ.cycleType.count i)! := by
  unfold zBook
  rw [Finset.prod_mul_distrib, ← Finset.prod_multiset_count, Equiv.Perm.parts_partition,
    Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one, Equiv.Perm.sum_cycleType]
  have h1 : (1 : ℕ) ∉ σ.cycleType.toFinset := fun h => by
    have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp h)
    omega
  have hsub : (σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).toFinset ⊆
      insert 1 σ.cycleType.toFinset := by
    intro i hi
    rw [Multiset.mem_toFinset, Multiset.mem_add] at hi
    rw [Finset.mem_insert, Multiset.mem_toFinset]
    rcases hi with hi | hi
    · exact Or.inr hi
    · exact Or.inl (Multiset.eq_of_mem_replicate hi)
  rw [Finset.prod_subset hsub (fun i _ hi => by
      rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h)),
        Nat.factorial_zero]),
    Finset.prod_insert h1]
  have hc1 : (σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).count 1 =
      Fintype.card α - σ.support.card := by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h => h1 (Multiset.mem_toFinset.mpr h)),
      Multiset.count_replicate_self, zero_add]
  have hci : ∀ i ∈ σ.cycleType.toFinset,
      ((σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).count i)! =
        (σ.cycleType.count i)! := by
    intro i hi
    have hn : i ∉ Multiset.replicate (Fintype.card α - σ.support.card) 1 := by
      intro h
      rw [Multiset.eq_of_mem_replicate h] at hi
      exact h1 hi
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hn, add_zero]
  rw [hc1, Finset.prod_congr rfl hci]
  ring

/-- **The order of a centralizer.** Let $\sigma \in S_n$ have the cycle type $\lambda$. Then
$|C_{S_n}(\sigma)| = z_\lambda$, and the class of $\sigma$ has $n!/z_\lambda$ elements.

In Lean: the cycle type with its parts `1` is Mathlib's `σ.partition`, and $z_\lambda$ is
`zBook`. The proof uses Mathlib's `Equiv.Perm.nat_card_centralizer` and
`Equiv.Perm.card_isConj_eq`. -/
@[book "prop:symr-centralizer-order"]
theorem symr_centralizer_order {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {σ}) = zBook σ.partition ∧
      Nat.card {τ : Equiv.Perm (Fin n) | IsConj σ τ} = n ! / zBook σ.partition := by
  rw [zBook_partition σ]
  refine ⟨Equiv.Perm.nat_card_centralizer (g := σ), ?_⟩
  rw [Equiv.Perm.card_isConj_eq (g := σ), Fintype.card_fin]

/-- The part $\lambda_i$ of a partition, for $i \ge 1$, with the parts in decreasing order. It is
`0` for $i$ larger than the number of the parts. -/
def partBook {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  (lam.parts.sort).reverse.getD (i - 1) 0

/-- **Young diagram.** Let $\lambda$ be a partition of $n$ with $k$ parts. The Young diagram of
$\lambda$ is the set of the boxes $(i, j)$ with $1 \le i \le k$ and $1 \le j \le \lambda_i$. We
draw it with $\lambda_i$ boxes in row $i$, the rows from top to bottom, and all rows starting in
the same column.

In Lean: the set of the pairs `(i, j)` with `1 ≤ i ≤ k` and `1 ≤ j ≤ partBook lam i`. -/
@[book "def:symr-young-diagram"]
def youngDiagramBook {n : ℕ} (lam : n.Partition) : Set (ℕ × ℕ) :=
  {b | 1 ≤ b.1 ∧ b.1 ≤ Multiset.card lam.parts ∧ 1 ≤ b.2 ∧ b.2 ≤ partBook lam b.1}

/-- The sum $\lambda_1 + \dots + \lambda_i$ of the first `i` parts. -/
def partialSumBook {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, partBook lam j

/-- The row of a number. The rows of $\{1, \dots, n\}$ for $\lambda$ are
$R_i = \{\lambda_1 + \dots + \lambda_{i-1} + 1, \dots, \lambda_1 + \dots + \lambda_i\}$. The
number `x + 1` lies in row `i` exactly when `i - 1` of the sums $\lambda_1 + \dots + \lambda_j$,
$1 \le j \le k$, are at most `x`. -/
def rowOfBook {n : ℕ} (lam : n.Partition) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 (Multiset.card lam.parts)).filter fun j => partialSumBook lam j ≤ x).card + 1

/-- **Young subgroup.** The Young subgroup $S_\lambda$ is the subgroup of the permutations
$\sigma \in S_n$ with $\sigma(R_i) = R_i$ for $i = 1, \dots, k$.

In Lean: the numbers $1, \dots, n$ are `Fin n`, with `x` for the number `x + 1`, and
`rowOfBook lam` gives the row of a number. A permutation keeps each row exactly when it keeps
the row of each number. -/
@[book "def:symr-young-subgroup"]
def youngSubgroupBook {n : ℕ} (lam : n.Partition) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, rowOfBook lam (σ x) = rowOfBook lam x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm

/-- A filling of $\lambda$: the numbers $1, \dots, n$, here `Fin n`, written in the boxes of the
Young diagram, each number once. -/
abbrev fillingBook {n : ℕ} (lam : n.Partition) : Type :=
  youngDiagramBook lam ≃ Fin n

/-- Row equivalence of fillings: each number lies in the same row of both fillings. -/
def rowEquivBook {n : ℕ} (lam : n.Partition) : Setoid (fillingBook lam) where
  r t s := ∀ x : Fin n, (t.symm x).1.1 = (s.symm x).1.1
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩

/-- **Tabloid.** Two fillings of $\lambda$ are row equivalent if each row of one holds the same set
of numbers as the same row of the other. A tabloid of shape $\lambda$ is a class of row
equivalent fillings. We write $\{t\}$ for the tabloid of a filling $t$.

In Lean: the quotient of the fillings by `rowEquivBook lam`. Two fillings have the same rows
exactly when each number lies in the same row of both. -/
@[book "def:symr-tabloid"]
def tabloidBook {n : ℕ} (lam : n.Partition) : Type :=
  Quotient (rowEquivBook lam)

/-- The action of `S_n` on tabloids: $\sigma\{t\} = \{\sigma t\}$. -/
instance tabloidMulAction {n : ℕ} (lam : n.Partition) :
    MulAction (Equiv.Perm (Fin n)) (tabloidBook lam) where
  smul σ := Quotient.map' (fun t => t.trans σ) fun _ _ h x => h (σ.symm x)
  one_smul q := Quotient.inductionOn' q fun t => congrArg Quotient.mk'' (Equiv.trans_refl t)
  mul_smul σ τ q := Quotient.inductionOn' q fun t =>
    congrArg Quotient.mk'' (Equiv.trans_assoc t τ σ).symm

/-- **Young permutation module.** The Young permutation module $M^\lambda$ is the permutation
representation of $S_n$ on the tabloids of shape $\lambda$, over $\mathbb{C}$. Its character is
written $\xi^\lambda$.

In Lean: `permutationRepBook` for the action of `S_n` on `tabloidBook lam`. The character
$\xi^\lambda$ is `youngCharacterBook lam`, the number of fixed tabloids. -/
@[book "def:symr-permutation-module"]
noncomputable abbrev youngModuleBook {n : ℕ} (lam : n.Partition) :
    Representation ℂ (Equiv.Perm (Fin n)) (MonoidAlgebra ℂ (tabloidBook lam)) :=
  permutationRepBook ℂ (Equiv.Perm (Fin n)) (tabloidBook lam)

/-- The character $\xi^\lambda$ of the Young permutation module. -/
noncomputable def youngCharacterBook {n : ℕ} (lam : n.Partition) :
    Equiv.Perm (Fin n) → ℂ :=
  permCharacterBook (Equiv.Perm (Fin n)) (tabloidBook lam)

/-- **Dominance order.** Let $\lambda$ and $\mu$ be partitions of $n$. Then $\mu$ dominates
$\lambda$, written $\mu \trianglerighteq \lambda$, if
$\mu_1 + \dots + \mu_i \ge \lambda_1 + \dots + \lambda_i$ for all $i \ge 1$. This relation is the
dominance order. We write $\mu \triangleright \lambda$ when $\mu \trianglerighteq \lambda$ and
$\mu \ne \lambda$.

In Lean: `DominatesBook mu lam` is $\mu \trianglerighteq \lambda$, and
`StrictlyDominatesBook mu lam` is $\mu \triangleright \lambda$. -/
@[book "def:symr-dominance"]
def DominatesBook {n : ℕ} (mu lam : n.Partition) : Prop :=
  ∀ i, 1 ≤ i → partialSumBook lam i ≤ partialSumBook mu i

/-- Strict dominance: $\mu \trianglerighteq \lambda$ and $\mu \ne \lambda$. -/
def StrictlyDominatesBook {n : ℕ} (mu lam : n.Partition) : Prop :=
  DominatesBook mu lam ∧ mu ≠ lam

end Math3.A8
