/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Math3.F3.Ch08CofinalityKonig

/-!
# F3 Chapter 10: the cumulative hierarchy

This module states and proves the results of Chapter 10 of the volume F3.

* The stages `V_α`: they are transitive and grow, and their sizes.
* The transitive closure of a set.
* Foundation puts each set in a stage, the rank of a set, and `∈`-induction.
* Inaccessible cardinals.

The sets are the elements of the type `ZFSet` of Mathlib, a model of ZFC. The stages are the stages
`ZFSet.vonNeumann` of Mathlib, and the rank is `ZFSet.rank`. Each declaration that carries a
statement of the book quotes it in its docstring and has the attribute `@[book "<label>"]` with the
label of the book.
-/

namespace Math3.F3

universe u

open Cardinal Ordinal ZFSet

/-! ### The stages -/

/-- **Definition (Stage of the cumulative hierarchy).** The stages `V_α`, one for each ordinal
`α`, are defined by transfinite recursion: `V_0 = ∅`, `V_{α + 1} = 𝒫(V_α)`, and
`V_λ = ⋃_{α < λ} V_α` for a limit ordinal `λ`.

In Lean: `cumStage o` is the stage `ZFSet.vonNeumann o` of Mathlib; `cumStage_zero`,
`cumStage_add_one` and `cumStage_limit` give the three equations of the recursion. -/
@[book "def:cum-stage"]
noncomputable def cumStage (o : Ordinal.{u}) : ZFSet.{u} :=
  vonNeumann o

/-- **Definition (Stage of the cumulative hierarchy).** The cumulative hierarchy is the class `V`
of the sets `x` with `x ∈ V_α` for some ordinal `α`. -/
@[book "def:cum-stage"]
def InCumulativeHierarchy (x : ZFSet.{u}) : Prop :=
  ∃ o : Ordinal.{u}, x ∈ cumStage o

theorem cumStage_zero : cumStage.{u} 0 = ∅ :=
  vonNeumann_zero

theorem cumStage_add_one (o : Ordinal.{u}) : cumStage (o + 1) = powerset (cumStage o) :=
  vonNeumann_add_one o

theorem cumStage_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    cumStage o = ZFSet.iUnion fun a : Set.Iio o => cumStage a :=
  vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit

/-- **Proposition (The stages are transitive and grow).** For all ordinals `α` and `β`:

1. `V_α` is transitive;
2. if `β ≤ α`, then `V_β ⊆ V_α`;
3. if `β < α`, then `V_β ∈ V_α`. -/
@[book "prop:cum-stage-transitive"]
theorem cumStage_transitive (α β : Ordinal.{u}) :
    (cumStage α).IsTransitive ∧ (β ≤ α → cumStage β ⊆ cumStage α) ∧
      (β < α → cumStage β ∈ cumStage α) :=
  ⟨isTransitive_vonNeumann α, vonNeumann_subset_vonNeumann_iff.2,
    vonNeumann_mem_vonNeumann_iff.2⟩

/-- The tower of twos: `t(0) = 0` and `t(n + 1) = 2 ^ t(n)`. -/
def tower : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ tower n

/-- **Proposition (The sizes of the stages).** Let `t(0) = 0` and `t(n + 1) = 2 ^ t(n)`. Then
`|V_n| = t(n)` for each `n ∈ ω`. The stage `V_ω` is countable, and `|V_{ω + α}| = ℶ_α` for each
ordinal `α`.

In Lean: the codes of the members of `V_n` are not formalised here. -/
@[book "prop:cum-stage-sizes"]
theorem cumStage_sizes :
    (∀ n : ℕ, (cumStage (n : Ordinal.{u})).card = tower n) ∧ (cumStage.{u} ω).card = ℵ₀ ∧
      ∀ α : Ordinal.{u}, (cumStage (ω + α)).card = ℶ_ α := by
  have ht : ∀ n, (fun m : ℕ => 2 ^ m)^[n] 0 = tower n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨fun n => ?_, ?_, fun α => ?_⟩
  · rw [cumStage, card_vonNeumann, preBeth_natCast, ht]
  · rw [cumStage, card_vonNeumann, preBeth_omega]
  · rw [cumStage, card_vonNeumann, ← beth_eq_preBeth]

/-! ### The transitive closure -/

/-- The sets `x_n` of the transitive closure: `x_0 = x` and `x_{n+1} = ⋃ x_n`. -/
noncomputable def tcSeq (x : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => x
  | n + 1 => ⋃₀ tcSeq x n

/-- **Definition (Transitive closure).** Let `x` be a set. Define `x_0 = x` and `x_{n+1} = ⋃ x_n`
by recursion on `n`. The transitive closure of `x` is the set `TC(x) = ⋃_{n ∈ ω} x_n`. -/
@[book "def:cum-transitive-closure"]
noncomputable def transClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (tcSeq x)

/-- The transitive closure of `x` is a transitive set that contains `x` as a subset. -/
theorem transClosure_spec (x : ZFSet.{u}) :
    x ⊆ transClosure x ∧ (transClosure x).IsTransitive := by
  refine ⟨fun y hy => mem_iUnion.2 ⟨0, hy⟩, fun y hy z hz => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨n + 1, mem_sUnion.2 ⟨y, hn, hz⟩⟩

/-! ### Foundation and rank -/

/-- **Theorem (Foundation puts each set in a stage).** Under the axioms of ZF, each set is a member
of some stage `V_α`. So `V` is the class of all sets. -/
@[book "thm:cum-foundation-hierarchy"]
theorem inCumulativeHierarchy (x : ZFSet.{u}) : InCumulativeHierarchy x :=
  exists_mem_vonNeumann x

/-- **Definition (Rank).** The rank of a set `x` is the least ordinal `α` with `x ⊆ V_α`. -/
@[book "def:cum-rank"]
noncomputable def rankOf (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {o | x ⊆ cumStage o}

/-- The rank of the book is the rank `ZFSet.rank` of Mathlib. -/
theorem rankOf_eq (x : ZFSet.{u}) : rankOf x = ZFSet.rank x := by
  have h : {o | x ⊆ cumStage o} = Set.Ici (ZFSet.rank x) := by
    ext o
    exact subset_vonNeumann
  rw [rankOf, h, csInf_Ici]

/-- **Proposition (Properties of the rank).** For all sets `x`, `y` and each ordinal `α`:

1. `x ∈ V_α` exactly when `rank(x) < α`; so `V_α = {x : rank(x) < α}`;
2. if `y ∈ x`, then `rank(y) < rank(x)`;
3. `rank(x) = sup {rank(y) + 1 : y ∈ x}`;
4. `rank(α) = α`. -/
@[book "prop:cum-rank-properties"]
theorem rank_properties (x y : ZFSet.{u}) (α : Ordinal.{u}) :
    (x ∈ cumStage α ↔ rankOf x < α) ∧ (y ∈ x → rankOf y < rankOf x) ∧
      IsLUB {o | ∃ z ∈ x, o = rankOf z + 1} (rankOf x) ∧ rankOf α.toZFSet = α := by
  refine ⟨?_, fun h => ?_, ⟨?_, fun b hb => ?_⟩, ?_⟩
  · rw [rankOf_eq, cumStage, mem_vonNeumann]
  · rw [rankOf_eq, rankOf_eq]
    exact rank_lt_of_mem h
  · rintro o ⟨z, hz, rfl⟩
    rw [rankOf_eq, rankOf_eq]
    exact Order.add_one_le_of_lt (rank_lt_of_mem hz)
  · rw [rankOf_eq, rank_le_iff]
    intro z hz
    have hzb := hb ⟨z, hz, rfl⟩
    rw [rankOf_eq] at hzb
    exact (Order.lt_add_one_iff.2 le_rfl).trans_le hzb
  · rw [rankOf_eq, Ordinal.rank_toZFSet]

/-- **Theorem (∈-induction).** Let `φ(x)` be a formula, possibly with parameters. Suppose that for
each set `x`, if `φ(y)` holds for each `y ∈ x`, then `φ(x)` holds. Then `φ(x)` holds for each set
`x`.

In Lean: the formula is a predicate `φ` on sets. -/
@[book "thm:cum-epsilon-induction"]
theorem epsilon_induction (φ : ZFSet.{u} → Prop) (h : ∀ x, (∀ y ∈ x, φ y) → φ x) (x : ZFSet.{u}) :
    φ x :=
  ZFSet.inductionOn x h

/-! ### Inaccessible cardinals -/

/-- **Definition (Inaccessible cardinal).** A cardinal `κ` is an inaccessible cardinal if it is
uncountable, regular and a strong limit: `2 ^ μ < κ` for each cardinal `μ < κ`. -/
@[book "def:cum-inaccessible"]
def IsInaccessibleCard (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ IsRegularCard κ ∧ ∀ μ < κ, 2 ^ μ < κ

end Math3.F3
