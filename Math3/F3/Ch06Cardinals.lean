/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Math3.F3.Ch05OrdinalArithmetic

/-!
# F3 Chapter 6: cardinals

This module states and proves the results of Chapter 6 of the volume F3.

* Initial ordinals, and the cardinal of a set as the least ordinal equinumerous to it.
* The Hartogs number, and the alephs `ω_α`.
* Sums and products of two cardinals, and their laws.
* The canonical order on pairs of ordinals, and Hessenberg's theorem `κ · κ = κ`.
* Powers of cardinals, the continuum, sums and products of families, and the union bound.
* The beth numbers, and the size of the set of continuous functions on `ℝ`.

The ordinals are the type `Ordinal` of Mathlib, and an ordinal `α` is the set of its elements as the
type `α.ToType`. Two ordinals are equinumerous when there is a bijection between these types. A
cardinal of the book is an initial ordinal; Mathlib keeps the cardinals as a separate type
`Cardinal`, and `κ.ord` is the initial ordinal of a cardinal `κ`. The sums, products and powers are
defined here by the sets of the book, and each is proved to be the operation of Mathlib. In Lean
each type has a well-order, by the axiom of choice of Mathlib, so the hypothesis that a set has a
well-order is not needed. Each declaration that carries a statement of the book quotes it in its
docstring and has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

open Cardinal Ordinal

/-! ### Initial ordinals and cardinals -/

/-- **Definition (Initial ordinal).** An ordinal `κ` is an initial ordinal when no ordinal `α < κ`
is equinumerous to `κ`. -/
@[book "def:crd-initial-ordinal"]
def IsInitialOrdinal (κ : Ordinal.{u}) : Prop :=
  ∀ α < κ, IsEmpty (α.ToType ≃ κ.ToType)

/-- An ordinal `α` is equinumerous to a type `A` when its cardinal is the cardinal of `A`. -/
theorem nonempty_equiv_iff (α : Ordinal.{u}) (A : Type u) :
    Nonempty (α.ToType ≃ A) ↔ α.card = #A := by
  rw [← Cardinal.mk_toType, Cardinal.eq]

/-- An initial ordinal of the book is an initial ordinal `Ordinal.IsInitial` of Mathlib. -/
theorem isInitialOrdinal_iff (κ : Ordinal.{u}) : IsInitialOrdinal κ ↔ κ.IsInitial := by
  have key : ∀ α : Ordinal.{u}, IsEmpty (α.ToType ≃ κ.ToType) ↔ α.card ≠ κ.card := by
    intro α
    rw [← not_nonempty_iff, nonempty_equiv_iff, Cardinal.mk_toType]
  simp only [IsInitialOrdinal, key]
  constructor
  · intro h
    change κ.card.ord = κ
    exact le_antisymm (ord_card_le κ) (not_lt.1 fun hlt => h _ hlt (card_ord _))
  · intro h α hα
    exact (h.card_lt_card.2 hα).ne

/-- **Proposition (Infinite initial ordinals are limits).** Each infinite initial ordinal is a
limit ordinal. -/
@[book "prop:crd-initial-limit"]
theorem isSuccLimit_of_isInitialOrdinal {κ : Ordinal.{u}} (h : IsInitialOrdinal κ) (hω : ω ≤ κ) :
    Order.IsSuccLimit κ := by
  obtain ⟨o, rfl⟩ := mem_range_omega_iff.2 ⟨hω, (isInitialOrdinal_iff κ).1 h⟩
  exact isSuccLimit_omega o

/-- **Proposition (One initial ordinal for each size).** Let `A` be a set that has a well-order.
Then exactly one initial ordinal is equinumerous to `A`. It is the least ordinal equinumerous to
`A`. -/
@[book "prop:crd-unique-initial"]
theorem unique_initial (A : Type u) :
    (∃! κ : Ordinal.{u}, IsInitialOrdinal κ ∧ Nonempty (κ.ToType ≃ A)) ∧
      ∀ κ : Ordinal.{u}, IsInitialOrdinal κ → Nonempty (κ.ToType ≃ A) →
        ∀ α : Ordinal.{u}, Nonempty (α.ToType ≃ A) → κ ≤ α := by
  have hκ : IsInitialOrdinal (#A).ord := (isInitialOrdinal_iff _).2 (isInitial_ord _)
  refine ⟨⟨(#A).ord, ⟨hκ, (nonempty_equiv_iff _ _).2 (card_ord _)⟩, fun κ ⟨h1, h2⟩ => ?_⟩,
    fun κ h1 h2 α h3 => ?_⟩
  · rw [← ((isInitialOrdinal_iff κ).1 h1).ord_card, (nonempty_equiv_iff _ _).1 h2]
  · rw [← ((isInitialOrdinal_iff κ).1 h1).ord_card, (nonempty_equiv_iff _ _).1 h2,
      ← (nonempty_equiv_iff _ _).1 h3]
    exact ord_card_le α

/-- **Definition (Cardinal).** A cardinal number, or cardinal, is an initial ordinal. -/
@[book "def:crd-cardinal"]
abbrev IsCardinalNumber (κ : Ordinal.{u}) : Prop :=
  IsInitialOrdinal κ

/-- **Definition (Cardinal).** For a set `A` with a well-order, the cardinal of `A`, written `|A|`,
is the least ordinal equinumerous to `A`. -/
@[book "def:crd-cardinal"]
noncomputable def cardOf (A : Type u) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | Nonempty (α.ToType ≃ A)}

/-- The cardinal `|A|` is the initial ordinal `(#A).ord` of the cardinal `#A` of Mathlib. -/
theorem cardOf_eq (A : Type u) : cardOf A = (#A).ord := by
  have hA : (#A).ord ∈ {α : Ordinal.{u} | Nonempty (α.ToType ≃ A)} :=
    (nonempty_equiv_iff _ _).2 (card_ord _)
  refine le_antisymm (csInf_le' hA) (le_csInf ⟨_, hA⟩ fun α h => ?_)
  rw [← (nonempty_equiv_iff _ _).1 h]
  exact ord_card_le α

/-- **Proposition (Cardinals compare sizes).** Let `A` and `B` be sets with well-orders.

1. `|A| = |B|` if and only if `A` and `B` are equinumerous.
2. `|A| ≤ |B|` if and only if `A ≼ B`.
3. For any two such sets, `A ≼ B` or `B ≼ A`. -/
@[book "prop:crd-compare"]
theorem cardOf_compare (A B : Type u) :
    (cardOf A = cardOf B ↔ Nonempty (A ≃ B)) ∧ (cardOf A ≤ cardOf B ↔ Nonempty (A ↪ B)) ∧
      (Nonempty (A ↪ B) ∨ Nonempty (B ↪ A)) := by
  refine ⟨?_, ?_, Function.Embedding.total A B⟩
  · rw [cardOf_eq, cardOf_eq, ord_injective.eq_iff, Cardinal.eq]
  · rw [cardOf_eq, cardOf_eq, ord_le_ord, Cardinal.le_def]

/-! ### The Hartogs number and the alephs -/

/-- **Definition (Hartogs number).** The Hartogs number `h(A)` of a set `A` is the least ordinal
that does not inject into `A`. -/
@[book "def:crd-hartogs"]
noncomputable def hartogs (A : Type u) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | IsEmpty (α.ToType ↪ A)}

/-- An ordinal injects into `A` exactly when it is below the initial ordinal of `succ #A`. -/
theorem nonempty_embedding_iff (α : Ordinal.{u}) (A : Type u) :
    Nonempty (α.ToType ↪ A) ↔ α < (Order.succ #A).ord := by
  rw [lt_ord, Order.lt_succ_iff, ← Cardinal.mk_toType, Cardinal.le_def]

/-- The Hartogs number of `A` is the initial ordinal of the successor cardinal of `#A`. -/
theorem hartogs_eq (A : Type u) : hartogs A = (Order.succ #A).ord := by
  have key : ∀ α : Ordinal.{u}, IsEmpty (α.ToType ↪ A) ↔ (Order.succ #A).ord ≤ α := by
    intro α
    rw [← not_nonempty_iff, nonempty_embedding_iff, not_lt]
  refine le_antisymm (csInf_le' ((key _).2 le_rfl)) (le_csInf ⟨_, (key _).2 le_rfl⟩ fun α h => ?_)
  exact (key α).1 h

/-- **Theorem (Hartogs' theorem).** For each set `A` there is an ordinal that does not inject into
`A`. The Hartogs number `h(A)` is the set of the ordinals that inject into `A`, and it is a
cardinal. The proof does not use the axiom of choice.

In Lean: the ordinals of `h(A)` are the ordinals `α < h(A)`.

Partial: The last remark, that the proof does not use the axiom of choice, is left out: Mathlib
assumes the axiom of choice throughout. -/
@[book "thm:crd-hartogs"]
theorem hartogs_spec (A : Type u) :
    (∃ α : Ordinal.{u}, IsEmpty (α.ToType ↪ A)) ∧
      (∀ α : Ordinal.{u}, α < hartogs A ↔ Nonempty (α.ToType ↪ A)) ∧
        IsCardinalNumber (hartogs A) := by
  refine ⟨⟨hartogs A, ?_⟩, fun α => ?_, ?_⟩
  · rw [← not_nonempty_iff, nonempty_embedding_iff, hartogs_eq]
    exact lt_irrefl _
  · rw [nonempty_embedding_iff, hartogs_eq]
  · rw [IsCardinalNumber, isInitialOrdinal_iff, hartogs_eq]
    exact isInitial_ord _

/-- **Definition (Aleph).** By recursion on the ordinal `α`, let

1. `ω_0 = ω`;
2. `ω_{α + 1} = ω_α⁺ = h(ω_α)`;
3. `ω_λ = sup {ω_α : α < λ}` for a limit ordinal `λ`.

The cardinal `ω_α` is also written `ℵ_α`, and it is the aleph with index `α`. -/
@[book "def:crd-aleph"]
noncomputable def omegaRec (α : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn (motive := fun _ => Ordinal.{u}) α ω (fun _ x => hartogs x.ToType)
    fun l _ ih => ⨆ γ : Set.Iio l, ih γ.1 γ.2

theorem omegaRec_zero : omegaRec.{u} 0 = ω :=
  Ordinal.limitRecOn_zero _ _ _

theorem omegaRec_add_one (α : Ordinal.{u}) : omegaRec (α + 1) = hartogs (omegaRec α).ToType :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem omegaRec_limit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    omegaRec l = ⨆ γ : Set.Iio l, omegaRec γ :=
  Ordinal.limitRecOn_limit _ _ _ _ hl

/-- The recursion gives the function `Ordinal.omega` of Mathlib. -/
theorem omegaRec_eq (α : Ordinal.{u}) : omegaRec α = ω_ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [omegaRec_zero, omega_zero]
  | add_one β ih =>
    rw [omegaRec_add_one, ih, hartogs_eq, Cardinal.mk_toType, card_omega, succ_aleph, ord_aleph]
  | limit l hl ih =>
    rw [omegaRec_limit hl, isNormal_omega.apply_of_isSuccLimit hl]
    exact iSup_congr fun γ => ih γ.1 γ.2

/-- **Proposition (The alephs list the infinite cardinals).**

1. Each `ω_α` is an infinite cardinal, and `α < β` implies `ω_α < ω_β`.
2. The map `α ↦ ω_α` is a normal function.
3. Each infinite cardinal is `ω_α` for exactly one `α`. -/
@[book "prop:crd-alephs"]
theorem omegaRec_spec :
    (∀ α : Ordinal.{u}, IsCardinalNumber (omegaRec α) ∧ ω ≤ omegaRec α) ∧
      StrictMono omegaRec.{u} ∧ IsNormalFunction omegaRec.{u} ∧
      ∀ κ : Ordinal.{u}, IsCardinalNumber κ → ω ≤ κ → ∃! α, omegaRec α = κ := by
  have e : omegaRec.{u} = fun α => ω_ α := funext omegaRec_eq
  simp only [e]
  refine ⟨fun α => ⟨(isInitialOrdinal_iff _).2 (isInitial_omega α), omega0_le_omega α⟩,
    omega_strictMono, (isNormalFunction_iff _).2 isNormal_omega, fun κ hκ hω => ?_⟩
  obtain ⟨α, rfl⟩ := mem_range_omega_iff.2 ⟨hω, (isInitialOrdinal_iff κ).1 hκ⟩
  exact ⟨α, rfl, fun β hβ => omega_strictMono.injective hβ⟩

/-! ### Cardinal arithmetic -/

/-- **Definition (Sum of two cardinals).** For cardinals `κ` and `λ`, the sum is
`κ + λ = |(κ × {0}) ∪ (λ × {1})|`. This operation is cardinal addition.

In Lean: the set `(κ × {0}) ∪ (λ × {1})` is the disjoint union `κ ⊕ λ` of the initial ordinals. -/
@[book "def:crd-sum"]
noncomputable def cardAdd (κ μ : Cardinal.{u}) : Cardinal.{u} :=
  #(κ.ord.ToType ⊕ μ.ord.ToType)

/-- The sum of the book is the sum of Mathlib. -/
theorem cardAdd_eq (κ μ : Cardinal.{u}) : cardAdd κ μ = κ + μ := by
  simp only [cardAdd, mk_sum, Cardinal.lift_id, Cardinal.mk_toType, card_ord]

/-- **Definition (Product of two cardinals).** For cardinals `κ` and `λ`, the product is
`κ · λ = |κ × λ|`. This operation is cardinal multiplication. -/
@[book "def:crd-product"]
noncomputable def cardMul (κ μ : Cardinal.{u}) : Cardinal.{u} :=
  #(κ.ord.ToType × μ.ord.ToType)

/-- The product of the book is the product of Mathlib. -/
theorem cardMul_eq (κ μ : Cardinal.{u}) : cardMul κ μ = κ * μ := by
  simp only [cardMul, mk_prod, Cardinal.lift_id, Cardinal.mk_toType, card_ord]

/-- **Proposition (Laws of cardinal arithmetic).** For all cardinals `κ`, `λ` and `μ`:

1. `κ + λ = λ + κ` and `κ · λ = λ · κ`;
2. `(κ + λ) + μ = κ + (λ + μ)` and `(κ · λ) · μ = κ · (λ · μ)`;
3. `κ · (λ + μ) = κ · λ + κ · μ`;
4. `κ + 0 = κ`, `κ · 1 = κ` and `κ · 0 = 0`;
5. if `κ ≤ κ'` and `λ ≤ λ'`, then `κ + λ ≤ κ' + λ'` and `κ · λ ≤ κ' · λ'`.

In Lean: by `cardAdd_eq` and `cardMul_eq`, the operations are `+` and `*` of Mathlib. -/
@[book "prop:crd-laws"]
theorem cardinal_laws (κ μ ν : Cardinal.{u}) :
    (κ + μ = μ + κ ∧ κ * μ = μ * κ) ∧ (κ + μ + ν = κ + (μ + ν) ∧ κ * μ * ν = κ * (μ * ν)) ∧
      κ * (μ + ν) = κ * μ + κ * ν ∧ (κ + 0 = κ ∧ κ * 1 = κ ∧ κ * 0 = 0) ∧
      ∀ κ' μ' : Cardinal.{u}, κ ≤ κ' → μ ≤ μ' → κ + μ ≤ κ' + μ' ∧ κ * μ ≤ κ' * μ' :=
  ⟨⟨add_comm κ μ, mul_comm κ μ⟩, ⟨add_assoc κ μ ν, mul_assoc κ μ ν⟩, mul_add κ μ ν,
    ⟨add_zero κ, mul_one κ, mul_zero κ⟩, fun _ _ h1 h2 => ⟨add_le_add h1 h2, by gcongr⟩⟩

/-! ### The canonical order and Hessenberg's theorem -/

/-- **Definition (Canonical order).** For pairs of ordinals, `(α, β) ◁ (γ, δ)` when

1. `max(α, β) < max(γ, δ)`, or
2. `max(α, β) = max(γ, δ)` and `α < γ`, or
3. `max(α, β) = max(γ, δ)`, `α = γ` and `β < δ`.

This relation is the canonical order of the pairs of ordinals.

In Lean: the same relation is defined on the pairs of each linear order, such as `Ordinal` or the
type `α.ToType` of the elements of an ordinal `α`. -/
@[book "def:crd-canonical-order"]
def CanonLT {α : Type*} [LinearOrder α] (p q : α × α) : Prop :=
  max p.1 p.2 < max q.1 q.2 ∨ (max p.1 p.2 = max q.1 q.2 ∧ p.1 < q.1) ∨
    (max p.1 p.2 = max q.1 q.2 ∧ p.1 = q.1 ∧ p.2 < q.2)

/-- The canonical order is the lexicographic order on the triples `(max, first, second)`. -/
def canonEmbedding (α : Type*) [LinearOrder α] :
    @CanonLT α _ ↪r
      Prod.Lex (fun a b : α => a < b) (Prod.Lex (fun a b : α => a < b) (fun a b : α => a < b)) where
  toFun p := (max p.1 p.2, p.1, p.2)
  inj' p q h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  map_rel_iff' := by
    intro p q
    simp only [Prod.lex_def, CanonLT]
    tauto

instance canonLT_isWellOrder (α : Type*) [LinearOrder α] [WellFoundedLT α] :
    IsWellOrder (α × α) CanonLT :=
  (canonEmbedding α).isWellOrder

/-- A predecessor in the canonical order has a maximum at most the maximum of the pair. -/
theorem canonLT_max_le {α : Type*} [LinearOrder α] {p q : α × α} (h : CanonLT p q) :
    max p.1 p.2 ≤ max q.1 q.2 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.le
  · exact h.le
  · exact h.le

/-- **Proposition (The canonical order is a well-order).**

1. For each ordinal `θ`, the canonical order is a well-order on `θ × θ`.
2. If `δ = max(β, γ)`, then each predecessor of `(β, γ)` lies in `(δ + 1) × (δ + 1)`.
3. The set `θ × θ` is an initial segment of the canonical order on all pairs of ordinals. -/
@[book "prop:crd-canonical-order"]
theorem canon_order (θ : Ordinal.{u}) :
    IsWellOrder {p : Ordinal.{u} × Ordinal.{u} // p.1 < θ ∧ p.2 < θ}
        (Subrel CanonLT fun p => p.1 < θ ∧ p.2 < θ) ∧
      (∀ p q : Ordinal.{u} × Ordinal.{u}, CanonLT p q →
        p.1 < max q.1 q.2 + 1 ∧ p.2 < max q.1 q.2 + 1) ∧
      ∀ p q : Ordinal.{u} × Ordinal.{u}, CanonLT p q → q.1 < θ ∧ q.2 < θ → p.1 < θ ∧ p.2 < θ := by
  refine ⟨inferInstance, fun p q h => ?_, fun p q h hq => ?_⟩
  · have hm := canonLT_max_le h
    exact ⟨Order.lt_add_one_iff.2 ((le_max_left _ _).trans hm),
      Order.lt_add_one_iff.2 ((le_max_right _ _).trans hm)⟩
  · have hm := (canonLT_max_le h).trans_lt (max_lt hq.1 hq.2)
    exact ⟨(le_max_left _ _).trans_lt hm, (le_max_right _ _).trans_lt hm⟩

/-- **Theorem (Hessenberg's theorem).** For each ordinal `α`, the canonical order on
`ω_α × ω_α` has order type `ω_α`. Thus `ℵ_α · ℵ_α = ℵ_α`, and `κ · κ = κ` for each infinite
cardinal `κ`. -/
@[book "thm:crd-hessenberg"]
theorem hessenberg (o : Ordinal.{u}) :
    type (@CanonLT (ω_ o).ToType _) = ω_ o ∧ ℵ_ o * ℵ_ o = ℵ_ o ∧
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → κ * κ = κ := by
  refine ⟨?_, mul_eq_self (aleph0_le_aleph o), fun κ hκ => mul_eq_self hκ⟩
  have hT : #(ω_ o).ToType = ℵ_ o := by rw [Cardinal.mk_toType, card_omega]
  have hinf : ℵ₀ ≤ ℵ_ o := aleph0_le_aleph o
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx⟩ := typein_surj (@CanonLT (ω_ o).ToType _) hlt
    have h1 : #(Set.Iio (max x.1 x.2)) < ℵ_ o := by
      have h : typein (α := (ω_ o).ToType) (· < ·) (max x.1 x.2) < (ℵ_ o).ord :=
        ((typein_lt_type _ _).trans_eq (type_toType _)).trans_eq (ord_aleph o).symm
      have h' := lt_ord.1 h
      rw [card_typein] at h'
      exact h'
    have h2 : #(Set.Iic (max x.1 x.2)) < ℵ_ o := by
      rw [← Set.insert_Iio]
      exact Cardinal.mk_insert_le.trans_lt
        (add_lt_of_lt hinf h1 (one_lt_aleph0.trans_le hinf))
    have hy : ∀ y : {y // CanonLT y x}, y.1.1 ≤ max x.1 x.2 ∧ y.1.2 ≤ max x.1 x.2 := fun y =>
      ⟨(le_max_left _ _).trans (canonLT_max_le y.2), (le_max_right _ _).trans (canonLT_max_le y.2)⟩
    have h3 : #{y // CanonLT y x} ≤ #(Set.Iic (max x.1 x.2) × Set.Iic (max x.1 x.2)) := by
      refine Cardinal.mk_le_of_injective
        (f := fun y => ((⟨y.1.1, (hy y).1⟩ : Set.Iic (max x.1 x.2)), ⟨y.1.2, (hy y).2⟩)) ?_
      intro y z h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
    rw [mk_prod, Cardinal.lift_id] at h3
    have hseg := h3.trans_lt (mul_lt_of_lt hinf h2 h2)
    have hc := card_typein (r := @CanonLT (ω_ o).ToType _) x
    rw [hx, card_omega] at hc
    rw [← hc] at hseg
    exact lt_irrefl _ hseg
  · have hc : card (type (@CanonLT (ω_ o).ToType _)) = ℵ_ o := by
      rw [card_type, mk_prod, Cardinal.lift_id, hT, mul_eq_self hinf]
    calc ω_ o = (ℵ_ o).ord := (ord_aleph o).symm
      _ = (card (type (@CanonLT (ω_ o).ToType _))).ord := by rw [hc]
      _ ≤ type (@CanonLT (ω_ o).ToType _) := ord_card_le _

/-- **Proposition (Sums and products are maxima).** Let `κ` and `λ` be cardinals, with at least
one of them infinite. Then `κ + λ = max(κ, λ)`, and if both are nonzero, then
`κ · λ = max(κ, λ)`. -/
@[book "prop:crd-max"]
theorem add_mul_eq_max {κ μ : Cardinal.{u}} (h : ℵ₀ ≤ κ ∨ ℵ₀ ≤ μ) :
    κ + μ = max κ μ ∧ (κ ≠ 0 → μ ≠ 0 → κ * μ = max κ μ) := by
  rcases h with h | h
  · exact ⟨add_eq_max h, fun _ hμ => mul_eq_max_of_aleph0_le_left h hμ⟩
  · exact ⟨add_eq_max' h, fun hκ _ => mul_eq_max_of_aleph0_le_right hκ h⟩

/-! ### Powers -/

/-- **Definition (Power of cardinals).** For cardinals `κ` and `λ`, the power is `κ^λ = |^λκ|`,
the size of the set of the functions from `λ` to `κ`. This operation is cardinal
exponentiation. -/
@[book "def:crd-power"]
noncomputable def cardPow (κ μ : Cardinal.{u}) : Cardinal.{u} :=
  #(μ.ord.ToType → κ.ord.ToType)

/-- The power of the book is the power of Mathlib. -/
theorem cardPow_eq (κ μ : Cardinal.{u}) : cardPow κ μ = κ ^ μ := by
  rw [cardPow, ← power_def, Cardinal.mk_toType, Cardinal.mk_toType, card_ord, card_ord]

/-- **Proposition (Laws of powers).** For all cardinals `κ`, `λ` and `μ`:

1. `κ^(λ + μ) = κ^λ · κ^μ`;
2. `(κ^λ)^μ = κ^(λ · μ)`;
3. `(κ · λ)^μ = κ^μ · λ^μ`;
4. if `κ ≤ κ'` and `λ ≤ λ'`, and not `κ = λ = 0`, then `κ^λ ≤ κ'^λ'`. -/
@[book "prop:crd-power-laws"]
theorem power_laws (κ μ ν : Cardinal.{u}) :
    κ ^ (μ + ν) = κ ^ μ * κ ^ ν ∧ (κ ^ μ) ^ ν = κ ^ (μ * ν) ∧ (κ * μ) ^ ν = κ ^ ν * μ ^ ν ∧
      ∀ κ' μ' : Cardinal.{u}, κ ≤ κ' → μ ≤ μ' → ¬(κ = 0 ∧ μ = 0) → κ ^ μ ≤ κ' ^ μ' := by
  refine ⟨power_add κ μ ν, power_mul.symm, mul_power, fun κ' μ' hκ hμ h0 => ?_⟩
  rcases eq_or_ne κ 0 with rfl | hκ0
  · rw [zero_power fun e => h0 ⟨rfl, e⟩]
    exact zero_le
  · exact (power_le_power_left hκ0 hμ).trans (power_le_power_right hκ)

/-- **Proposition (The cardinal of the continuum).** `|ℝ| = 2^ℵ₀ = ℵ₀^ℵ₀`. This cardinal is
written `𝔠`, the cardinal of the continuum. -/
@[book "prop:crd-continuum"]
theorem continuum_eq : #ℝ = 2 ^ ℵ₀ ∧ (2 : Cardinal.{0}) ^ ℵ₀ = ℵ₀ ^ ℵ₀ :=
  ⟨by rw [mk_real, two_power_aleph0], (power_self_eq le_rfl).symm⟩

/-! ### Sums and products of families -/

/-- **Definition (Sum and product of a family).** The sum of a family `(κ_i)_{i ∈ I}` of cardinals
is `∑_{i ∈ I} κ_i = |⋃_{i ∈ I} κ_i × {i}|`.

In Lean: the set `⋃_{i ∈ I} κ_i × {i}` is the dependent sum of the initial ordinals. -/
@[book "def:crd-family-sum"]
noncomputable def familySum {I : Type u} (κ : I → Cardinal.{u}) : Cardinal.{u} :=
  #(Σ i, (κ i).ord.ToType)

/-- **Definition (Sum and product of a family).** The product of a family `(κ_i)_{i ∈ I}` of
cardinals is `∏_{i ∈ I} κ_i = |∏_{i ∈ I} κ_i|`. In the product on the right, `∏_{i ∈ I} κ_i` is the
set of the functions `f` on `I` with `f(i) ∈ κ_i` for each `i`. -/
@[book "def:crd-family-sum"]
noncomputable def familyProd {I : Type u} (κ : I → Cardinal.{u}) : Cardinal.{u} :=
  #(∀ i, (κ i).ord.ToType)

/-- The sum of a family is `Cardinal.sum` of Mathlib. -/
theorem familySum_eq {I : Type u} (κ : I → Cardinal.{u}) : familySum κ = Cardinal.sum κ := by
  simp only [familySum, mk_sigma, Cardinal.mk_toType, card_ord]

/-- The product of a family is `Cardinal.prod` of Mathlib. -/
theorem familyProd_eq {I : Type u} (κ : I → Cardinal.{u}) : familyProd κ = Cardinal.prod κ := by
  simp only [familyProd, mk_pi, Cardinal.mk_toType, card_ord]

/-- **Proposition (The size of a sum).** Let `(κ_i)_{i ∈ I}` be a family of nonzero cardinals, with
`I` or some `κ_i` infinite. Let `κ = sup_{i ∈ I} κ_i`. Then
`∑_{i ∈ I} κ_i = |I| · κ = max(|I|, κ)`. -/
@[book "prop:crd-sum-sup"]
theorem sum_eq_mul_iSup {I : Type u} (κ : I → Cardinal.{u}) (h0 : ∀ i, κ i ≠ 0)
    (hinf : ℵ₀ ≤ #I ∨ ∃ i, ℵ₀ ≤ κ i) :
    Cardinal.sum κ = #I * ⨆ i, κ i ∧ #I * ⨆ i, κ i = max #I (⨆ i, κ i) := by
  have hbdd : BddAbove (Set.range κ) := bddAbove_of_small
  have hI : #I ≤ Cardinal.sum κ :=
    calc #I = Cardinal.sum fun _ : I => (1 : Cardinal.{u}) := by rw [sum_const', mul_one]
      _ ≤ Cardinal.sum κ := sum_le_sum _ _ fun i => Cardinal.one_le_iff_ne_zero.2 (h0 i)
  have hmax : #I * ⨆ i, κ i = max #I (⨆ i, κ i) := by
    rcases hinf with hI' | ⟨i, hi⟩
    · obtain ⟨i⟩ := mk_ne_zero_iff.1 (aleph0_pos.trans_le hI').ne'
      exact mul_eq_max_of_aleph0_le_left hI'
        ((pos_iff_ne_zero.2 (h0 i)).trans_le (le_ciSup hbdd i)).ne'
    · exact mul_eq_max_of_aleph0_le_right (mk_ne_zero_iff.2 ⟨i⟩) (hi.trans (le_ciSup hbdd i))
  refine ⟨le_antisymm (sum_le_mk_mul_iSup κ) ?_, hmax⟩
  rw [hmax]
  exact max_le hI (iSup_le_sum κ)

/-- **Theorem (The union bound).** Let `(A_i)_{i ∈ I}` be a family of sets, with `|A_i| ≤ κ` for
each `i ∈ I`. Then `|⋃_{i ∈ I} A_i| ≤ |I| · κ`.

In Lean: the sets `A_i` are subsets of one type `X`. -/
@[book "thm:crd-union-bound"]
theorem mk_iUnion_le_mul {X I : Type u} (A : I → Set X) (κ : Cardinal.{u})
    (h : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ #I * κ :=
  mk_iUnion_le_sum_mk.trans ((sum_le_sum _ _ h).trans_eq (sum_const' I κ))

/-! ### The beth numbers -/

/-- **Definition (Beth number).** By recursion on the ordinal `α`, let

1. `ℶ_0 = ℵ_0`;
2. `ℶ_{α + 1} = 2^{ℶ_α}`;
3. `ℶ_λ = sup {ℶ_α : α < λ}` for a limit ordinal `λ`.

The cardinal `ℶ_α` is the beth number with index `α`. -/
@[book "def:crd-beth"]
noncomputable def bethRec (α : Ordinal.{u}) : Cardinal.{u} :=
  Ordinal.limitRecOn (motive := fun _ => Cardinal.{u}) α ℵ₀ (fun _ x => 2 ^ x)
    fun l _ ih => ⨆ γ : Set.Iio l, ih γ.1 γ.2

/-- The recursion gives the function `Cardinal.beth` of Mathlib. -/
theorem bethRec_eq (α : Ordinal.{u}) : bethRec α = ℶ_ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [bethRec, Ordinal.limitRecOn_zero, beth_zero]
  | add_one β ih => rw [bethRec, Ordinal.limitRecOn_add_one, ← bethRec, ih, beth_add_one]
  | limit l hl ih =>
    rw [bethRec, Ordinal.limitRecOn_limit _ _ _ _ hl, beth_limit hl]
    exact iSup_congr fun γ => ih γ.1 γ.2

/-- **Proposition (The continuous functions).** The set `C(ℝ)` of the continuous functions from
`ℝ` to `ℝ` has size `𝔠`. The set `ℝ^ℝ` of all functions from `ℝ` to `ℝ` has size `2^𝔠`. -/
@[book "prop:crd-continuous-functions"]
theorem mk_continuous_functions : #C(ℝ, ℝ) = 𝔠 ∧ #(ℝ → ℝ) = 2 ^ 𝔠 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have hinj : Function.Injective fun (f : C(ℝ, ℝ)) (q : ℚ) => f q := by
      intro f g h
      exact ContinuousMap.ext
        (congrFun ((Rat.denseRange_cast (𝕜 := ℝ)).equalizer f.continuous g.continuous h))
    calc #C(ℝ, ℝ) ≤ #(ℚ → ℝ) := mk_le_of_injective hinj
      _ = 𝔠 := by rw [← power_def, mk_real, Cardinal.mkRat, continuum_power_aleph0]
  · calc 𝔠 = #ℝ := mk_real.symm
      _ ≤ #C(ℝ, ℝ) := mk_le_of_injective (f := fun r : ℝ => ContinuousMap.const ℝ r)
          fun a b h => by simpa using congrArg (fun f : C(ℝ, ℝ) => f 0) h
  · rw [← power_def, mk_real, power_self_eq aleph0_le_continuum]

end Math3.F3
