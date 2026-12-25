/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal
import Math3.F3.Ch04TransfiniteRecursion

/-!
# F3 Chapter 5: ordinal arithmetic

This module states and proves the results of Chapter 5 of the volume F3.

* Addition, multiplication and exponentiation of ordinals by recursion, and their laws.
* Ordered sums and products, and their order types.
* Subtraction and division with remainder.
* Normal forms in a base `b ≥ 2`, and the Cantor normal form.
* Absorption, and the arithmetic of normal forms.
* Epsilon numbers and `ε₀`.

The ordinals are the type `Ordinal` of Mathlib. The three operations are defined here by the
recursions of the book (`addRec`, `mulRec`, `opowRec`), and each is proved to be the operation `+`,
`*` or `^` of Mathlib. A normal form is a list of pairs `(exponent, digit)`, as `Ordinal.CNF` of
Mathlib. Each declaration that carries a statement of the book quotes it in its docstring and has
the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

open Ordinal

/-- A normal function maps the supremum of a nonempty set of ordinals to the supremum of the
image. -/
theorem normal_map_sSup {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    {S : Set Ordinal.{u}} (hne : S.Nonempty) (hbdd : BddAbove S) : f (sSup S) = sSup (f '' S) :=
  ((hf.leftOrdContinuous hne (isLUB_csSup hne hbdd)).csSup_eq (hne.image f)).symm

/-! ### Addition -/

/-- **Definition (Ordinal addition).** For ordinals `α` and `β`, the sum `α + β` is defined by
recursion on `β`:

1. `α + 0 = α`;
2. `α + (β + 1) = (α + β) + 1`;
3. `α + λ = sup {α + β : β < λ}` for a limit ordinal `λ`. -/
@[book "def:oar-addition"]
noncomputable def addRec (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn (motive := fun _ => Ordinal.{u}) β α (fun _ x => x + 1)
    fun l _ ih => ⨆ γ : Set.Iio l, ih γ.1 γ.2

theorem addRec_zero (α : Ordinal.{u}) : addRec α 0 = α :=
  Ordinal.limitRecOn_zero _ _ _

theorem addRec_add_one (α β : Ordinal.{u}) : addRec α (β + 1) = addRec α β + 1 :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem addRec_limit (α : Ordinal.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    addRec α l = ⨆ γ : Set.Iio l, addRec α γ :=
  Ordinal.limitRecOn_limit _ _ _ _ hl

/-- The sum by recursion is the sum `α + β` of Mathlib. -/
theorem addRec_eq (α β : Ordinal.{u}) : addRec α β = α + β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [addRec_zero, add_zero]
  | add_one β ih => rw [addRec_add_one, ih, add_assoc]
  | limit l hl ih =>
    rw [addRec_limit α hl, (isNormal_add_right α).apply_of_isSuccLimit hl]
    exact iSup_congr fun γ => ih γ.1 γ.2

/-- **Definition (Ordered sum).** Let `(A, <_A)` and `(B, <_B)` be linear orders. Their ordered sum
`A ⊕ B` is the set `({0} × A) ∪ ({1} × B)`, ordered so that each element of the first part comes
before each element of the second part, and each part keeps its own order.

In Lean: the disjoint union `α ⊕ β` with the order `Sum.Lex r s`. -/
@[book "def:oar-ordered-sum"]
abbrev orderedSum {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) : α ⊕ β → α ⊕ β → Prop :=
  Sum.Lex r s

/-- **Lemma (Embeddings do not lower the type).** Let `A` and `B` be well-orders, and let
`f : A → B` be increasing. Then `type(A) ≤ type(B)`. -/
@[book "lem:oar-embed"]
theorem type_le_of_increasing {α β : Type u} (r : α → α → Prop) (s : β → β → Prop)
    [IsWellOrder α r] [IsWellOrder β s] (f : α → β) (hf : IsIncreasing r s f) :
    type r ≤ type s :=
  (RelEmbedding.ofMonotone f hf).ordinal_type_le

/-- **Lemma (Unions of segments).** Let `W` be a well-order, and let `S` be a nonempty set of
initial segments of `W` whose union is `W`. Then `type(W) = sup {type(I) : I ∈ S}`. -/
@[book "lem:oar-union"]
theorem type_eq_iSup_segments {α : Type u} (r : α → α → Prop) [IsWellOrder α r]
    (S : Set (Set α)) (hS : ∀ I ∈ S, IsInitialSegment r I) (hU : ⋃₀ S = Set.univ) :
    type r = ⨆ I : S, type (Subrel r (· ∈ I.1)) := by
  refine le_antisymm (le_of_forall_lt fun o ho => ?_) (Ordinal.iSup_le fun I => ?_)
  · obtain ⟨a, rfl⟩ := typein_surj r ho
    have ha : a ∈ ⋃₀ S := by
      rw [hU]
      trivial
    obtain ⟨I, hI, haI⟩ := ha
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup (fun I : S => type (Subrel r (· ∈ I.1))) ⟨I, hI⟩)
    by_cases hIu : I = Set.univ
    · subst hIu
      have : type (Subrel r (· ∈ (Set.univ : Set α))) = type r :=
        type_eq.2 ⟨⟨Equiv.Set.univ α, Iff.rfl⟩⟩
      change typein r a < type (Subrel r (· ∈ (Set.univ : Set α)))
      rw [this]
      exact typein_lt_type r a
    · obtain ⟨b, -, -, hb⟩ := segments_are_segBelow r (hS I hI) hIu
      change typein r a < type (Subrel r (· ∈ I))
      rw [hb, type_segBelow, typein_lt_typein]
      rw [hb] at haI
      exact haI
  · exact (Subrel.relEmbedding r _).ordinal_type_le

/-- **Proposition (Sum as an order type).** For well-orders `A` and `B`,
`type(A ⊕ B) = type(A) + type(B)`. -/
@[book "prop:oar-add-type"]
theorem type_orderedSum {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
    [IsWellOrder β s] : type (orderedSum r s) = type r + type s :=
  type_sum_lex r s

/-- **Proposition (Laws of addition).** For all ordinals `α`, `β` and `γ`:

1. `0 + α = α`;
2. `(α + β) + γ = α + (β + γ)`;
3. if `β < γ`, then `α + β < α + γ`;
4. if `α + β = α + γ`, then `β = γ` (left cancellation);
5. if `β ≤ γ`, then `β + α ≤ γ + α`;
6. `α ≤ α + β` and `β ≤ α + β`;
7. for a nonempty set `S` of ordinals, `α + sup S = sup {α + β : β ∈ S}`.

In Lean: a set of ordinals is a set `S` that is bounded above. -/
@[book "prop:oar-add-laws"]
theorem add_laws (α β γ : Ordinal.{u}) :
    0 + α = α ∧ α + β + γ = α + (β + γ) ∧ (β < γ → α + β < α + γ) ∧
      (α + β = α + γ → β = γ) ∧ (β ≤ γ → β + α ≤ γ + α) ∧ (α ≤ α + β ∧ β ≤ α + β) ∧
      ∀ S : Set Ordinal.{u}, S.Nonempty → BddAbove S → α + sSup S = sSup ((α + ·) '' S) :=
  ⟨zero_add α, add_assoc α β γ, fun h => (isNormal_add_right α).strictMono h,
    fun h => (isNormal_add_right α).strictMono.injective h, fun h => by gcongr,
    ⟨le_self_add, (isNormal_add_right α).strictMono.le_apply⟩,
    fun _ hne hbdd => normal_map_sSup (isNormal_add_right α) hne hbdd⟩

/-! ### Multiplication -/

/-- **Definition (Ordinal multiplication).** For ordinals `α` and `β`, the product `α · β` is
defined by recursion on `β`:

1. `α · 0 = 0`;
2. `α · (β + 1) = α · β + α`;
3. `α · λ = sup {α · β : β < λ}` for a limit ordinal `λ`. -/
@[book "def:oar-multiplication"]
noncomputable def mulRec (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn (motive := fun _ => Ordinal.{u}) β 0 (fun _ x => x + α)
    fun l _ ih => ⨆ γ : Set.Iio l, ih γ.1 γ.2

theorem mulRec_zero (α : Ordinal.{u}) : mulRec α 0 = 0 :=
  Ordinal.limitRecOn_zero _ _ _

theorem mulRec_add_one (α β : Ordinal.{u}) : mulRec α (β + 1) = mulRec α β + α :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem mulRec_limit (α : Ordinal.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    mulRec α l = ⨆ γ : Set.Iio l, mulRec α γ :=
  Ordinal.limitRecOn_limit _ _ _ _ hl

/-- The product by recursion is the product `α * β` of Mathlib. -/
theorem mulRec_eq (α β : Ordinal.{u}) : mulRec α β = α * β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [mulRec_zero, mul_zero]
  | add_one β ih => rw [mulRec_add_one, ih, mul_add_one]
  | limit l hl ih =>
    rw [mulRec_limit α hl]
    rcases eq_or_ne α 0 with rfl | hα
    · rw [zero_mul]
      refine le_antisymm (Ordinal.iSup_le fun γ => ?_) (by simp)
      rw [ih γ.1 γ.2, zero_mul]
    · rw [(isNormal_mul_right (pos_iff_ne_zero.2 hα)).apply_of_isSuccLimit hl]
      exact iSup_congr fun γ => ih γ.1 γ.2

/-- **Definition (Ordered product).** Let `A` and `B` be linear orders. Their ordered product
`A ⊗ B` is the set `A × B` with the order `(a, b) < (a', b')` if `b < b'`, or `b = b'` and
`a < a'`. -/
@[book "def:oar-ordered-product"]
def orderedProduct {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) :
    α × β → α × β → Prop :=
  fun p q => s p.2 q.2 ∨ p.2 = q.2 ∧ r p.1 q.1

/-- The ordered product is the lexicographic order on `B × A`, after the swap of the factors. -/
def orderedProductIso {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) :
    orderedProduct r s ≃r Prod.Lex s r where
  toEquiv := Equiv.prodComm α β
  map_rel_iff' := fun {p q} => by
    change Prod.Lex s r (p.2, p.1) (q.2, q.1) ↔ _
    rw [Prod.lex_def]
    rfl

instance {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
    [IsWellOrder β s] : IsWellOrder (α × β) (orderedProduct r s) :=
  (orderedProductIso r s).toRelEmbedding.isWellOrder

/-- **Proposition (Product as an order type).** For well-orders `A` and `B`,
`type(A ⊗ B) = type(A) · type(B)`. -/
@[book "prop:oar-mul-type"]
theorem type_orderedProduct {α β : Type u} (r : α → α → Prop) (s : β → β → Prop)
    [IsWellOrder α r] [IsWellOrder β s] : type (orderedProduct r s) = type r * type s :=
  (type_eq.2 ⟨orderedProductIso r s⟩).trans (type_prod_lex r s)

/-- **Proposition (Laws of multiplication).** For all ordinals `α`, `β` and `γ`:

1. `0 · α = 0` and `1 · α = α = α · 1`;
2. `(α · β) · γ = α · (β · γ)`;
3. `α · (β + γ) = α · β + α · γ` (left distributivity);
4. if `α > 0` and `β < γ`, then `α · β < α · γ`;
5. if `α > 0` and `α · β = α · γ`, then `β = γ`;
6. if `β ≤ γ`, then `β · α ≤ γ · α`;
7. if `α · β = 0`, then `α = 0` or `β = 0`;
8. for a nonempty set `S` of ordinals, `α · sup S = sup {α · β : β ∈ S}`.

In Lean: a set of ordinals is a set `S` that is bounded above. -/
@[book "prop:oar-mul-laws"]
theorem mul_laws (α β γ : Ordinal.{u}) :
    (0 * α = 0 ∧ 1 * α = α ∧ α * 1 = α) ∧ α * β * γ = α * (β * γ) ∧
      α * (β + γ) = α * β + α * γ ∧ (0 < α → β < γ → α * β < α * γ) ∧
      (0 < α → α * β = α * γ → β = γ) ∧ (β ≤ γ → β * α ≤ γ * α) ∧
      (α * β = 0 → α = 0 ∨ β = 0) ∧
      ∀ S : Set Ordinal.{u}, S.Nonempty → BddAbove S → α * sSup S = sSup ((α * ·) '' S) := by
  refine ⟨⟨zero_mul α, one_mul α, mul_one α⟩, mul_assoc α β γ, mul_add α β γ,
    fun h hβγ => (isNormal_mul_right h).strictMono hβγ,
    fun h e => (isNormal_mul_right h).strictMono.injective e, fun h => by gcongr,
    fun h => mul_eq_zero.1 h, fun S hne hbdd => ?_⟩
  rcases eq_or_ne α 0 with rfl | hα
  · simp only [zero_mul]
    rw [hne.image_const, csSup_singleton]
  · exact normal_map_sSup (isNormal_mul_right (pos_iff_ne_zero.2 hα)) hne hbdd

/-! ### Exponentiation -/

open Classical in
/-- **Definition (Ordinal exponentiation).** For ordinals `α` and `β`, the power `α ^ β` is defined
by recursion on `β`:

1. `α ^ 0 = 1`;
2. `α ^ (β + 1) = α ^ β · α`;
3. for a limit ordinal `λ`, `α ^ λ = sup {α ^ β : β < λ}` if `α > 0`, and `0 ^ λ = 0`. -/
@[book "def:oar-exponentiation"]
noncomputable def opowRec (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn (motive := fun _ => Ordinal.{u}) β 1 (fun _ x => x * α)
    fun l _ ih => if α = 0 then 0 else ⨆ γ : Set.Iio l, ih γ.1 γ.2

theorem opowRec_zero (α : Ordinal.{u}) : opowRec α 0 = 1 :=
  Ordinal.limitRecOn_zero _ _ _

theorem opowRec_add_one (α β : Ordinal.{u}) : opowRec α (β + 1) = opowRec α β * α :=
  Ordinal.limitRecOn_add_one _ _ _ _

open Classical in
theorem opowRec_limit (α : Ordinal.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    opowRec α l = if α = 0 then 0 else ⨆ γ : Set.Iio l, opowRec α γ :=
  Ordinal.limitRecOn_limit _ _ _ _ hl

/-- The power by recursion is the power `α ^ β` of Mathlib. -/
theorem opowRec_eq (α β : Ordinal.{u}) : opowRec α β = α ^ β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [opowRec_zero, opow_zero]
  | add_one β ih => rw [opowRec_add_one, ih, opow_add_one]
  | limit l hl ih =>
    rw [opowRec_limit α hl]
    rcases eq_or_ne α 0 with rfl | hα
    · rw [ite_eq_left rfl, zero_opow (Order.IsSuccLimit.ne_bot hl)]
    · rw [ite_eq_right hα, opow_limit hα hl]
      exact iSup_congr fun γ => ih γ.1 γ.2

/-- **Proposition (Laws of exponentiation).** For all ordinals `α`, `β` and `γ`:

1. `α ^ 1 = α`, `1 ^ β = 1`, and `0 ^ β = 0` for `β > 0`;
2. `α ^ (β + γ) = α ^ β · α ^ γ`;
3. `(α ^ β) ^ γ = α ^ (β · γ)`;
4. if `α > 1` and `β < γ`, then `α ^ β < α ^ γ`;
5. if `α ≤ α'`, then `α ^ β ≤ α' ^ β`;
6. if `α > 1`, then `β ≤ α ^ β`;
7. if `α > 0`, then `α ^ (sup S) = sup {α ^ β : β ∈ S}` for a nonempty set `S` of ordinals.

In Lean: a set of ordinals is a set `S` that is bounded above. -/
@[book "prop:oar-exp-laws"]
theorem opow_laws (α β γ : Ordinal.{u}) :
    (α ^ (1 : Ordinal.{u}) = α ∧ (1 : Ordinal.{u}) ^ β = 1 ∧ (0 < β → (0 : Ordinal.{u}) ^ β = 0)) ∧
      α ^ (β + γ) = α ^ β * α ^ γ ∧ (α ^ β) ^ γ = α ^ (β * γ) ∧
      (1 < α → β < γ → α ^ β < α ^ γ) ∧ (∀ α' : Ordinal.{u}, α ≤ α' → α ^ β ≤ α' ^ β) ∧
      (1 < α → β ≤ α ^ β) ∧
      (0 < α → ∀ S : Set Ordinal.{u}, S.Nonempty → BddAbove S →
        α ^ sSup S = sSup ((α ^ ·) '' S)) := by
  refine ⟨⟨opow_one α, one_opow β, fun h => zero_opow h.ne'⟩, opow_add α β γ,
    (opow_mul α β γ).symm, fun h hβγ => (opow_lt_opow_iff_right h).2 hβγ,
    fun α' h => opow_le_opow_left β h, fun h => right_le_opow β h, fun hα S hne hbdd => ?_⟩
  rcases eq_or_ne α 1 with rfl | h1
  · simp only [one_opow]
    rw [hne.image_const, csSup_singleton]
  · have h : 1 < α := lt_of_le_of_ne (Order.one_le_iff_pos.2 hα) h1.symm
    exact normal_map_sSup (isNormal_opow h) hne hbdd

/-! ### Subtraction and division -/

/-- **Theorem (Subtraction and division).** Let `α` and `γ` be ordinals.

1. If `α ≤ γ`, there is exactly one ordinal `β` with `α + β = γ`.
2. If `β > 0`, there are exactly one ordinal `q` and one ordinal `r` with `α = β · q + r` and
   `r < β`. -/
@[book "thm:oar-division"]
theorem sub_div_unique :
    (∀ α γ : Ordinal.{u}, α ≤ γ → ∃! β, α + β = γ) ∧
      ∀ α β : Ordinal.{u}, 0 < β → ∃! qr : Ordinal.{u} × Ordinal.{u},
        α = β * qr.1 + qr.2 ∧ qr.2 < β := by
  refine ⟨fun α γ h => ⟨γ - α, Ordinal.add_sub_cancel_of_le h, fun β hβ =>
    (isNormal_add_right α).strictMono.injective (hβ.trans (Ordinal.add_sub_cancel_of_le h).symm)⟩,
    fun α β hβ => ⟨(α / β, α % β), ⟨(div_add_mod α β).symm, mod_lt α hβ.ne'⟩, ?_⟩⟩
  rintro ⟨q, r⟩ ⟨he, hr⟩
  have hq : α / β = q := by
    rw [he, mul_add_div q hβ.ne' r, div_eq_zero_of_lt hr, add_zero]
  have hr' : α % β = r := by
    rw [he, mul_add_mod_self, mod_eq_of_lt hr]
  exact Prod.ext hq.symm hr'.symm

/-! ### Normal forms -/

/-- **Definition (Normal form).** Let `b ≥ 2` be an ordinal. A base-`b` normal form of an ordinal
`α` is an expression `α = b ^ β₁ · γ₁ + b ^ β₂ · γ₂ + ⋯ + b ^ βₖ · γₖ` with `k ≥ 0`, exponents
`β₁ > β₂ > ⋯ > βₖ`, and digits `0 < γᵢ < b`. For `k = 0` the sum is empty and `α = 0`. For `b = ω`
the digits are natural numbers `cᵢ > 0`, and the expression is the Cantor normal form of `α`.

In Lean: the expression is the list `[(β₁, γ₁), …, (βₖ, γₖ)]`. -/
@[book "def:oar-normal-form"]
def IsNormalForm (b α : Ordinal.{u}) (l : List (Ordinal.{u} × Ordinal.{u})) : Prop :=
  (l.map Prod.fst).SortedGT ∧ (∀ x ∈ l, 0 < x.2 ∧ x.2 < b) ∧
    l.foldr (fun p r => b ^ p.1 * p.2 + r) 0 = α

theorem isNormalForm_cons {b α e c : Ordinal.{u}} {l : List (Ordinal.{u} × Ordinal.{u})}
    (h : IsNormalForm b α ((e, c) :: l)) :
    (∀ x ∈ l, x.1 < e) ∧ 0 < c ∧ c < b ∧
      IsNormalForm b (l.foldr (fun p r => b ^ p.1 * p.2 + r) 0) l ∧
      α = b ^ e * c + l.foldr (fun p r => b ^ p.1 * p.2 + r) 0 := by
  obtain ⟨hs, hd, hα⟩ := h
  rw [List.map_cons, List.sortedGT_cons] at hs
  have hc := hd (e, c) List.mem_cons_self
  exact ⟨fun x hx => hs.1 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩), hc.1, hc.2,
    ⟨hs.2, fun x hx => hd x (List.mem_cons_of_mem _ hx), rfl⟩, hα.symm⟩

/-- A normal form with exponents below `e` gives an ordinal below `b ^ e`. -/
theorem normalForm_lt {b : Ordinal.{u}} (hb : 1 < b) :
    ∀ (l : List (Ordinal.{u} × Ordinal.{u})) (α e : Ordinal.{u}), IsNormalForm b α l →
      (∀ x ∈ l, x.1 < e) → α < b ^ e := by
  intro l
  induction l with
  | nil =>
    intro α e h _
    rw [← h.2.2]
    exact opow_pos e (zero_lt_one.trans hb)
  | cons p l ih =>
    intro α e h he
    obtain ⟨e', c'⟩ := p
    obtain ⟨hl, -, hc, hnf, rfl⟩ := isNormalForm_cons h
    exact opow_mul_add_lt_opow hc (ih _ e' hnf hl) (he (e', c') List.mem_cons_self)

/-- **Lemma (A normal form is below its next power).** If `β₁ > ⋯ > βₖ` and `0 < γᵢ < b`, with
`k ≥ 1`, then `b ^ β₁ ≤ b ^ β₁ · γ₁ + ⋯ + b ^ βₖ · γₖ < b ^ β₁ · (γ₁ + 1) ≤ b ^ (β₁ + 1)`. -/
@[book "lem:oar-normal-bound"]
theorem normalForm_bound {b α e c : Ordinal.{u}} {l : List (Ordinal.{u} × Ordinal.{u})}
    (hb : 1 < b) (h : IsNormalForm b α ((e, c) :: l)) :
    b ^ e ≤ α ∧ α < b ^ e * (c + 1) ∧ b ^ e * (c + 1) ≤ b ^ (e + 1) := by
  obtain ⟨hl, hc0, hc, hnf, rfl⟩ := isNormalForm_cons h
  have hy := normalForm_lt hb l _ e hnf hl
  refine ⟨(le_mul_left _ hc0).trans le_self_add, ?_, ?_⟩
  · rw [mul_add_one]
    exact (add_lt_add_iff_left _).2 hy
  · rw [opow_add_one]
    have : c + 1 ≤ b := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt hc
    gcongr

/-- A normal form in base `b > 1` is the list `CNF b α` of Mathlib. -/
theorem normalForm_eq_CNF {b : Ordinal.{u}} (hb : 1 < b) :
    ∀ (l : List (Ordinal.{u} × Ordinal.{u})) (α : Ordinal.{u}), IsNormalForm b α l →
      l = Ordinal.CNF b α := by
  intro l
  induction l with
  | nil =>
    intro α h
    rw [← h.2.2]
    exact (CNF.zero_right b).symm
  | cons p l ih =>
    intro α h
    obtain ⟨e, c⟩ := p
    obtain ⟨hl, hc0, hc, hnf, rfl⟩ := isNormalForm_cons h
    rw [CNF.opow_mul_add hb hc0.ne' hc (normalForm_lt hb l _ e hnf hl), ← ih _ hnf]

/-- **Theorem (Cantor normal form).** Let `b ≥ 2`. Each ordinal `α` has exactly one base-`b`
normal form. In particular, each ordinal `α > 0` can be written in one way only as
`α = ω ^ β₁ · c₁ + ⋯ + ω ^ βₖ · cₖ` with `β₁ > ⋯ > βₖ` and natural numbers `cᵢ > 0`.

In Lean: the digits `cᵢ < ω` are natural numbers by `Ordinal.lt_omega0`. -/
@[book "thm:oar-cantor-normal-form"]
theorem cantor_normal_form :
    (∀ b α : Ordinal.{u}, 1 < b → ∃! l, IsNormalForm b α l) ∧
      ∀ α : Ordinal.{u}, ∃! l, IsNormalForm ω α l := by
  have key : ∀ b α : Ordinal.{u}, 1 < b → ∃! l, IsNormalForm b α l := fun b α hb =>
    ⟨Ordinal.CNF b α, ⟨CNF.sortedGT b α, fun _ hx => ⟨CNF.snd_pos hx, CNF.snd_lt hb hx⟩,
      CNF.foldr b α⟩, fun l h => normalForm_eq_CNF hb l α h⟩
  exact ⟨key, fun α => key ω α one_lt_omega0⟩

/-- **Lemma (Absorption).** If `ξ < ω ^ γ`, then `ξ + ω ^ γ = ω ^ γ`. -/
@[book "lem:oar-absorb"]
theorem absorb {ξ γ : Ordinal.{u}} (h : ξ < ω ^ γ) : ξ + ω ^ γ = ω ^ γ :=
  add_omega0_opow h

/-- **Lemma (Sum and product of normal forms).** Let `α = ω ^ β₁ · c₁ + ρ` be in Cantor normal
form, with `ρ < ω ^ β₁` the rest of its terms.

1. If `β < β₁` and `c ≥ 1`, then `ω ^ β · c + ω ^ β₁ = ω ^ β₁`. A term with exponent `β'` merges
   with the leading term of `α'`: `ω ^ β' · c + ω ^ β' · c' = ω ^ β' · (c + c')`.
2. For a natural number `n ≥ 1`, `α · n = ω ^ β₁ · (c₁ n) + ρ`.
3. For `β ≥ 1`, `α · ω ^ β = ω ^ (β₁ + β)`. -/
@[book "lem:oar-normal-arith"]
theorem normalForm_arith :
    (∀ (β β₁ : Ordinal.{u}) (c : ℕ), β < β₁ → ω ^ β * c + ω ^ β₁ = ω ^ β₁) ∧
      (∀ (β' : Ordinal.{u}) (c c' : ℕ), ω ^ β' * c + ω ^ β' * c' = ω ^ β' * ((c + c' : ℕ))) ∧
      (∀ (β₁ ρ : Ordinal.{u}) (c₁ : ℕ), 1 ≤ c₁ → ρ < ω ^ β₁ → ∀ n : ℕ, 1 ≤ n →
        (ω ^ β₁ * c₁ + ρ) * n = ω ^ β₁ * ((c₁ * n : ℕ)) + ρ) ∧
      ∀ (β₁ ρ β : Ordinal.{u}) (c₁ : ℕ), 1 ≤ c₁ → ρ < ω ^ β₁ → 1 ≤ β →
        (ω ^ β₁ * c₁ + ρ) * ω ^ β = ω ^ (β₁ + β) := by
  refine ⟨fun β β₁ c h => add_omega0_opow ?_, fun β' c c' => by rw [Nat.cast_add, mul_add],
    fun β₁ ρ c₁ hc hρ n hn => ?_, fun β₁ ρ β c₁ hc hρ hβ => ?_⟩
  · exact opow_mul_lt_opow (natCast_lt_omega0 c) h
  · have habs : ρ + ω ^ β₁ * c₁ = ω ^ β₁ * c₁ := by
      obtain ⟨k, rfl⟩ : ∃ k, c₁ = 1 + k := ⟨c₁ - 1, by omega⟩
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, add_omega0_opow hρ]
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.cast_one, mul_one, mul_one]
    | succ n _ ih =>
      rw [Nat.cast_add, Nat.cast_one, mul_add_one, ih, add_assoc, ← add_assoc ρ, habs,
        ← add_assoc, ← mul_add, ← Nat.cast_add, Nat.mul_add_one]
  · have hα : ω ^ β₁ ≤ ω ^ β₁ * c₁ + ρ := by
      refine (le_mul_left _ ?_).trans le_self_add
      exact_mod_cast hc
    have hα' : ω ^ β₁ * c₁ + ρ < ω ^ (β₁ + 1) :=
      opow_mul_add_lt_opow (natCast_lt_omega0 c₁) hρ (lt_add_one β₁)
    have hω : (ω ^ β₁ * c₁ + ρ) * ω = ω ^ (β₁ + 1) := by
      refine le_antisymm ?_ ?_
      · rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
        intro b hb
        obtain ⟨m, rfl⟩ := lt_omega0.1 hb
        exact (mul_lt_omega0_opow (by simp) hα' (natCast_lt_omega0 m)).le
      · rw [opow_add_one]
        gcongr
    obtain ⟨γ, rfl⟩ : ∃ γ, β = 1 + γ := ⟨β - 1, (Ordinal.add_sub_cancel_of_le hβ).symm⟩
    rw [opow_add ω 1 γ, opow_one, ← mul_assoc, hω, ← opow_add ω (β₁ + 1) γ, add_assoc]

/-! ### Epsilon numbers -/

/-- **Definition (Epsilon number).** An epsilon number is an ordinal `ε` with `ω ^ ε = ε`. -/
@[book "def:oar-epsilon-number"]
def IsEpsilonNumber (ε : Ordinal.{u}) : Prop :=
  ω ^ ε = ε

/-- The ordinal `ε₀ = sup {0, ω ^ 0, ω ^ ω ^ 0, …}`. -/
noncomputable def epsilonZero : Ordinal.{u} :=
  ⨆ n : ℕ, (fun x : Ordinal.{u} => ω ^ x)^[n] 0

/-- **Proposition (The least epsilon number).**

1. `ω ^ ε₀ = ε₀`, and each epsilon number `ε` has `ε₀ ≤ ε`.
2. If `0 < α < ε₀`, the exponents in the Cantor normal form of `α` are smaller than `α`.

In Lean: part 2 is stated with Mathlib's Cantor normal form `Ordinal.CNF`.

Partial: Part 3, on the finite trees of normal forms, is left out. -/
@[book "prop:oar-epsilon-zero"]
theorem epsilon_zero :
    (IsEpsilonNumber epsilonZero.{u} ∧ ∀ ε : Ordinal.{u}, IsEpsilonNumber ε → epsilonZero ≤ ε) ∧
      ∀ α : Ordinal.{u}, 0 < α → α < epsilonZero → ∀ x ∈ Ordinal.CNF ω α, x.1 < α := by
  have hf : IsNormalFunction fun x : Ordinal.{u} => ω ^ x :=
    (isNormalFunction_iff _).2 (isNormal_opow one_lt_omega0)
  obtain ⟨⟨h1, -, h3⟩, -, -⟩ := normal_fixed_point hf 0
  have hleast : ∀ ε : Ordinal.{u}, IsEpsilonNumber ε → epsilonZero ≤ ε :=
    fun ε hε => h3 ε (by simp) hε
  refine ⟨⟨h1, hleast⟩, fun α hα hlt x hx => (CNF.fst_le_log hx).trans_lt ?_⟩
  by_contra h
  have hle : ω ^ α ≤ α :=
    (opow_le_opow_right omega0_pos (not_lt.1 h)).trans (opow_log_le_self ω hα.ne')
  have heq : IsEpsilonNumber α := le_antisymm hle (right_le_opow α one_lt_omega0)
  exact absurd (hleast α heq) (not_le.2 hlt)

end Math3.F3
