/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Cardinal.Regular
import Math3.F3.Ch06Cardinals

/-!
# F3 Chapter 8: cofinality and König's theorem

This module states and proves the results of Chapter 8 of the volume F3.

* Cofinal subsets and the cofinality `cf α` of an ordinal.
* Regular and singular cardinals; successor cardinals are regular, and `ℵ_ω` is singular.
* König's theorem, and its consequences for powers and for the continuum.
* The continuum hypothesis, the generalized continuum hypothesis and strong limit cardinals.
* Powers under the generalized continuum hypothesis, and Hausdorff's formula.

An ordinal `α` is the set of its elements as the type `α.ToType`, as in Chapter 6. The cofinality
of the book is an ordinal; Mathlib keeps the cofinality `α.cof` as a cardinal, and `cf_eq` shows
that `cf α = α.cof.ord`. Where the book compares a cardinal with `cf κ`, the Lean statement uses
the cardinal `κ.ord.cof`. Each declaration that carries a statement of the book quotes it in its
docstring and has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

open Cardinal Ordinal

/-! ### Cofinal subsets and cofinality -/

/-- **Definition (Cofinal subset).** Let `α` be an ordinal. A subset `X ⊆ α` is a cofinal subset of
`α` if for each `β < α` there is a `γ ∈ X` with `β ≤ γ`. -/
@[book "def:cof-cofinal"]
def IsCofinalSubset (α : Ordinal.{u}) (X : Set α.ToType) : Prop :=
  ∀ β : α.ToType, ∃ γ ∈ X, β ≤ γ

/-- **Definition (Cofinal subset).** A function with values in `α` is cofinal in `α` if its range
is a cofinal subset of `α`. -/
@[book "def:cof-cofinal"]
def IsCofinalFun {ι : Type u} (α : Ordinal.{u}) (h : ι → α.ToType) : Prop :=
  IsCofinalSubset α (Set.range h)

/-- A cofinal subset of the book is a cofinal set `IsCofinal` of Mathlib. -/
theorem isCofinalSubset_iff (α : Ordinal.{u}) (X : Set α.ToType) :
    IsCofinalSubset α X ↔ IsCofinal X :=
  Iff.rfl

/-- **Definition (Cofinality).** The cofinality of an ordinal `α`, written `cf α`, is the least
order type of a cofinal subset of `α`. -/
@[book "def:cof-cofinality"]
noncomputable def cf (α : Ordinal.{u}) : Ordinal.{u} :=
  sInf {o | ∃ X : Set α.ToType, IsCofinalSubset α X ∧ typeLT X = o}

/-- The cofinality of the book is the initial ordinal of the cofinality `Ordinal.cof` of
Mathlib. -/
theorem cf_eq (α : Ordinal.{u}) : cf α = α.cof.ord := by
  have hmem : α.cof.ord ∈ {o | ∃ X : Set α.ToType, IsCofinalSubset α X ∧ typeLT X = o} := by
    obtain ⟨s, hs, he⟩ := Ordinal.exists_ord_cof_eq (α := α.ToType)
    exact ⟨s, hs, by rw [he, cof_toType]⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro o ⟨X, hX, rfl⟩
  rw [ord_le, card_type, ← cof_toType]
  exact Order.cof_le hX

/-- **Lemma (A cofinal map gives a cofinal subset).** Let `β` and `α` be ordinals. If a function
`h : β → α` is cofinal in `α`, then `cf α ≤ β`. -/
@[book "lem:cof-any-map"]
theorem cf_le_of_isCofinalFun {α β : Ordinal.{u}} (h : β.ToType → α.ToType)
    (hh : IsCofinalFun α h) : cf α ≤ β := by
  rw [cf_eq, ord_le, ← cof_toType]
  exact (Order.cof_le hh).trans (mk_range_le.trans (Cardinal.mk_toType β).le)

/-- **Proposition (The cofinality is a cardinal).** Let `α` be an ordinal.

1. `cf α` is a cardinal.
2. `cf cf α = cf α`.
3. If `α` is a limit, then `cf α ≥ ω`. -/
@[book "prop:cof-cof-cof"]
theorem cf_cf (α : Ordinal.{u}) :
    IsCardinalNumber (cf α) ∧ cf (cf α) = cf α ∧ (Order.IsSuccLimit α → ω ≤ cf α) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [cf_eq, IsCardinalNumber, isInitialOrdinal_iff]
    exact isInitial_ord _
  · rw [cf_eq, cf_eq, cof_ord_cof]
  · rw [cf_eq, ← ord_aleph0, ord_le_ord]
    exact Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 h)

/-! ### Regular and singular cardinals -/

/-- **Definition (Regular cardinal).** An infinite cardinal `κ` is a regular cardinal if
`cf κ = κ`. -/
@[book "def:cof-regular"]
def IsRegularCard (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ cf κ.ord = κ.ord

/-- A regular cardinal of the book is a regular cardinal `Cardinal.IsRegular` of Mathlib. -/
theorem isRegularCard_iff (κ : Cardinal.{u}) : IsRegularCard κ ↔ κ.IsRegular := by
  rw [IsRegularCard, cf_eq, ord_injective.eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.ge⟩, fun h => ⟨h.aleph0_le, h.cof_ord⟩⟩

/-- **Definition (Singular cardinal).** An infinite cardinal `κ` is a singular cardinal if
`cf κ < κ`. -/
@[book "def:cof-singular"]
def IsSingularCard (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ cf κ.ord < κ.ord

/-- A singular cardinal of the book is a singular cardinal `Cardinal.IsSingular` of Mathlib. -/
theorem isSingularCard_iff (κ : Cardinal.{u}) : IsSingularCard κ ↔ κ.IsSingular := by
  rw [IsSingularCard, cf_eq, ord_lt_ord]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.ne⟩, fun h => ⟨h.aleph0_le, h.cof_ord_lt⟩⟩

/-- **Lemma (Small subsets are bounded).** Let `κ` be an infinite cardinal. Each subset `X ⊆ κ`
with `|X| < cf κ` is bounded in `κ`: some `β < κ` lies above each element of `X`.

In Lean: the proof does not need that `κ` is infinite. -/
@[book "lem:cof-bounded"]
theorem bounded_of_mk_lt_cof (κ : Cardinal.{u}) (X : Set κ.ord.ToType) (hX : #X < κ.ord.cof) :
    ∃ β : κ.ord.ToType, ∀ x ∈ X, x < β := by
  by_contra h
  push Not at h
  have hc : IsCofinal X := fun β =>
    let ⟨x, hx, hβ⟩ := h β
    ⟨x, hx, hβ⟩
  have h1 := Order.cof_le hc
  rw [cof_toType] at h1
  exact absurd hX (not_lt.2 h1)

/-- **Theorem (Successor cardinals are regular).** For each infinite cardinal `κ`, the successor
cardinal `κ⁺` is regular. -/
@[book "thm:cof-successor-regular"]
theorem isRegularCard_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : IsRegularCard (Order.succ κ) :=
  (isRegularCard_iff _).2 (isRegular_succ hκ)

/-- **Proposition (Cofinality of a limit aleph).** For each limit ordinal `α`, `cf ℵ_α = cf α`.
In particular `cf ℵ_ω = ℵ_0`, and `ℵ_ω` is singular.

In Lean: the cardinal `ℵ_α` is the initial ordinal `ω_α`, and `ℵ_0` is `ω`. -/
@[book "prop:cof-aleph-omega"]
theorem cf_omega {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    cf (ω_ α) = cf α ∧ cf (ω_ ω) = ω ∧ IsSingularCard (ℵ_ ω) :=
  ⟨by rw [cf_eq, cf_eq, cof_omega hα],
    by rw [cf_eq, cof_omega isSuccLimit_omega0, cof_omega0, ord_aleph0],
    (isSingularCard_iff _).2 isSingular_aleph_omega0⟩

/-! ### König's theorem -/

/-- **Theorem (König's theorem).** Let `(κ_i)_{i ∈ I}` and `(λ_i)_{i ∈ I}` be families of cardinals
with `κ_i < λ_i` for each `i ∈ I`. Then `∑_{i ∈ I} κ_i < ∏_{i ∈ I} λ_i`. -/
@[book "thm:cof-konig"]
theorem konig {I : Type u} (κ μ : I → Cardinal.{u}) (h : ∀ i, κ i < μ i) :
    familySum κ < familyProd μ := by
  rw [familySum_eq, familyProd_eq]
  exact sum_lt_prod κ μ h

/-- **Proposition (Cantor's theorem from König's).** For each cardinal `κ`, `κ < 2^κ`.

In Lean: the sum of `κ` copies of `1` is `κ`, and the product of `κ` copies of `2` is `2^κ`. -/
@[book "prop:cof-cantor-special"]
theorem cantor_of_konig (κ : Cardinal.{u}) : κ < 2 ^ κ := by
  have h := sum_lt_prod (fun _ : κ.ord.ToType => (1 : Cardinal.{u})) (fun _ => 2)
    fun _ => one_lt_two
  rwa [sum_const', prod_const', mul_one, Cardinal.mk_toType, card_ord] at h

/-- **Theorem (A cardinal is less than its power to its cofinality).** For each infinite cardinal
`κ`, `κ < κ^cf κ`. -/
@[book "thm:cof-power-cof"]
theorem lt_power_cf {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : κ < κ ^ κ.ord.cof :=
  lt_power_cof_ord hκ

/-- **Corollary (The cofinality of a power).** Let `κ` be an infinite cardinal and let `λ ≥ 2`.
Then `cf λ^κ > κ`. In particular `cf 2^κ > κ`. -/
@[book "cor:cof-cof-power"]
theorem lt_cf_power {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : 2 ≤ μ) :
    κ.ord < cf (μ ^ κ).ord ∧ κ.ord < cf ((2 : Cardinal.{u}) ^ κ).ord := by
  have key : ∀ b : Cardinal.{u}, 1 < b → κ.ord < cf (b ^ κ).ord := fun b hb => by
    rw [cf_eq, ord_lt_ord]
    exact lt_cof_ord_power hκ hb
  exact ⟨key μ (Cardinal.one_lt_two.trans_le hμ), key 2 Cardinal.one_lt_two⟩

/-- **Corollary (The continuum is not aleph omega).** `2^ℵ_0 ≠ ℵ_ω`. -/
@[book "cor:cof-continuum-not-aleph-omega"]
theorem two_power_aleph0_ne_aleph_omega0 : (2 : Cardinal.{u}) ^ ℵ₀ ≠ ℵ_ ω := by
  intro h
  have h1 := lt_cof_ord_power (a := ℵ₀) (b := (2 : Cardinal.{u})) le_rfl one_lt_two
  rw [h, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at h1
  exact lt_irrefl _ h1

/-! ### The continuum hypothesis -/

/-- **Definition (Continuum hypothesis).** The continuum hypothesis, `CH`, is the statement
`2^ℵ_0 = ℵ_1`. -/
@[book "def:cof-ch"]
def ContinuumHypothesis : Prop :=
  (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1

/-- **Definition (Generalized continuum hypothesis).** The generalized continuum hypothesis,
`GCH`, is the statement that `2^κ = κ⁺` for each infinite cardinal `κ`. Equivalently,
`2^ℵ_α = ℵ_{α + 1}` for each ordinal `α`.

In Lean: the equivalent form is `gch_iff`. -/
@[book "def:cof-gch"]
def GCH : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ

/-- The two forms of `GCH` are equivalent. -/
theorem gch_iff : GCH.{u} ↔ ∀ α : Ordinal.{u}, 2 ^ ℵ_ α = ℵ_ (α + 1) := by
  constructor
  · intro h α
    rw [h _ (aleph0_le_aleph α), succ_aleph]
  · intro h κ hκ
    obtain ⟨α, rfl⟩ := mem_range_aleph_iff.2 hκ
    rw [h, succ_aleph]

/-- **Definition (Strong limit cardinal).** An infinite cardinal `κ` is a strong limit cardinal if
`2^λ < κ` for each cardinal `λ < κ`. -/
@[book "def:cof-strong-limit"]
def IsStrongLimitCard (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ ∀ μ < κ, 2 ^ μ < κ

/-- Each element of the initial ordinal of `κ` has fewer than `κ` predecessors. -/
theorem mk_Iio_lt (κ : Cardinal.{u}) (β : κ.ord.ToType) : #(Set.Iio β) < κ := by
  have h : typein (α := κ.ord.ToType) (· < ·) β < κ.ord :=
    (typein_lt_type _ _).trans_eq (type_toType _)
  have h' := lt_ord.1 h
  rw [card_typein] at h'
  exact h'

/-- If `λ < cf κ`, and `μ^λ ≤ ν` for each `μ < κ`, then `κ^λ ≤ κ · ν`: each function from `λ` to
`κ` is bounded. -/
theorem power_le_mul_of_lt_cof {κ μ ν : Cardinal.{u}} (hμ : μ < κ.ord.cof)
    (hν : ∀ ρ < κ, ρ ^ μ ≤ ν) : κ ^ μ ≤ κ * ν := by
  have hT : #κ.ord.ToType = κ := by rw [Cardinal.mk_toType, card_ord]
  have hL : #μ.ord.ToType = μ := by rw [Cardinal.mk_toType, card_ord]
  have hb : ∀ f : μ.ord.ToType → κ.ord.ToType, ∃ β, ∀ l, f l < β := by
    intro f
    obtain ⟨β, hβ⟩ := bounded_of_mk_lt_cof κ (Set.range f) (mk_range_le.trans_lt (hL.trans_lt hμ))
    exact ⟨β, fun l => hβ _ ⟨l, rfl⟩⟩
  have hsub : (Set.univ : Set (μ.ord.ToType → κ.ord.ToType)) ⊆
      ⋃ β : κ.ord.ToType, {f : μ.ord.ToType → κ.ord.ToType | ∀ l, f l < β} :=
    fun f _ => Set.mem_iUnion.2 (hb f)
  have hpiece : ∀ β : κ.ord.ToType,
      #{f : μ.ord.ToType → κ.ord.ToType | ∀ l, f l < β} ≤ ν := by
    intro β
    calc #{f : μ.ord.ToType → κ.ord.ToType | ∀ l, f l < β}
        ≤ #(μ.ord.ToType → Set.Iio β) :=
          mk_le_of_injective (f := fun f l => ⟨f.1 l, f.2 l⟩) fun f g h =>
            Subtype.ext (funext fun l => congrArg Subtype.val (congrFun h l))
      _ = #(Set.Iio β) ^ μ := by rw [← power_def, hL]
      _ ≤ ν := hν _ (mk_Iio_lt κ β)
  calc κ ^ μ = #(μ.ord.ToType → κ.ord.ToType) := by rw [← power_def, hT, hL]
    _ = #(Set.univ : Set (μ.ord.ToType → κ.ord.ToType)) := mk_univ.symm
    _ ≤ #(⋃ β : κ.ord.ToType, {f : μ.ord.ToType → κ.ord.ToType | ∀ l, f l < β}) :=
      mk_le_mk_of_subset hsub
    _ ≤ Cardinal.sum fun β : κ.ord.ToType =>
        #{f : μ.ord.ToType → κ.ord.ToType | ∀ l, f l < β} := mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : κ.ord.ToType => ν := sum_le_sum _ _ hpiece
    _ = κ * ν := by rw [sum_const', hT]

/-- **Proposition (Powers under GCH).** Assume `GCH`. Let `κ` and `λ` be infinite cardinals.

1. If `κ ≤ λ`, then `κ^λ = λ⁺`.
2. If `cf κ ≤ λ < κ`, then `κ^λ = κ⁺`.
3. If `λ < cf κ`, then `κ^λ = κ`. -/
@[book "prop:cof-gch-powers"]
theorem gch_powers (hgch : GCH.{u}) {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : ℵ₀ ≤ μ) :
    (κ ≤ μ → κ ^ μ = Order.succ μ) ∧ (κ.ord.cof ≤ μ → μ < κ → κ ^ μ = Order.succ κ) ∧
      (μ < κ.ord.cof → κ ^ μ = κ) := by
  have h2κ : (2 : Cardinal.{u}) ≤ κ := ofNat_le_aleph0.trans hκ
  have hκ0 : κ ≠ 0 := (aleph0_pos.trans_le hκ).ne'
  refine ⟨fun h => le_antisymm ?_ ?_, fun h1 h2 => le_antisymm ?_ ?_, fun h => le_antisymm ?_ ?_⟩
  · calc κ ^ μ ≤ μ ^ μ := power_le_power_right h
      _ = 2 ^ μ := power_self_eq hμ
      _ = Order.succ μ := hgch μ hμ
  · rw [← hgch μ hμ]
    exact power_le_power_right h2κ
  · calc κ ^ μ ≤ κ ^ κ := power_le_power_left hκ0 h2.le
      _ = 2 ^ κ := power_self_eq hκ
      _ = Order.succ κ := hgch κ hκ
  · exact Order.succ_le_of_lt ((lt_power_cof_ord hκ).trans_le (power_le_power_left hκ0 h1))
  · have hμκ : μ < κ := h.trans_le (cof_ord_le κ)
    have hρ : ∀ ρ < κ, ρ ^ μ ≤ κ := by
      intro ρ hρ
      have hm : max ρ μ < κ := max_lt hρ hμκ
      have hm0 : ℵ₀ ≤ max ρ μ := hμ.trans (le_max_right _ _)
      calc ρ ^ μ ≤ max ρ μ ^ μ := power_le_power_right (le_max_left _ _)
        _ ≤ max ρ μ ^ max ρ μ :=
          power_le_power_left (aleph0_pos.trans_le hm0).ne' (le_max_right _ _)
        _ = 2 ^ max ρ μ := power_self_eq hm0
        _ = Order.succ (max ρ μ) := hgch _ hm0
        _ ≤ κ := Order.succ_le_of_lt hm
    calc κ ^ μ ≤ κ * κ := power_le_mul_of_lt_cof h hρ
      _ = κ := mul_eq_self hκ
  · exact self_le_power κ (one_le_aleph0.trans hμ)

/-- **Theorem (Hausdorff's formula).** For all ordinals `α` and `β`,
`ℵ_{α + 1}^{ℵ_β} = ℵ_{α + 1} · ℵ_α^{ℵ_β}`. -/
@[book "thm:cof-hausdorff"]
theorem hausdorff_formula (α β : Ordinal.{u}) :
    ℵ_ (α + 1) ^ ℵ_ β = ℵ_ (α + 1) * ℵ_ α ^ ℵ_ β := by
  have hκ0 : ℵ₀ ≤ ℵ_ (α + 1) := aleph0_le_aleph _
  have hμ0 : ℵ₀ ≤ ℵ_ β := aleph0_le_aleph β
  have hle : ℵ_ α ≤ ℵ_ (α + 1) := (Order.le_succ _).trans_eq (succ_aleph α)
  have hlo : ℵ_ (α + 1) * ℵ_ α ^ ℵ_ β ≤ ℵ_ (α + 1) ^ ℵ_ β := by
    have h1 : ℵ_ (α + 1) ≤ ℵ_ (α + 1) ^ ℵ_ β := self_le_power _ (one_le_aleph0.trans hμ0)
    calc ℵ_ (α + 1) * ℵ_ α ^ ℵ_ β ≤ ℵ_ (α + 1) ^ ℵ_ β * ℵ_ (α + 1) ^ ℵ_ β :=
          mul_le_mul' h1 (power_le_power_right hle)
      _ = ℵ_ (α + 1) ^ ℵ_ β := mul_eq_self (hκ0.trans h1)
  refine le_antisymm ?_ hlo
  rcases le_or_gt (ℵ_ (α + 1)) (ℵ_ β) with h | h
  · calc ℵ_ (α + 1) ^ ℵ_ β ≤ ℵ_ β ^ ℵ_ β := power_le_power_right h
      _ = 2 ^ ℵ_ β := power_self_eq hμ0
      _ ≤ ℵ_ α ^ ℵ_ β := power_le_power_right (ofNat_le_aleph0.trans (aleph0_le_aleph α))
      _ ≤ ℵ_ (α + 1) * ℵ_ α ^ ℵ_ β := Cardinal.le_mul_left (aleph0_pos.trans_le hκ0).ne'
  · have hcof : ℵ_ β < (ℵ_ (α + 1)).ord.cof := by
      rw [(isRegular_aleph_add_one α).cof_ord]
      exact h
    refine power_le_mul_of_lt_cof hcof fun ρ hρ => power_le_power_right ?_
    rw [← succ_aleph] at hρ
    exact Order.lt_succ_iff.1 hρ

end Math3.F3
