/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.F1.Ch05Functions

/-!
# F1 Chapter 10: Cardinality

This module states and proves the results of Chapter 10 of the volume F1.

* A set is a type, or a subset `S : Set α` seen as a type. Two sets are equinumerous when there
  is a bijection between them, with `IsBijective` of Chapter 5, and this is proved equal to
  Mathlib's `Nonempty (α ≃ β)`.
* The set `{1, ..., n}` of the book is `cardUpTo n`. A set is finite when it is equinumerous to
  one of these sets, and its number of elements is Mathlib's `Nat.card`. The finiteness of the
  book is proved equal to Mathlib's `Finite`.
* Countable and countably infinite sets are defined as in the book, and proved equal to Mathlib's
  `Countable` and to `Countable` together with `Infinite`.
* The Cantor pairing `cardPair m n = T(m + n) + n` is proved bijective by hand, with the blocks
  of the book. The Calkin-Wilf tree is `cardCalkinWilf`, indexed by the paths from the root.
* Cantor's diagonal argument, Cantor's theorem and the Schröder-Bernstein theorem follow the
  book, with Mathlib's `Function.cantor_surjective` and
  `Function.Embedding.schroeder_bernstein`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

open Function

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-! ### Same size -/

/-- Two sets `A` and `B` are equinumerous, or have the same size, if there is a bijection
`f : A → B`. We write `A ≈ B`.

In Lean: the sets are types, and a bijection is `IsBijective` of Chapter 5. -/
@[book "def:equinumerous"]
def Equinumerous (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, IsBijective f

theorem equinumerous_iff (α : Type u) (β : Type v) : Equinumerous α β ↔ Nonempty (α ≃ β) :=
  ⟨fun ⟨f, hf⟩ => ⟨Equiv.ofBijective f hf⟩, fun ⟨e⟩ => ⟨e, e.bijective⟩⟩

/-- For all sets `A`, `B` and `C`:

1. `A ≈ A`;
2. if `A ≈ B`, then `B ≈ A`;
3. if `A ≈ B` and `B ≈ C`, then `A ≈ C`. -/
@[book "prop:card-equinumerous-equivalence"]
theorem equinumerous_equivalence :
    Equinumerous α α ∧ (Equinumerous α β → Equinumerous β α) ∧
      (Equinumerous α β → Equinumerous β γ → Equinumerous α γ) := by
  refine ⟨⟨id, Function.bijective_id⟩, ?_, ?_⟩
  · intro h
    obtain ⟨e⟩ := (equinumerous_iff α β).1 h
    exact (equinumerous_iff β α).2 ⟨e.symm⟩
  · intro h₁ h₂
    obtain ⟨f, hf⟩ := h₁
    obtain ⟨g, hg⟩ := h₂
    exact ⟨g ∘ f, comp_bijective hf hg⟩

/-- Equinumerous sets have the same number of elements in Mathlib's sense. -/
theorem Equinumerous.natCard_eq {α : Type u} {β : Type v} (h : Equinumerous α β) :
    Nat.card α = Nat.card β := by
  obtain ⟨e⟩ := (equinumerous_iff α β).1 h
  exact Nat.card_congr e

/-! ### Finite sets -/

/-- The set `{1, 2, ..., n}`. For `n = 0` it is the empty set. -/
def cardUpTo (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ≤ n}

theorem cardUpTo_eq (n : ℕ) : cardUpTo n = Set.Icc 1 n :=
  rfl

/-- The set `{1, ..., n}` has `n` elements in Mathlib's sense. -/
theorem natCard_cardUpTo (n : ℕ) : Nat.card (cardUpTo n) = n := by
  rw [cardUpTo_eq, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Set.toFinset_Icc,
    Nat.card_Icc]
  omega

instance (n : ℕ) : Finite (cardUpTo n) := by
  rw [cardUpTo_eq]
  infer_instance

/-- A set `A` is finite if `A ≈ {1, 2, ..., n}` for some `n ∈ ℕ`. For `n = 0` the set
`{1, ..., n}` is the empty set. A set that is not finite is infinite. -/
@[book "def:finite-set"]
def IsFiniteSet (α : Type u) : Prop :=
  ∃ n : ℕ, Equinumerous α (cardUpTo n)

/-- A set that is not finite is infinite. -/
@[book "def:finite-set"]
def IsInfiniteSet (α : Type u) : Prop :=
  ¬ IsFiniteSet α

/-- A finite set `A` is equinumerous to `{1, ..., n}` for `n` its number of elements in Mathlib's
sense. -/
theorem equinumerous_cardUpTo_natCard (α : Type u) [Finite α] :
    Equinumerous α (cardUpTo (Nat.card α)) := by
  rw [equinumerous_iff, ← Finite.card_eq, natCard_cardUpTo]

theorem isFiniteSet_iff (α : Type u) : IsFiniteSet α ↔ Finite α := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨e⟩ := (equinumerous_iff _ _).1 h
    exact Finite.of_equiv _ e.symm
  · intro h
    exact ⟨Nat.card α, equinumerous_cardUpTo_natCard α⟩

theorem isInfiniteSet_iff (α : Type u) : IsInfiniteSet α ↔ Infinite α := by
  rw [IsInfiniteSet, isFiniteSet_iff, not_finite_iff_infinite]

/-- For each `n ∈ ℕ`, there is no injective function from `{1, ..., n + 1}` to `{1, ..., n}`. -/
@[book "thm:no-injection-succ"]
theorem no_injection_succ (n : ℕ) :
    ¬ ∃ f : cardUpTo (n + 1) → cardUpTo n, IsInjective f := by
  rintro ⟨f, hf⟩
  have h := Nat.card_le_card_of_injective f hf
  rw [natCard_cardUpTo, natCard_cardUpTo] at h
  omega

/-- If `m > n`, there is no injective function from `{1, ..., m}` to `{1, ..., n}`. -/
@[book "cor:card-no-injection"]
theorem card_no_injection {m n : ℕ} (hmn : n < m) :
    ¬ ∃ f : cardUpTo m → cardUpTo n, IsInjective f := by
  rintro ⟨f, hf⟩
  have h := Nat.card_le_card_of_injective f hf
  rw [natCard_cardUpTo, natCard_cardUpTo] at h
  omega

/-- If `A ≈ {1, ..., m}` and `A ≈ {1, ..., n}`, then `m = n`. -/
@[book "cor:card-well-defined"]
theorem card_well_defined {m n : ℕ} (hm : Equinumerous α (cardUpTo m))
    (hn : Equinumerous α (cardUpTo n)) : m = n := by
  rw [← natCard_cardUpTo m, ← natCard_cardUpTo n, ← hm.natCard_eq, ← hn.natCard_eq]

/-- Let `A` be a finite set. The unique `n ∈ ℕ` with `A ≈ {1, ..., n}` is the number of elements,
or the cardinality, of `A`. We write `|A| = n`.

In Lean: `cardNum α` is Mathlib's `Nat.card α`; `equinumerous_cardUpTo_iff` says that for a
finite set it is the unique `n` of the book. -/
@[book "def:cardinality-finite"]
noncomputable def cardNum (α : Type u) : ℕ :=
  Nat.card α

theorem cardNum_eq (α : Type u) : cardNum α = Nat.card α :=
  rfl

/-- For a finite set `A`, `A ≈ {1, ..., n}` holds exactly for `n = |A|`. -/
theorem equinumerous_cardUpTo_iff (α : Type u) [Finite α] (n : ℕ) :
    Equinumerous α (cardUpTo n) ↔ cardNum α = n :=
  ⟨fun h => card_well_defined (equinumerous_cardUpTo_natCard α) h,
    fun h => h ▸ equinumerous_cardUpTo_natCard α⟩

/-- Let `A` and `B` be finite sets with `|A| > |B|`. Then each function `f : A → B` has two
different elements `a ≠ a'` with `f(a) = f(a')`. -/
@[book "cor:card-pigeonhole"]
theorem card_pigeonhole (hA : IsFiniteSet α) (hB : IsFiniteSet β)
    (h : cardNum β < cardNum α) (f : α → β) : ∃ a a', a ≠ a' ∧ f a = f a' := by
  rw [isFiniteSet_iff] at hA hB
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [cardNum, Nat.card_eq_fintype_card] at h
  exact Fintype.exists_ne_map_eq_of_card_lt f h

/-- Let `A` be a finite set and `S ⊆ A`. Then `S` is finite and `|S| ≤ |A|`. If `|S| = |A|`, then
`S = A`.

In Lean: `A` and `S` are subsets of a type `α`, seen as types. -/
@[book "prop:card-subset-finite"]
theorem card_subset_finite {A S : Set α} (hA : IsFiniteSet A) (hS : S ⊆ A) :
    IsFiniteSet S ∧ cardNum S ≤ cardNum A ∧ (cardNum S = cardNum A → S = A) := by
  rw [isFiniteSet_iff, Set.finite_coe_iff] at hA
  simp only [cardNum, Nat.card_coe_set_eq]
  refine ⟨?_, Set.ncard_le_ncard hS hA, fun h => Set.eq_of_subset_of_ncard_le hS h.ge hA⟩
  rw [isFiniteSet_iff, Set.finite_coe_iff]
  exact hA.subset hS

/-- A finite set is not equinumerous to any proper subset of itself.

In Lean: the set is a subset `A` of a type, and the proper subset is `S ⊂ A`. -/
@[book "prop:card-finite-proper-subset"]
theorem card_finite_proper_subset {A S : Set α} (hA : IsFiniteSet A) (hS : S ⊂ A) :
    ¬ Equinumerous S A := by
  intro h
  exact hS.ne ((card_subset_finite hA hS.subset).2.2 h.natCard_eq)

/-- The set `ℕ` is infinite. More generally, a set `A` is infinite if there is an injective
function `f : ℕ → A`. -/
@[book "prop:card-nat-infinite"]
theorem card_nat_infinite :
    IsInfiniteSet ℕ ∧ ∀ α : Type u, (∃ f : ℕ → α, IsInjective f) → IsInfiniteSet α := by
  refine ⟨(isInfiniteSet_iff ℕ).2 inferInstance, ?_⟩
  rintro α ⟨f, hf⟩
  exact (isInfiniteSet_iff α).2 (Infinite.of_injective f hf)

/-! ### Countable sets -/

/-- A set `A` is countably infinite if `A ≈ ℕ`. -/
@[book "def:countable"]
def IsCountablyInfinite (α : Type u) : Prop :=
  Equinumerous α ℕ

/-- A set is countable if it is finite or countably infinite. -/
@[book "def:countable"]
def IsCountableSet (α : Type u) : Prop :=
  IsFiniteSet α ∨ IsCountablyInfinite α

theorem isCountablyInfinite_iff (α : Type u) :
    IsCountablyInfinite α ↔ Countable α ∧ Infinite α := by
  constructor
  · intro h
    obtain ⟨e⟩ := (equinumerous_iff _ _).1 h
    exact ⟨e.injective.countable, Infinite.of_injective e.symm e.symm.injective⟩
  · rintro ⟨_, _⟩
    exact (equinumerous_iff _ _).2 nonempty_equiv_of_countable

theorem isCountableSet_iff (α : Type u) : IsCountableSet α ↔ Countable α := by
  rw [IsCountableSet, isFiniteSet_iff, isCountablyInfinite_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · infer_instance
    · exact h
  · intro h
    rcases finite_or_infinite α with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h, h'⟩

/-- A subset of a type is countable in the sense of the book exactly when it is Mathlib's
`Set.Countable`. -/
theorem isCountableSet_coe_iff (S : Set α) : IsCountableSet S ↔ S.Countable := by
  rw [isCountableSet_iff, Set.countable_coe_iff]

/-- Each infinite subset `S` of `ℕ` is countably infinite. Hence each subset of `ℕ` is
countable. -/
@[book "lem:card-subset-nat"]
theorem card_subset_nat :
    (∀ S : Set ℕ, IsInfiniteSet S → IsCountablyInfinite S) ∧
      ∀ S : Set ℕ, IsCountableSet S := by
  refine ⟨fun S hS => ?_, fun S => (isCountableSet_coe_iff S).2 S.to_countable⟩
  rw [isInfiniteSet_iff] at hS
  exact (isCountablyInfinite_iff S).2 ⟨inferInstance, hS⟩

/-- For a set `A`, the following are equivalent.

1. `A` is countable.
2. There is an injective function `f : A → ℕ`.
3. `A` is empty, or there is a surjective function `g : ℕ → A`.

In Lean: the two equivalences of 1 with 2 and of 1 with 3. -/
@[book "prop:countable-iff-injection"]
theorem countable_iff_injection (α : Type u) :
    (IsCountableSet α ↔ ∃ f : α → ℕ, IsInjective f) ∧
      (IsCountableSet α ↔ IsEmpty α ∨ ∃ g : ℕ → α, IsSurjective g) := by
  rw [isCountableSet_iff]
  refine ⟨countable_iff_exists_injective α, ?_⟩
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨fun _ => Or.inl h, fun _ => inferInstance⟩
  · rw [countable_iff_exists_surjective]
    exact ⟨Or.inr, fun h' => h'.resolve_left (not_isEmpty_of_nonempty α)⟩

/-- Each subset of a countable set is countable.

In Lean: the sets are subsets `S ⊆ A` of a type. -/
@[book "cor:card-subset-countable"]
theorem card_subset_countable {A S : Set α} (hA : IsCountableSet A) (hS : S ⊆ A) :
    IsCountableSet S := by
  rw [isCountableSet_coe_iff] at hA ⊢
  exact hA.mono hS

/-- Let `A` be countable and `f : A → B` surjective. Then `B` is countable. -/
@[book "cor:card-image-countable"]
theorem card_image_countable (hA : IsCountableSet α) {f : α → β} (hf : IsSurjective f) :
    IsCountableSet β := by
  rw [isCountableSet_iff] at hA ⊢
  exact Function.Surjective.countable hf

/-! ### The Cantor pairing -/

/-- The triangular number `T(d) = 0 + 1 + 2 + ... + d = d(d + 1)/2`. -/
def cardTri (d : ℕ) : ℕ :=
  d * (d + 1) / 2

theorem cardTri_zero : cardTri 0 = 0 :=
  rfl

theorem cardTri_succ (d : ℕ) : cardTri (d + 1) = cardTri d + (d + 1) := by
  unfold cardTri
  rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]

theorem cardTri_mono {d e : ℕ} (h : d ≤ e) : cardTri d ≤ cardTri e := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cardTri_succ]; omega

/-- The diagonal `d` starts after the places of the earlier diagonals: if `d < e`, then
`T(d) + d < T(e)`. -/
theorem cardTri_add_lt {d e : ℕ} (h : d < e) : cardTri d + d < cardTri e := by
  have := cardTri_mono (Nat.succ_le_of_lt h)
  rw [cardTri_succ] at this
  omega

/-- The Cantor pairing `π(m, n) = T(m + n) + n`. -/
def cardPair (m n : ℕ) : ℕ :=
  cardTri (m + n) + n

/-- If `n ≤ d` and `n' ≤ d'` and `T(d) + n = T(d') + n'`, then `d = d'`: the blocks are
disjoint. -/
theorem cardTri_block_eq {d d' n n' : ℕ} (hn : n ≤ d) (hn' : n' ≤ d')
    (h : cardTri d + n = cardTri d' + n') : d = d' := by
  rcases lt_trichotomy d d' with hd | hd | hd
  · have := cardTri_add_lt hd
    omega
  · exact hd
  · have := cardTri_add_lt hd
    omega

/-- Each natural number `p` lies in a block: there is `d` with `T(d) ≤ p < T(d + 1)`. -/
theorem cardTri_exists_block (p : ℕ) : ∃ d, cardTri d ≤ p ∧ p < cardTri (d + 1) := by
  have hex : ∃ d, p < cardTri (d + 1) := by
    refine ⟨p, ?_⟩
    rw [cardTri_succ]
    omega
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · rw [cardTri_zero]
    omega
  · have := Nat.find_min hex (show k < Nat.find hex by omega)
    omega

/-- The function `π : ℕ × ℕ → ℕ`, `π(m, n) = T(m + n) + n`, is a bijection. Hence `ℕ × ℕ` is
countably infinite. -/
@[book "prop:card-pairing"]
theorem card_pairing :
    IsBijective (fun p : ℕ × ℕ => cardPair p.1 p.2) ∧ IsCountablyInfinite (ℕ × ℕ) := by
  have hbij : IsBijective (fun p : ℕ × ℕ => cardPair p.1 p.2) := by
    constructor
    · rintro ⟨m, n⟩ ⟨m', n'⟩ h
      simp only [cardPair] at h
      have hd := cardTri_block_eq (by omega) (by omega) h
      have hn : n = n' := by rw [hd] at h; omega
      simp only [Prod.mk.injEq]
      omega
    · intro p
      obtain ⟨d, hd, hp⟩ := cardTri_exists_block p
      rw [cardTri_succ] at hp
      refine ⟨(d - (p - cardTri d), p - cardTri d), ?_⟩
      simp only [cardPair]
      rw [show d - (p - cardTri d) + (p - cardTri d) = d by omega]
      omega
  exact ⟨hbij, ⟨_, hbij⟩⟩

/-- The set `ℚ` is countably infinite. -/
@[book "thm:rationals-countable"]
theorem rationals_countable : IsCountablyInfinite ℚ :=
  (isCountablyInfinite_iff ℚ).2 ⟨inferInstance, inferInstance⟩

/-! ### The Calkin-Wilf tree -/

/-- A step down the Calkin-Wilf tree: the left child of `a/b` is `a/(a + b)`, and the right child
is `(a + b)/b`. The fraction `a/b` is the pair `(a, b)`. -/
def cardCWChild : Bool → ℕ × ℕ → ℕ × ℕ
  | false, (a, b) => (a, a + b)
  | true, (a, b) => (a + b, b)

/-- The fraction at a place of the Calkin-Wilf tree. A place is the list of the steps from the
root (`false` for left, `true` for right), the last step first. The root is `1/1`. -/
def cardCalkinWilf : List Bool → ℕ × ℕ
  | [] => (1, 1)
  | d :: l => cardCWChild d (cardCalkinWilf l)

/-- Each fraction of the tree has a numerator and a denominator at least 1, and is in lowest
terms. -/
theorem cardCalkinWilf_pos_coprime (l : List Bool) :
    1 ≤ (cardCalkinWilf l).1 ∧ 1 ≤ (cardCalkinWilf l).2 ∧
      Nat.Coprime (cardCalkinWilf l).1 (cardCalkinWilf l).2 := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl, Nat.coprime_one_left 1⟩
  | cons d l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases d
    · refine ⟨h1, by simp only [cardCalkinWilf, cardCWChild]; omega, ?_⟩
      simpa only [cardCalkinWilf, cardCWChild, Nat.coprime_self_add_right] using h3
    · refine ⟨by simp only [cardCalkinWilf, cardCWChild]; omega, h2, ?_⟩
      simpa only [cardCalkinWilf, cardCWChild, Nat.coprime_add_self_left] using h3

/-- Each fraction `a/b` in lowest terms with `a, b ≥ 1` is at some place of the tree. -/
theorem cardCalkinWilf_surj :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → ∃ l, cardCalkinWilf l = (a, b) := by
  suffices h : ∀ s a b, a + b = s → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      ∃ l, cardCalkinWilf l = (a, b) from fun a b => h _ a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · have hc : Nat.Coprime a (b - a) := (Nat.coprime_sub_self_right h.le).2 hab
      obtain ⟨l, hl⟩ := ih b (by omega) a (b - a) (by omega) ha (by omega) hc
      refine ⟨false :: l, ?_⟩
      simp only [cardCalkinWilf, hl, cardCWChild, Prod.mk.injEq, true_and]
      omega
    · subst h
      rw [Nat.coprime_self] at hab
      subst hab
      exact ⟨[], rfl⟩
    · have hc : Nat.Coprime (a - b) b := (Nat.coprime_sub_self_left h.le).2 hab
      obtain ⟨l, hl⟩ := ih a (by omega) (a - b) b (by omega) (by omega) hb hc
      refine ⟨true :: l, ?_⟩
      simp only [cardCalkinWilf, hl, cardCWChild, Prod.mk.injEq, and_true]
      omega

/-- Different places of the tree hold different fractions. -/
theorem cardCalkinWilf_injective : Function.Injective cardCalkinWilf := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons d l' =>
      have := cardCalkinWilf_pos_coprime l'
      cases d <;> simp [cardCalkinWilf, cardCWChild, Prod.ext_iff] at h <;> omega
  | cons d l ih =>
    intro l' h
    cases l' with
    | nil =>
      have := cardCalkinWilf_pos_coprime l
      cases d <;> simp [cardCalkinWilf, cardCWChild, Prod.ext_iff] at h <;> omega
    | cons d' l' =>
      have h₁ := cardCalkinWilf_pos_coprime l
      have h₂ := cardCalkinWilf_pos_coprime l'
      cases d <;> cases d' <;>
        simp only [cardCalkinWilf, cardCWChild, Prod.ext_iff] at h
      · rw [ih (Prod.ext h.1 (by omega))]
      · omega
      · omega
      · rw [ih (Prod.ext (by omega) h.2)]

/-- The value of a fraction `(a, b)` as a rational number. -/
def cardFracVal (p : ℕ × ℕ) : ℚ :=
  (p.1 : ℚ) / p.2

/-- Two fractions in lowest terms with positive denominators and the same value are equal. -/
theorem cardFracVal_inj {a b a' b' : ℕ} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (h : Nat.Coprime a b) (h' : Nat.Coprime a' b')
    (hv : cardFracVal (a, b) = cardFracVal (a', b')) : (a, b) = (a', b') := by
  simp only [cardFracVal] at hv
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hb0' : (b' : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hb0 hb0'] at hv
  have hm : a * b' = a' * b := by exact_mod_cast hv
  have h1 : a ∣ a' := h.dvd_of_dvd_mul_right ⟨b', hm.symm⟩
  have h2 : a' ∣ a := h'.dvd_of_dvd_mul_right ⟨b, hm⟩
  have ha : a = a' := Nat.dvd_antisymm h1 h2
  subst ha
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    rw [Nat.coprime_zero_left] at h h'
    rw [h, h']
  · rw [Prod.mk.injEq]
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left h0 hm).symm⟩

/-- Each fraction in the Calkin-Wilf tree is in lowest terms, and each positive rational number
appears in the tree exactly once.

In Lean: a place of the tree is a list of steps, as in `cardCalkinWilf`, and the fraction at a
place `l` has the value `cardFracVal (cardCalkinWilf l)`. -/
@[book "prop:card-calkin-wilf"]
theorem card_calkin_wilf :
    (∀ l, Nat.Coprime (cardCalkinWilf l).1 (cardCalkinWilf l).2) ∧
      ∀ q : ℚ, 0 < q → ∃! l, cardFracVal (cardCalkinWilf l) = q := by
  refine ⟨fun l => (cardCalkinWilf_pos_coprime l).2.2, fun q hq => ?_⟩
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨l, hl⟩ := cardCalkinWilf_surj q.num.natAbs q.den (by omega) q.den_pos q.reduced
  have hval : cardFracVal (cardCalkinWilf l) = q := by
    rw [hl, cardFracVal]
    simp only
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le, Rat.num_div_den]
  refine ⟨l, hval, fun l' hl' => cardCalkinWilf_injective ?_⟩
  obtain ⟨-, h₁, h₂⟩ := cardCalkinWilf_pos_coprime l
  obtain ⟨-, h₁', h₂'⟩ := cardCalkinWilf_pos_coprime l'
  exact cardFracVal_inj h₁' h₁ h₂' h₂ (hl'.trans hval.symm)

/-! ### Unions and products -/

/-- If `A` and `B` are countable, then `A × B` is countable. -/
@[book "prop:card-product-countable"]
theorem card_product_countable (hA : IsCountableSet α) (hB : IsCountableSet β) :
    IsCountableSet (α × β) := by
  rw [isCountableSet_iff] at hA hB ⊢
  infer_instance

/-- If `A` and `B` are countable, then `A ∪ B` is countable.

In Lean: `A` and `B` are subsets of a type. -/
@[book "prop:card-union-two"]
theorem card_union_two {A B : Set α} (hA : IsCountableSet A) (hB : IsCountableSet B) :
    IsCountableSet (A ∪ B : Set α) := by
  rw [isCountableSet_coe_iff] at hA hB ⊢
  exact hA.union hB

/-- Let `(A_k)_{k ∈ ℕ}` be a family of countable sets. Then the union `⋃_{k ∈ ℕ} A_k` is
countable.

In Lean: the sets `A k` are subsets of a type. -/
@[book "prop:card-countable-union"]
theorem card_countable_union (A : ℕ → Set α) (hA : ∀ k, IsCountableSet (A k)) :
    IsCountableSet (⋃ k, A k : Set α) := by
  simp only [isCountableSet_coe_iff] at hA ⊢
  exact Set.countable_iUnion hA

/-- Let `L` be the set of all finite lists `(a_1, ..., a_k)` of natural numbers, of any length
`k ≥ 0`. Then `L` is countably infinite.

In Lean: `L` is the type `List ℕ`. -/
@[book "prop:card-finite-sequences"]
theorem card_finite_sequences : IsCountablyInfinite (List ℕ) :=
  (isCountablyInfinite_iff _).2 ⟨inferInstance, inferInstance⟩

/-! ### The diagonal argument -/

/-- A set is uncountable if it is not countable. -/
@[book "def:uncountable"]
def IsUncountable (α : Type u) : Prop :=
  ¬ IsCountableSet α

theorem isUncountable_iff (α : Type u) : IsUncountable α ↔ Uncountable α := by
  rw [IsUncountable, isCountableSet_iff, not_countable_iff]

/-- The set `{0, 1}^ℕ` of all sequences of 0s and 1s is uncountable.

In Lean: a sequence of 0s and 1s is a `Sequence Bool` of Chapter 5, with `false` and `true` for
0 and 1. -/
@[book "thm:cantor-diagonal"]
theorem cantor_diagonal : IsUncountable (Sequence Bool) := by
  intro h
  rcases (countable_iff_injection _).2.1 h with h | ⟨f, hf⟩
  · exact h.false (fun _ => false)
  · obtain ⟨k, hk⟩ := hf (fun n => !f n n)
    have h' := congrFun hk k
    simp at h'

/-- The indicator function `χ_S : ℕ → {0, 1}` of a set `S ⊆ ℕ`: `χ_S(n) = 1` if `n ∈ S`, and
`χ_S(n) = 0` otherwise. -/
noncomputable def cardIndicator (S : Set ℕ) : Sequence Bool := by
  classical
  exact fun n => decide (n ∈ S)

theorem cardIndicator_apply (S : Set ℕ) (n : ℕ) : cardIndicator S n = true ↔ n ∈ S := by
  simp [cardIndicator]

/-- The function `S ↦ χ_S` is a bijection from `𝒫(ℕ)` to `{0, 1}^ℕ`. Hence `𝒫(ℕ)` is
uncountable.

In Lean: `𝒫(ℕ)` is the type `Set ℕ`. -/
@[book "cor:card-power-nat-uncountable"]
theorem card_power_nat_uncountable :
    IsBijective cardIndicator ∧ IsUncountable (Set ℕ) := by
  have hbij : IsBijective cardIndicator := by
    constructor
    · intro S T h
      ext n
      rw [← cardIndicator_apply, ← cardIndicator_apply, h]
    · intro s
      refine ⟨{n | s n = true}, ?_⟩
      funext n
      rw [Bool.eq_iff_iff, cardIndicator_apply]
      rfl
  refine ⟨hbij, fun h => cantor_diagonal ?_⟩
  exact card_image_countable h hbij.2

/-! ### Cantor's theorem -/

/-- Let `A` be a set. No function `f : A → 𝒫(A)` is surjective.

In Lean: `𝒫(A)` is the type `Set α`, and this is Mathlib's `Function.cantor_surjective`. -/
@[book "thm:cantor-power-set"]
theorem cantor_power_set (f : α → Set α) : ¬ IsSurjective f :=
  Function.cantor_surjective f

/-- We write `A ≼ B` if there is an injective function `A → B`, and we say that `A` is at most as
large as `B`. -/
@[book "def:card-at-most"]
def CardLe (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, IsInjective f

/-- We write `A ≺ B` if `A ≼ B` and `A ≉ B`, and say that `A` is smaller than `B`. -/
@[book "def:card-at-most"]
def CardLt (α : Type u) (β : Type v) : Prop :=
  CardLe α β ∧ ¬ Equinumerous α β

theorem cardLe_iff (α : Type u) (β : Type v) : CardLe α β ↔ Nonempty (α ↪ β) :=
  ⟨fun ⟨f, hf⟩ => ⟨⟨f, hf⟩⟩, fun ⟨e⟩ => ⟨e, e.injective⟩⟩

/-- For each set `A`, `A ≺ 𝒫(A)`. -/
@[book "cor:card-power-larger"]
theorem card_power_larger (α : Type u) : CardLt α (Set α) := by
  refine ⟨⟨fun a => {a}, Set.singleton_injective⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact cantor_power_set f hf.2

/-! ### The Schröder-Bernstein theorem -/

/-- Let `A` and `B` be sets. If there are injective functions `f : A → B` and `g : B → A`, then
`A ≈ B`. In symbols: `A ≼ B` and `B ≼ A` imply `A ≈ B`.

In Lean: Mathlib's `Function.Embedding.schroeder_bernstein`. -/
@[book "thm:schroeder-bernstein"]
theorem schroeder_bernstein (h₁ : CardLe α β) (h₂ : CardLe β α) : Equinumerous α β := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact Function.Embedding.schroeder_bernstein hf hg

end Math3.F1
