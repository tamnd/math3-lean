/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Types

/-!
# F8 Chapter 7: saturated models

This module has the saturated models of Section 7.5 of the volume F8.

* The definitions, `MtypIsKSaturated` and `MtypIsSaturated`.
* A saturated model realizes the types in many variables, `mtyp_one_variable`.

The relation `MtypSame L a b` says that two families `a : P → M` and `b : P → N` have the same type
over the empty set. A partial elementary map is the same thing as such a pair of families, and the
families are easier to extend.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂ w₃

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
  {P : Type w₁}

/-! ### The definitions -/

/-- **Saturated model.** "Let `κ` be an infinite cardinal and `𝔐` an `𝓛`-structure. 1. `𝔐` is
*`κ`-saturated* if for each `A ⊆ M` with `|A| < κ`, each `p ∈ S₁(A)` is realized in `𝔐`."

In Lean: the definition is for any cardinal `κ`, and the theorems have the assumption `ℵ₀ ≤ κ` when
they need it.

Partial: This declaration is part 1. Part 2, the saturated models, is `MtypIsSaturated`. -/
@[book "def:mtyp-saturated"]
def MtypIsKSaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] (κ : Cardinal.{w}) :
    Prop :=
  ∀ A : Set M, #A < κ → ∀ p : Set (L.Formula (A ⊕ Fin 1)),
    MtypIsComplete (Subtype.val : A → M) p → MtypIsRealized (Subtype.val : A → M) p

/-- **Saturated model.** "2. `𝔐` is a **saturated model** if for each `A ⊆ M` with `|A| < |M|`, each
`p ∈ S₁(A)` is realized in `𝔐`."

Partial: This declaration is part 2. Part 1, the `κ`-saturated models, is `MtypIsKSaturated`. -/
@[book "def:mtyp-saturated"]
def MtypIsSaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  MtypIsKSaturated L M #M

theorem MtypIsKSaturated.mono {κ κ' : Cardinal.{w}} (h : MtypIsKSaturated L M κ) (hκ : κ' ≤ κ) :
    MtypIsKSaturated L M κ' :=
  fun A hA => h A (hA.trans_le hκ)

/-- A `κ`-saturated model realizes each partial type in one variable over a family of parameters
with fewer than `κ` values. -/
theorem MtypIsKSaturated.family [Nonempty M] {κ : Cardinal.{w}} (h : MtypIsKSaturated L M κ)
    (c : P → M) (hc : #(Set.range c) < κ) {p : Set (L.Formula (P ⊕ Fin 1))}
    (hp : MtypIsPartial c p) : MtypIsRealized c p := by
  obtain ⟨q, hpq, hq⟩ := hp.exists_complete
  choose s hs using fun a : Set.range c => a.2
  obtain ⟨b, hb⟩ := h (Set.range c) hc _ (hq.reindex hs)
  exact ⟨b, fun φ hφ => hq.realizes_reindex hs Subtype.range_coe.ge hb φ (hpq hφ)⟩

/-! ### Families with the same type -/

/-- Two families of elements have the same type over the empty set. -/
def MtypSame (L : Language.{u, v}) {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {P : Type w₁} (a : P → M) (b : P → N) : Prop :=
  ∀ φ : L.Formula P, φ.Realize a ↔ φ.Realize b

theorem MtypSame.symm {a : P → M} {b : P → N} (h : MtypSame L a b) : MtypSame L b a :=
  fun φ => (h φ).symm

theorem MtypSame.trans {K : Type w₃} [L.Structure K] {a : P → M} {b : P → N} {d : P → K}
    (h : MtypSame L a b) (h' : MtypSame L b d) : MtypSame L a d :=
  fun φ => (h φ).trans (h' φ)

theorem MtypSame.comp {Q : Type w₂} {a : P → M} {b : P → N} (h : MtypSame L a b) (g : Q → P) :
    MtypSame L (a ∘ g) (b ∘ g) := fun φ => by
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact h _

theorem mtyp_same_embedding (f : M ↪ₑ[L] N) (a : P → M) : MtypSame L (f ∘ a) a :=
  fun φ => f.map_formula φ a

theorem mtyp_same_iff_tp {Q : Type w₂} {c : P → M} {d : P → N} {a : Q → M} {b : Q → N} :
    MtypSame L (Sum.elim c a) (Sum.elim d b) ↔ mtypTp L c a = mtypTp L d b :=
  ⟨fun h => Set.ext h, fun h φ => Set.ext_iff.1 h φ⟩

/-- One more element, with a saturated target. -/
theorem MtypIsKSaturated.same_one [Nonempty M] [Nonempty N] {κ : Cardinal.{w'}}
    (hN : MtypIsKSaturated L N κ) {a : P → M} {b : P → N} (h : MtypSame L a b)
    (hb : #(Set.range b) < κ) (x : Fin 1 → M) :
    ∃ y : Fin 1 → N, MtypSame L (Sum.elim a x) (Sum.elim b y) := by
  have h1 := (mtyp_complete_congr h _).1 (mtyp_tp_complete a x)
  obtain ⟨y, hy⟩ := hN.family b hb h1.1
  exact ⟨y, mtyp_same_iff_tp.2 (h1.realizes_iff.1 hy).symm⟩

/-- A finite number of new elements, with a saturated target. -/
theorem MtypIsKSaturated.same_fin [Nonempty M] [Nonempty N] {κ : Cardinal.{w'}} (hκ : ℵ₀ ≤ κ)
    (hN : MtypIsKSaturated L N κ) {a : P → M} {b : P → N} (h : MtypSame L a b)
    (hb : #(Set.range b) < κ) (n : ℕ) (x : Fin n → M) :
    ∃ y : Fin n → N, MtypSame L (Sum.elim a x) (Sum.elim b y) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have h1 := h.comp (Sum.elim id Fin.elim0 : P ⊕ Fin 0 → P)
    have h2 : a ∘ (Sum.elim id Fin.elim0 : P ⊕ Fin 0 → P) = Sum.elim a x :=
      funext (Sum.rec (fun _ => rfl) fun i => i.elim0)
    have h3 : b ∘ (Sum.elim id Fin.elim0 : P ⊕ Fin 0 → P) = Sum.elim b Fin.elim0 :=
      funext (Sum.rec (fun _ => rfl) fun i => i.elim0)
    rwa [h2, h3] at h1
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih fun i => x i.castSucc
    have h1 : #(Set.range (Sum.elim b y)) < κ := by
      rw [Set.Sum.elim_range]
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hb
        ((Cardinal.lt_aleph0_of_finite _).trans_le hκ))
    obtain ⟨z, hz⟩ := hN.same_one hy h1 fun _ => x (Fin.last n)
    let g : P ⊕ Fin (n + 1) → (P ⊕ Fin n) ⊕ Fin 1 :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (Sum.inr 0) fun i => Sum.inl (Sum.inr i))
    refine ⟨Fin.snoc y (z 0), ?_⟩
    have h2 := hz.comp g
    have h3 : Sum.elim (Sum.elim a fun i => x (Fin.castSucc i)) (fun _ => x (Fin.last n)) ∘ g =
        Sum.elim a x := by
      funext s
      rcases s with s | s
      · rfl
      · induction s using Fin.lastCases <;> simp [g]
    have h4 : Sum.elim (Sum.elim b y) z ∘ g = Sum.elim b (Fin.snoc y (z 0)) := by
      funext s
      rcases s with s | s
      · rfl
      · induction s using Fin.lastCases <;> simp [g]
    rwa [h3, h4] at h2

/-- A `κ`-saturated model realizes each partial type in finitely many variables over a family of
parameters with fewer than `κ` values. -/
theorem MtypIsKSaturated.family_fin [Nonempty M] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (h : MtypIsKSaturated L M κ) (c : P → M) (hc : #(Set.range c) < κ) {n : ℕ}
    {p : Set (L.Formula (P ⊕ Fin n))} (hp : MtypIsPartial c p) : MtypIsRealized c p := by
  obtain ⟨K, iK, f, b, hb⟩ := (mtyp_realize c p).out 1 3 |>.1 hp
  have : Nonempty K := ⟨f (Classical.arbitrary M)⟩
  obtain ⟨y, hy⟩ := h.same_fin hκ (mtyp_same_embedding f c) hc n b
  exact ⟨y, fun φ hφ => (hy φ).1 (hb φ hφ)⟩

/-- **From one variable to many.** "Let `𝔐` be `κ`-saturated and `A ⊆ M` with `|A| < κ`. Then for
each `n ≥ 1`: 1. each `p ∈ Sₙ(A)` is realized in `𝔐`; 2. each partial type over `A` in `n` variables
is realized in `𝔐`."

In Lean: the number of variables can also be `0`. -/
@[book "lem:mtyp-one-variable"]
theorem mtyp_one_variable [Nonempty M] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (h : MtypIsKSaturated L M κ) (A : Set M) (hA : #A < κ) (n : ℕ)
    (p : Set (L.Formula (A ⊕ Fin n))) :
    (MtypIsComplete (Subtype.val : A → M) p → MtypIsRealized (Subtype.val : A → M) p) ∧
    (MtypIsPartial (Subtype.val : A → M) p → MtypIsRealized (Subtype.val : A → M) p) := by
  have h1 : MtypIsPartial (Subtype.val : A → M) p → MtypIsRealized (Subtype.val : A → M) p :=
    h.family_fin hκ _ (by rwa [Subtype.range_coe])
  exact ⟨fun h2 => h1 h2.1, h1⟩

end Math3.F8
