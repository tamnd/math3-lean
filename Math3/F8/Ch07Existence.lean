/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Saturated
import Math3.F8.Ch07Tower

/-!
# F8 Chapter 7: saturated elementary extensions

This module has the existence of saturated models, in Section 7.5 of the volume F8.

* A structure with at most `2 ^ κ` elements has a `κ⁺`-saturated elementary extension with at most
  `2 ^ κ` elements, `mtyp_saturated_exists`.
* Each structure has a `κ`-saturated elementary extension, and under `2 ^ κ = κ⁺` there are
  saturated ones, `mtyp_saturated_extension` and `mtyp_saturated_size`.

The construction is a chain of the length `κ⁺`, `mtyp_long_chain`. The lemma `mtyp_chain_saturated`
says that the union of such a chain is `κ⁺`-saturated when each step realizes the types over the
small sets of the step before.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

variable {L : Language.{u, v}}

/-! ### Steps that realize types -/

section Step

variable {A : Type w} [L.Structure A] {B : Type w'} [L.Structure B]

theorem MtypIsRealized.map (f : A ↪ₑ[L] B) {P : Type w₁} {α : Type w₂} {c : P → A}
    {p : Set (L.Formula (P ⊕ α))} (h : MtypIsRealized c p) : MtypIsRealized (f ∘ c) p := by
  obtain ⟨b, hb⟩ := h
  refine ⟨f ∘ b, fun φ hφ => ?_⟩
  rw [← Sum.comp_elim]
  exact (f.map_formula φ _).2 (hb φ hφ)

/-- The elementary extension realizes each complete type in one variable over each set of the small
structure that has at most `κ` elements. -/
def MtypRealizesAll (κ : Cardinal.{w}) (f : A ↪ₑ[L] B) : Prop :=
  ∀ X : Set A, #X ≤ κ → ∀ p : Set (L.Formula (X ⊕ Fin 1)),
    MtypIsComplete (Subtype.val : X → A) p → MtypIsRealized (f ∘ (Subtype.val : X → A)) p

theorem MtypRealizesAll.comp {C : Type w₁} [L.Structure C] {κ : Cardinal.{w}} {f : A ↪ₑ[L] B}
    (h : MtypRealizesAll κ f) (g : B ↪ₑ[L] C) : MtypRealizesAll κ (g.comp f) :=
  fun X hX p hp => (h X hX p hp).map g

theorem MtypRealizesAll.family [Nonempty A] {κ : Cardinal.{w}} {f : A ↪ₑ[L] B}
    (h : MtypRealizesAll κ f) {P : Type w₁} (c : P → A) (hc : #(Set.range c) ≤ κ)
    {p : Set (L.Formula (P ⊕ Fin 1))} (hp : MtypIsPartial c p) : MtypIsRealized (f ∘ c) p := by
  have : Nonempty B := ⟨f (Classical.arbitrary A)⟩
  obtain ⟨q, hpq, hq⟩ := hp.exists_complete
  choose s hs using fun a : Set.range c => a.2
  obtain ⟨b, hb⟩ := h (Set.range c) hc _ (hq.reindex hs)
  have hq' : MtypIsComplete (f ∘ c) q := (mtyp_complete_congr (mtyp_same_embedding f c) q).2 hq
  refine ⟨b, fun φ hφ => hq'.realizes_reindex (d := f ∘ Subtype.val) (s := s)
    (fun a => congrArg f (hs a)) ?_ hb φ (hpq hφ)⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨c x, x, rfl⟩, rfl⟩

end Step

/-! ### Chains of the length `κ⁺` -/

section Chain

variable {κ : Cardinal.{w}}

/-- At most `κ` members of a well-order of the type `κ⁺` have a strict upper bound. -/
theorem mtyp_bounded (hκ : ℵ₀ ≤ κ) {J : Type w₁}
    (hJ : Cardinal.lift.{w} #J ≤ Cardinal.lift.{w₁} κ) (s : J → (Order.succ κ).ord.ToType) :
    ∃ i, ∀ j, s j < i := by
  by_contra hn
  push Not at hn
  have h1 : (Set.univ : Set (Order.succ κ).ord.ToType) ⊆ ⋃ r : Set.range s, Set.Iic r.1 :=
    fun i _ => by
      obtain ⟨j, hj⟩ := hn i
      exact Set.mem_iUnion.2 ⟨⟨s j, j, rfl⟩, hj⟩
  have h2 : ∀ r : Set.range s, #(Set.Iic r.1) ≤ κ := fun r => by
    rw [← Set.insert_Iio]
    refine Cardinal.mk_insert_le.trans (Cardinal.add_le_of_le hκ ?_ (one_lt_aleph0.le.trans hκ))
    have h3 : #(Set.Iio r.1) < #(Order.succ κ).ord.ToType := Cardinal.mk_Iio_lt _ (by
      rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at h3
    exact Order.lt_succ_iff.1 h3
  have h4 : #(Set.range s) ≤ κ :=
    Cardinal.lift_le.1 (Cardinal.mk_range_le_lift.trans hJ)
  have h5 := (Cardinal.mk_le_mk_of_subset h1).trans (Cardinal.mk_iUnion_le _)
  rw [Cardinal.mk_univ, Cardinal.mk_ord_toType] at h5
  have h6 : Order.succ κ ≤ κ :=
    h5.trans ((mul_le_mul' h4 (ciSup_le' h2)).trans (Cardinal.mul_eq_self hκ).le)
  exact (Order.lt_succ κ).not_ge h6

variable {N : Type w} [L.Structure N] {G : (Order.succ κ).ord.ToType → Type w}
  [∀ i, L.Structure (G i)]

/-- A family of at most `κ` elements of the union of the chain comes from one member. -/
theorem mtyp_chain_lift (hκ : ℵ₀ ≤ κ) (ι : ∀ i, G i ↪ₑ[L] N) (hcov : ∀ x, ∃ i a, ι i a = x)
    (hmono : ∀ i k, i < k → Set.range (ι i) ⊆ Set.range (ι k)) {J : Type w₁} (c : J → N)
    (hJ : Cardinal.lift.{w} #(Set.range c) ≤ Cardinal.lift.{w} κ) :
    ∃ i, ∃ c' : J → G i, ∀ j, ι i (c' j) = c j := by
  choose s a ha using hcov
  obtain ⟨i, hi⟩ := mtyp_bounded hκ hJ fun x => s x.1
  choose d hd using fun j => hmono _ i (hi ⟨c j, j, rfl⟩) ⟨a (c j), rfl⟩
  exact ⟨i, d, fun j => (hd j).trans (ha _)⟩

/-- The union of a chain of the length `κ⁺` is `κ⁺`-saturated, when each step realizes the types
over the sets with at most `κ` elements. -/
theorem mtyp_chain_saturated (hκ : ℵ₀ ≤ κ) (hne : ∀ i, Nonempty (G i)) (ι : ∀ i, G i ↪ₑ[L] N)
    (hcov : ∀ x, ∃ i a, ι i a = x)
    (hQ : ∀ i k, i < k → ∃ f : G i ↪ₑ[L] G k, (∀ a, ι k (f a) = ι i a) ∧ MtypRealizesAll κ f) :
    MtypIsKSaturated L N (Order.succ κ) := by
  intro A hA p hp
  have hmono : ∀ i k, i < k → Set.range (ι i) ⊆ Set.range (ι k) := fun i k hik => by
    obtain ⟨f, hf, -⟩ := hQ i k hik
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, hf a⟩
  have hA' : #(Set.range (Subtype.val : A → N)) ≤ κ := by
    rw [Subtype.range_coe]
    exact Order.lt_succ_iff.1 hA
  obtain ⟨i, c, hc⟩ := mtyp_chain_lift hκ ι hcov hmono (Subtype.val : A → N)
    (Cardinal.lift_le.2 hA')
  have hc' : ι i ∘ c = Subtype.val := funext hc
  obtain ⟨k, hk⟩ := mtyp_bounded hκ (J := Unit) (by simpa using one_lt_aleph0.le.trans hκ)
    fun _ => i
  obtain ⟨f, hf, hQf⟩ := hQ i k (hk ())
  have := hne i
  have : Nonempty N := ⟨ι i (Classical.arbitrary _)⟩
  have hp' : MtypIsComplete c p := by
    refine (mtyp_complete_congr (mtyp_same_embedding (ι i) c) p).1 ?_
    rwa [hc']
  have h1 : #(Set.range c) ≤ κ := by
    refine le_trans ?_ (Order.lt_succ_iff.1 hA)
    exact Cardinal.mk_range_le
  have h2 := (hQf.family c h1 hp'.1).map (ι k)
  have h3 : ι k ∘ (f ∘ c) = Subtype.val := funext fun j => (hf _).trans (hc j)
  rwa [h3] at h2

end Chain

/-! ### Existence -/

/-- One step of the chain: an elementary extension that realizes all types over the sets with at
most `κ` elements. -/
theorem mtyp_realizes_all_step {A : Type (max u v w)} [L.Structure A] [Nonempty A]
    {κ : Cardinal.{max u v w}} (hL : Cardinal.lift.{w} (mstrSize L) ≤ κ) (hA : #A ≤ 2 ^ κ) :
    ∃ (B : Type (max u v w)) (_ : L.Structure B) (f : A ↪ₑ[L] B), #B ≤ 2 ^ κ ∧
      MtypRealizesAll κ f := by
  have hκ : ℵ₀ ≤ κ := (Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans hL
  have hκ2 : ℵ₀ ≤ 2 ^ κ := hκ.trans (Cardinal.cantor κ).le
  let ι : Type (max u v w) := Σ X : {X : Set A // #X ≤ κ},
    {p : Set (L.Formula (X.1 ⊕ Fin 1)) // MtypIsComplete (Subtype.val : X.1 → A) p}
  obtain ⟨B, iB, f, hf, hB⟩ := mtyp_realize_all.{u, v, max u v w, max u v w, max u v w}
    (ι := ι) (n := fun _ => 1) (fun i => (Subtype.val : i.1.1 → A)) (fun i => i.2.1)
    fun i => i.2.2.1
  refine ⟨B, iB, f, ?_, fun X hX p hp => hf ⟨⟨X, hX⟩, p, hp⟩⟩
  have h1 : #{X : Set A // #X ≤ κ} ≤ 2 ^ κ := by
    refine (Cardinal.mk_bounded_set_le A κ).trans ?_
    refine (Cardinal.power_le_power_right (max_le hA hκ2)).trans ?_
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  have h2 : ∀ X : {X : Set A // #X ≤ κ},
      #{p : Set (L.Formula (X.1 ⊕ Fin 1)) // MtypIsComplete (Subtype.val : X.1 → A) p} ≤
        2 ^ κ := fun X => by
    refine (Cardinal.mk_subtype_le _).trans ?_
    rw [Cardinal.mk_set]
    refine Cardinal.power_le_power_left two_ne_zero ?_
    have h3 : #(L.Formula (X.1 ⊕ Fin 1)) ≤ #(Σ n, L.BoundedFormula (X.1 ⊕ Fin 1) n) :=
      Cardinal.mk_le_of_injective
        (f := fun φ : L.Formula (X.1 ⊕ Fin 1) => (⟨0, φ⟩ : Σ n, L.BoundedFormula (X.1 ⊕ Fin 1) n))
        fun φ ψ h => eq_of_heq (Sigma.mk.inj h).2
    refine h3.trans (BoundedFormula.card_le.trans (max_le hκ (Cardinal.add_le_of_le hκ ?_ ?_)))
    · have h4 : #(X.1 ⊕ Fin 1) ≤ κ := by
        rw [Cardinal.mk_sum]
        refine Cardinal.add_le_of_le hκ (by simpa using X.2) ?_
        simpa using one_lt_aleph0.le.trans hκ
      exact (Cardinal.lift_id'.{max u v, w} _).le.trans h4
    · refine le_trans ?_ hL
      have h5 := Cardinal.lift_le.{w}.2 (le_max_right ℵ₀ L.card)
      exact (congrFun Cardinal.lift_umax.{max u v, w} L.card).le.trans h5
  have h6 : #ι ≤ 2 ^ κ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ _ h2).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' h1 le_rfl).trans (Cardinal.mul_eq_self hκ2).le
  refine hB.trans (Cardinal.add_le_of_le hκ2 (Cardinal.add_le_of_le hκ2 ?_ ?_) ?_)
  · simpa using hA
  · refine le_trans ?_ (hL.trans (Cardinal.cantor κ).le)
    exact (congrFun Cardinal.lift_umax.{max u v, w} (mstrSize L)).le
  · simpa using h6

theorem mtyp_saturated_exists_aux {M : Type (max u v w)} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{max u v w}} (hL : Cardinal.lift.{w} (mstrSize L) ≤ κ) (hM : #M ≤ 2 ^ κ) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      MtypIsKSaturated L N (Order.succ κ) ∧ #N ≤ 2 ^ κ := by
  have hκ : ℵ₀ ≤ κ := (Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans hL
  have hκ2 : ℵ₀ ≤ 2 ^ κ := hκ.trans (Cardinal.cantor κ).le
  have hI : #(Order.succ κ).ord.ToType = Order.succ κ := Cardinal.mk_ord_toType _
  have : Nonempty (Order.succ κ).ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, hI]
    exact (Cardinal.succ_pos κ).ne'
  obtain ⟨N, iN, G, iG, ι, j, hN, -, hne, -, hcov, hQ⟩ := mtyp_long_chain (L := L)
    (Cardinal.isRegular_succ hκ2) (fun A B _ _ f => MtypRealizesAll κ f)
    (fun A B C _ _ _ f g h => h.comp g)
    (fun A _ _ hA => by
      obtain ⟨B, iB, f, hB, hf⟩ := mtyp_realizes_all_step.{u, v, w} hL (Order.lt_succ_iff.1 hA)
      exact ⟨B, iB, f, Order.lt_succ_iff.2 hB, hf⟩)
    M (Order.lt_succ_iff.2 hM) (Order.succ κ).ord.ToType (by
      rw [hI]
      exact Order.succ_lt_succ (Cardinal.cantor κ))
  exact ⟨N, iN, j, mtyp_chain_saturated hκ hne ι hcov hQ, Order.lt_succ_iff.1 hN⟩

/-- **Saturated elementary extensions.** "Let `κ ≥ |𝓛|` be a cardinal, and `𝔐` an `𝓛`-structure with
`|M| ≤ 2^κ`. Then `𝔐` has a `κ⁺`-saturated elementary extension `𝔑` with `|N| ≤ 2^κ`."

In Lean: `mstrSize L` is the size of the language, which is infinite. The structure `N` lives in a
universe that holds the language, the structure `M` and the cardinal `κ`, so the bounds have lifts
of cardinals. -/
@[book "thm:mtyp-saturated-exists"]
theorem mtyp_saturated_exists {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{max u v w w'}} (hL : Cardinal.lift.{max w w'} (mstrSize L) ≤ κ)
    (hM : Cardinal.lift.{max u v w'} #M ≤ 2 ^ κ) :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      MtypIsKSaturated L N (Order.succ κ) ∧ #N ≤ 2 ^ κ := by
  obtain ⟨K, iK, ⟨e⟩, hK⟩ := mtyp_shrink.{u, v, max u v w w', w} (L := L) (N := M)
    (κ := Cardinal.lift.{max u v w'} #M) (by simp)
  have : Nonempty K := ⟨e (Classical.arbitrary M)⟩
  have hK' : #K ≤ 2 ^ κ := by
    refine le_trans (le_of_eq ?_) hM
    rw [Cardinal.lift_id'.{w, max u v w'}] at hK
    rw [hK]
    exact congrFun Cardinal.lift_umax.{w, max u v w'} #M
  obtain ⟨N, iN, f, hN⟩ := mtyp_saturated_exists_aux.{u, v, max w w'} hL hK'
  exact ⟨N, iN, f.comp e.toElementaryEmbedding, hN⟩

/-- **Two consequences.** "1. For each structure `𝔐` and each infinite `κ`, `𝔐` has a `κ`-saturated
elementary extension."

In Lean: the extension lives in a universe that holds the language, the structure `M` and the
cardinal `κ`, so `κ` has a lift.

Partial: This declaration is part 1. Part 2, on saturated extensions of the size `κ⁺`, is
`mtyp_saturated_size`. -/
@[book "cor:mtyp-saturated-size"]
theorem mtyp_saturated_extension (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w'}) :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      MtypIsKSaturated L N (Cardinal.lift.{max u v w} κ) := by
  let μ : Cardinal.{max u v w w'} := Cardinal.lift.{max u v w'} #M +
    Cardinal.lift.{max w w'} (mstrSize L) + Cardinal.lift.{max u v w} κ
  obtain ⟨N, iN, f, hN, -⟩ := mtyp_saturated_exists.{u, v, w, w'} (L := L) (M := M) (κ := μ)
    ((self_le_add_left _ _).trans (self_le_add_right _ _))
    (((self_le_add_right _ _).trans (self_le_add_right _ _)).trans (Cardinal.cantor μ).le)
  exact ⟨N, iN, f, hN.mono ((self_le_add_left _ _).trans (Order.le_succ μ))⟩

/-- An infinite structure that is `κ`-saturated has at least `κ` elements. -/
theorem MtypIsKSaturated.le_card {N : Type w} [L.Structure N] [Infinite N] {κ : Cardinal.{w}}
    (h : MtypIsKSaturated L N κ) : κ ≤ #N := by
  by_contra hn
  rw [not_le] at hn
  let φ : N → L.Formula (N ⊕ Fin 1) := fun a =>
    ((Term.var (Sum.inr 0) : L.Term (N ⊕ Fin 1)).equal (Term.var (Sum.inl a))).not
  have hφ : ∀ a (b : Fin 1 → N), (φ a).Realize (Sum.elim id b) ↔ b 0 ≠ a := fun a b => by
    rw [Formula.realize_not, Formula.realize_equal]
    rfl
  obtain ⟨b, hb⟩ := h.family (id : N → N) (by rwa [Set.range_id, Cardinal.mk_univ])
    (p := Set.range φ) fun Γ hΓ hf => by
      obtain ⟨D, -, hD, hDe⟩ : ∃ D ⊆ (Set.univ : Set N), D.Finite ∧ φ '' D = Γ :=
        (Set.exists_subset_image_finite_and (p := fun t => t = Γ)).1
          ⟨Γ, by rwa [Set.image_univ], hf, rfl⟩
      obtain ⟨x, hx⟩ := hD.exists_notMem
      refine ⟨fun _ => x, fun ψ hψ => ?_⟩
      obtain ⟨a, ha, rfl⟩ := hDe.ge hψ
      exact (hφ a _).2 fun hxa => hx (hxa ▸ ha)
  exact (hφ (b 0) b).1 (hb _ ⟨b 0, rfl⟩) rfl

/-- **Two consequences.** "2. Let `κ ≥ |𝓛|` with `2^κ = κ⁺`. Each infinite structure `𝔐` with
`|M| ≤ κ⁺` has a saturated elementary extension of size `κ⁺`."

In Lean: the extension lives in a universe that holds the language, the structure `M` and the
cardinal `κ`, so the bounds have lifts of cardinals.

Partial: This declaration is part 2. Part 1, the `κ`-saturated extension of any structure, is
`mtyp_saturated_extension`. -/
@[book "cor:mtyp-saturated-size"]
theorem mtyp_saturated_size {M : Type w} [L.Structure M] [Infinite M]
    {κ : Cardinal.{max u v w w'}} (hL : Cardinal.lift.{max w w'} (mstrSize L) ≤ κ)
    (hκ : 2 ^ κ = Order.succ κ) (hM : Cardinal.lift.{max u v w'} #M ≤ Order.succ κ) :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      MtypIsSaturated L N ∧ #N = Order.succ κ := by
  obtain ⟨N, iN, f, hN, hc⟩ := mtyp_saturated_exists.{u, v, w, w'} hL (hM.trans hκ.ge)
  have : Infinite N := Infinite.of_injective f f.injective
  have h1 : #N = Order.succ κ := (hc.trans hκ.le).antisymm hN.le_card
  refine ⟨N, iN, f, ?_, h1⟩
  rw [MtypIsSaturated, h1]
  exact hN

end Math3.F8
