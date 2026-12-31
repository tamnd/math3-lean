/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Cuts
import Mathlib.Analysis.Real.Cardinality
import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# F8 Chapter 7: the real numbers are not saturated

The order of the real numbers is `ℵ₀`-saturated, like each dense linear order without endpoints. It
is not `ℵ₁`-saturated, since no real number is positive and below each `1/n`. The ordered field of
the real numbers is not even `ℵ₀`-saturated, since no real number is above each natural number.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe w w'

/-- A dense linear order without endpoints is `ℵ₀`-saturated. -/
theorem mtyp_dlo_aleph0_saturated (M : Type w) [LinearOrder M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [Nonempty M] : MtypIsKSaturated Language.order M ℵ₀ := by
  intro A hA p hp
  have : Finite A := Cardinal.lt_aleph0_iff_finite.1 hA
  obtain ⟨N, _, _, _, _, _, _, f, x, hx⟩ := mtyp_cut_realize hp
  have : Nonempty N := ‹Nonempty M›.map f
  have h1 : ∀ a b : A, (f ∘ Subtype.val) a ≤ (f ∘ Subtype.val) b ↔ (a : M) ≤ b :=
    ((mtyp_same_embedding f (Subtype.val : A → M)).sameQF).order
  obtain ⟨d, hd⟩ := mtyp_order_partner h1 (x 0)
  refine ⟨fun _ => d, hp.realizes_iff.2 ?_⟩
  rw [← hx]
  refine (mtyp_same_iff_tp.1 (mtyp_dlo_same (mtyp_order_cases h1 hd fun k => ?_))).symm
  rcases k with a | i
  · exact Or.inl ⟨a, rfl, rfl⟩
  · exact Or.inr ⟨congrArg x (Subsingleton.elim i 0), rfl⟩

/-- The structure `(ℝ, ≤)` in the language of orders. -/
local instance mtypRealOrder : Language.order.Structure ℝ :=
  orderStructure ℝ

local instance mtyp_real_ordered : Language.order.OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

/-- The order of the real numbers is not `ℵ₁`-saturated. -/
theorem mtyp_real_not_aleph1_saturated : ¬ MtypIsKSaturated Language.order ℝ ℵ₁ := by
  intro h
  -- The parameters are `0` and the numbers `1/n`.
  let e : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  let S : Set ℕ := {n | 0 < n}
  have hpos : ∀ n ∈ S, 0 < e n := fun n hn => inv_pos.2 (Nat.cast_pos.2 hn)
  have hp : MtypIsPartial e (insert (mtypAbove 0) (mtypBelow '' S)) := by
    intro Γ hΓ hf
    have h1 : Γ \ {mtypAbove 0} ⊆ mtypBelow '' S := fun φ hφ =>
      (hΓ hφ.1).resolve_left hφ.2
    obtain ⟨t, ht, htf, h2⟩ := (Set.exists_subset_image_finite_and
      (p := fun t => t = Γ \ {mtypAbove 0})).1 ⟨_, h1, hf.subset Set.sdiff_subset, rfl⟩
    obtain ⟨m, hm⟩ := htf.bddAbove
    refine ⟨fun _ => e (m + 1), fun φ hφ => ?_⟩
    by_cases h3 : φ = mtypAbove 0
    · rw [h3]
      refine (mtyp_realize_above e _ 0).2 ?_
      change ((0 : ℕ) : ℝ)⁻¹ < e (m + 1)
      rw [Nat.cast_zero, inv_zero]
      exact hpos _ (Nat.succ_pos m)
    · obtain ⟨n, hn, rfl⟩ : φ ∈ mtypBelow '' t := h2.ge ⟨hφ, h3⟩
      refine (mtyp_realize_below e _ n).2 ?_
      have h4 : (0 : ℝ) < n := Nat.cast_pos.2 (ht hn)
      exact inv_strictAnti₀ h4 (Nat.cast_lt.2 (Nat.lt_succ_of_le (hm hn)))
  have hc : #(Set.range e) < ℵ₁ :=
    Cardinal.lt_aleph_one_iff.2 (Set.countable_range e).le_aleph0
  obtain ⟨x, hx⟩ := h.family e hc hp
  have h1 : 0 < x 0 := by
    have h2 := (mtyp_realize_above e x 0).1 (hx _ (Set.mem_insert _ _))
    change ((0 : ℕ) : ℝ)⁻¹ < x 0 at h2
    rwa [Nat.cast_zero, inv_zero] at h2
  obtain ⟨n, hn⟩ := exists_nat_gt (x 0)⁻¹
  have h3 : (0 : ℝ) < n := (inv_pos.2 h1).trans hn
  have h4 := (mtyp_realize_below e x n).1
    (hx _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (Nat.cast_pos.1 h3))))
  exact lt_asymm h4 (inv_lt_of_inv_lt₀ h1 hn)

/-! ### The ordered field of the real numbers -/

/-- The language `{0, 1, +, -, ·, ≤}` of ordered rings. -/
abbrev mtypOrderedRing : Language :=
  Language.ring.sum Language.order

/-- An ordered ring as a structure in the language of ordered rings. -/
@[instance_reducible]
def mtypOrderedRingStructure (R : Type w) [Ring R] [LE R] : mtypOrderedRing.Structure R :=
  let _ : Language.ring.Structure R := (Ring.compatibleRingOfRing R).toStructure
  let _ : Language.order.Structure R := orderStructure R
  inferInstanceAs ((Language.ring.sum Language.order).Structure R)

/-- The term `1 + ... + 1` with `n` summands. -/
def mtypNat {α : Type w} : ℕ → Language.ring.Term α
  | 0 => 0
  | n + 1 => mtypNat n + 1

theorem mtyp_realize_nat {α : Type w} {R : Type w'} [Ring R] [Ring.CompatibleRing R] (v : α → R)
    (n : ℕ) : (mtypNat n).realize v = (n : R) := by
  induction n with
  | zero => exact (Ring.realize_zero v).trans Nat.cast_zero.symm
  | succ n ih =>
    rw [mtypNat, Ring.realize_add, Ring.realize_one, ih, Nat.cast_succ]

/-- The formula `n < x` for a natural number `n`. -/
def mtypAboveNat (n : ℕ) : mtypOrderedRing.Formula (Empty ⊕ Fin 1) :=
  Term.lt (n := 0) ((LHom.sumInl : Language.ring →ᴸ mtypOrderedRing).onTerm (mtypNat n))
    (Term.var (Sum.inl (Sum.inr 0)))

/-- The ordered field of the real numbers is not `ℵ₀`-saturated. -/
theorem mtyp_real_field_not_saturated :
    ¬ @MtypIsKSaturated mtypOrderedRing ℝ (mtypOrderedRingStructure ℝ) ℵ₀ := by
  let _ : Ring.CompatibleRing ℝ := Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := orderStructure ℝ
  have : mtypOrderedRing.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩
  intro h
  change MtypIsKSaturated mtypOrderedRing ℝ ℵ₀ at h
  have key : ∀ (n : ℕ) (x : Fin 1 → ℝ),
      (mtypAboveNat n).Realize (Sum.elim (Empty.elim : Empty → ℝ) x) ↔ (n : ℝ) < x 0 := by
    intro n x
    refine Term.realize_lt.trans ?_
    rw [LHom.realize_onTerm, mtyp_realize_nat]
    rfl
  have hp : MtypIsPartial (Empty.elim : Empty → ℝ) (mtypAboveNat '' Set.univ) := by
    intro Γ hΓ hf
    obtain ⟨t, -, htf, rfl⟩ := (Set.exists_subset_image_finite_and (p := fun t => t = Γ)).1
      ⟨Γ, hΓ, hf, rfl⟩
    obtain ⟨m, hm⟩ := htf.bddAbove
    refine ⟨fun _ => (m + 1 : ℕ), ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (key n _).2 (Nat.cast_lt.2 (Nat.lt_succ_of_le (hm hn)))
  have hc : #(Set.range (Empty.elim : Empty → ℝ)) < ℵ₀ :=
    Cardinal.lt_aleph0_iff_finite.2 inferInstance
  obtain ⟨x, hx⟩ := h.family _ hc hp
  obtain ⟨n, hn⟩ := exists_nat_gt (x 0)
  exact lt_asymm hn ((key n x).1 (hx _ (Set.mem_image_of_mem _ (Set.mem_univ n))))

/-- **The real numbers are not saturated.** "1. The order `(ℝ, <)` is `ℵ₀`-saturated and not
`ℵ₁`-saturated, so it is not saturated. 2. The ordered field `ℝ` is not `ℵ₀`-saturated."

In Lean: the language of orders has the relation `≤`, and `ℝ` has the structure in which this
relation is the order of `ℝ`. The language of ordered rings has the symbols
`0`, `1`, `+`, `-`, `·` and `≤`. -/
@[book "prop:mtyp-real-not-saturated"]
theorem mtyp_real_not_saturated :
    (MtypIsKSaturated Language.order ℝ ℵ₀ ∧ ¬ MtypIsKSaturated Language.order ℝ ℵ₁ ∧
      ¬ MtypIsSaturated Language.order ℝ) ∧
    ¬ @MtypIsKSaturated mtypOrderedRing ℝ (mtypOrderedRingStructure ℝ) ℵ₀ := by
  refine ⟨⟨mtyp_dlo_aleph0_saturated ℝ, mtyp_real_not_aleph1_saturated, fun h => ?_⟩,
    mtyp_real_field_not_saturated⟩
  refine mtyp_real_not_aleph1_saturated (h.mono ?_)
  rw [Cardinal.mk_real]
  exact Cardinal.aleph_one_le_continuum

end Math3.F8
