/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Math3.A7.Ch01PrimeSpectrum

/-!
# A7 Chapter 10: Valuation rings, discrete valuation rings and Dedekind domains

The statements of Chapter 10 of A7 Commutative Algebra. A valuation ring of a field `K` is Mathlib's
`ValuationSubring K`, a discrete valuation ring is `IsDiscreteValuationRing`, a Dedekind domain is
`IsDedekindDomain`, and a fractional ideal is `FractionalIdeal`. A valuation of the book is
`DedeValuation`, which is Mathlib's `AddValuation` with values in an ordered abelian group with the
element `∞` added.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

universe u v w

/-! ### Valuation rings -/

/-- Let `K` be a field. A subring `V` of `K` is a valuation ring of `K` when for each nonzero `α` in
`K` at least one of `α`, `α⁻¹` lies in `V`.

In Lean: Mathlib's `ValuationSubring K`. Its condition also covers `α = 0`, which lies in each
subring; see `dede_valuation_ring_iff`. -/
@[book "def:dede-valuation-ring"]
abbrev DedeValuationRing (K : Type u) [Field K] : Type u := ValuationSubring K

/-- A subring `V` of a field is a valuation ring exactly when it has the property of the book. -/
theorem dede_valuation_ring_iff {K : Type u} [Field K] (V : Subring K) :
    (∃ W : DedeValuationRing K, W.toSubring = V) ↔ ∀ α : K, α ≠ 0 → α ∈ V ∨ α⁻¹ ∈ V := by
  constructor
  · rintro ⟨W, rfl⟩ α -
    exact W.mem_or_inv_mem α
  · intro h
    refine ⟨ValuationSubring.ofSubring V fun x => ?_, rfl⟩
    by_cases hx : x = 0
    · exact Or.inl (hx ▸ V.zero_mem)
    · exact h x hx

/-- **Proposition (first properties).** Let `V` be a valuation ring of `K`.

1. For ideals `I` and `J` of `V`, `I ⊆ J` or `J ⊆ I`.
2. `V` is a local ring.
3. Every finitely generated ideal of `V` is principal.
4. `V` is integrally closed. -/
@[book "prop:dede-valuation-local"]
theorem dede_valuation_local {K : Type u} [Field K] (V : DedeValuationRing K) :
    (∀ I J : Ideal V, I ≤ J ∨ J ≤ I) ∧ IsLocalRing V ∧
      (∀ I : Ideal V, I.FG → I.IsPrincipal) ∧ IsIntegrallyClosed V :=
  ⟨fun I J => (ValuationRing.iff_ideal_total.mp inferInstance).total I J, inferInstance,
    fun I hI => IsBezout.isPrincipal_of_FG I hI, inferInstance⟩

/-! ### Valuations -/

/-- Let `K` be a field and `Γ` an ordered abelian group. A valuation on `K` with values in `Γ` is a
map `v : Kˣ → Γ` such that `v(α β) = v(α) + v(β)`, and `v(α + β) ≥ min(v(α), v(β))` if
`α + β ≠ 0`. We put `v(0) = ∞`, larger than every element of `Γ`.

In Lean: Mathlib's `AddValuation`, a map from `K` to `Γ` with the element `∞ = ⊤` added. The
restriction to `Kˣ` is `dedeVal`, the value group is `dedeValueGroup`, and a discrete valuation has
the property `DedeDiscrete`. `DedeValuation.mk'` makes a valuation from a map on `Kˣ`. -/
@[book "def:dede-valuation"]
abbrev DedeValuation (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : Type (max u v) :=
  AddValuation K (WithTop Γ)

section Valuation

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : DedeValuation K Γ)

/-- The value of a nonzero element of `K`, as an element of the group `Γ`. -/
noncomputable def dedeVal (α : Kˣ) : Γ :=
  (v (α : K)).untop ((AddValuation.ne_top_iff v).mpr α.ne_zero)

private theorem dede_coe_val (α : Kˣ) : ((dedeVal v α : Γ) : WithTop Γ) = v (α : K) :=
  WithTop.coe_untop _ _

private theorem dede_val_mul (α β : Kˣ) : dedeVal v (α * β) = dedeVal v α + dedeVal v β := by
  rw [← WithTop.coe_eq_coe, WithTop.coe_add, dede_coe_val, dede_coe_val, dede_coe_val,
    Units.val_mul, AddValuation.map_mul]

/-- The value group `v(Kˣ)` of a valuation `v`, a subgroup of `Γ`. -/
@[book "def:dede-valuation"]
noncomputable def dedeValueGroup : AddSubgroup Γ :=
  (AddMonoidHom.mk' (fun α : Additive Kˣ => dedeVal v α.toMul)
    fun α β => dede_val_mul v α.toMul β.toMul).range

private theorem dede_mem_valueGroup (γ : Γ) : γ ∈ dedeValueGroup v ↔ ∃ α : Kˣ, dedeVal v α = γ :=
  Iff.rfl

/-- A discrete valuation is a valuation with value group `ℤ`. -/
@[book "def:dede-valuation"]
def DedeDiscrete (v : DedeValuation K ℤ) : Prop := dedeValueGroup v = ⊤

/-- A map `Kˣ → Γ` with the two properties of the book gives a valuation. -/
noncomputable def DedeValuation.mk' (f : Kˣ → Γ) (hm : ∀ α β, f (α * β) = f α + f β)
    (ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ) : DedeValuation K Γ := by
  classical
  exact AddValuation.of (fun x => if h : x = 0 then ⊤ else (f (Units.mk0 x h) : WithTop Γ))
    (dite_eq_left rfl) (by
      have h1 : f 1 = 0 := by simpa using hm 1 1
      have h2 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
      rw [dite_eq_right one_ne_zero, h2, h1, WithTop.coe_zero])
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right hxy, ← WithTop.coe_min,
        WithTop.coe_le_coe]
      exact ha _ _ _ rfl)
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right (mul_ne_zero hx hy), ← WithTop.coe_add,
        ← hm]
      congr 2
      ext
      rfl)

private theorem dede_mk'_apply (f : Kˣ → Γ) (hm : ∀ α β, f (α * β) = f α + f β)
    (ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ) (α : Kˣ) :
    DedeValuation.mk' f hm ha (α : K) = f α := by
  classical
  rw [DedeValuation.mk', AddValuation.of_apply, dite_eq_right α.ne_zero]
  congr 2
  ext
  rfl

/-- The valuation ring `{α : v(α) ≥ 0}` of a valuation. -/
def dedeRing : DedeValuationRing K where
  carrier := { α | 0 ≤ v α }
  mul_mem' ha hb := by
    rw [Set.mem_ofPred_eq, AddValuation.map_mul]
    exact add_nonneg ha hb
  one_mem' := (AddValuation.map_one v).ge
  add_mem' ha hb := AddValuation.map_le_add v ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq, AddValuation.map_zero]
    exact le_top
  neg_mem' {a} ha := by
    change 0 ≤ v (-a)
    rw [AddValuation.map_neg]
    exact ha
  mem_or_inv_mem' α := by
    by_cases h : α = 0
    · refine Or.inl ?_
      rw [h, Set.mem_ofPred_eq, AddValuation.map_zero]
      exact le_top
    · have h1 := dede_val_mul v (Units.mk0 α h) (Units.mk0 α h)⁻¹
      have h2 : dedeVal v (1 : Kˣ) = 0 := by simpa using dede_val_mul v 1 1
      rw [mul_inv_cancel, h2] at h1
      rcases le_total 0 (dedeVal v (Units.mk0 α h)) with h3 | h3
      · refine Or.inl ?_
        have h4 := WithTop.coe_le_coe.mpr h3
        rwa [dede_coe_val] at h4
      · refine Or.inr ?_
        have h4 : 0 ≤ dedeVal v (Units.mk0 α h)⁻¹ := by
          rw [← neg_eq_of_add_eq_zero_right h1.symm]
          exact neg_nonneg.mpr h3
        have h5 := WithTop.coe_le_coe.mpr h4
        rwa [dede_coe_val] at h5

private theorem dede_mem_ring (α : K) : α ∈ dedeRing v ↔ 0 ≤ v α := Iff.rfl

private theorem dede_unit_mem_ring (α : Kˣ) : (α : K) ∈ dedeRing v ↔ 0 ≤ dedeVal v α := by
  rw [dede_mem_ring, ← dede_coe_val, ← WithTop.coe_zero, WithTop.coe_le_coe]

private theorem dede_val_one : dedeVal v 1 = 0 := by simpa using dede_val_mul v 1 1

private theorem dede_val_inv (α : Kˣ) : dedeVal v α⁻¹ = -dedeVal v α := by
  have h1 := dede_val_mul v α α⁻¹
  rw [mul_inv_cancel, dede_val_one] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

private theorem dede_isUnit_iff (a : dedeRing v) : IsUnit a ↔ v (a : K) = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have h1 : v (a : K) + v (b : K) = 0 := by
      rw [← AddValuation.map_mul, ← AddValuation.map_one v]
      exact congrArg (fun x : dedeRing v => v (x : K)) hb
    exact (add_eq_zero_iff_of_nonneg a.2 b.2).mp h1 |>.1
  · intro h
    have h0 : (a : K) ≠ 0 := fun h0 => by simp [h0] at h
    have h1 : dedeVal v (Units.mk0 (a : K) h0) = 0 := by
      rw [← WithTop.coe_eq_coe, dede_coe_val]
      exact h
    have h2 : (a : K)⁻¹ ∈ dedeRing v := by
      have h3 := dede_unit_mem_ring v (Units.mk0 (a : K) h0)⁻¹
      rw [dede_val_inv, h1, neg_zero] at h3
      exact h3.mpr le_rfl
    exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ h0))

/-- Two nonzero elements have the same value exactly when their quotient is a unit. -/
theorem dede_val_le_iff (α β : Kˣ) :
    dedeVal v α ≤ dedeVal v β ↔ (β : K) / α ∈ dedeRing v := by
  have h1 : (β : K) / α = ((β * α⁻¹ : Kˣ) : K) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rw [h1, dede_unit_mem_ring, dede_val_mul, dede_val_inv, ← sub_eq_add_neg, sub_nonneg]

end Valuation

/-- The order on `Kˣ / Vˣ` for a valuation ring `V` of `K`: `α Vˣ ≤ β Vˣ` when `β / α ∈ V`. -/
theorem dede_quotient_order {K : Type u} [Field K] (V : DedeValuationRing K) :
    ∃ (_ : LinearOrder (Kˣ ⧸ V.unitGroup)) (_ : IsOrderedMonoid (Kˣ ⧸ V.unitGroup)),
      ∀ α β : Kˣ, (α : Kˣ ⧸ V.unitGroup) ≤ β ↔ (β : K) / α ∈ V := by
  classical
  have hu : ∀ a : Kˣ, a ∈ V.unitGroup ↔ (a : K) ∈ V ∧ (a : K)⁻¹ ∈ V := by
    intro a
    rw [ValuationSubring.mem_unitGroup_iff]
    have h1 := V.valuation_le_one_iff (a : K)
    have h2 := V.valuation_le_one_iff (a : K)⁻¹
    rw [← h1, ← h2, map_inv₀]
    have h0 : V.valuation (a : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
    constructor
    · intro h
      rw [h]
      simp
    · rintro ⟨h3, h4⟩
      exact le_antisymm h3 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h4)
  let r : Kˣ → Kˣ → Prop := fun α β => (β : K) / α ∈ V
  have hr : ∀ a₁ b₁ a₂ b₂ : Kˣ, a₁⁻¹ * a₂ ∈ V.unitGroup → b₁⁻¹ * b₂ ∈ V.unitGroup →
      r a₁ b₁ → r a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha hb h
    rw [hu] at ha hb
    have h1 := V.mul_mem _ _ (V.mul_mem _ _ h ha.2) hb.1
    change (b₂ : K) / a₂ ∈ V
    convert h1 using 1
    have e1 := a₁.ne_zero
    have e2 := a₂.ne_zero
    have e3 := b₁.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  let le : (Kˣ ⧸ V.unitGroup) → (Kˣ ⧸ V.unitGroup) → Prop := fun x y =>
    Quotient.liftOn₂' x y r fun a₁ b₁ a₂ b₂ ha hb => propext
      ⟨hr _ _ _ _ (QuotientGroup.leftRel_apply.mp ha) (QuotientGroup.leftRel_apply.mp hb),
        hr _ _ _ _ (QuotientGroup.leftRel_apply.mp (Setoid.symm' _ ha))
          (QuotientGroup.leftRel_apply.mp (Setoid.symm' _ hb))⟩
  let ord : LinearOrder (Kˣ ⧸ V.unitGroup) :=
    { le := le
      le_refl := by
        rintro ⟨a⟩
        change (a : K) / a ∈ V
        rw [div_self a.ne_zero]
        exact V.one_mem
      le_trans := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h1 h2
        change (c : K) / a ∈ V
        have h3 := V.mul_mem _ _ h2 h1
        rwa [div_mul_div_cancel₀ b.ne_zero] at h3
      le_antisymm := by
        rintro ⟨a⟩ ⟨b⟩ h1 h2
        refine QuotientGroup.eq.mpr ((hu _).mpr ⟨?_, ?_⟩)
        · rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_div]
          exact h1
        · rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_div, inv_div]
          exact h2
      le_total := by
        rintro ⟨a⟩ ⟨b⟩
        change (b : K) / a ∈ V ∨ (a : K) / b ∈ V
        rw [← inv_div (b : K)]
        exact V.mem_or_inv_mem _
      toDecidableLE := Classical.decRel _ }
  refine ⟨ord, { mul_le_mul_left := ?_ }, fun α β => Iff.rfl⟩
  rintro ⟨a⟩ ⟨b⟩ h ⟨c⟩
  change ((b * c : Kˣ) : K) / (a * c : Kˣ) ∈ V
  rw [Units.val_mul, Units.val_mul, mul_div_mul_right _ _ c.ne_zero]
  exact h

/-- **Proposition (valuation rings come from valuations).**

1. Let `v` be a valuation on `K`. Then `V = {α : v(α) ≥ 0}` is a valuation ring of `K`. Its units
   are the `α` with `v(α) = 0`, and its maximal ideal is `{α : v(α) > 0}`.
2. Let `V` be a valuation ring of `K`. Order the group `Kˣ / Vˣ` by `α Vˣ ≤ β Vˣ` when
   `β / α ∈ V`. This is an ordered abelian group, and `Kˣ → Kˣ / Vˣ` is a valuation with valuation
   ring `V`.
3. Let `v` and `v'` be valuations on `K` with the same valuation ring. Then there is an isomorphism
   of ordered groups `φ : v(Kˣ) → v'(Kˣ)` with `v' = φ ∘ v` on `Kˣ`.

In Lean: the valuation ring of `v` is `dedeRing v`. The group in part 2 is written additively, with
`Additive`, since the values of a valuation are in an additive group. -/
@[book "prop:dede-value-group"]
theorem dede_value_group {K : Type u} [Field K] :
    (∀ {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (v : DedeValuation K Γ), (∀ α : K, α ∈ dedeRing v ↔ 0 ≤ v α) ∧
        (∀ a : dedeRing v, IsUnit a ↔ v (a : K) = 0) ∧
        ∀ a : dedeRing v, a ∈ IsLocalRing.maximalIdeal (dedeRing v) ↔ 0 < v (a : K)) ∧
      (∀ V : DedeValuationRing K, ∃ (_ : LinearOrder (Kˣ ⧸ V.unitGroup))
        (_ : IsOrderedMonoid (Kˣ ⧸ V.unitGroup)),
        (∀ α β : Kˣ, (α : Kˣ ⧸ V.unitGroup) ≤ β ↔ (β : K) / α ∈ V) ∧
          ∃ v : DedeValuation K (Additive (Kˣ ⧸ V.unitGroup)),
            (∀ α : Kˣ, dedeVal v α = Additive.ofMul (α : Kˣ ⧸ V.unitGroup)) ∧ dedeRing v = V) ∧
      ∀ {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {Γ' : Type w}
        [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] (v : DedeValuation K Γ)
        (v' : DedeValuation K Γ'), dedeRing v = dedeRing v' →
          ∃ φ : dedeValueGroup v ≃+o dedeValueGroup v',
            ∀ α : Kˣ, (φ ⟨dedeVal v α, α, rfl⟩ : Γ') = dedeVal v' α := by
  refine ⟨fun v => ⟨fun α => Iff.rfl, dede_isUnit_iff v, fun a => ?_⟩, fun V => ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dede_isUnit_iff]
    exact ⟨fun h => lt_of_le_of_ne a.2 (Ne.symm h), fun h => h.ne'⟩
  · obtain ⟨ord, hord, h⟩ := dede_quotient_order V
    refine ⟨ord, hord, h, ?_⟩
    let f : Kˣ → Additive (Kˣ ⧸ V.unitGroup) := fun α => Additive.ofMul (α : Kˣ ⧸ V.unitGroup)
    have hm : ∀ α β, f (α * β) = f α + f β := fun α β => rfl
    have ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ := by
      intro α β γ hγ
      rw [min_le_iff]
      rcases le_total (α : Kˣ ⧸ V.unitGroup) (β : Kˣ ⧸ V.unitGroup) with h1 | h1
      · refine Or.inl ((h α γ).mpr ?_)
        rw [hγ, add_div, div_self α.ne_zero]
        exact V.add_mem _ _ V.one_mem ((h _ _).mp h1)
      · refine Or.inr ((h β γ).mpr ?_)
        rw [hγ, add_div, div_self β.ne_zero]
        exact V.add_mem _ _ ((h _ _).mp h1) V.one_mem
    have hv : ∀ α : Kˣ, dedeVal (DedeValuation.mk' f hm ha) α = f α := fun α => by
      rw [← WithTop.coe_eq_coe, dede_coe_val, dede_mk'_apply]
    refine ⟨DedeValuation.mk' f hm ha, hv, ?_⟩
    ext x
    by_cases hx : x = 0
    · rw [hx]
      exact ⟨fun _ => V.zero_mem, fun _ => ValuationSubring.zero_mem _⟩
    · have h1 := dede_unit_mem_ring (DedeValuation.mk' f hm ha) (Units.mk0 x hx)
      rw [hv] at h1
      refine h1.trans ?_
      have h2 := h 1 (Units.mk0 x hx)
      rw [Units.val_one, div_one] at h2
      exact h2
  · intro Γ _ _ _ Γ' _ _ _ v v' hvv
    have hle : ∀ α β : Kˣ, dedeVal v α ≤ dedeVal v β ↔ dedeVal v' α ≤ dedeVal v' β := by
      intro α β
      rw [dede_val_le_iff, dede_val_le_iff, hvv]
    have heq : ∀ α β : Kˣ, dedeVal v α = dedeVal v β ↔ dedeVal v' α = dedeVal v' β := by
      intro α β
      rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
    have hs : ∀ x : dedeValueGroup v, ∃ α : Kˣ, dedeVal v α = x := fun x => x.2
    have hs' : ∀ x : dedeValueGroup v', ∃ α : Kˣ, dedeVal v' α = x := fun x => x.2
    choose s hs using hs
    choose s' hs' using hs'
    let φ : dedeValueGroup v ≃ dedeValueGroup v' :=
      { toFun := fun x => ⟨dedeVal v' (s x), s x, rfl⟩
        invFun := fun x => ⟨dedeVal v (s' x), s' x, rfl⟩
        left_inv := fun x => Subtype.ext (by
          rw [← hs x, heq, hs'])
        right_inv := fun x => Subtype.ext (by
          rw [← hs' x, ← heq, hs]) }
    have hφ : ∀ α : Kˣ, (φ ⟨dedeVal v α, α, rfl⟩ : Γ') = dedeVal v' α := fun α =>
      (heq _ _).mp (hs ⟨dedeVal v α, α, rfl⟩)
    refine ⟨{ φ with
      map_add' := ?_
      map_le_map_iff' := ?_ }, hφ⟩
    · rintro ⟨_, (α : Kˣ), rfl⟩ ⟨_, (β : Kˣ), rfl⟩
      refine Subtype.ext ?_
      have h1 : (⟨dedeVal v (α * β), α * β, rfl⟩ : dedeValueGroup v) =
          ⟨dedeVal v α, α, rfl⟩ + ⟨dedeVal v β, β, rfl⟩ := Subtype.ext (dede_val_mul v α β)
      have h2 := hφ (α * β)
      rw [h1, dede_val_mul, ← hφ α, ← hφ β] at h2
      exact h2
    · rintro ⟨_, (α : Kˣ), rfl⟩ ⟨_, (β : Kˣ), rfl⟩
      have h1 := hle α β
      rw [← hφ α, ← hφ β] at h1
      exact h1.symm

/-! ### Existence of valuation rings -/

/-- **Theorem (existence of valuation rings).** Let `K` be a field and `A` a subring of `K` that is
a local ring. Then there is a valuation ring `V` of `K` that contains `A` and dominates it.

In Lean: `V` dominates `A` when the elements of `A` in the maximal ideal of `V` are those of the
maximal ideal of `A`. -/
@[book "thm:dede-existence"]
theorem dede_existence {K : Type u} [Field K] (A : Subring K) [IsLocalRing A] :
    ∃ (V : DedeValuationRing K) (h : A ≤ V.toSubring), ∀ a : A,
      (⟨a, h a.2⟩ : V) ∈ IsLocalRing.maximalIdeal V ↔ a ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨V, h, hl⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk A)
  refine ⟨V, h, fun a => not_congr ⟨fun ha => hl.map_nonunit a ha, fun ha => ?_⟩⟩
  exact ha.map (Subring.inclusion h)

/-- **Corollary (integral closure as an intersection).** Let `A` be a subring of a field `K`. The
integral closure of `A` in `K` is the intersection of all valuation rings of `K` that contain
`A`. -/
@[book "cor:dede-intersection"]
theorem dede_intersection {K : Type u} [Field K] (A : Subring K) :
    (integralClosure A K : Set K) =
      ⋂ (V : DedeValuationRing K) (_ : A ≤ V.toSubring), (V : Set K) := by
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_integralClosure_iff]
  constructor
  · intro hx V hV
    let _ : Algebra A V := (Subring.inclusion hV).toAlgebra
    have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
    exact hy ▸ y.2
  · intro h
    have h1 := iInf_valuationSubring_superset (s := (A : Set K))
    rw [Subring.closure_eq] at h1
    have h2 : x ∈ (integralClosure A K).toSubring := by
      rw [← h1, Subring.mem_iInf]
      exact fun V => h V.1 V.2
    exact h2

/-! ### Discrete valuation rings -/

section Adic

open IsDedekindDomain

variable {A : Type u} [CommRing A] [IsDedekindDomain A] (p : HeightOneSpectrum A)
  (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The valuation `v_p` on the field of fractions `K` of a Dedekind domain `A`, for a nonzero prime
`p` of `A`. -/
noncomputable def dedeAdic : DedeValuation K ℤ :=
  DedeValuation.mk' (fun α => -WithZero.log (p.valuation K (α : K)))
    (fun α β => by
      have h (γ : Kˣ) : p.valuation K (γ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr γ.ne_zero
      rw [Units.val_mul, map_mul, WithZero.log_mul (h α) (h β), neg_add])
    fun α β γ hγ => by
      have h (γ : Kˣ) : p.valuation K (γ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr γ.ne_zero
      have h1 : p.valuation K (γ : K) ≤ max (p.valuation K (α : K)) (p.valuation K (β : K)) := by
        rw [hγ]
        exact Valuation.map_add _ _ _
      rw [min_le_iff, neg_le_neg_iff, neg_le_neg_iff, WithZero.log_le_log (h _) (h _),
        WithZero.log_le_log (h _) (h _)]
      exact le_max_iff.mp h1

private theorem dede_adic_apply (α : Kˣ) :
    dedeAdic p K (α : K) = ((-WithZero.log (p.valuation K (α : K)) : ℤ) : WithTop ℤ) :=
  dede_mk'_apply _ _ _ α

private theorem dede_adic_val (α : Kˣ) :
    dedeVal (dedeAdic p K) α = -WithZero.log (p.valuation K (α : K)) := by
  rw [← WithTop.coe_eq_coe, dede_coe_val, dede_adic_apply]

private theorem dede_adic_nonneg (α : K) : 0 ≤ dedeAdic p K α ↔ p.valuation K α ≤ 1 := by
  by_cases hα : α = 0
  · simp [hα]
  · have h : p.valuation K α ≠ 0 := (Valuation.ne_zero_iff _).mpr hα
    have h1 := dede_adic_apply p K (Units.mk0 α hα)
    rw [Units.val_mk0] at h1
    rw [h1, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg, ← WithZero.log_one,
      WithZero.log_le_log h one_ne_zero]

/-- The valuation `v_p` is discrete. -/
theorem dede_adic_discrete : DedeDiscrete (dedeAdic p K) := by
  rw [DedeDiscrete, eq_top_iff]
  intro n _
  obtain ⟨α, hα⟩ := p.valuation_surjective K (WithZero.exp (-n))
  have h0 : α ≠ 0 := by
    rw [← Valuation.ne_zero_iff (p.valuation K), hα]
    exact WithZero.exp_ne_zero
  refine ⟨Additive.ofMul (Units.mk0 α h0), ?_⟩
  change dedeVal _ (Units.mk0 α h0) = n
  rw [dede_adic_val, Units.val_mk0, hα, WithZero.log_exp, neg_neg]

end Adic

/-- A discrete valuation ring, or DVR, is the valuation ring `V = {α ∈ K : v(α) ≥ 0}` of a discrete
valuation `v` on a field `K`.

In Lean: Mathlib's `IsDiscreteValuationRing`, a local principal ideal domain that is not a field.
The theorem `dede_dvr_iff` shows that this is the same as the definition of the book. -/
@[book "def:dede-dvr"]
abbrev DedeDVR (A : Type u) [CommRing A] [IsDomain A] : Prop := IsDiscreteValuationRing A

/-- A domain `A` with field of fractions `K` is a discrete valuation ring exactly when it is the
valuation ring of a discrete valuation on `K`. -/
theorem dede_dvr_iff (A : Type u) [CommRing A] [IsDomain A] (K : Type v) [Field K] [Algebra A K]
    [IsFractionRing A K] :
    DedeDVR A ↔ ∃ v : DedeValuation K ℤ, DedeDiscrete v ∧
      ∀ α : K, α ∈ dedeRing v ↔ α ∈ (algebraMap A K).range := by
  constructor
  · intro _
    let p : IsDedekindDomain.HeightOneSpectrum A :=
      ⟨IsLocalRing.maximalIdeal A, inferInstance, IsDiscreteValuationRing.not_a_field A⟩
    refine ⟨dedeAdic p K, dede_adic_discrete p K, fun α => ?_⟩
    rw [dede_mem_ring, dede_adic_nonneg]
    constructor
    · intro h
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K α fun q => ?_
      have hq : q = p := by
        ext1
        exact IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal q.ne_bot)
      rwa [hq]
    · rintro ⟨a, rfl⟩
      exact p.valuation_le_one a
  · rintro ⟨v, hv, h⟩
    have hinj := IsFractionRing.injective A K
    have hnn (a : A) : 0 ≤ v (algebraMap A K a) := (h _).mpr ⟨a, rfl⟩
    have hunit : ∀ a : A, v (algebraMap A K a) = 0 → IsUnit a := by
      intro a ha
      have h0 : algebraMap A K a ≠ 0 := fun h0 => by simp [h0] at ha
      have h1 : dedeVal v (Units.mk0 _ h0) = 0 := by
        rw [← WithTop.coe_eq_coe, dede_coe_val]
        exact ha
      have h2 := dede_unit_mem_ring v (Units.mk0 _ h0)⁻¹
      rw [dede_val_inv, h1, neg_zero] at h2
      obtain ⟨b, hb⟩ := (h _).mp (h2.mpr le_rfl)
      refine IsUnit.of_mul_eq_one b (hinj ?_)
      rw [map_mul, hb, map_one, Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ h0]
    obtain ⟨π, hπ⟩ : ∃ π : Kˣ, dedeVal v π = 1 := by
      have h1 : (1 : ℤ) ∈ dedeValueGroup v := by
        rw [hv]
        trivial
      exact h1
    have hπ' : v (π : K) = 1 := by
      rw [← dede_coe_val, hπ, WithTop.coe_one]
    obtain ⟨p, hp⟩ := (h π).mp ((dede_unit_mem_ring v π).mpr (by rw [hπ]; exact zero_le_one))
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, ⟨?_, ?_⟩, ?_⟩
    · intro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : v (algebraMap A K p) + v (algebraMap A K b) = 0 := by
        rw [← AddValuation.map_mul, ← map_mul, hb, map_one, AddValuation.map_one]
      have h2 := (add_eq_zero_iff_of_nonneg (hnn p) (hnn b)).mp h1 |>.1
      rw [hp, hπ'] at h2
      exact one_ne_zero h2
    · intro a b hab
      have ha0 : algebraMap A K a ≠ 0 := by
        intro h0
        apply π.ne_zero
        rw [← hp, hab, map_mul, h0, zero_mul]
      have hb0 : algebraMap A K b ≠ 0 := by
        intro h0
        apply π.ne_zero
        rw [← hp, hab, map_mul, h0, mul_zero]
      have h1 : dedeVal v (Units.mk0 _ ha0) + dedeVal v (Units.mk0 _ hb0) = 1 := by
        rw [← dede_val_mul, ← hπ]
        congr 1
        ext
        rw [Units.val_mul, Units.val_mk0, Units.val_mk0, ← map_mul, ← hab, hp]
      have h2 := (dede_unit_mem_ring v (Units.mk0 _ ha0)).mp (hnn a)
      have h3 := (dede_unit_mem_ring v (Units.mk0 _ hb0)).mp (hnn b)
      have h4 : dedeVal v (Units.mk0 _ ha0) = 0 ∨ dedeVal v (Units.mk0 _ hb0) = 0 := by omega
      refine h4.imp (fun h5 => hunit a ?_) fun h5 => hunit b ?_
      · have h6 := dede_coe_val v (Units.mk0 _ ha0)
        rw [h5] at h6
        exact h6.symm
      · have h6 := dede_coe_val v (Units.mk0 _ hb0)
        rw [h5] at h6
        exact h6.symm
    · intro x hx
      have hx0 : algebraMap A K x ≠ 0 := fun h0 => hx (hinj (by rw [h0, map_zero]))
      have h2 := (dede_unit_mem_ring v (Units.mk0 _ hx0)).mp (hnn x)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h2
      have h3 : dedeVal v (π ^ n) = n := by
        clear hn
        induction n with
        | zero => simp [dede_val_one]
        | succ n ih => rw [pow_succ, dede_val_mul, ih, hπ, Nat.cast_succ]
      have h4 : dedeVal v (Units.mk0 _ hx0 * (π ^ n)⁻¹) = 0 := by
        rw [dede_val_mul, dede_val_inv, h3, hn]
        exact add_neg_cancel _
      obtain ⟨u, hu⟩ := (h _).mp ((dede_unit_mem_ring v _).mpr h4.ge)
      have hu1 : IsUnit u := by
        refine hunit u ?_
        rw [hu, ← dede_coe_val, h4, WithTop.coe_zero]
      refine ⟨n, hu1.unit, hinj ?_⟩
      rw [IsUnit.unit_spec, map_mul, map_pow, hu, hp, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp

/-- Let `V` be a DVR with discrete valuation `v`. A uniformizer of `V`, also called a uniformizing
parameter, is an element `π` of `V` with `v(π) = 1`. -/
@[book "def:dede-uniformizer"]
def DedeUniformizer {K : Type u} [Field K] (v : DedeValuation K ℤ) (π : dedeRing v) : Prop :=
  v (π : K) = 1

/-- **Lemma (a principal maximal ideal).** Let `A` be a Noetherian local domain whose maximal ideal
is `m = (π)` with `π ≠ 0`. Then every nonzero `a` in `A` is `u π^n` for a unit `u` and an integer
`n ≥ 0`, both determined by `a`. The nonzero ideals of `A` are the ideals `(π^n) = m^n` with
`n ≥ 0`, and they are all different. -/
@[book "lem:dede-powers"]
theorem dede_powers {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (π : A) (hπ : π ≠ 0) (hm : IsLocalRing.maximalIdeal A = Ideal.span {π}) :
    (∀ a : A, a ≠ 0 → ∃! x : Aˣ × ℕ, a = x.1 * π ^ x.2) ∧
      (∀ n : ℕ, Ideal.span {π ^ n} = IsLocalRing.maximalIdeal A ^ n) ∧
      (∀ I : Ideal A, I ≠ ⊥ ↔ ∃ n : ℕ, I = IsLocalRing.maximalIdeal A ^ n) ∧
      Function.Injective fun n : ℕ => IsLocalRing.maximalIdeal A ^ n := by
  have hne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    rwa [hm, Ne, Ideal.span_singleton_eq_bot]
  have hf : ¬IsField A := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hne
  have hd : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hf).out 1 5).mpr (by
      rw [hm]
      exact ⟨⟨π, rfl⟩⟩)
  have hi : Irreducible π := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπ hm
  have hs : ∀ n : ℕ, Ideal.span {π ^ n} = IsLocalRing.maximalIdeal A ^ n := fun n => by
    rw [hm, Ideal.span_singleton_pow]
  refine ⟨fun a ha => ?_, hs, fun I => ⟨fun hI => ?_, ?_⟩, fun m n hmn => ?_⟩
  · obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
    refine ⟨(u, n), h, ?_⟩
    rintro ⟨u', n'⟩ h'
    have h1 := h'.symm.trans h
    exact Prod.ext (IsDiscreteValuationRing.unit_mul_pow_congr_unit hi _ _ _ _ h1)
      (IsDiscreteValuationRing.unit_mul_pow_congr_pow hi hi _ _ _ _ h1)
  · refine exists_maximalIdeal_pow_eq_of_principal A ?_ I hI
    rw [hm]
    exact ⟨⟨π, rfl⟩⟩
  · rintro ⟨n, rfl⟩
    exact pow_ne_zero n hne
  · obtain ⟨u, hu⟩ : Associated (π ^ m) (π ^ n) := by
      rw [← Ideal.span_singleton_eq_span_singleton, hs, hs]
      exact hmn
    refine IsDiscreteValuationRing.unit_mul_pow_congr_pow hi hi u 1 m n ?_
    rw [Units.val_one, one_mul, mul_comm, hu]

/-- **Theorem (characterizations of a DVR).** Let `A` be a Noetherian local domain of dimension `1`
with maximal ideal `m`. The following are equivalent.

1. `A` is a discrete valuation ring.
2. `A` is integrally closed.
3. `m` is a principal ideal.
4. Every nonzero ideal of `A` is a power `m^n` with `n ≥ 0`. -/
@[book "thm:dede-dvr"]
theorem dede_dvr {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (hA : prspDim A = 1) :
    List.TFAE [DedeDVR A, IsIntegrallyClosed A, (IsLocalRing.maximalIdeal A).IsPrincipal,
      ∀ I : Ideal A, I ≠ ⊥ → ∃ n : ℕ, I = IsLocalRing.maximalIdeal A ^ n] := by
  have hf : ¬IsField A := fun hf => by
    have h := ringKrullDim_eq_zero_of_isField hf
    rw [prspDim, h] at hA
    exact zero_ne_one hA
  have hdim := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    ((Ring.krullDimLE_iff (n := 1) (R := A)).mpr hA.le)
  have h := IsDiscreteValuationRing.TFAE A hf
  have h4 : DedeDVR A ↔ IsIntegrallyClosed A ∧ ∃! P : Ideal A, P ≠ ⊥ ∧ P.IsPrime := h.out 1 4
  tfae_have 1 ↔ 3 := h.out 1 5
  tfae_have 1 ↔ 4 := h.out 1 7
  tfae_have 1 → 2 := fun _ => inferInstance
  tfae_have 2 → 1 := fun hc => h4.mpr ⟨hc, IsLocalRing.maximalIdeal A,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hf, inferInstance⟩,
    fun P hP => IsLocalRing.eq_maximalIdeal (hdim P hP.1 hP.2)⟩
  tfae_finish

/-! ### Dedekind domains -/

/-- A Dedekind domain is a Noetherian integrally closed domain of dimension at most `1`.

In Lean: Mathlib's `IsDedekindDomain`; see `dede_dedekind_iff`. -/
@[book "def:dede-dedekind"]
abbrev DedeDedekind (A : Type u) [CommRing A] : Prop := IsDedekindDomain A

/-- The definition of Mathlib is the one of the book. -/
theorem dede_dedekind_iff (A : Type u) [CommRing A] [IsDomain A] :
    DedeDedekind A ↔ IsNoetherianRing A ∧ IsIntegrallyClosed A ∧ prspDim A ≤ 1 := by
  have hdim : prspDim A ≤ 1 ↔ ∀ I : Ideal A, I ≠ ⊥ → I.IsPrime → I.IsMaximal :=
    (Ring.krullDimLE_iff (n := 1) (R := A)).symm.trans Ring.krullDimLE_one_iff_of_noZeroDivisors
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance, hdim.mpr fun I h1 h2 => h2.isMaximal h1⟩
  · rintro ⟨_, _, h3⟩
    have _ : Ring.DimensionLEOne A := ⟨fun h1 h2 => hdim.mp h3 _ h1 h2⟩
    have _ : IsDedekindRing A := { }
    exact { }

/-- **Proposition (Dedekind domains are locally DVRs).** Let `A` be a Noetherian domain. Then `A` is
a Dedekind domain if and only if `A_p` is a discrete valuation ring for every nonzero prime `p` of
`A`. -/
@[book "prop:dede-local"]
theorem dede_local {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] :
    DedeDedekind A ↔ ∀ (p : Ideal A) [p.IsPrime], p ≠ ⊥ → DedeDVR (Localization.AtPrime p) := by
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.trans ?_
  exact ⟨fun h p _ hp => h.2 p hp inferInstance, fun h => ⟨inferInstance, fun p hp _ => h p hp⟩⟩

/-- **Proposition (integral closure of a Dedekind domain).** Let `A` be a Dedekind domain with field
of fractions `K`, let `L / K` be a finite separable extension, and let `B` be the integral closure
of `A` in `L`. Then `B` is a Dedekind domain with field of fractions `L`, and `B` is a finitely
generated `A`-module. -/
@[book "prop:dede-closure"]
theorem dede_closure {A : Type u} [CommRing A] [IsDedekindDomain A] (K : Type v) [Field K]
    [Algebra A K] [IsFractionRing A K] (L : Type w) [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    DedeDedekind (integralClosure A L) ∧ IsFractionRing (integralClosure A L) L ∧
      Module.Finite A (integralClosure A L) :=
  ⟨integralClosure.isDedekindDomain A K L,
    integralClosure.isFractionRing_of_finite_extension K L,
    IsIntegralClosure.finite A K L (integralClosure A L)⟩

/-! ### Fractional ideals -/

section Fractional

open scoped nonZeroDivisors
open IsDedekindDomain FractionalIdeal

/-- Let `A` be a domain with field of fractions `K`. A fractional ideal of `A` is an `A`-submodule
`I` of `K` such that `a I ⊆ A` for some nonzero `a` in `A`. It is principal when `I = α A` for some
`α` in `K`.

In Lean: Mathlib's `FractionalIdeal A⁰ K`; see `dede_fractional_iff`. The principal ones have the
property `DedePrincipal`. -/
@[book "def:dede-fractional"]
abbrev DedeFractional (A : Type u) [CommRing A] (K : Type v) [Field K] [Algebra A K] : Type v :=
  FractionalIdeal A⁰ K

/-- A submodule of `K` is a fractional ideal exactly when it has the property of the book. -/
theorem dede_fractional_iff {A : Type u} [CommRing A] [IsDomain A] {K : Type v} [Field K]
    [Algebra A K] (M : Submodule A K) :
    (∃ I : DedeFractional A K, (I : Submodule A K) = M) ↔
      ∃ a : A, a ≠ 0 ∧ ∀ x ∈ M, ∃ b : A, algebraMap A K b = a • x := by
  constructor
  · rintro ⟨I, rfl⟩
    obtain ⟨a, ha, h⟩ := I.2
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨M, a, mem_nonZeroDivisors_of_ne_zero ha, h⟩, rfl⟩

/-- A fractional ideal is principal when it is `α A` for some `α` in `K`. -/
@[book "def:dede-fractional"]
def DedePrincipal {A : Type u} [CommRing A] {K : Type v} [Field K] [Algebra A K]
    [IsFractionRing A K] (I : DedeFractional A K) : Prop :=
  ∃ α : K, I = spanSingleton A⁰ α

/-- A fractional ideal `I` is an invertible ideal when there is a fractional ideal `J` with
`I J = A`. -/
@[book "def:dede-invertible"]
def DedeInvertible {A : Type u} [CommRing A] {K : Type v} [Field K] [Algebra A K]
    (I : DedeFractional A K) : Prop :=
  ∃ J : DedeFractional A K, I * J = 1

/-- **Lemma (invertible ideals are finitely generated and projective).** Let `I` be an invertible
fractional ideal of `A`. Then `I` is a finitely generated projective `A`-module. -/
@[book "lem:dede-invertible"]
theorem dede_invertible_module {A : Type u} [CommRing A] [IsDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] (I : DedeFractional A K) (hI : DedeInvertible I) :
    Module.Finite A I ∧ Module.Projective A I := by
  obtain ⟨J, hJ⟩ := hI
  have h : IsUnit (I : Submodule A K) := by
    refine IsUnit.of_mul_eq_one (J : Submodule A K) ?_
    rw [← coeToSubmodule_mul, hJ, coeToSubmodule_one]
  exact ⟨Module.Finite.iff_fg.mpr (fg_of_isUnit I (IsUnit.of_mul_eq_one J hJ)),
    Submodule.projective_of_isUnit h⟩

/-- **Theorem (Dedekind domains by invertible ideals).** A domain `A` is a Dedekind domain if and
only if every nonzero fractional ideal of `A` is invertible. -/
@[book "thm:dede-invertible"]
theorem dede_invertible (A : Type u) [CommRing A] [IsDomain A] (K : Type v) [Field K] [Algebra A K]
    [IsFractionRing A K] :
    DedeDedekind A ↔ ∀ I : DedeFractional A K, I ≠ 0 → DedeInvertible I := by
  refine (isDedekindDomain_iff_mul_inv_cancel (K := K)).trans
    (forall_congr' fun I => imp_congr Iff.rfl ?_)
  exact mul_inv_cancel_iff K

section Dedekind

variable {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- The value `v_p(α)` is the exponent of `p` in the fractional ideal `α A`. -/
theorem dede_count_span (p : HeightOneSpectrum A) (α : Kˣ) :
    dedeVal (dedeAdic p K) α = count K p (spanSingleton A⁰ (α : K)) := by
  classical
  rw [dede_adic_val]
  obtain ⟨n, d, hα⟩ := IsLocalization.exists_mk'_eq A⁰ (α : K)
  have hd : (d : A) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hn : n ≠ 0 := by
    rintro rfl
    rw [IsLocalization.mk'_zero] at hα
    exact α.ne_zero hα.symm
  have h1 : spanSingleton A⁰ (α : K) =
      spanSingleton A⁰ ((algebraMap A K) d)⁻¹ * ((Ideal.span {n} : Ideal A) : FractionalIdeal A⁰ K)
      := by
    rw [coeIdeal_span_singleton, ← map_mul, ← hα, IsFractionRing.mk'_eq_div,
      div_eq_inv_mul]
  rw [count_well_defined K p (spanSingleton_ne_zero_iff.mpr α.ne_zero) h1, ← hα,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ hd, ← WithZero.exp_sub, WithZero.log_exp]
  ring

/-- The values `v_p(α)` of the nonzero elements `α` of a fractional ideal `I`. The number `v_p(I)`
of the book is the least element of this set. -/
def dedeIdealValues (p : HeightOneSpectrum A) (I : DedeFractional A K) : Set ℤ :=
  { m | ∃ α : Kˣ, (α : K) ∈ I ∧ dedeVal (dedeAdic p K) α = m }

private theorem dede_count_le (p : HeightOneSpectrum A) {I : DedeFractional A K} {α : Kˣ}
    (hα : (α : K) ∈ I) : count K p I ≤ dedeVal (dedeAdic p K) α := by
  rw [dede_count_span]
  exact count_mono K p (spanSingleton_ne_zero_iff.mpr α.ne_zero)
    ((spanSingleton_le_iff_mem).mpr hα)

/-- For a finite set of primes there is one element of `I` with the smallest value at each of
them. -/
theorem dede_exists_count (s : Finset (HeightOneSpectrum A)) {I : DedeFractional A K}
    (hI : I ≠ 0) :
    ∃ α : Kˣ, (α : K) ∈ I ∧ ∀ p ∈ s, dedeVal (dedeAdic p K) α = count K p I := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff (I : Submodule A K)).mp
      (fun h => hI (coeToSubmodule_eq_bot.mp h))
    exact ⟨Units.mk0 x h0, hx, by simp⟩
  · have hp0 : ∀ p : HeightOneSpectrum A, (p.asIdeal : FractionalIdeal A⁰ K) ≠ 0 := fun p =>
      coeIdeal_ne_zero.mpr p.ne_bot
    let P : Ideal A := ∏ p ∈ s, p.asIdeal
    have hP : P ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun p _ => p.ne_bot
    have hPle : ∀ p ∈ s, P ≤ p.asIdeal := fun p hp =>
      Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp)
    have hle : ∀ p ∈ s, I * (P : FractionalIdeal A⁰ K) ≤ I * p.asIdeal := fun p hp =>
      mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr (hPle p hp)) I
    have hlt : ∀ p : HeightOneSpectrum A, ¬I ≤ I * p.asIdeal := fun p h => by
      have h1 := count_mono K p hI h
      rw [count_mul K p hI (hp0 p), count_self] at h1
      omega
    obtain ⟨x, hx⟩ := exists_add_spanSingleton_mul_eq (a := I * (P : FractionalIdeal A⁰ K))
      (b := 1) (c := I) (mul_le_of_le_one_right' coeIdeal_le_one)
      (mul_ne_zero hI (coeIdeal_ne_zero.mpr hP)) one_ne_zero
    rw [mul_one] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, add_zero] at hx
      refine hlt q (le_trans ?_ (hle q hq))
      rw [hx]
    have hxI : spanSingleton A⁰ x ≤ I := by
      conv_rhs => rw [← hx]
      exact le_add_self
    refine ⟨Units.mk0 x hx0, spanSingleton_le_iff_mem.mp hxI, fun p hp => ?_⟩
    refine le_antisymm ?_ (dede_count_le p (spanSingleton_le_iff_mem.mp hxI))
    by_contra! hc
    rw [dede_count_span, Units.val_mk0] at hc
    obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.mp (show I⁻¹ * spanSingleton A⁰ x ≤ 1 by
      rw [← inv_mul_cancel₀ hI]
      exact mul_le_mul_right hxI _)
    have hx1 : spanSingleton A⁰ x = I * J := by
      rw [hJ, mul_inv_cancel_left₀ hI]
    have hJ0 : J ≠ 0 := by
      rintro rfl
      rw [Ideal.zero_eq_bot, coeIdeal_bot, mul_zero, spanSingleton_eq_zero_iff] at hx1
      exact hx0 hx1
    rw [hx1, count_mul K p hI (coeIdeal_ne_zero.mpr hJ0), count_coeIdeal K p hJ0] at hc
    have h2 : (Associates.mk p.asIdeal).count (Associates.mk J).factors ≠ 0 := by omega
    have h3 : J ≤ p.asIdeal := Ideal.le_of_dvd
      ((Associates.count_ne_zero_iff_dvd hJ0 p.irreducible).mp h2)
    refine hlt p ?_
    conv_lhs => rw [← hx]
    rw [← sup_eq_add]
    refine sup_le (hle p hp) ?_
    rw [hx1]
    exact mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr h3) I

/-- The exponent of `p` in the fractional ideal `I` is the least of the values `v_p(α)`. -/
theorem dede_count_isLeast (p : HeightOneSpectrum A) {I : DedeFractional A K} (hI : I ≠ 0) :
    IsLeast (dedeIdealValues p I) (count K p I) := by
  obtain ⟨α, h1, h2⟩ := dede_exists_count {p} hI
  refine ⟨⟨α, h1, h2 p (Finset.mem_singleton_self p)⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact dede_count_le p hβ

/-- **Theorem (unique factorization of ideals).** Let `A` be a Dedekind domain.

1. Every nonzero ideal of `A` is a product `p_1 ⋯ p_r` of nonzero primes with `r ≥ 0`, and the
   factors are unique up to order.
2. Every nonzero fractional ideal is `I = ∏ p^{n_p}` over the nonzero primes, with unique integers
   `n_p`, almost all of them `0`. Here `n_p = v_p(I)`, where `v_p(I)` is the least of the values
   `v_p(α)` with `α ∈ I` and `α ≠ 0`.

In Lean: the factors in part 1 are a multiset. The family `(n_p)` in part 2 is a function with
finite support on Mathlib's `HeightOneSpectrum A`, the type of the nonzero primes. -/
@[book "thm:dede-factorization"]
theorem dede_factorization :
    (∀ I : Ideal A, I ≠ ⊥ →
      ∃! s : Multiset (Ideal A), (∀ p ∈ s, p.IsPrime ∧ p ≠ ⊥) ∧ s.prod = I) ∧
      ∀ I : DedeFractional A K, I ≠ 0 →
        (∃! n : HeightOneSpectrum A →₀ ℤ,
          I = n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k) ∧
        ∀ n : HeightOneSpectrum A →₀ ℤ,
          I = (n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k) →
          ∀ p, IsLeast (dedeIdealValues p I) (n p) := by
  classical
  refine ⟨fun I hI => ?_, fun I hI => ⟨?_, ?_⟩⟩
  · refine ⟨UniqueFactorizationMonoid.normalizedFactors I, ⟨fun p hp => ?_,
      Ideal.prod_normalizedFactors_eq_self hI⟩, ?_⟩
    · have h := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
      exact ⟨Ideal.isPrime_of_prime h, h.ne_zero⟩
    · rintro s ⟨hs, rfl⟩
      exact (UniqueFactorizationMonoid.normalizedFactors_prod_of_prime fun p hp =>
        (Ideal.prime_iff_isPrime (hs p hp).2).mpr (hs p hp).1).symm
  · let n : HeightOneSpectrum A →₀ ℤ := Finsupp.ofSupportFinite (fun p => count K p I)
      (finite_factors I)
    refine ⟨n, ?_, fun m hm => ?_⟩
    · change I = n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k
      conv_lhs => rw [← finprod_heightOneSpectrum_factorization' K hI]
      rw [Finsupp.prod]
      refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hp ?_
      have h' : count K p I = 0 := h
      simp only [h', zpow_zero]
    · ext p
      change m p = count K p I
      rw [hm, count_finsuppProd]
  · rintro n hn p
    have h := dede_count_isLeast p hI
    have h1 : count K p I = n p := by
      rw [hn, count_finsuppProd]
    rwa [h1] at h

/-- **Proposition (prescribed residues and prescribed valuations).** Let `A` be a Dedekind domain
and `p_1, …, p_r` different nonzero primes.

1. For `a_i` in `A` and integers `n_i ≥ 0` there is an `a` in `A` with `a ≡ a_i` modulo `p_i^{n_i}`
   for all `i`.
2. Let `I` be a nonzero fractional ideal. There is a nonzero `α` in `I` with
   `v_{p_i}(α) = v_{p_i}(I)` for all `i`.

In Lean: `v_p(I)` is the least element of `dedeIdealValues p I`. -/
@[book "prop:dede-crt"]
theorem dede_crt {r : ℕ} (p : Fin r → HeightOneSpectrum A) (hp : Function.Injective p) :
    (∀ (a : Fin r → A) (n : Fin r → ℕ), ∃ b : A, ∀ i, b - a i ∈ (p i).asIdeal ^ n i) ∧
      ∀ I : DedeFractional A K, I ≠ 0 → ∃ α : Kˣ, (α : K) ∈ I ∧
        ∀ i, IsLeast (dedeIdealValues (p i) I) (dedeVal (dedeAdic (p i) K) α) := by
  classical
  refine ⟨fun a n => ?_, fun I hI => ?_⟩
  · obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
      (fun i => (p i).asIdeal) n (fun i _ => (p i).prime)
      (fun i _ j _ hij h => hij (hp (HeightOneSpectrum.ext h))) fun i => a i
    exact ⟨b, fun i => hb i (Finset.mem_univ i)⟩
  · obtain ⟨α, h1, h2⟩ := dede_exists_count (Finset.univ.image p) hI
    refine ⟨α, h1, fun i => ?_⟩
    rw [h2 (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]
    exact dede_count_isLeast (p i) hI

/-- **Proposition (two generators).** Let `A` be a Dedekind domain, `I` a nonzero fractional ideal
and `α ∈ I` nonzero. Then there is `β ∈ I` with `I = α A + β A`.

In Lean: `I ≠ 0` is not an assumption, since it follows from `α ∈ I` and `α ≠ 0`. -/
@[book "prop:dede-two-generators"]
theorem dede_two_generators (I : DedeFractional A K) (α : K) (hα : α ∈ I) (h0 : α ≠ 0) :
    ∃ β ∈ I, I = spanSingleton A⁰ α + spanSingleton A⁰ β := by
  obtain ⟨β, hβ⟩ := exists_add_spanSingleton_mul_eq (spanSingleton_le_iff_mem.mpr hα)
    (spanSingleton_ne_zero_iff.mpr h0) one_ne_zero
  rw [mul_one] at hβ
  refine ⟨β, spanSingleton_le_iff_mem.mp ?_, hβ.symm⟩
  conv_rhs => rw [← hβ]
  exact le_add_self

end Dedekind

/-! ### The class group -/

/-- Let `A` be a Dedekind domain with field of fractions `K`. The ideal class group `Cl(A)` is the
group of nonzero fractional ideals of `A` modulo the subgroup of the principal ones `α A` with
`α ∈ Kˣ`. We write `[I]` for the class of `I`.

In Lean: Mathlib's `ClassGroup A`, the group of invertible fractional ideals modulo the principal
ones, for the standard field of fractions. In a Dedekind domain every nonzero fractional ideal is
invertible, and the field of fractions does not matter; see `dedeClass` and `dede_class_eq_iff`. -/
@[book "def:dede-class-group"]
abbrev DedeClassGroup (A : Type u) [CommRing A] [IsDomain A] : Type u := ClassGroup A

/-- The class `[I]` of a nonzero fractional ideal `I`. -/
noncomputable def dedeClass {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] (I : DedeFractional A K) (hI : I ≠ 0) : DedeClassGroup A :=
  ClassGroup.mk K (Units.mk0 I hI)

/-- The class map is onto and multiplicative, and `[I] = [J]` exactly when `J = α I` for a nonzero
`α` in `K`. -/
theorem dede_class_eq_iff {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] :
    (∀ C : DedeClassGroup A, ∃ (I : DedeFractional A K) (hI : I ≠ 0), dedeClass I hI = C) ∧
      (∀ (I J : DedeFractional A K) (hI : I ≠ 0) (hJ : J ≠ 0),
        dedeClass (I * J) (mul_ne_zero hI hJ) = dedeClass I hI * dedeClass J hJ) ∧
      ∀ (I J : DedeFractional A K) (hI : I ≠ 0) (hJ : J ≠ 0),
        dedeClass I hI = dedeClass J hJ ↔ ∃ α : K, α ≠ 0 ∧ J = spanSingleton A⁰ α * I := by
  refine ⟨fun C => ?_, fun I J hI hJ => ?_, fun I J hI hJ => ?_⟩
  · refine ClassGroup.induction K (fun I => ⟨I, I.ne_zero, ?_⟩) C
    rw [dedeClass, Units.mk0_val]
  · rw [dedeClass, dedeClass, dedeClass, ← map_mul]
    congr 1
    ext1
    rfl
  · rw [dedeClass, dedeClass, eq_comm, ← div_eq_one, ← map_div, ClassGroup.mk_eq_one_iff,
      Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
    constructor
    · rintro ⟨x, hx⟩
      have h1 : J / I = spanSingleton A⁰ x := coeToSubmodule_injective
        (hx.trans (coeToSubmodule_spanSingleton A⁰ x).symm)
      rw [div_eq_iff hI] at h1
      refine ⟨x, ?_, h1⟩
      rintro rfl
      rw [map_zero, zero_mul] at h1
      exact hJ h1
    · rintro ⟨α, h0, h1⟩
      rw [← div_eq_iff hI] at h1
      rw [h1, coeToSubmodule_spanSingleton]
      exact ⟨⟨α, rfl⟩⟩

/-- **Proposition (trivial class group).** For a Dedekind domain `A` the following are equivalent:
`Cl(A)` is trivial; `A` is a principal ideal domain; `A` is a unique factorization domain. -/
@[book "prop:dede-class-trivial"]
theorem dede_class_trivial (A : Type u) [CommRing A] [IsDedekindDomain A] :
    List.TFAE [Subsingleton (DedeClassGroup A), IsPrincipalIdealRing A,
      UniqueFactorizationMonoid A] := by
  tfae_have 1 → 2 := fun h => by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · rw [hI]
      exact bot_isPrincipal
    · exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI)).mp
        (Subsingleton.elim _ _)
  tfae_have 2 → 1 := fun _ =>
    Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := A)).le
  tfae_have 2 → 3 := fun _ => inferInstance
  tfae_have 3 → 2 := fun _ =>
    IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid A
  tfae_finish

end Fractional

/-! ### Norms of ideals -/

section Norms

open Zsqrtd

/-- The norm `N(I)` of an ideal `I` of `A` is the number of elements of `A / I`. In Lean the norm
is `0` if `A / I` is infinite. -/
noncomputable def dedeNorm {A : Type u} [CommRing A] (I : Ideal A) : ℕ := Nat.card (A ⧸ I)

/-- `ℤ[√d]` is a domain if `d` is not a square. -/
theorem dede_zsqrtd_domain {d : ℤ} (hd : ¬IsSquare d) : IsDomain (ℤ√d) := by
  have h (a : ℤ√d) : a.norm = 0 ↔ a = 0 :=
    norm_eq_zero (fun n hn => hd ⟨n, hn⟩) a
  have _ : NoZeroDivisors (ℤ√d) := ⟨fun {a b} hab => by
    rw [← h a, ← h b, ← mul_eq_zero, ← norm_mul, hab, norm_zero]⟩
  exact NoZeroDivisors.to_isDomain _

/-- The basis `1, √d` of `ℤ[√d]`. -/
noncomputable def dedeZsqrtdBasis (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  Module.Basis.ofEquivFun
    { toFun := fun z => ![z.re, z.im]
      invFun := fun f => ⟨f 0, f 1⟩
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by
        ext i
        have h : c • x = (c : ℤ√d) * x := zsmul_eq_mul x c
        fin_cases i <;> simp [h]
      left_inv := fun x => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }

private theorem dede_card_span {d : ℤ} (hd : ¬IsSquare d) (α : ℤ√d) (hα : α ≠ 0) :
    dedeNorm (Ideal.span {α}) = α.norm.natAbs := by
  have _ := dede_zsqrtd_domain hd
  have _ : Module.Free ℤ (ℤ√d) := Module.Free.of_basis (dedeZsqrtdBasis d)
  have _ : Module.Finite ℤ (ℤ√d) := Module.Finite.of_basis (dedeZsqrtdBasis d)
  have h := Submodule.natAbs_det_basis_change (dedeZsqrtdBasis d)
    ((Ideal.span {α}).restrictScalars ℤ) (Ideal.basisSpanSingleton (dedeZsqrtdBasis d) hα)
  refine h.symm.trans (congrArg Int.natAbs ?_)
  have h0 : dedeZsqrtdBasis d 0 = 1 := by
    rw [dedeZsqrtdBasis, Module.Basis.coe_ofEquivFun]
    rfl
  have h1 : dedeZsqrtdBasis d 1 = sqrtd := by
    rw [dedeZsqrtdBasis, Module.Basis.coe_ofEquivFun]
    rfl
  have hr : ∀ (z : ℤ√d), (dedeZsqrtdBasis d).repr z 0 = z.re := fun z => rfl
  have hi : ∀ (z : ℤ√d), (dedeZsqrtdBasis d).repr z 1 = z.im := fun z => rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Function.comp_apply, hr, hi]
  have e0 := Ideal.basisSpanSingleton_apply (dedeZsqrtdBasis d) hα 0
  have e1 := Ideal.basisSpanSingleton_apply (dedeZsqrtdBasis d) hα 1
  rw [h0] at e0
  rw [h1] at e1
  refine (congrArg₂ (fun x y : ℤ√d => x.re * y.im - y.re * x.im) e0 e1).trans ?_
  simp only [mul_one, re_mul, im_mul, re_sqrtd, im_sqrtd, mul_zero, zero_add, add_zero, norm_def]

/-- **Lemma (the norm is multiplicative).**

1. Let `A` be a Dedekind domain such that `A / p` is finite for every nonzero prime `p`. Then `N(I)`
   is finite and `N(I J) = N(I) N(J)` for all nonzero ideals `I`, `J`.
2. Let `A = ℤ[√d]` with `d` not a square. Then `α A` has index `|N(α)|` in `A` for every nonzero
   `α` in `A`. -/
@[book "lem:dede-norm"]
theorem dede_norm :
    (∀ (A : Type u) [CommRing A] [IsDedekindDomain A],
      (∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → Finite (A ⧸ p)) →
        (∀ I : Ideal A, I ≠ ⊥ → Finite (A ⧸ I)) ∧
          ∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → dedeNorm (I * J) = dedeNorm I * dedeNorm J) ∧
      ∀ d : ℤ, ¬IsSquare d → ∀ α : ℤ√d, α ≠ 0 →
        dedeNorm (Ideal.span {α}) = α.norm.natAbs := by
  refine ⟨fun A _ _ hA => ?_, fun d hd α hα => dede_card_span hd α hα⟩
  rcases finite_or_infinite A with hfin | hinf
  · refine ⟨fun I _ => Quotient.finite _, fun I J hI hJ => ?_⟩
    let _ := (Finite.isField_of_domain A).toField
    rw [(eq_bot_or_eq_top I).resolve_left hI, (eq_bot_or_eq_top J).resolve_left hJ,
      Ideal.top_mul]
    have h : dedeNorm (⊤ : Ideal A) = 1 := Nat.card_unique
    rw [h]
  · have hmul : ∀ I J : Ideal A, dedeNorm (I * J) = dedeNorm I * dedeNorm J :=
      fun I J => cardQuot_mul I J
    refine ⟨fun I hI => ?_, fun I J _ _ => hmul I J⟩
    suffices h : dedeNorm I ≠ 0 from Nat.finite_of_card_ne_zero h
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ I h =>
      rw [Ideal.isUnit_iff.mp h]
      have h : dedeNorm (⊤ : Ideal A) = 1 := Nat.card_unique
      rw [h]
      exact one_ne_zero
    | h₃ I p hI0 hp ih =>
      rw [hmul]
      have _ := hA p (Ideal.isPrime_of_prime hp) hp.ne_zero
      exact mul_ne_zero Nat.card_pos.ne' (ih hI0)

/-! ### Prime numbers in quadratic rings -/

/-- The homomorphism `ℤ[√d] → ℤ/p` with `√d ↦ r`. -/
noncomputable def dedeQuadHom {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    ℤ√d →+* ZMod p :=
  Zsqrtd.lift ⟨(r : ZMod p), by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 - d) p).mpr hr
    push_cast at h
    rw [← sub_eq_zero, ← h]
    ring⟩

private theorem dede_quadHom_apply {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) (z : ℤ√d) :
    dedeQuadHom hr z = ((z.re + z.im * r : ℤ) : ZMod p) := by
  rw [dedeQuadHom, Zsqrtd.lift_apply_apply]
  push_cast
  rfl

/-- The prime `(p, √d - r)` is the kernel of `√d ↦ r`. -/
theorem dede_quad_ker {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} = RingHom.ker (dedeQuadHom hr) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun z hz => ?_
  · rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, dede_quadHom_apply]
      simp
  · rw [RingHom.mem_ker, dede_quadHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨c, hc⟩ := hz
    refine Ideal.mem_span_pair.mpr ⟨(c : ℤ√d), (z.im : ℤ√d), ?_⟩
    ext
    · simp only [re_add, re_mul, re_intCast, re_natCast, im_intCast, im_natCast, re_sub, re_sqrtd,
        im_sub, im_sqrtd]
      linear_combination -hc
    · simp

private theorem dede_quad_prime {d : ℤ} {p : ℕ} (hp : p.Prime) {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}).IsPrime ∧
      dedeNorm (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [dede_quad_ker hr]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  have hs : Function.Surjective (dedeQuadHom hr) := fun x => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n, map_intCast _ n⟩
  rw [dedeNorm, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

/-- **Proposition (prime numbers in `ℤ[√d]`).** Let `d ≠ 0, 1` be squarefree with `d ≡ 2, 3` modulo
`4`, let `A = ℤ[√d]`, and let `p` be a prime number.

1. If `r² ≡ d` modulo `p` for an integer `r`, then `𝔭 = (p, √d - r)` and `𝔭' = (p, √d + r)` are
   primes of norm `p`, and `(p) = 𝔭 𝔭'`. They are equal exactly when `p` divides `2 r`.
2. If `d` is not a square modulo `p`, then `(p)` is a prime of norm `p²`.

In Lean: `d ≠ 0, 1` is not an assumption, since it follows from the condition modulo `4`. -/
@[book "prop:dede-quadratic-primes"]
theorem dede_quadratic_primes (d : ℤ) (hd : Squarefree d) (h4 : d % 4 = 2 ∨ d % 4 = 3) (p : ℕ)
    (hp : p.Prime) :
    (∀ r : ℤ, r ^ 2 ≡ d [ZMOD p] →
      ((Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}).IsPrime ∧
          dedeNorm (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}) = p) ∧
        ((Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)}).IsPrime ∧
          dedeNorm (Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)}) = p) ∧
        Ideal.span {(p : ℤ√d)} = Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} *
          Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)} ∧
        (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} = Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)} ↔
          (p : ℤ) ∣ 2 * r)) ∧
      ((¬∃ r : ℤ, r ^ 2 ≡ d [ZMOD p]) →
        (Ideal.span {(p : ℤ√d)}).IsPrime ∧ dedeNorm (Ideal.span {(p : ℤ√d)}) = p ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro r hr0
    have hr : (p : ℤ) ∣ r ^ 2 - d := hr0.symm.dvd
    have hr' : (p : ℤ) ∣ (-r) ^ 2 - d := by rwa [neg_sq]
    have hs : sqrtd + (r : ℤ√d) = sqrtd - ((-r : ℤ) : ℤ√d) := by
      rw [Int.cast_neg, sub_neg_eq_add]
    refine ⟨dede_quad_prime hp hr, ?_, ?_, ?_⟩
    · rw [hs]
      exact dede_quad_prime hp hr'
    · have hbez : ∃ x y z : ℤ, (p : ℤ) = x * p ^ 2 + y * (2 * r * p) + z * (d - r ^ 2) := by
        by_cases h2 : (p : ℤ) ^ 2 ∣ d - r ^ 2
        · have h3 : ¬(p : ℤ) ∣ 2 * r := by
            intro h3
            rcases (Nat.Prime.eq_two_or_odd' hp) with rfl | hodd
            · obtain ⟨c, hc⟩ := h2
              obtain ⟨m, hm⟩ := Int.even_or_odd' r
              rcases hm with rfl | rfl <;> ring_nf at hc <;> omega
            · rcases hpZ.dvd_or_dvd h3 with h5 | h5
              · have h6 : p ∣ 2 := by exact_mod_cast h5
                have h7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h6
                rw [h7] at hodd
                exact absurd hodd (by decide)
              · have h6 : (p : ℤ) * p ∣ d := by
                  have h7 : (p : ℤ) ^ 2 ∣ r ^ 2 := pow_dvd_pow_of_dvd h5 2
                  have h8 := dvd_add h2 h7
                  rwa [sub_add_cancel, sq] at h8
                exact hpZ.not_isUnit (hd _ h6)
          obtain ⟨a, b, hab⟩ := (Int.prime_iff_natAbs_prime.mpr
            (by simpa using hp)).coprime_iff_not_dvd.mpr h3
          exact ⟨a, b, 0, by linear_combination -(p : ℤ) * hab⟩
        · obtain ⟨c, hc⟩ := hr
          have h3 : ¬(p : ℤ) ∣ c := by
            rintro ⟨e, rfl⟩
            exact h2 ⟨-e, by linear_combination -hc⟩
          obtain ⟨a, b, hab⟩ := (Int.prime_iff_natAbs_prime.mpr
            (by simpa using hp)).coprime_iff_not_dvd.mpr h3
          exact ⟨a, 0, -b, by linear_combination -(p : ℤ) * hab - b * hc⟩
      rw [Ideal.span_pair_mul_span_pair]
      have hd2 : (sqrtd : ℤ√d) * sqrtd = (d : ℤ√d) := dmuld
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rw [Set.singleton_subset_iff, SetLike.mem_coe]
        obtain ⟨x, y, z, h⟩ := hbez
        have h' : (p : ℤ√d) = (x : ℤ√d) * ((p : ℤ√d) * (p : ℤ√d)) +
              (y : ℤ√d) * ((p : ℤ√d) * (sqrtd + (r : ℤ√d))) -
            (y : ℤ√d) * ((sqrtd - (r : ℤ√d)) * (p : ℤ√d)) +
              (z : ℤ√d) * ((sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))) := by
          have h1 := congrArg (Int.cast : ℤ → ℤ√d) h
          push_cast at h1
          linear_combination h1 - (z : ℤ√d) * hd2
        have hm : ∀ w ∈ ({(p : ℤ√d) * p, (p : ℤ√d) * (sqrtd + (r : ℤ√d)),
            (sqrtd - (r : ℤ√d)) * (p : ℤ√d), (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))} :
              Set (ℤ√d)), ∀ c : ℤ√d,
            c * w ∈ Ideal.span ({(p : ℤ√d) * p, (p : ℤ√d) * (sqrtd + (r : ℤ√d)),
              (sqrtd - (r : ℤ√d)) * (p : ℤ√d), (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))} :
                Set (ℤ√d)) := fun w hw c =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span hw)
        have key := Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _
          (hm ((p : ℤ√d) * p) (by simp) (x : ℤ√d))
          (hm ((p : ℤ√d) * (sqrtd + (r : ℤ√d))) (by simp) (y : ℤ√d)))
          (hm ((sqrtd - (r : ℤ√d)) * (p : ℤ√d)) (by simp) (y : ℤ√d)))
          (hm ((sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))) (by simp) (z : ℤ√d))
        rwa [← h'] at key
      · obtain ⟨c, hc⟩ := hr
        have hc' : (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d)) = (p : ℤ√d) * ((-c : ℤ) : ℤ√d) := by
          have h1 := congrArg (Int.cast : ℤ → ℤ√d) hc
          push_cast at h1 ⊢
          linear_combination hd2 - h1
        rintro x (rfl | rfl | rfl | rfl)
        · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, hc'⟩
    · constructor
      · intro h
        have h1 : sqrtd + (r : ℤ√d) ∈ Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} := by
          rw [h]
          exact Ideal.subset_span (by simp)
        rw [dede_quad_ker hr, RingHom.mem_ker, dede_quadHom_apply,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
        convert h1 using 1
        simp
        ring
      · rintro ⟨c, hc⟩
        have hc' : (2 : ℤ√d) * r = p * c := by exact_mod_cast congrArg (Int.cast : ℤ → ℤ√d) hc
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro x (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.mem_span_pair.mpr ⟨-c, 1, by linear_combination hc'⟩
        · rintro x (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.mem_span_pair.mpr ⟨c, 1, by linear_combination -hc'⟩
  · intro hno
    have hsq : ¬IsSquare d := by
      rintro ⟨k, rfl⟩
      exact hno ⟨k, by rw [sq]⟩
    have _ := dede_zsqrtd_domain hsq
    have hp0 : (p : ℤ√d) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    refine ⟨?_, ?_⟩
    · rw [Ideal.span_singleton_prime hp0]
      have key : ∀ z : ℤ√d, (p : ℤ) ∣ z.norm → (p : ℤ√d) ∣ z := by
        intro z hz
        rw [norm_def] at hz
        have hb : (p : ℤ) ∣ z.im := by
          by_contra hb
          have hF : Fact p.Prime := ⟨hp⟩
          have hb' : ((z.im : ℤ) : ZMod p) ≠ 0 := fun h =>
            hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
          obtain ⟨r, hr⟩ := ZMod.intCast_surjective ((z.re : ZMod p) / (z.im : ZMod p))
          refine hno ⟨r, ?_⟩
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [hr, div_pow, div_eq_iff (pow_ne_zero 2 hb')]
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
          push_cast at h1
          linear_combination h1
        have ha : (p : ℤ) ∣ z.re := by
          have h1 : (p : ℤ) ∣ z.re * z.re := by
            have h2 := dvd_add hz (hb.mul_left (d * z.im))
            rwa [sub_add_cancel] at h2
          exact (hpZ.dvd_or_dvd h1).elim id id
        have h1 := (intCast_dvd (p : ℤ) z).mpr ⟨ha, hb⟩
        rwa [Int.cast_natCast] at h1
      refine ⟨hp0, ?_, fun x y hxy => ?_⟩
      · intro hu
        have h1 := (isUnit_iff_norm_isUnit _).mp hu
        rw [Zsqrtd.norm_natCast] at h1
        exact hpZ.not_isUnit (isUnit_of_mul_isUnit_left h1)
      · obtain ⟨c, hc⟩ := hxy
        have h1 : (p : ℤ) ∣ x.norm * y.norm := by
          rw [← Zsqrtd.norm_mul, hc, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, mul_assoc]
          exact dvd_mul_right _ _
        exact (hpZ.dvd_or_dvd h1).imp (key x) (key y)
    · rw [dede_card_span hsq _ hp0, Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast, sq]

end Norms

/-! ### A short vector in a lattice -/

/-- **Lemma (a short vector in a lattice).** Let `Λ = ℤ α_1 + ℤ α_2` in `ℂ` be a lattice of area
`Δ > 0`. A nonzero `α` in `Λ` of smallest absolute value satisfies `|α|² ≤ (2 / √3) Δ`.

In Lean: the area of the lattice is the area `|Im(conj α_1 · α_2)|` of the parallelogram with sides
`α_1` and `α_2`. -/
@[book "lem:dede-short-vector"]
theorem dede_short_vector (α₁ α₂ : ℂ) (Δ : ℝ) (hΔ : Δ = |(starRingEnd ℂ α₁ * α₂).im|)
    (hpos : 0 < Δ) (α : ℂ) (hα : α ∈ Submodule.span ℤ {α₁, α₂}) (h0 : α ≠ 0)
    (hmin : ∀ γ ∈ Submodule.span ℤ {α₁, α₂}, γ ≠ 0 → ‖α‖ ≤ ‖γ‖) :
    ‖α‖ ^ 2 ≤ 2 / √3 * Δ := by
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hα
  set α : ℂ := m • α₁ + n • α₂ with hαd
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr h0
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    have hg0 : Int.gcd m n ≠ 0 := by
      intro hg0
      rw [Int.gcd_eq_zero_iff] at hg0
      exact h0 (by rw [hαd, hg0.1, hg0.2]; simp)
    obtain ⟨m', hm'⟩ := Int.gcd_dvd_left m n
    obtain ⟨n', hn'⟩ := Int.gcd_dvd_right m n
    have h1 : α = (Int.gcd m n : ℂ) * (m' • α₁ + n' • α₂) := by
      have h2 : (m : ℂ) = (Int.gcd m n : ℂ) * m' := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm'
      have h3 : (n : ℂ) = (Int.gcd m n : ℂ) * n' := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hn'
      rw [hαd]
      simp only [zsmul_eq_mul]
      linear_combination α₁ * h2 + α₂ * h3
    have h2 : m' • α₁ + n' • α₂ ≠ 0 := by
      intro h2
      rw [h2, mul_zero] at h1
      exact h0 h1
    have h3 := hmin _ (Submodule.mem_span_pair.mpr ⟨m', n', rfl⟩) h2
    have h4 : (2 : ℝ) ≤ (Int.gcd m n : ℝ) := by
      have : 2 ≤ Int.gcd m n := by omega
      exact_mod_cast this
    have h5 : ‖α‖ = (Int.gcd m n : ℝ) * ‖m' • α₁ + n' • α₂‖ := by
      conv_lhs => rw [h1]
      rw [norm_mul, Complex.norm_natCast]
    have h6 := norm_pos_iff.mpr h2
    nlinarith
  obtain ⟨x, y, hxy⟩ := hcop
  let β : ℂ := (-y) • α₁ + x • α₂
  let q : ℤ := round ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2)
  let γ : ℂ := β - q • α
  have hγ : γ ∈ Submodule.span ℤ {α₁, α₂} :=
    Submodule.mem_span_pair.mpr ⟨-y - q * m, x - q * n, by
      simp only [γ, β, hαd, zsmul_eq_mul]
      push_cast
      ring⟩
  have hαα : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (starRingEnd ℂ α * γ).im = (starRingEnd ℂ α₁ * α₂).im := by
    have h1 : (starRingEnd ℂ α * γ).im = (starRingEnd ℂ α * β).im := by
      have h2 : starRingEnd ℂ α * γ = starRingEnd ℂ α * β - (q : ℂ) * (‖α‖ ^ 2 : ℝ) := by
        rw [← hαα]
        simp only [γ, zsmul_eq_mul]
        ring
      rw [h2, Complex.sub_im, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im,
        sub_zero]
    rw [h1]
    have h3 : (x : ℝ) * m + y * n = 1 := by exact_mod_cast hxy
    simp only [β, hαd, zsmul_eq_mul, map_add, map_mul, map_intCast, Complex.mul_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    linear_combination (α₁.re * α₂.im - α₁.im * α₂.re) * h3
  have hre : |(starRingEnd ℂ α * γ).re| ≤ ‖α‖ ^ 2 / 2 := by
    have h2 : starRingEnd ℂ α * γ = starRingEnd ℂ α * β - (q : ℂ) * (‖α‖ ^ 2 : ℝ) := by
      rw [← hαα]
      simp only [γ, zsmul_eq_mul]
      ring
    have h3 : (starRingEnd ℂ α * γ).re =
        ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2 - q) * ‖α‖ ^ 2 := by
      rw [h2, Complex.sub_re, sub_mul, div_mul_cancel₀ _ (pow_pos hαpos 2).ne']
      congr 1
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h3, abs_mul, abs_of_pos (pow_pos hαpos 2)]
    have h4 := abs_sub_round ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2)
    have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos hαpos 2).le
    calc _ ≤ 1 / 2 * ‖α‖ ^ 2 := h5
      _ = _ := by ring
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, mul_zero, Complex.zero_im] at him
    rw [hΔ, ← him, abs_zero] at hpos
    exact lt_irrefl _ hpos
  have h1 := hmin γ hγ hγ0
  have h2 : (‖α‖ * ‖γ‖) ^ 2 = (starRingEnd ℂ α * γ).re ^ 2 + Δ ^ 2 := by
    rw [hΔ, sq_abs, ← him]
    have h3 : ‖α‖ * ‖γ‖ = ‖starRingEnd ℂ α * γ‖ := by rw [norm_mul, Complex.norm_conj]
    rw [h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h3 : (starRingEnd ℂ α * γ).re ^ 2 ≤ (‖α‖ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h4 : (‖α‖ ^ 2) ^ 2 ≤ (‖α‖ * ‖γ‖) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) 2
  have h5 : (0 : ℝ) < √3 := by positivity
  have h6 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, h6]
  nlinarith

/-! ### The class group of `ℤ[√-5]` -/

section ZSqrtFive

open Zsqrtd nonZeroDivisors

private theorem dede_five_approx (u v : ℚ) : ∃ a b : ℤ,
    (u - a) ^ 2 + 5 * (v - b) ^ 2 < 1 ∨ (2 * u - a) ^ 2 + 5 * (2 * v - b) ^ 2 < 1 := by
  have hsq : ∀ x : ℚ, (x - round x) ^ 2 ≤ 1 / 4 := fun x => by
    have h := abs_sub_round x
    rw [← sq_abs]
    nlinarith [abs_nonneg (x - round x)]
  have hv := abs_le.mp (abs_sub_round v)
  by_cases h : 5 * (v - round v) ^ 2 < 3 / 4
  · exact ⟨round u, round v, Or.inl (by linarith [hsq u])⟩
  · push Not at h
    have hu := hsq (2 * u)
    rcases le_total 0 (v - round v) with h0 | h0
    · refine ⟨round (2 * u), 2 * round v + 1, Or.inr ?_⟩
      push_cast
      have h1 : 19 / 50 ≤ v - round v := by
        by_contra! hc
        nlinarith
      nlinarith
    · refine ⟨round (2 * u), 2 * round v - 1, Or.inr ?_⟩
      push_cast
      have h1 : v - round v ≤ -(19 / 50) := by
        by_contra! hc
        nlinarith
      nlinarith

private theorem dede_five_not_square : ¬IsSquare (-5 : ℤ) := by
  rintro ⟨k, hk⟩
  nlinarith [mul_self_nonneg k]

/-- `ℤ[√-5]` is a domain. -/
instance dede_five_domain : IsDomain (ℤ√(-5)) := dede_zsqrtd_domain dede_five_not_square

/-- The ideal `P = (2, 1 + √-5)` of `ℤ[√-5]`. -/
def dedeFiveP : Ideal (ℤ√(-5)) := Ideal.span {2, 1 + sqrtd}

private theorem dede_mem_fiveP (z : ℤ√(-5)) : z ∈ dedeFiveP ↔ 2 ∣ z.re + z.im := by
  rw [dedeFiveP, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp only [re_add, re_mul, im_add, im_mul, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
      im_sqrtd]
    refine ⟨a.re + a.im + b.re - 2 * b.im, ?_⟩
    push_cast
    ring
  · rintro ⟨c, hc⟩
    refine ⟨((c - z.im : ℤ) : ℤ√(-5)), (z.im : ℤ√(-5)), ?_⟩
    ext
    · simp only [re_add, re_mul, im_add, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
        im_sqrtd, re_intCast, im_intCast]
      push_cast
      linarith
    · simp only [re_add, im_mul, im_add, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
        im_sqrtd, re_intCast, im_intCast]
      push_cast
      ring

private theorem dede_five_mul : dedeFiveP * dedeFiveP = Ideal.span {2} := by
  rw [dedeFiveP, Ideal.span_pair_mul_span_pair]
  have hs : (sqrtd : ℤ√(-5)) * sqrtd = -5 := by
    rw [dmuld]
    norm_num
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
    · exact Ideal.mem_span_singleton.mpr ⟨-2 + sqrtd, by linear_combination hs⟩
  · rw [Set.singleton_subset_iff, SetLike.mem_coe]
    have h : (2 : ℤ√(-5)) = (2 * 2) * 2 + (1 + sqrtd) * (1 + sqrtd) - 2 * (1 + sqrtd) := by
      linear_combination -hs
    have hm : ∀ w ∈ ({2 * 2, 2 * (1 + sqrtd), (1 + sqrtd) * 2, (1 + sqrtd) * (1 + sqrtd)} :
        Set (ℤ√(-5))), w ∈ Ideal.span ({2 * 2, 2 * (1 + sqrtd), (1 + sqrtd) * 2,
          (1 + sqrtd) * (1 + sqrtd)} : Set (ℤ√(-5))) := fun w hw => Ideal.subset_span hw
    have key := Ideal.sub_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right 2 _ (hm (2 * 2) (by simp)))
      (hm ((1 + sqrtd) * (1 + sqrtd)) (by simp))) (hm (2 * (1 + sqrtd)) (by simp))
    rwa [← h] at key

private theorem dede_five_contains_two (J : Ideal (ℤ√(-5))) (hJ : 2 ∈ J) :
    J = ⊤ ∨ J = dedeFiveP ∨ J = Ideal.span {2} := by
  have h2 : ∀ z : ℤ√(-5), 2 * z ∈ J := fun z => Ideal.mul_mem_right _ _ hJ
  by_cases h1 : ∃ x ∈ J, ¬2 ∣ x.re + x.im
  · refine Or.inl ((Ideal.eq_top_iff_one J).mpr ?_)
    obtain ⟨x, hx, hodd⟩ := h1
    obtain ⟨a, ha⟩ := Int.even_or_odd' x.re
    obtain ⟨b, hb⟩ := Int.even_or_odd' x.im
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · omega
    · have h3 : (sqrtd : ℤ√(-5)) ∈ J := by
        have h4 := J.sub_mem hx (h2 ⟨a, b⟩)
        convert h4 using 1
        ext <;> simp [ha, hb]
      have h4 := J.add_mem (J.mul_mem_left sqrtd h3) (h2 3)
      convert h4 using 1
      ext <;> simp
    · have h4 := J.sub_mem hx (h2 ⟨a, b⟩)
      convert h4 using 1
      ext <;> simp [ha, hb]
    · omega
  · push Not at h1
    have hle : J ≤ dedeFiveP := fun x hx => (dede_mem_fiveP x).mpr (h1 x hx)
    by_cases h3 : ∃ x ∈ J, ¬2 ∣ x.re
    · refine Or.inr (Or.inl (le_antisymm hle (Ideal.span_le.mpr ?_)))
      obtain ⟨x, hx, hodd⟩ := h3
      have h4 := h1 x hx
      obtain ⟨a, ha⟩ : ∃ a, x.re = 2 * a + 1 := ⟨x.re / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, x.im = 2 * b + 1 := ⟨x.im / 2, by omega⟩
      rintro y (rfl | rfl)
      · exact hJ
      · have h5 := J.sub_mem hx (h2 ⟨a, b⟩)
        rw [SetLike.mem_coe]
        convert h5 using 1
        ext <;> simp [ha, hb]
    · push Not at h3
      refine Or.inr (Or.inr (le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr ?_)))
      · have h4 := h1 x hx
        have h5 := h3 x hx
        rw [Ideal.mem_span_singleton]
        have h6 := (Zsqrtd.intCast_dvd 2 x).mpr ⟨h5, by omega⟩
        exact_mod_cast h6
      · rwa [Set.singleton_subset_iff]

/-- Each nonzero ideal `I` of `ℤ[√-5]` has `2 I = α J` with `J` one of `A`, `P` and `(2)`. -/
private theorem dede_five_reduce (I : Ideal (ℤ√(-5))) (hI : I ≠ ⊥) :
    ∃ (α : ℤ√(-5)) (J : Ideal (ℤ√(-5))), α ≠ 0 ∧ Ideal.span {2} * I = Ideal.span {α} * J ∧
      (J = ⊤ ∨ J = dedeFiveP ∨ J = Ideal.span {2}) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨α, ⟨hα, hα0⟩, hmin⟩ := (measure fun z : ℤ√(-5) => z.norm.natAbs).wf.has_min
    {z | z ∈ I ∧ z ≠ 0} ⟨x, hx, hx0⟩
  have hnn : ∀ z : ℤ√(-5), 0 ≤ z.norm := norm_nonneg (by norm_num)
  have hpos : 0 < α.norm := lt_of_le_of_ne (hnn α) fun h =>
    hα0 ((norm_eq_zero_iff (by norm_num) α).mp h.symm)
  have hstep : ∀ β ∈ I, ∀ q : ℤ√(-5),
      ((β * star α).re - q.re * α.norm) ^ 2 + 5 * ((β * star α).im - q.im * α.norm) ^ 2 <
        α.norm ^ 2 → β = q * α := by
    intro β hβ q h
    by_contra hne
    refine hmin (β - q * α) ⟨I.sub_mem hβ (I.mul_mem_left q hα), sub_ne_zero.mpr hne⟩ ?_
    change (β - q * α).norm.natAbs < α.norm.natAbs
    have h1 : (β - q * α).norm * α.norm = ((β * star α).re - q.re * α.norm) ^ 2 +
        5 * ((β * star α).im - q.im * α.norm) ^ 2 := by
      simp only [norm_def, re_sub, im_sub, re_mul, im_mul, re_star, im_star]
      ring
    have h2 : (β - q * α).norm < α.norm := by
      rw [← h1, sq] at h
      exact lt_of_mul_lt_mul_right h hpos.le
    have h3 := hnn (β - q * α)
    omega
  have hdvd : ∀ β ∈ I, α ∣ 2 * β := by
    intro β hβ
    have hN : (0 : ℚ) < α.norm := by exact_mod_cast hpos
    obtain ⟨a, b, h⟩ := dede_five_approx ((β * star α).re / α.norm) ((β * star α).im / α.norm)
    rcases h with h | h
    · have h1 : β = ⟨a, b⟩ * α := by
        refine hstep β hβ ⟨a, b⟩ ?_
        have h2 := mul_lt_mul_of_pos_right h (pow_pos hN 2)
        have h3 : (((β * star α).re - a * α.norm : ℚ)) ^ 2 +
            5 * ((β * star α).im - b * α.norm) ^ 2 < (α.norm : ℚ) ^ 2 := by
          calc _ = ((((β * star α).re : ℚ) / α.norm - a) ^ 2 +
                5 * (((β * star α).im : ℚ) / α.norm - b) ^ 2) * (α.norm : ℚ) ^ 2 := by
                field_simp
            _ < _ := by linarith
        exact_mod_cast h3
      exact ⟨2 * ⟨a, b⟩, by rw [h1]; ring⟩
    · have h1 : 2 * β = ⟨a, b⟩ * α := by
        refine hstep (2 * β) (I.mul_mem_left 2 hβ) ⟨a, b⟩ ?_
        have h2 := mul_lt_mul_of_pos_right h (pow_pos hN 2)
        have hr : (2 * β * star α).re = 2 * (β * star α).re := by
          rw [mul_assoc]
          simp
        have hi : (2 * β * star α).im = 2 * (β * star α).im := by
          rw [mul_assoc]
          simp
        rw [hr, hi]
        have h3 : ((2 * (β * star α).re - a * α.norm : ℚ)) ^ 2 +
            5 * (2 * (β * star α).im - b * α.norm) ^ 2 < (α.norm : ℚ) ^ 2 := by
          calc _ = ((2 * (((β * star α).re : ℚ) / α.norm) - a) ^ 2 +
                5 * (2 * (((β * star α).im : ℚ) / α.norm) - b) ^ 2) * (α.norm : ℚ) ^ 2 := by
                field_simp
            _ < _ := by linarith
        exact_mod_cast h3
      exact ⟨⟨a, b⟩, by rw [h1, mul_comm]⟩
  let J : Ideal (ℤ√(-5)) := Submodule.comap (LinearMap.mulLeft (ℤ√(-5)) α) (Ideal.span {2} * I)
  have hJ : ∀ z, z ∈ J ↔ α * z ∈ Ideal.span {2} * I := fun z => Iff.rfl
  refine ⟨α, J, hα0, ?_, dede_five_contains_two J ?_⟩
  · ext z
    rw [Ideal.mem_span_singleton_mul (I := J)]
    constructor
    · intro hz
      obtain ⟨β, hβ, rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
      obtain ⟨y, hy⟩ := hdvd β hβ
      exact ⟨y, (hJ y).mpr (by rwa [← hy]), hy.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hJ y).mp hy
  · rw [hJ, mul_comm α 2]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) hα

/-- `ℤ[√-5]` is a Dedekind domain. -/
instance dede_five_dedekind : IsDedekindDomain (ℤ√(-5)) := by
  refine (dede_invertible (ℤ√(-5)) (FractionRing (ℤ√(-5)))).mpr fun X hX => ?_
  have hu : ∀ c : ℤ√(-5), c ≠ 0 → IsUnit ((Ideal.span {c} : Ideal (ℤ√(-5))) :
      FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
    intro c hc
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact (IsUnit.mk0 _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc)).map _
  have h2 : (2 : ℤ√(-5)) ≠ 0 := two_ne_zero
  have hI : ∀ I : Ideal (ℤ√(-5)), I ≠ ⊥ →
      IsUnit (I : FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
    intro I hI
    obtain ⟨α, J, hα, h, hJ⟩ := dede_five_reduce I hI
    have hJu : IsUnit (J : FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
      rcases hJ with rfl | rfl | rfl
      · rw [FractionalIdeal.coeIdeal_top]
        exact isUnit_one
      · have h1 := hu 2 h2
        rw [← dede_five_mul, FractionalIdeal.coeIdeal_mul] at h1
        exact isUnit_of_mul_isUnit_left h1
      · exact hu 2 h2
    have h1 := (hu α hα).mul hJu
    rw [← FractionalIdeal.coeIdeal_mul, ← h, FractionalIdeal.coeIdeal_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  obtain ⟨a, I, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul X
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, mul_zero] at h
    exact hX h
  refine isUnit_iff_exists_inv.mp ?_
  rw [h]
  exact ((IsUnit.mk0 _ (inv_ne_zero (IsFractionRing.to_map_eq_zero_iff.not.mpr ha))).map _).mul
    (hI I hI0)

private theorem dede_five_not_principal : ¬dedeFiveP.IsPrincipal := by
  rintro ⟨x, hx⟩
  have hx' : dedeFiveP = Ideal.span {x} := hx
  have h1 : x ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← hx', dede_mem_fiveP]
    simp
  have h2 : x ∣ 1 + sqrtd := by
    rw [← Ideal.mem_span_singleton, ← hx', dede_mem_fiveP]
    simp
  have n1 : x.norm ∣ 4 := by
    obtain ⟨y, hy⟩ := h1
    refine ⟨y.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hy]
    simp [norm_def]
  have n2 : x.norm ∣ 6 := by
    obtain ⟨y, hy⟩ := h2
    refine ⟨y.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hy]
    simp [norm_def]
  have n3 : x.norm ∣ 2 := by
    have h := dvd_sub n2 n1
    norm_num at h
    exact h
  have hnn : 0 ≤ x.norm := norm_nonneg (by norm_num) x
  have hle := Int.le_of_dvd (by norm_num) n3
  have hne : x.norm ≠ 0 := by
    intro h0
    rw [h0] at n3
    norm_num at n3
  have hcases : x.norm = 1 ∨ x.norm = 2 := by omega
  rcases hcases with h | h
  · have hu := (norm_eq_one_iff' (by norm_num) x).mp h
    have ht : dedeFiveP = ⊤ := by rw [hx', Ideal.span_singleton_eq_top.mpr hu]
    have h3 := (dede_mem_fiveP 1).mp (ht ▸ Submodule.mem_top)
    norm_num at h3
  · rw [norm_def] at h
    have h5 := mul_self_nonneg x.re
    have h6 : x.im < 1 := by nlinarith
    have h7 : -1 < x.im := by nlinarith
    have him : x.im = 0 := by omega
    rw [him] at h
    have h3 : x.re < 2 := by nlinarith
    have h4 : -2 < x.re := by nlinarith
    interval_cases x.re <;> omega

/-- **Proposition (the class group of `ℤ[√-5]`).** The class group of `ℤ[√-5]` has order `2`. It is
generated by the class of `P = (2, 1 + √-5)`.

In Lean: `ℤ[√-5]` is a Dedekind domain by the instance `dede_five_dedekind`. -/
@[book "prop:dede-class-z-sqrt-5"]
theorem dede_class_z_sqrt_5 : Nat.card (DedeClassGroup (ℤ√(-5))) = 2 ∧
    ∃ hP : Ideal.span {2, 1 + sqrtd} ∈ (Ideal (ℤ√(-5)))⁰,
      Subgroup.zpowers (ClassGroup.mk0 ⟨Ideal.span {2, 1 + sqrtd}, hP⟩) = ⊤ := by
  have h20 : (2 : ℤ√(-5)) ≠ 0 := two_ne_zero
  have hP0 : dedeFiveP ≠ ⊥ := by
    intro h
    have h1 : (2 : ℤ√(-5)) ∈ dedeFiveP := Ideal.subset_span (by simp)
    rw [h] at h1
    exact h20 h1
  have hP : dedeFiveP ∈ (Ideal (ℤ√(-5)))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hP0
  have hc1 : ClassGroup.mk0 ⟨dedeFiveP, hP⟩ ≠ 1 := fun h =>
    dede_five_not_principal ((ClassGroup.mk0_eq_one_iff hP).mp h)
  have hall : ∀ C : ClassGroup (ℤ√(-5)), C = 1 ∨ C = ClassGroup.mk0 ⟨dedeFiveP, hP⟩ := by
    intro C
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective C
    obtain ⟨α, J, hα, h, hJ⟩ := dede_five_reduce I (mem_nonZeroDivisors_iff_ne_zero.mp hI)
    have hJ0 : J ∈ (Ideal (ℤ√(-5)))⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      rintro rfl
      rw [mul_zero, mul_eq_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h
      exact h.elim h20 (mem_nonZeroDivisors_iff_ne_zero.mp hI)
    have h1 : ClassGroup.mk0 ⟨I, hI⟩ = ClassGroup.mk0 ⟨J, hJ0⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mpr ⟨2, α, h20, hα, h⟩
    rw [h1]
    rcases hJ with rfl | rfl | rfl
    · exact Or.inl ((ClassGroup.mk0_eq_one_iff hJ0).mpr inferInstance)
    · exact Or.inr rfl
    · exact Or.inl ((ClassGroup.mk0_eq_one_iff hJ0).mpr ⟨⟨2, rfl⟩⟩)
  refine ⟨Nat.card_eq_two_iff.mpr ⟨1, _, hc1.symm, ?_⟩, hP, ?_⟩
  · exact Set.eq_univ_of_forall fun C => hall C
  · rw [eq_top_iff]
    intro C _
    rcases hall C with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

end ZSqrtFive

/-! ### Modules over a Dedekind domain -/

section Modules

open nonZeroDivisors TensorProduct

private theorem dede_split {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N] (φ : M →ₗ[R] N)
    (hφ : Function.Surjective φ) : Nonempty ((LinearMap.ker φ × N) ≃ₗ[R] M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ
  have hs' : ∀ x, φ (s x) = x := fun x => LinearMap.congr_fun hs x
  refine ⟨LinearEquiv.ofBijective ((LinearMap.ker φ).subtype.coprod s) ⟨?_, fun m => ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨a, ha⟩, b⟩ h
    have h1 : a + s b = 0 := h
    have h2 := congrArg φ h1
    rw [map_add, hs', LinearMap.mem_ker.mp ha, zero_add, map_zero] at h2
    subst h2
    rw [map_zero, add_zero] at h1
    subst h1
    exact Submodule.zero_mem _
  · refine ⟨(⟨m - s (φ m), ?_⟩, φ m), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hs', sub_self]
    · change m - s (φ m) + s (φ m) = m
      exact sub_add_cancel _ _

private theorem dede_projective (R : Type u) (M : Type v) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  have _ : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

private theorem dede_finrank_ideal {R : Type u} [CommRing R] [IsDedekindDomain R] (I : Ideal R)
    (hI : I ≠ ⊥) : Module.finrank R I = 1 := by
  have h1 : Module.finrank R I ≤ Module.finrank R R :=
    LinearMap.finrank_le_finrank_of_injective (f := I.subtype) I.injective_subtype
  rw [Module.finrank_self] at h1
  have _ : Nontrivial I := (Submodule.nontrivial_iff_ne_bot).mpr hI
  have h2 : 0 < Module.finrank R I := Module.finrank_pos
  omega

private theorem dede_sum_of_ideals {R : Type u} [CommRing R] [IsDedekindDomain R] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M],
      Module.finrank R M = n → ∃ I : Fin n → Ideal R, (∀ i, I i ≠ ⊥) ∧
        Nonempty (M ≃ₗ[R] ((i : Fin n) → I i)) := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have _ : Subsingleton M := (Module.finrank_zero_iff (R := R)).mp h
    exact ⟨fun _ => ⊤, fun i => i.elim0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ n ih =>
    intro M _ _ _ _ h
    have _ : Module.Projective R M := dede_projective R M
    have _ : Nontrivial M := (Module.finrank_pos_iff (R := R)).mp (by omega)
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual R M, φ m ≠ 0 := by
      by_contra! hc
      exact hm ((Module.forall_dual_apply_eq_zero_iff R m).mp hc)
    let J : Ideal R := LinearMap.range φ
    have hJ : J ≠ ⊥ := fun hb => hφ (by
      have h1 : φ m ∈ J := ⟨m, rfl⟩
      rwa [hb] at h1)
    have _ : Module.Projective R J := dede_projective R J
    obtain ⟨e⟩ := dede_split (N := J) φ.rangeRestrict φ.surjective_rangeRestrict
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ.rangeRestrict)
    have hq1 : Module.finrank R (M ⧸ LinearMap.ker φ.rangeRestrict) = 1 := by
      rw [(φ.rangeRestrict.quotKerEquivOfSurjective φ.surjective_rangeRestrict).finrank_eq]
      exact dede_finrank_ideal J hJ
    obtain ⟨I, hI, ⟨f⟩⟩ := ih (LinearMap.ker φ.rangeRestrict) (by omega)
    refine ⟨Fin.cons J I, fun i => ?_, ⟨?_⟩⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hJ
      · exact hI i
    · exact e.symm.trans ((LinearEquiv.prodComm R _ _).trans
        (((LinearEquiv.refl R J).prodCongr f).trans
          (Fin.consLinearEquiv R (fun i => ((Fin.cons J I : Fin (n + 1) → Ideal R) i)))))

/-- **Proposition (torsion-free modules are sums of ideals).** Let `R` be a Dedekind domain with
field of fractions `K`. Let `M` be a finitely generated torsion-free `R`-module of rank
`n = dim_K (K ⊗ M)`. Then `M` is isomorphic to `I_1 ⊕ ... ⊕ I_n` for nonzero ideals `I_i` of `R`,
and `M` is projective. Conversely, every projective `R`-module is torsion-free. -/
@[book "prop:dede-torsion-free"]
theorem dede_torsion_free (R : Type u) [CommRing R] [DedeDedekind R] (K : Type w)
    [Field K] [Algebra R K] [IsFractionRing R K] (M : Type v) [AddCommGroup M] [Module R M] :
    ((Module.Finite R M ∧ Module.IsTorsionFree R M) →
      (∃ I : Fin (Module.finrank K (K ⊗[R] M)) → Ideal R, (∀ i, I i ≠ ⊥) ∧
        Nonempty (M ≃ₗ[R] ((i : Fin (Module.finrank K (K ⊗[R] M))) → I i))) ∧
      Module.Projective R M) ∧
    (Module.Projective R M → Module.IsTorsionFree R M) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, dede_projective R M⟩, fun h => ?_⟩
  · refine dede_sum_of_ideals _ M ?_
    have _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
      (IsFractionRing.injective R K)
    exact (TensorProduct.isBaseChange R M K).finrank_eq.symm
  · infer_instance

private theorem dede_ker_equiv {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I * J = I ⊓ J) :
    Nonempty ((I * J : Ideal R) ≃ₗ[R] LinearMap.ker (I.subtype.coprod J.subtype)) := by
  have h1 : I * J ≤ I := hIJ ▸ inf_le_left
  have h2 : I * J ≤ J := hIJ ▸ inf_le_right
  let g : (I * J : Ideal R) →ₗ[R] (I × J) :=
    (Submodule.inclusion h1).prod (-Submodule.inclusion h2)
  have hg : Function.Injective g := fun a b hab =>
    Subtype.ext (congrArg (fun z : I × J => (z.1 : R)) hab)
  have hr : LinearMap.range g = LinearMap.ker (I.subtype.coprod J.subtype) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact add_neg_cancel (c : R)
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      have h3 : a + b = 0 := hab
      have h4 : b = -a := (neg_eq_of_add_eq_zero_right h3).symm
      subst h4
      have h5 : a ∈ I * J := by
        rw [hIJ]
        exact ⟨ha, neg_neg a ▸ J.neg_mem hb⟩
      exact ⟨⟨a, h5⟩, rfl⟩
  exact ⟨(LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hr)⟩

private theorem dede_coprime_sum {R : Type u} [CommRing R] (I J : Ideal R) (h : IsCoprime I J) :
    Nonempty ((I × J) ≃ₗ[R] (R × (I * J : Ideal R))) := by
  have hs : Function.Surjective (I.subtype.coprod J.subtype) := by
    intro r
    have h1 : r ∈ I ⊔ J := by
      rw [Ideal.isCoprime_iff_sup_eq.mp h]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h1
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  obtain ⟨e⟩ := dede_split _ hs
  obtain ⟨g⟩ := dede_ker_equiv I J (Ideal.mul_eq_inf_of_isCoprime h)
  exact ⟨e.symm.trans ((LinearEquiv.prodComm R _ _).trans
    ((LinearEquiv.refl R R).prodCongr g.symm))⟩

section Fractional

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
  [IsFractionRing R K]

private theorem dede_scale (I J : FractionalIdeal R⁰ K) (c : K) (hc : c ≠ 0)
    (h : I = FractionalIdeal.spanSingleton R⁰ c * J) :
    Nonempty ((J : Submodule R K) ≃ₗ[R] (I : Submodule R K)) := by
  have hm : ∀ x ∈ J, c * x ∈ I := fun x hx => by
    rw [h]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨x, hx, rfl⟩
  let g : (J : Submodule R K) →ₗ[R] (I : Submodule R K) :=
    ((LinearMap.mulLeft R c).restrict (p := (J : Submodule R K)) (q := (I : Submodule R K)) hm)
  refine ⟨LinearEquiv.ofBijective g ⟨fun a b hab => ?_, ?_⟩⟩
  · exact Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    have hy' : y ∈ I := hy
    rw [h] at hy'
    obtain ⟨x, hx, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy'
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem dede_coe_equiv (I : Ideal R) :
    Nonempty (I ≃ₗ[R] ((I : FractionalIdeal R⁰ K) : Submodule R K)) := by
  let g : I →ₗ[R] ((I : FractionalIdeal R⁰ K) : Submodule R K) :=
    ((Algebra.linearMap R K).restrict (p := I)
      (q := ((I : FractionalIdeal R⁰ K) : Submodule R K))
      fun x hx => (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨x, hx, rfl⟩)
  refine ⟨LinearEquiv.ofBijective g ⟨fun a b hab => ?_, ?_⟩⟩
  · exact Subtype.ext (IsFractionRing.injective R K (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem dede_exists_ideal [IsDomain R] (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ (c : K) (I₀ : Ideal R), c ≠ 0 ∧ I₀ ≠ ⊥ ∧
      I = FractionalIdeal.spanSingleton R⁰ c * (I₀ : FractionalIdeal R⁰ K) := by
  obtain ⟨a, I₀, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  refine ⟨_, I₀, inv_ne_zero (IsFractionRing.to_map_eq_zero_iff.not.mpr ha), ?_, h⟩
  rintro rfl
  rw [FractionalIdeal.coeIdeal_bot, mul_zero] at h
  exact hI h

end Fractional

/-- **Proposition (the sum of two ideals).** Let `R` be a Dedekind domain with field of fractions
`K`. For nonzero fractional ideals `I` and `J` of `R`, `I ⊕ J ≅ R ⊕ IJ`. -/
@[book "prop:dede-sum"]
theorem dede_sum (R : Type u) [CommRing R] [DedeDedekind R] (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (I J : DedeFractional R K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((↥(I : Submodule R K) × ↥(J : Submodule R K)) ≃ₗ[R]
      (R × ↥((I * J : DedeFractional R K) : Submodule R K))) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  obtain ⟨a, I₀, ha, hI₀, rfl⟩ := dede_exists_ideal I hI
  obtain ⟨b, J₀, hb, hJ₀, rfl⟩ := dede_exists_ideal J hJ
  have hI₀' : I₀ ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI₀
  obtain ⟨⟨I₁, hI₁⟩, hc, hcop⟩ :=
    ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 ⟨I₀, hI₀'⟩) hJ₀
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  change Ideal.span {x} * I₁ = Ideal.span {y} * I₀ at hxy
  have hx' : algebraMap R K x ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hx
  have hy' : algebraMap R K y ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hy
  have h1 : (I₀ : FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰
      ((algebraMap R K y)⁻¹ * algebraMap R K x) * (I₁ : FractionalIdeal R⁰ K) := by
    have h2 := congrArg (fun L : Ideal R => (L : FractionalIdeal R⁰ K)) hxy
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at h2
    rw [map_mul, mul_assoc, h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy', map_one, one_mul]
  have hd : (algebraMap R K y)⁻¹ * algebraMap R K x ≠ 0 := mul_ne_zero (inv_ne_zero hy') hx'
  obtain ⟨e⟩ := dede_coprime_sum I₁ J₀ hcop
  obtain ⟨e₁⟩ := dede_coe_equiv (K := K) I₁
  obtain ⟨e₂⟩ := dede_coe_equiv (K := K) J₀
  obtain ⟨e₃⟩ := dede_coe_equiv (K := K) (I₁ * J₀)
  obtain ⟨f₁⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ a * (I₀ : FractionalIdeal R⁰ K))
    (I₁ : FractionalIdeal R⁰ K) (a * ((algebraMap R K y)⁻¹ * algebraMap R K x))
    (mul_ne_zero ha hd) (by rw [h1, ← mul_assoc, ← map_mul])
  obtain ⟨f₂⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ b * (J₀ : FractionalIdeal R⁰ K))
    (J₀ : FractionalIdeal R⁰ K) b hb rfl
  obtain ⟨f₃⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ a * (I₀ : FractionalIdeal R⁰ K) *
      (FractionalIdeal.spanSingleton R⁰ b * (J₀ : FractionalIdeal R⁰ K)))
    ((I₁ * J₀ : Ideal R) : FractionalIdeal R⁰ K)
    (a * ((algebraMap R K y)⁻¹ * algebraMap R K x) * b) (mul_ne_zero (mul_ne_zero ha hd) hb) (by
      rw [h1, FractionalIdeal.coeIdeal_mul, map_mul _ _ b, map_mul _ a]
      ring)
  exact ⟨((e₁.trans f₁).prodCongr (e₂.trans f₂)).symm.trans
    (e.trans ((LinearEquiv.refl R R).prodCongr (e₃.trans f₃)))⟩

private theorem dede_sum_ideal {R : Type u} [CommRing R] [IsDedekindDomain R] (I J : Ideal R)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : Nonempty ((I × J) ≃ₗ[R] (R × (I * J : Ideal R))) := by
  obtain ⟨e⟩ := dede_sum R (FractionRing R) (I : FractionalIdeal R⁰ (FractionRing R))
    (J : FractionalIdeal R⁰ (FractionRing R)) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
    (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
  obtain ⟨e₁⟩ := dede_coe_equiv (K := FractionRing R) I
  obtain ⟨e₂⟩ := dede_coe_equiv (K := FractionRing R) J
  obtain ⟨e₃⟩ := dede_coe_equiv (K := FractionRing R) (I * J)
  rw [FractionalIdeal.coeIdeal_mul] at e₃
  exact ⟨(e₁.prodCongr e₂).trans (e.trans ((LinearEquiv.refl R R).prodCongr e₃.symm))⟩

private theorem dede_rearrange {R A F J Q : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] [AddCommGroup J] [Module R J] [AddCommGroup Q] [Module R Q]
    (e : (A × J) ≃ₗ[R] (R × Q)) : Nonempty ((A × (F × J)) ≃ₗ[R] ((R × F) × Q)) := by
  have e₁ := (LinearEquiv.prodAssoc R A F J).symm
  have e₂ := (LinearEquiv.prodComm R A F).prodCongr (LinearEquiv.refl R J)
  have e₃ := LinearEquiv.prodAssoc R F A J
  have e₄ := (LinearEquiv.refl R F).prodCongr e
  have e₅ := (LinearEquiv.prodAssoc R F R Q).symm
  have e₆ := (LinearEquiv.prodComm R F R).prodCongr (LinearEquiv.refl R Q)
  exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))⟩

private theorem dede_collect {R : Type u} [CommRing R] [IsDedekindDomain R] (n : ℕ) :
    ∀ I : Fin (n + 1) → Ideal R, (∀ i, I i ≠ ⊥) → ∃ J : Ideal R, J ≠ ⊥ ∧
      Nonempty (((i : Fin (n + 1)) → I i) ≃ₗ[R] ((Fin n → R) × J)) := by
  induction n with
  | zero =>
    intro I hI
    have e₁ : (I 0 × ((i : Fin 0) → I i.succ)) ≃ₗ[R] ((i : Fin 1) → I i) :=
      Fin.consLinearEquiv R (fun i : Fin 1 => I i)
    have e₂ := LinearEquiv.prodComm R (I 0) ((i : Fin 0) → I i.succ)
    have e₃ : ((i : Fin 0) → I i.succ) ≃ₗ[R] (Fin 0 → R) := LinearEquiv.ofSubsingleton _ _
    exact ⟨I 0, hI 0, ⟨e₁.symm.trans (e₂.trans (e₃.prodCongr (LinearEquiv.refl R (I 0))))⟩⟩
  | succ n ih =>
    intro I hI
    obtain ⟨J, hJ, ⟨e⟩⟩ := ih (fun i => I i.succ) fun i => hI i.succ
    obtain ⟨f⟩ := dede_sum_ideal (I 0) J (hI 0) hJ
    obtain ⟨g⟩ := dede_rearrange (F := Fin n → R) f
    have e₁ : (I 0 × ((i : Fin (n + 1)) → I i.succ)) ≃ₗ[R] ((i : Fin (n + 2)) → I i) :=
      Fin.consLinearEquiv R (fun i : Fin (n + 2) => I i)
    have e₂ : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
      Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R)
    exact ⟨I 0 * J, mul_ne_zero (hI 0) hJ,
      ⟨e₁.symm.trans (((LinearEquiv.refl R (I 0)).prodCongr e).trans
        (g.trans (e₂.prodCongr (LinearEquiv.refl R _))))⟩⟩

end Modules

section Steinitz

open nonZeroDivisors

/-- The coordinates of an element of `R^a ⊕ J` in `R^a ⊕ R`. -/
def dedeCoord {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R) (i : Fin a ⊕ Unit) :
    ((Fin a → R) × J) →ₗ[R] R :=
  Sum.elim (fun k => LinearMap.proj k ∘ₗ LinearMap.fst R _ _)
    (fun _ => J.subtype ∘ₗ LinearMap.snd R _ _) i

/-- The matrix whose columns are the coordinates of a family in `R^a ⊕ J`. -/
def dedeMat {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (m : Fin a ⊕ Unit → (Fin a → R) × J) : Matrix (Fin a ⊕ Unit) (Fin a ⊕ Unit) R :=
  Matrix.of fun i j => dedeCoord J i (m j)

private theorem dede_det_mem {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (m : Fin a ⊕ Unit → (Fin a → R) × J) : (dedeMat J m).det ∈ J := by
  rw [Matrix.det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (J.mem_of_dvd (Finset.dvd_prod_of_mem _
    (Finset.mem_univ (σ.symm (Sum.inr ())))) ?_) _
  rw [Equiv.apply_symm_apply]
  exact (m (σ.symm (Sum.inr ()))).2.2

private theorem dede_det_surj {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R) (c : J) :
    ∃ m : Fin a ⊕ Unit → (Fin a → R) × J, (dedeMat J m).det = c := by
  refine ⟨Sum.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, c)), ?_⟩
  have h : dedeMat J (Sum.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, c))) =
      Matrix.diagonal (Sum.elim (fun _ : Fin a => (1 : R)) (fun _ : Unit => (c : R))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [dedeMat, dedeCoord, Matrix.diagonal_apply, Pi.single_apply]
    · simp [dedeMat, dedeCoord]
    · simp [dedeMat, dedeCoord]
    · simp [dedeMat, dedeCoord]
  rw [h, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp

private theorem dede_linear_formula {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (ψ : ((Fin a → R) × J) →ₗ[R] R) (c : J) (m : (Fin a → R) × J) :
    (c : R) * ψ m = ∑ k, ((c : R) * ψ (Pi.single k 1, 0)) * m.1 k + ψ (0, c) * m.2 := by
  obtain ⟨x, y⟩ := m
  have h1 : ψ (x, y) = ψ (x, 0) + ψ (0, y) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h2 : ψ (x, 0) = ∑ k, x k * ψ (Pi.single k 1, 0) := by
    have h := LinearMap.pi_apply_eq_sum_univ (ψ ∘ₗ LinearMap.inl R _ _) x
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    have h' : (fun j => if k = j then (1 : R) else 0) = Pi.single k 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [h']
    rfl
  have h3 : (c : R) * ψ (0, y) = ψ (0, c) * y := by
    have h4 : (c : R) • ((0, y) : (Fin a → R) × J) = (y : R) • (0, c) := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact (smul_zero _).trans (smul_zero _).symm
      · exact mul_comm _ _
    have h5 := congrArg ψ h4
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h5
    rw [h5, mul_comm]
  rw [h1, mul_add, h3, h2, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem dede_transport {R : Type u} [CommRing R] {a : ℕ} (J J' : Ideal R)
    (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin a → R) × J')) (c : J) :
    ∃ V : Matrix (Fin a ⊕ Unit) (Fin a ⊕ Unit) R, ∀ m : Fin a ⊕ Unit → (Fin a → R) × J,
      (c : R) ^ (a + 1) * (dedeMat J' fun j => f (m j)).det = V.det * (dedeMat J m).det := by
  refine ⟨Matrix.of fun i j => Sum.elim
    (fun k => (c : R) * dedeCoord J' i (f (Pi.single k 1, 0)))
    (fun _ => dedeCoord J' i (f (0, c))) j, fun m => ?_⟩
  rw [← Matrix.det_mul]
  have h : (c : R) ^ (a + 1) = (c : R) ^ Fintype.card (Fin a ⊕ Unit) := by simp
  rw [h, ← Matrix.det_smul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 := dede_linear_formula J (dedeCoord J' i ∘ₗ f.toLinearMap) c (m j)
  simpa [dedeMat, dedeCoord] using h1

private theorem dede_rank_le {R : Type u} [CommRing R] [IsDomain R] {a b : ℕ} (J J' : Ideal R)
    (hJ : J ≠ ⊥) (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin b → R) × J')) : a ≤ b := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  let g : ((Fin a → R) × R) →ₗ[R] ((Fin a → R) × J) :=
    LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton R J ⟨c, hc⟩)
  have hg : Function.Injective g := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : r * c = s * c := congrArg (fun z => (z.2 : R)) h
    rw [h1, mul_right_cancel₀ hc0 h2]
  let g' : ((Fin b → R) × J') →ₗ[R] ((Fin b → R) × R) :=
    LinearMap.prodMap LinearMap.id J'.subtype
  have hg' : Function.Injective g' := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : (r : R) = s := congrArg Prod.snd h
    rw [h1, Subtype.ext h2]
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := g' ∘ₗ f.toLinearMap ∘ₗ g) (hg'.comp (f.injective.comp hg))
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_self] at h
  omega

private theorem dede_steinitz_class {R : Type u} [CommRing R] [IsDomain R] {K : Type v} [Field K]
    [Algebra R K] [IsFractionRing R K] {a : ℕ} (J J' : Ideal R) (hJ : J ≠ ⊥) (hJ' : J' ≠ ⊥)
    (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin a → R) × J')) : ∃ l : K, l ≠ 0 ∧
      (J' : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ l * (J : FractionalIdeal R⁰ K) := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨V, hV⟩ := dede_transport J J' f ⟨c, hc⟩
  have hcK : algebraMap R K c ^ (a + 1) ≠ 0 :=
    pow_ne_zero _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc0)
  have key : ∀ m : Fin a ⊕ Unit → (Fin a → R) × J,
      algebraMap R K (dedeMat J' fun j => f (m j)).det =
        algebraMap R K V.det / algebraMap R K c ^ (a + 1) *
          algebraMap R K (dedeMat J m).det := by
    intro m
    have h := congrArg (algebraMap R K) (hV m)
    rw [map_mul, map_mul, map_pow] at h
    rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hcK]
  refine ⟨algebraMap R K V.det / algebraMap R K c ^ (a + 1), ?_, le_antisymm ?_ ?_⟩
  · intro h0
    obtain ⟨c', hc', hc0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ'
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J' ⟨c', hc'⟩
    have h := key fun j => f.symm (m j)
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [hm, h0, zero_mul] at h
    exact hc0' (IsFractionRing.to_map_eq_zero_iff.mp h)
  · intro x hx
    obtain ⟨c', hc', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J' ⟨c', hc'⟩
    have h := key fun j => f.symm (m j)
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [hm] at h
    refine FractionalIdeal.mem_singleton_mul.mpr
      ⟨_, FractionalIdeal.mem_coeIdeal_of_mem R⁰ (dede_det_mem J fun j => f.symm (m j)), h⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J ⟨d, hd⟩
    have h := key m
    rw [hm] at h
    rw [← h]
    exact FractionalIdeal.mem_coeIdeal_of_mem R⁰ (dede_det_mem J' fun j => f (m j))

/-- **Theorem (Steinitz).** Let `R` be a Dedekind domain with field of fractions `K`.
1. For nonzero ideals `J` and `J'`, `J ⊕ J' ≅ R ⊕ JJ'`.
2. A finitely generated `R`-module `M ≠ 0` is projective exactly when it is torsion-free. Then
   `M ≅ R^(n-1) ⊕ J` for some `n ≥ 1` and some nonzero ideal `J`.
3. For `n, m ≥ 1` and nonzero ideals `J` and `J'`, `R^(n-1) ⊕ J ≅ R^(m-1) ⊕ J'` exactly when
   `n = m` and `J' = λ J` for some nonzero `λ` in `K`.

In Lean: `J' = λ J` is an equality of fractional ideals in `K`. -/
@[book "thm:dede-steinitz"]
theorem dede_steinitz (R : Type u) [CommRing R] [DedeDedekind R] (K : Type w)
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ J J' : Ideal R, J ≠ ⊥ → J' ≠ ⊥ →
      Nonempty ((J × J') ≃ₗ[R] (R × (J * J' : Ideal R)))) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
      (Module.Projective R M ↔ Module.IsTorsionFree R M) ∧
      (Module.IsTorsionFree R M → ∃ n : ℕ, 1 ≤ n ∧ ∃ J : Ideal R, J ≠ ⊥ ∧
        Nonempty (M ≃ₗ[R] ((Fin (n - 1) → R) × J)))) ∧
    (∀ (n m : ℕ) (J J' : Ideal R), 1 ≤ n → 1 ≤ m → J ≠ ⊥ → J' ≠ ⊥ →
      (Nonempty (((Fin (n - 1) → R) × J) ≃ₗ[R] ((Fin (m - 1) → R) × J')) ↔
        n = m ∧ ∃ l : K, l ≠ 0 ∧ (J' : FractionalIdeal R⁰ K) =
          FractionalIdeal.spanSingleton R⁰ l * (J : FractionalIdeal R⁰ K))) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  refine ⟨dede_sum_ideal, fun M _ _ _ _ => ⟨⟨fun h => ?_, fun h => dede_projective R M⟩,
    fun h => ?_⟩, fun n m J J' hn hm hJ hJ' => ⟨fun ⟨f⟩ => ?_, ?_⟩⟩
  · infer_instance
  · have hpos : 0 < Module.finrank R M := Module.finrank_pos
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank R M = n + 1 := ⟨Module.finrank R M - 1, by omega⟩
    obtain ⟨I, hI, ⟨e⟩⟩ := dede_sum_of_ideals (n + 1) M hn
    obtain ⟨J, hJ, ⟨f⟩⟩ := dede_collect n I hI
    exact ⟨n + 1, by omega, J, hJ, ⟨e.trans f⟩⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
    have hab : a = b := le_antisymm (dede_rank_le J J' hJ f) (dede_rank_le J' J hJ' f.symm)
    subst hab
    exact ⟨rfl, dede_steinitz_class J J' hJ hJ' f⟩
  · rintro ⟨rfl, l, hl, h⟩
    obtain ⟨e⟩ := dede_scale (J' : FractionalIdeal R⁰ K) (J : FractionalIdeal R⁰ K) l hl h
    obtain ⟨e₁⟩ := dede_coe_equiv (K := K) J
    obtain ⟨e₂⟩ := dede_coe_equiv (K := K) J'
    exact ⟨(LinearEquiv.refl R _).prodCongr (e₁.trans (e.trans e₂.symm))⟩

end Steinitz

end Math3.A7
