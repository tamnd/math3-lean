/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Group
import Math3.F8.Ch02Coloring

/-!
# F8 Chapter 2: ordered groups

This module treats the invariant linear orders on a group, from Chapter 2 of the volume F8.

* An invariant linear order is the same as its set of positive elements.
* A group is orderable when each finitely generated subgroup is orderable.
* Levi's theorem: an abelian group is orderable when it is torsion-free.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open Filter

section Group

variable {G : Type*} [Group G]

/-- **Definition (Orderable group).** A linear order `<` on a group `G` is *invariant* if
`x < y` implies `u x v < u y v` for all `x, y, u, v ∈ G`.

Partial: The orderable group is left out here; it is `CpctIsOrderable`. -/
@[book "def:cpct-orderable-group"]
structure CpctIsInvariantOrder (r : G → G → Prop) : Prop extends CpctIsLinearOrder r where
  mul : ∀ x y u v, r x y → r (u * x * v) (u * y * v)

variable (G) in
/-- **Definition (Orderable group), continued.** A group is an orderable group if it has an
invariant linear order.

Partial: The invariant order is left out here as a separate notion; it is `CpctIsInvariantOrder`. -/
@[book "def:cpct-orderable-group"]
def CpctIsOrderable : Prop :=
  ∃ r : G → G → Prop, CpctIsInvariantOrder r

/-- The three properties of the set `P` of the positive elements of an invariant linear order:
1. if `x, y ∈ P`, then `x y ∈ P`;
2. for each `x ∈ G` exactly one of `x ∈ P`, `x = 1`, `x⁻¹ ∈ P` is true;
3. if `x ∈ P` and `g ∈ G`, then `g⁻¹ x g ∈ P`. -/
structure CpctIsCone (P : Set G) : Prop where
  mul : ∀ x y, x ∈ P → y ∈ P → x * y ∈ P
  tri : ∀ x, (x ∈ P ∧ x ≠ 1 ∧ x⁻¹ ∉ P) ∨ (x ∉ P ∧ x = 1 ∧ x⁻¹ ∉ P) ∨
    (x ∉ P ∧ x ≠ 1 ∧ x⁻¹ ∈ P)
  conj : ∀ x g, x ∈ P → g⁻¹ * x * g ∈ P

namespace CpctIsInvariantOrder

variable {r : G → G → Prop}

theorem iff_one_lt (h : CpctIsInvariantOrder r) (x y : G) : r x y ↔ r 1 (x⁻¹ * y) := by
  constructor
  · intro hxy
    have := h.mul x y x⁻¹ 1 hxy
    rwa [inv_mul_cancel, mul_one, mul_one] at this
  · intro hxy
    have := h.mul 1 (x⁻¹ * y) x 1 hxy
    rwa [mul_one, mul_one, mul_one, mul_inv_cancel_left] at this

theorem one_lt_mul (h : CpctIsInvariantOrder r) {x y : G} (hx : r 1 x) (hy : r 1 y) :
    r 1 (x * y) := by
  have := h.mul 1 x 1 y hx
  rw [one_mul, one_mul, one_mul] at this
  exact h.trans _ _ _ hy this

theorem one_lt_or (h : CpctIsInvariantOrder r) {x : G} (hx : x ≠ 1) : r 1 x ∨ r 1 x⁻¹ := by
  rcases h.total 1 x hx.symm with h1 | h1
  · exact Or.inl h1
  · right
    have := (h.iff_one_lt x 1).1 h1
    rwa [mul_one] at this

theorem isCone (h : CpctIsInvariantOrder r) : CpctIsCone {x : G | r 1 x} where
  mul _ _ hx hy := h.one_lt_mul hx hy
  tri x := by
    have hno : r 1 x → ¬r 1 x⁻¹ := fun h1 h2 => by
      have := h.one_lt_mul h1 h2
      rw [mul_inv_cancel] at this
      exact h.irrefl 1 this
    by_cases hx : x = 1
    · subst hx
      refine Or.inr (Or.inl ⟨h.irrefl 1, rfl, ?_⟩)
      rw [inv_one]
      exact h.irrefl 1
    · rcases h.one_lt_or hx with h1 | h1
      · exact Or.inl ⟨h1, hx, hno h1⟩
      · exact Or.inr (Or.inr ⟨fun h2 => hno h2 h1, hx, h1⟩)
  conj x g hx := by
    have := h.mul 1 x g⁻¹ g hx
    rwa [mul_one, inv_mul_cancel] at this

end CpctIsInvariantOrder

/-- The order `x < y ↔ x⁻¹ y ∈ P` of a set `P` with the three properties. -/
theorem CpctIsCone.isInvariantOrder {P : Set G} (h : CpctIsCone P) :
    CpctIsInvariantOrder fun x y : G => x⁻¹ * y ∈ P where
  irrefl x hx := by
    rw [inv_mul_cancel] at hx
    rcases h.tri 1 with h1 | h1 | h1
    · exact h1.2.1 rfl
    · exact h1.1 hx
    · exact h1.1 hx
  trans x y z hxy hyz := by
    have := h.mul _ _ hxy hyz
    rwa [mul_assoc, mul_inv_cancel_left] at this
  total x y hne := by
    have hne' : x⁻¹ * y ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1)
    rcases h.tri (x⁻¹ * y) with h1 | h1 | h1
    · exact Or.inl h1.1
    · exact absurd h1.2.1 hne'
    · right
      have := h1.2.2
      rwa [mul_inv_rev, inv_inv] at this
  mul x y u v hxy := by
    have e : (u * x * v)⁻¹ * (u * y * v) = v⁻¹ * (x⁻¹ * y) * v := by group
    rw [e]
    exact h.conj _ v hxy

variable (G) in
/-- The map `< ↦ P = {x ∈ G : 1 < x}` from the invariant linear orders to the subsets with the
three properties. -/
def cpctCone (r : {r : G → G → Prop // CpctIsInvariantOrder r}) :
    {P : Set G // CpctIsCone P} :=
  ⟨{x | r.1 1 x}, r.2.isCone⟩

variable (G) in
/-- **Lemma (Positive elements).** The map `< ↦ P = {x ∈ G : 1 < x}` is a bijection between the
invariant linear orders on `G` and the subsets `P` of `G` with these properties:

1. if `x, y ∈ P`, then `x y ∈ P`;
2. for each `x ∈ G` exactly one of `x ∈ P`, `x = 1`, `x⁻¹ ∈ P` is true;
3. if `x ∈ P` and `g ∈ G`, then `g⁻¹ x g ∈ P`.

In Lean: the map is `cpctCone G`, and the three properties are `CpctIsCone P`. -/
@[book "lem:cpct-cone"]
theorem cpct_cone : Function.Bijective (cpctCone G) := by
  constructor
  · intro r s hrs
    have hP : ∀ x, r.1 1 x ↔ s.1 1 x := fun x =>
      Set.ext_iff.1 (congrArg Subtype.val hrs) x
    refine Subtype.ext ?_
    funext x y
    exact propext (((r.2.iff_one_lt x y).trans (hP _)).trans (s.2.iff_one_lt x y).symm)
  · intro P
    refine ⟨⟨_, P.2.isInvariantOrder⟩, Subtype.ext ?_⟩
    ext x
    change (1 : G)⁻¹ * x ∈ P.1 ↔ x ∈ P.1
    rw [inv_one, one_mul]

/-- The powers of a positive element are positive. -/
theorem CpctIsInvariantOrder.one_lt_pow {r : G → G → Prop} (h : CpctIsInvariantOrder r) {x : G}
    (hx : r 1 x) (n : ℕ) : r 1 (x ^ (n + 1)) := by
  induction n with
  | zero => rwa [zero_add, pow_one]
  | succ n ih =>
    rw [pow_succ]
    exact h.one_lt_mul ih hx

/-- A group is orderable when it has an injective homomorphism into an orderable group. -/
theorem CpctIsOrderable.of_injective {H : Type*} [Group H] (h : CpctIsOrderable G) (f : H →* G)
    (hf : Function.Injective f) : CpctIsOrderable H := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun x y => r (f x) (f y), ⟨⟨⟨fun x => hr.irrefl _, fun x y z => hr.trans _ _ _⟩,
    fun x y hne => hr.total _ _ (hf.ne hne)⟩, fun x y u v hxy => ?_⟩⟩
  rw [map_mul, map_mul, map_mul, map_mul]
  exact hr.mul _ _ _ _ hxy

variable (G) in
/-- **Proposition (A local test).** A group `G` is orderable if and only if each finitely
generated subgroup of `G` is orderable. -/
@[book "prop:cpct-order-local"]
theorem cpct_order_local :
    CpctIsOrderable G ↔ ∀ H : Subgroup G, H.FG → CpctIsOrderable H := by
  classical
  refine ⟨fun h H _ => h.of_injective H.subtype H.subtype_injective, fun h => ?_⟩
  have h' : ∀ F : Finset G, CpctIsOrderable (Subgroup.closure (F : Set G)) := fun F =>
    h _ (Subgroup.isMulFG_iff.2 ⟨F, rfl⟩)
  choose r hr using h'
  let U : Ultrafilter (Finset G) := Ultrafilter.of atTop
  have hmem : ∀ x : G, ∀ᶠ F : Finset G in U, x ∈ Subgroup.closure (F : Set G) := by
    intro x
    have hx : ∀ᶠ F in (atTop : Filter (Finset G)), {x} ≤ F := eventually_ge_atTop {x}
    refine (hx.filter_mono (Ultrafilter.of_le atTop)).mono fun F hF => ?_
    exact Subgroup.subset_closure (Finset.mem_coe.2 (hF (Finset.mem_singleton_self x)))
  let s : Finset G → G → G → Prop := fun F x y =>
    ∃ (hx : x ∈ Subgroup.closure (F : Set G)) (hy : y ∈ Subgroup.closure (F : Set G)),
      r F ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun x y => ∀ᶠ F in (U : Filter (Finset G)), s F x y, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro x hx
    obtain ⟨F, hx, _, hF⟩ := hx.exists
    exact (hr F).irrefl _ hF
  · intro x y z hxy hyz
    filter_upwards [hxy, hyz]
    rintro F ⟨hx, hy, h1⟩ ⟨_, hz, h2⟩
    exact ⟨hx, hz, (hr F).trans _ _ _ h1 h2⟩
  · intro x y hne
    refine Ultrafilter.eventually_or.1 ?_
    filter_upwards [hmem x, hmem y] with F hx hy
    rcases (hr F).total ⟨x, hx⟩ ⟨y, hy⟩ fun e => hne (congrArg Subtype.val e) with h1 | h1
    · exact Or.inl ⟨hx, hy, h1⟩
    · exact Or.inr ⟨hy, hx, h1⟩
  · intro x y u v hxy
    filter_upwards [hxy, hmem u, hmem v]
    rintro F ⟨hx, hy, h1⟩ hu hv
    exact ⟨mul_mem (mul_mem hu hx) hv, mul_mem (mul_mem hu hy) hv,
      (hr F).mul _ _ ⟨u, hu⟩ ⟨v, hv⟩ h1⟩

end Group

/-- A finitely generated torsion-free abelian group is orderable: it is `ℤ^n`, which has the
lexicographic order. -/
theorem cpct_orderable_of_fg {H : Type*} [CommGroup H] (hfg : Group.FG H)
    (h : ∀ x : H, x ≠ 1 → ∀ n : ℕ, n ≠ 0 → x ^ n ≠ 1) : CpctIsOrderable H := by
  have hfin : Module.Finite ℤ (Additive H) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 hfg)
  have key : ∀ (n : ℕ) (m : Additive H), n • m = 0 → n = 0 ∨ m = 0 := by
    intro n m hm
    by_contra hc
    rw [not_or] at hc
    refine h (Additive.toMul m) (fun e => hc.2 (Additive.toMul.injective e)) n hc.1 ?_
    rw [← toMul_nsmul, hm]
    rfl
  have htf : Module.IsTorsionFree ℤ (Additive H) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun z m hz => ?_
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [natCast_zsmul] at hz
      exact (key n m hz).imp (fun e => by rw [e, Nat.cast_zero]) id
    · rw [neg_smul, neg_eq_zero, natCast_zsmul] at hz
      exact (key n m hz).imp (fun e => by rw [e, Nat.cast_zero, neg_zero]) id
  let b := Module.finBasis ℤ (Additive H)
  let f : H → Πₗ _ : Fin (Module.finrank ℤ (Additive H)), ℤ := fun x =>
    toLex (b.equivFun (Additive.ofMul x))
  have hf : Function.Injective f := fun x y hxy =>
    Additive.ofMul.injective (b.equivFun.injective (toLex.injective hxy))
  have hmul : ∀ x y, f (x * y) = f x + f y := fun x y => by
    change toLex (b.equivFun (Additive.ofMul x + Additive.ofMul y)) = _
    rw [map_add]
    rfl
  refine ⟨fun x y => f x < f y, ⟨⟨⟨fun x => lt_irrefl _, fun x y z => lt_trans⟩,
    fun x y hne => lt_or_gt_of_ne (hf.ne hne)⟩, fun x y u v hxy => ?_⟩⟩
  rw [hmul, hmul, hmul, hmul]
  gcongr

/-- **Theorem (Levi).** An abelian group is orderable if and only if it is torsion-free.

In Lean: `G` is torsion-free if `x ^ n ≠ 1` for each `x ≠ 1` and each `n ≠ 0`. -/
@[book "thm:cpct-levi"]
theorem cpct_levi (G : Type*) [CommGroup G] :
    CpctIsOrderable G ↔ ∀ x : G, x ≠ 1 → ∀ n : ℕ, n ≠ 0 → x ^ n ≠ 1 := by
  constructor
  · rintro ⟨r, hr⟩ x hx n hn hxn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rcases hr.one_lt_or hx with h1 | h1
    · have := hr.one_lt_pow h1 m
      rw [← Nat.succ_eq_add_one, hxn] at this
      exact hr.irrefl 1 this
    · have := hr.one_lt_pow h1 m
      rw [← Nat.succ_eq_add_one, inv_pow, hxn, inv_one] at this
      exact hr.irrefl 1 this
  · intro h
    refine (cpct_order_local G).2 fun H hH => ?_
    refine cpct_orderable_of_fg ((Group.fg_iff_subgroup_fg H).2 hH) fun x hx n hn hxn => ?_
    refine h x (fun e => hx (Subtype.ext e)) n hn ?_
    rw [← Subgroup.coe_pow, hxn, Subgroup.coe_one]

end Math3.F8
