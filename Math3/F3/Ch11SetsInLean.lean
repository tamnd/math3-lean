/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.ZFC.Class
import Math3.F3.Ch10CumulativeHierarchy

/-!
# F3 Chapter 11: sets in Lean

This module states and proves the results of Chapter 11 of the volume F3.

* Cardinals and ordinals as quotients of types, and Burali-Forti in Lean.
* Pre-sets, and the axioms of ZFC for the type `ZFSet`.
* The three theorems of the milestone in Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

open Cardinal Ordinal ZFSet

/-! ### Cardinals and ordinals as quotients -/

/-- **Proposition (Cardinals as a quotient).** For types `α` and `β` in `Type u`, the relation
"there is an equivalence `α ≃ β`" is an equivalence relation, and `Cardinal.{u}` is the quotient of
`Type u` by it. So `#α = #β` if and only if there is a bijection from `α` to `β`.

In Lean: each cardinal is `#α` for a type `α`, since `Cardinal.{u}` is the quotient. -/
@[book "prop:stl-cardinal-quotient"]
theorem cardinal_quotient :
    Equivalence (fun α β : Type u => Nonempty (α ≃ β)) ∧
      (∀ α β : Type u, #α = #β ↔ Nonempty (α ≃ β)) ∧ ∀ c : Cardinal.{u}, ∃ α : Type u, #α = c :=
  ⟨⟨fun α => ⟨Equiv.refl α⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩,
    fun _ _ => Cardinal.eq, fun c => ⟨c.out, mk_out c⟩⟩

/-- **Proposition (Ordinals as a quotient).** Two well-orders `r` on `α` and `s` on `β`, with `α`
and `β` in `Type u`, have the same ordinal if and only if there is an order isomorphism `r ≃r s`.
The type `Ordinal.{u}` is the quotient of the well-orders in `Type u` by order isomorphism.

In Lean: each ordinal `o` is the type of the well-order `<` on the type `o.ToType`. -/
@[book "prop:stl-ordinal-quotient"]
theorem ordinal_quotient :
    (∀ (α β : Type u) (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
      [IsWellOrder β s], type r = type s ↔ Nonempty (r ≃r s)) ∧
      ∀ o : Ordinal.{u}, typeLT o.ToType = o :=
  ⟨fun _ _ _ _ _ _ => type_eq, type_toType⟩

/-- **Proposition (Burali-Forti in Lean).** The type `Ordinal.{u}` is not equivalent to any type
in `Type u`. -/
@[book "prop:stl-not-small"]
theorem ordinal_not_small : ¬∃ α : Type u, Nonempty (Ordinal.{u} ≃ α) := by
  rintro ⟨α, e⟩
  exact not_small_ordinal.{u, u} ⟨⟨α, e⟩⟩

/-! ### Pre-sets and ZFSet -/

/-- **Definition (Pre-set).** A pre-set in universe `u` is `PSet.mk α A`, where `α` is a type in
`Type u` and `A : α → PSet` gives a pre-set for each index. The pre-sets `A a` are the members.

In Lean: the pre-sets are the pre-sets `PSet` of Mathlib. -/
@[book "def:stl-pre-set"]
abbrev PreSet : Type (u + 1) :=
  PSet.{u}

/-- **Definition (Pre-set).** Two pre-sets `PSet.mk α A` and `PSet.mk β B` are extensionally
equal, written `≈`, when each `A a` is extensionally equal to some `B b`, and each `B b` to some
`A a`.

In Lean: this is the relation `PSet.Equiv` of Mathlib; `preSetEquiv_mk` gives its recursion. -/
@[book "def:stl-pre-set"]
def PreSetEquiv (x y : PreSet.{u}) : Prop :=
  PSet.Equiv x y

theorem preSetEquiv_mk (α β : Type u) (A : α → PreSet.{u}) (B : β → PreSet.{u}) :
    PreSetEquiv (PSet.mk α A) (PSet.mk β B) ↔
      (∀ a, ∃ b, PreSetEquiv (A a) (B b)) ∧ ∀ b, ∃ a, PreSetEquiv (A a) (B b) :=
  Iff.rfl

/-- **Theorem (ZFSet is a model of ZFC).** With the membership that pre-sets give, the type
`ZFSet.{u}` satisfies each axiom of ZFC. Mathlib proves each axiom as a theorem about `ZFSet`.

In Lean: the axioms are extensionality, the empty set, pairing, union, power set, separation,
replacement, infinity, foundation and choice, in this order. -/
@[book "thm:stl-zfset-axioms"]
theorem zfset_axioms :
    (∀ x y : ZFSet.{u}, (∀ z, z ∈ x ↔ z ∈ y) → x = y) ∧
    (∀ z : ZFSet.{u}, z ∉ (∅ : ZFSet.{u})) ∧
    (∀ x y : ZFSet.{u}, ∃ p : ZFSet.{u}, ∀ z, z ∈ p ↔ z = x ∨ z = y) ∧
    (∀ x : ZFSet.{u}, ∃ U : ZFSet.{u}, ∀ z, z ∈ U ↔ ∃ y ∈ x, z ∈ y) ∧
    (∀ x : ZFSet.{u}, ∃ P : ZFSet.{u}, ∀ z, z ∈ P ↔ z ⊆ x) ∧
    (∀ (φ : ZFSet.{u} → Prop) (x : ZFSet.{u}), ∃ S : ZFSet.{u}, ∀ z, z ∈ S ↔ z ∈ x ∧ φ z) ∧
    (∀ (F : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}), ∃ R : ZFSet.{u},
      ∀ z, z ∈ R ↔ ∃ y ∈ x, F y = z) ∧
    (∃ I : ZFSet.{u}, ∅ ∈ I ∧ ∀ n ∈ I, insert n n ∈ I) ∧
    (∀ x : ZFSet.{u}, x ≠ ∅ → ∃ y ∈ x, x ∩ y = ∅) ∧
    (∀ x : ZFSet.{u}, ∅ ∉ x → ∃ f : ZFSet.{u}, IsFunc x (⋃₀ x) f ∧
      ∀ y ∈ x, ∃ z ∈ y, pair y z ∈ f) := by
  refine ⟨fun x y h => ZFSet.ext h, notMem_empty, fun x y => ⟨{x, y}, fun z => mem_pair⟩,
    fun x => ⟨⋃₀ x, fun z => mem_sUnion⟩, fun x => ⟨powerset x, fun z => mem_powerset⟩,
    fun φ x => ⟨ZFSet.sep φ x, fun z => mem_sep⟩, fun F x => ⟨range fun y : x => F y, ?_⟩,
    ⟨ZFSet.omega, ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩, regularity, fun x h => ?_⟩
  · intro z
    rw [mem_range]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hFy⟩ => ⟨⟨y, hy⟩, hFy⟩⟩
  · refine ⟨choice x, choice_isFunc x h, fun y hy => ⟨_, choice_mem_aux x h y hy, ?_⟩⟩
    exact (@mem_map _ (Classical.allZFSetDefinable _) _ _).2 ⟨y, hy, rfl⟩

/-! ### The milestone -/

/-- **Theorem (The milestone in Mathlib).** Mathlib proves the following three theorems.

1. For each infinite cardinal `κ`, `κ · κ = κ`.
2. If `κ_i < μ_i` for each `i ∈ I`, then `∑_{i ∈ I} κ_i < ∏_{i ∈ I} μ_i`.
3. `2^ℵ_0 ≠ ℵ_ω`. -/
@[book "thm:stl-milestone"]
theorem milestone :
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → κ * κ = κ) ∧
      (∀ (I : Type u) (κ μ : I → Cardinal.{u}), (∀ i, κ i < μ i) → sum κ < prod μ) ∧
      (2 : Cardinal.{u}) ^ ℵ₀ ≠ ℵ_ ω :=
  ⟨fun _ h => mul_eq_self h, fun _ _ _ h => sum_lt_prod _ _ h,
    two_power_aleph0_ne_aleph_omega0⟩

end Math3.F3
