/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Ordinal.FixedPoint
import Math3.F3.Ch03WellOrdersOrdinals

/-!
# F3 Chapter 4: transfinite induction and recursion

This module states and proves the results of Chapter 4 of the volume F3.

* Transfinite induction on a well-order and on the ordinals, also with three cases.
* Well-founded relations, well-founded induction, and the well-foundedness of `∈`.
* Class functions and transfinite recursion, on the ordinals and on a well-founded relation.
* Normal functions and their fixed points.
* Extensional relations and the Mostowski collapse.

The ordinals of the induction principles are the von Neumann ordinals `x : ZFSet` with
`x.IsOrdinal` of Chapter 3. The recursion theorems take values in a type `X` and run over the
ordinals `Ordinal` of Mathlib, which is the usual form in Lean; there `F ↾ α` is the family
`fun β _ => F β` of the values `F β` for `β < α`. The set `pred_R(x)` is `segBelow R x` of
Chapter 3. Each declaration that carries a statement of the book quotes it in its docstring and has
the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u v

open ZFSet

/-! ### Transfinite induction -/

/-- **Theorem (Transfinite induction).**

1. Let `(W, <)` be a well-order and let `A ⊆ W`. Suppose that for each `a ∈ W`, if `W_a ⊆ A` then
   `a ∈ A`. Then `A = W`.
2. Let `φ(x)` be a formula. Suppose that for each ordinal `α`, if `φ(β)` holds for all `β < α`, then
   `φ(α)` holds. Then `φ(α)` holds for each ordinal `α`. -/
@[book "thm:tfr-induction"]
theorem transfinite_induction :
    (∀ {α : Type u} (r : α → α → Prop) [IsWellOrder α r] (A : Set α),
      (∀ a, segBelow r a ⊆ A → a ∈ A) → A = Set.univ) ∧
      ∀ φ : ZFSet.{u} → Prop, (∀ α, α.IsOrdinal → (∀ β ∈ α, φ β) → φ α) →
        ∀ α, α.IsOrdinal → φ α := by
  refine ⟨fun r _ A h => ?_, fun φ h α => ?_⟩
  · refine Set.eq_univ_of_forall fun a => ?_
    exact (IsWellOrder.wf : WellFounded r).induction a fun a ih => h a fun x hx => ih x hx
  · refine ZFSet.mem_wf.induction (C := fun α => α.IsOrdinal → φ α) α ?_
    intro α ih hα
    exact h α hα fun β hβ => ih β hβ (hα.mem hβ)

/-- **Proposition (Induction with three cases).** Let `φ(x)` be a formula. Suppose that

1. `φ(0)` holds;
2. for each ordinal `α`, `φ(α)` implies `φ(α + 1)`;
3. for each limit ordinal `λ`, if `φ(β)` holds for all `β < λ`, then `φ(λ)` holds.

Then `φ(α)` holds for each ordinal `α`. -/
@[book "prop:tfr-induction-three"]
theorem induction_three (φ : ZFSet.{u} → Prop) (h0 : φ ∅)
    (h1 : ∀ α, α.IsOrdinal → φ α → φ (succ α))
    (h2 : ∀ l, IsLimitOrdinal l → (∀ β ∈ l, φ β) → φ l) : ∀ α, α.IsOrdinal → φ α := by
  refine transfinite_induction.2 φ fun α hα ih => ?_
  rcases (three_kinds hα).1 with rfl | ⟨γ, hγ, rfl⟩ | hl
  · exact h0
  · exact h1 γ hγ (ih γ (mem_succ.2 (Or.inr rfl)))
  · exact h2 α hl ih

/-! ### Well-founded relations -/

/-- **Definition (Well-founded relation).** A relation `R` on a set `A` is well-founded if each
nonempty subset `X` of `A` has an `R`-minimal element. -/
@[book "def:tfr-well-founded"]
def IsWellFoundedRel {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ s : Set α, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, ¬R x m

/-- A well-founded relation of the book is a well-founded relation `WellFounded` of Mathlib. -/
theorem isWellFoundedRel_iff {α : Type u} (R : α → α → Prop) :
    IsWellFoundedRel R ↔ WellFounded R :=
  WellFounded.wellFounded_iff_has_min.symm

/-- **Proposition (Well-founded induction).** Let `R` be a well-founded relation on a set `A`, and
let `X ⊆ A`. Suppose that for each `x ∈ A`, if `pred_R(x) ⊆ X` then `x ∈ X`. Then `X = A`. -/
@[book "prop:tfr-well-founded-induction"]
theorem wellFounded_induction {α : Type u} {R : α → α → Prop} (hR : IsWellFoundedRel R)
    (X : Set α) (h : ∀ x, segBelow R x ⊆ X → x ∈ X) : X = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  exact ((isWellFoundedRel_iff R).1 hR).induction a fun a ih => h a fun x hx => ih x hx

/-- **Proposition (Membership is well-founded).**

1. For each set `A`, the relation `∈` on `A` is well-founded.
2. Each nonempty class `C` has an `∈`-minimal element: some `m ∈ C` with `m ∩ C = ∅`.

In Lean: a class is a predicate `C`, and `m ∩ C = ∅` says that no element of `m` is in `C`. -/
@[book "prop:tfr-epsilon-well-founded"]
theorem mem_wellFounded :
    (∀ A : ZFSet.{u}, IsWellFoundedRel (Subrel (· ∈ ·) (· ∈ A))) ∧
      ∀ C : ZFSet.{u} → Prop, (∃ x, C x) → ∃ m, C m ∧ ∀ y ∈ m, ¬C y := by
  refine ⟨fun A => (isWellFoundedRel_iff _).2 (InvImage.wf Subtype.val ZFSet.mem_wf), ?_⟩
  rintro C ⟨x, hx⟩
  obtain ⟨m, hm, h⟩ := ZFSet.mem_wf.has_min {x | C x} ⟨x, hx⟩
  exact ⟨m, hm, fun y hy hC => h y hC hy⟩

/-! ### Transfinite recursion -/

/-- **Definition (Class function).** A class function `F` is given by a formula `ψ(x, y)`, possibly
with parameters, such that for each `x` there is at most one `y` with `ψ(x, y)`.

In Lean: a formula with parameters is a predicate `ψ` on pairs of sets. -/
@[book "def:tfr-class-function"]
def IsClassFunction (ψ : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ x y y', ψ x y → ψ x y' → y = y'

/-- **Definition (Class function).** The domain of `F` is the class of the `x` for which such a `y`
exists, and `F(x)` is this `y`. We say `F` is a class function on a class `D` when its domain is
`D`. -/
@[book "def:tfr-class-function"]
def IsClassFunctionOn (ψ : ZFSet.{u} → ZFSet.{u} → Prop) (D : ZFSet.{u} → Prop) : Prop :=
  IsClassFunction ψ ∧ ∀ x, D x ↔ ∃ y, ψ x y

/-- Two solutions of a recursion on a well-founded relation are equal. -/
theorem recursion_unique_of_wellFounded {α : Type u} {X : Sort v} {R : α → α → Prop}
    (hR : WellFounded R) (G : (x : α) → ((y : α) → R y x → X) → X) {F F' : α → X}
    (hF : ∀ x, F x = G x fun y _ => F y) (hF' : ∀ x, F' x = G x fun y _ => F' y) : F = F' := by
  funext x
  refine hR.induction (C := fun x => F x = F' x) x fun x ih => ?_
  rw [hF x, hF' x]
  congr 1
  funext y hy
  exact ih y hy

/-- **Theorem (Transfinite recursion).** Let `G` be a class function on all sets. There is a class
function `F` on the ordinals such that `F(α) = G(F ↾ α)` for each ordinal `α`.

In Lean: `G` takes the ordinal `α` and the family `F ↾ α`. -/
@[book "thm:tfr-recursion"]
theorem transfinite_recursion {X : Sort v}
    (G : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → X) → X) :
    ∃ F : Ordinal.{u} → X, ∀ α, F α = G α fun β _ => F β :=
  ⟨wellFounded_lt.fix G, wellFounded_lt.fix_eq G⟩

/-- **Proposition (The solution is unique).** Let `F` and `F'` be class functions on the ordinals
with `F(α) = G(F ↾ α)` and `F'(α) = G(F' ↾ α)` for each ordinal `α`. Then `F(α) = F'(α)` for each
`α`. -/
@[book "prop:tfr-recursion-unique"]
theorem transfinite_recursion_unique {X : Sort v}
    (G : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → X) → X) {F F' : Ordinal.{u} → X}
    (hF : ∀ α, F α = G α fun β _ => F β) (hF' : ∀ α, F' α = G α fun β _ => F' β) :
    ∀ α, F α = F' α :=
  congrFun (recursion_unique_of_wellFounded wellFounded_lt G hF hF')

/-- **Theorem (Recursion on a well-founded relation).** Let `R` be a well-founded relation on a set
`A`, and let `G` be a class function of two variables on all pairs of sets. There is exactly one
function `F` with domain `A` such that `F(x) = G(x, F ↾ pred_R(x))` for each `x ∈ A`. -/
@[book "thm:tfr-recursion-wf"]
theorem wellFounded_recursion {α : Type u} {X : Sort v} {R : α → α → Prop} (hR : WellFounded R)
    (G : (x : α) → ((y : α) → R y x → X) → X) :
    ∃! F : α → X, ∀ x, F x = G x fun y _ => F y :=
  ⟨hR.fix G, hR.fix_eq G, fun _ hF' =>
    recursion_unique_of_wellFounded hR G hF' (hR.fix_eq G)⟩

/-- **Proposition (Recursion with three cases).** Let `a` be a set, and let `G₁` and `G₂` be class
functions on all sets. There is exactly one class function `F` on the ordinals such that

1. `F(0) = a`;
2. `F(α + 1) = G₁(F(α))` for each ordinal `α`;
3. `F(λ) = G₂(F ↾ λ)` for each limit ordinal `λ`. -/
@[book "prop:tfr-three-cases"]
theorem recursion_three {X : Type v} (a : X) (G₁ : X → X)
    (G₂ : (l : Ordinal.{u}) → ((β : Ordinal.{u}) → β < l → X) → X) :
    ∃! F : Ordinal.{u} → X, F 0 = a ∧ (∀ α, F (α + 1) = G₁ (F α)) ∧
      ∀ l, Order.IsSuccLimit l → F l = G₂ l fun β _ => F β := by
  refine ⟨fun o => Ordinal.limitRecOn (motive := fun _ => X) o a (fun _ x => G₁ x)
    (fun l _ ih => G₂ l ih), ⟨Ordinal.limitRecOn_zero _ _ _,
    fun α => Ordinal.limitRecOn_add_one _ _ _ _,
    fun l hl => Ordinal.limitRecOn_limit _ _ _ _ hl⟩, ?_⟩
  rintro F ⟨h0, h1, h2⟩
  funext o
  refine wellFounded_lt.induction (C := fun o => F o = Ordinal.limitRecOn (motive := fun _ => X)
    o a (fun _ x => G₁ x) (fun l _ ih => G₂ l ih)) o fun o ih => ?_
  rcases Ordinal.zero_or_succ_or_isSuccLimit o with rfl | ⟨p, rfl⟩ | hl
  · rw [h0, Ordinal.limitRecOn_zero]
  · rw [Order.succ_eq_add_one, h1, Ordinal.limitRecOn_add_one,
      ih p (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ p)]
  · rw [h2 o hl, Ordinal.limitRecOn_limit _ _ _ _ hl]
    congr 1
    funext β hβ
    exact ih β hβ

/-! ### Normal functions -/

/-- **Definition (Normal function).** A class function `f` from the ordinals to the ordinals is a
normal function if

1. it is strictly increasing: `α < β` implies `f(α) < f(β)`;
2. it is continuous: `f(λ) = sup_{β < λ} f(β)` for each limit ordinal `λ`.

In Lean: `f(λ)` is the least upper bound of the set `{f(β) : β < λ}`. -/
@[book "def:tfr-normal"]
def IsNormalFunction (f : Ordinal.{u} → Ordinal.{u}) : Prop :=
  StrictMono f ∧ ∀ l, Order.IsSuccLimit l → IsLUB (f '' Set.Iio l) (f l)

/-- A normal function of the book is a normal function `Order.IsNormal` of Mathlib. -/
theorem isNormalFunction_iff (f : Ordinal.{u} → Ordinal.{u}) :
    IsNormalFunction f ↔ Order.IsNormal f :=
  ⟨fun h => ⟨h.1, fun hl => (h.2 _ hl).2⟩,
    fun h => ⟨h.strictMono, fun _ hl => h.isLUB_image_Iio_of_isSuccLimit hl⟩⟩

/-- **Theorem (Fixed points of normal functions).** Let `f` be a normal function and `α` an
ordinal.

1. The ordinal `β = sup_{n < ω} f^n(α)` is a fixed point of `f`, and it is the least fixed point
   `≥ α`.
2. The supremum of a nonempty set of fixed points of `f` is a fixed point.

So the fixed points of `f` form a class with no upper bound, and it is closed under suprema of sets.

In Lean: a set of ordinals is a set `S` that is bounded above. -/
@[book "thm:tfr-fixed-point"]
theorem normal_fixed_point {f : Ordinal.{u} → Ordinal.{u}} (hf : IsNormalFunction f)
    (α : Ordinal.{u}) :
    (f (⨆ n : ℕ, f^[n] α) = ⨆ n : ℕ, f^[n] α ∧ α ≤ ⨆ n : ℕ, f^[n] α ∧
        ∀ γ, α ≤ γ → f γ = γ → (⨆ n : ℕ, f^[n] α) ≤ γ) ∧
      (∀ S : Set Ordinal.{u}, S.Nonempty → BddAbove S → (∀ x ∈ S, f x = x) →
        f (sSup S) = sSup S) ∧
      ¬BddAbove (Function.fixedPoints f) := by
  have hn := (isNormalFunction_iff f).1 hf
  refine ⟨?_, fun S hne hbdd hS => ?_, Ordinal.not_bddAbove_fp hn⟩
  · rw [Ordinal.iSup_iterate_eq_nfp]
    exact ⟨Ordinal.nfp_fp hn α, Ordinal.le_nfp f α,
      fun γ hαγ hγ => Ordinal.nfp_le_fp hn.monotone hαγ hγ.le⟩
  · have hlub : IsLUB S (sSup S) := isLUB_csSup hne hbdd
    have himg : f '' S = S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hS y hy]
      · intro hx
        exact ⟨x, hx, hS x hx⟩
    have h := hn.leftOrdContinuous hne hlub
    rw [himg] at h
    exact h.unique hlub

/-! ### The Mostowski collapse -/

/-- **Definition (Extensional relation).** A relation `R` on a set `A` is extensional if for all
`x, y ∈ A`, `pred_R(x) = pred_R(y)` implies `x = y`. -/
@[book "def:tfr-extensional"]
def IsExtensionalRel {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ x y, segBelow R x = segBelow R y → x = y

/-- The Mostowski collapse of a well-founded relation `R`, given by the recursion
`π(x) = {π(y) : y R x}`. -/
noncomputable def collapse {α : Type u} {R : α → α → Prop} (hR : WellFounded R) :
    α → ZFSet.{u} :=
  hR.fix fun x ih => ZFSet.range fun y : {y // R y x} => ih y.1 y.2

theorem collapse_eq {α : Type u} {R : α → α → Prop} (hR : WellFounded R) (x : α) :
    collapse hR x = ZFSet.range fun y : {y // R y x} => collapse hR y.1 :=
  hR.fix_eq _ x

theorem mem_collapse {α : Type u} {R : α → α → Prop} (hR : WellFounded R) {x : α}
    {z : ZFSet.{u}} : z ∈ collapse hR x ↔ ∃ y, R y x ∧ collapse hR y = z := by
  rw [collapse_eq, mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- **Theorem (Mostowski collapse).** Let `R` be a well-founded and extensional relation on a set
`A`. There is exactly one transitive set `T` and exactly one bijection `π : A → T` such that
`y R x ↔ π(y) ∈ π(x)` for all `x, y ∈ A`. It is given by the recursion `π(x) = {π(y) : y R x}`.

In Lean: `π` is `collapse hR` and `T` is its range. -/
@[book "thm:tfr-mostowski"]
theorem mostowski {α : Type u} {R : α → α → Prop} (hR : WellFounded R)
    (hext : IsExtensionalRel R) :
    ((ZFSet.range (collapse hR)).IsTransitive ∧ Function.Injective (collapse hR) ∧
        (∀ x y, R y x ↔ collapse hR y ∈ collapse hR x) ∧
        ∀ x, collapse hR x = ZFSet.range fun y : {y // R y x} => collapse hR y.1) ∧
      ∀ (T : ZFSet.{u}) (π : α → ZFSet.{u}), T.IsTransitive → (∀ x, π x ∈ T) →
        (∀ t ∈ T, ∃ x, π x = t) → (∀ x y, R y x ↔ π y ∈ π x) →
        π = collapse hR ∧ T = ZFSet.range (collapse hR) := by
  have hinj : Function.Injective (collapse hR) := by
    intro x
    refine hR.induction x (C := fun x => ∀ y, collapse hR x = collapse hR y → x = y) ?_
    intro x ih y hxy
    refine hext x y (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · have hmem : collapse hR z ∈ collapse hR y := by
        rw [← hxy]
        exact (mem_collapse hR).2 ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := (mem_collapse hR).1 hmem
      have e := ih z hz w hwz.symm
      change R z y
      rw [e]
      exact hw
    · have hmem : collapse hR z ∈ collapse hR x := by
        rw [hxy]
        exact (mem_collapse hR).2 ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := (mem_collapse hR).1 hmem
      have e := ih w hw z hwz
      change R z x
      rw [← e]
      exact hw
  refine ⟨⟨fun t ht s hs => ?_, hinj, fun x y => ⟨fun h => (mem_collapse hR).2 ⟨y, h, rfl⟩,
    fun h => ?_⟩, collapse_eq hR⟩, fun T π hT hmem hsurj hrel => ?_⟩
  · obtain ⟨x, rfl⟩ := mem_range.1 ht
    obtain ⟨y, -, rfl⟩ := (mem_collapse hR).1 hs
    exact mem_range.2 ⟨y, rfl⟩
  · obtain ⟨w, hw, he⟩ := (mem_collapse hR).1 h
    rw [← hinj he]
    exact hw
  · have heq : ∀ x, π x = collapse hR x := by
      intro x
      refine hR.induction (C := fun x => π x = collapse hR x) x fun x ih => ?_
      rw [collapse_eq]
      refine ZFSet.ext fun z => ?_
      rw [mem_range]
      constructor
      · intro hz
        obtain ⟨y, rfl⟩ := hsurj z (hT _ (hmem x) hz)
        have hy : R y x := (hrel x y).2 hz
        exact ⟨⟨y, hy⟩, (ih y hy).symm⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        change collapse hR y ∈ π x
        rw [← ih y hy]
        exact (hrel x y).1 hy
    refine ⟨funext heq, ZFSet.ext fun t => ?_⟩
    rw [mem_range]
    constructor
    · intro ht
      obtain ⟨x, rfl⟩ := hsurj t ht
      exact ⟨x, (heq x).symm⟩
    · rintro ⟨x, rfl⟩
      rw [← heq x]
      exact hmem x

end Math3.F3
