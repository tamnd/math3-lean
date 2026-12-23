/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Subobject.Comma
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Separation.Hausdorff
import Math3.F6.Ch06Adjunctions

/-!
# F6 Chapter 7: Adjoint functor theorems

The statements of Chapter 7 of F6 Category Theory. The comma category `(X ↓ G)` is Mathlib's
`StructuredArrow X G`, the solution set condition is Mathlib's `SolutionSetCondition`, and a
coseparating set is Mathlib's `ObjectProperty.IsCoseparating`. The categories `C` and `D` have
their morphisms in the same universe `v`, so that "small" means "indexed by a type in `Type v`".

These statements are not stated here: the theorem of Gaifman and Hales `thm:aft-gaifman-hales`,
since Mathlib has no free complete Boolean algebras and no form of this theorem, and the absence of
a coseparating set of groups `prop:aft-grp-no-coseparator`, since the proof needs simple groups of
each large cardinality while Mathlib proves `alternatingGroup.isSimpleGroup` only for finite sets.
The parts of the statements that are not stated are named in the docstring of each declaration.
-/

universe w v u u'

namespace Math3.F6

open CategoryTheory Limits Opposite

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]

/-! ### Initial objects from weakly initial sets -/

/-- A family `B : ι → C` of objects is a weakly initial set when each object `X` receives at
least one morphism `B i ⟶ X`. -/
@[book "def:aft-weakly-initial"]
def IsWeaklyInitialFamily {ι : Type w} (B : ι → C) : Prop :=
  ∀ X : C, ∃ i, Nonempty (B i ⟶ X)

/-- An initial object `I` gives the weakly initial set `{I}`. -/
theorem isWeaklyInitialFamily_of_isInitial {I : C} (hI : IsInitial I) :
    IsWeaklyInitialFamily (fun _ : PUnit.{w + 1} => I) :=
  fun X => ⟨PUnit.unit, ⟨hI.to X⟩⟩

/-- A complete category with a weakly initial set has an initial object. -/
@[book "thm:aft-initial"]
theorem hasInitial_of_isWeaklyInitialFamily [HasLimits C] {ι : Type v} {B : ι → C}
    (hB : IsWeaklyInitialFamily B) : HasInitial C := by
  obtain ⟨T, hT⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts hB
  exact hasInitial_of_weakly_initial_and_hasWideEqualizers hT

/-- In a small complete category there is at most one morphism between two objects, so the
category is a preorder. -/
@[book "thm:aft-freyd-preorder"]
theorem subsingleton_hom_of_small_complete {E : Type u} [SmallCategory E] [HasLimits E]
    (X Y : E) : Subsingleton (X ⟶ Y) :=
  inferInstance

/-! ### The general adjoint functor theorem -/

/-- The comma category `(X ↓ G)`: an object is an object `A` of `D` with a morphism
`a : X ⟶ G(A)`, and a morphism `(A, a) ⟶ (B, b)` is a morphism `h : A ⟶ B` with
`a ≫ G(h) = b`.

In Lean: Mathlib's `StructuredArrow X G`. -/
@[book "def:aft-comma"]
abbrev CommaUnder (X : C) (G : D ⥤ C) : Type (max u' v) :=
  StructuredArrow X G

/-- A morphism `(A, a) ⟶ (B, b)` of `(X ↓ G)` is a morphism `h : A ⟶ B` with `a ≫ G(h) = b`. -/
theorem commaUnder_hom_w {X : C} {G : D ⥤ C} {f f' : CommaUnder X G} (h : f ⟶ f') :
    f.hom ≫ G.map h.right = f'.hom :=
  StructuredArrow.w h

/-- A pair `(A, η)` is a universal arrow from `X` to `G` exactly when it is an initial object
of `(X ↓ G)`. -/
@[book "lem:aft-comma-initial"]
theorem isUniversalArrow_iff_isInitial (G : D ⥤ C) {X : C} {A : D} (η : X ⟶ G.obj A) :
    IsUniversalArrowBook G η ↔ Nonempty (IsInitial (StructuredArrow.mk η)) := by
  constructor
  · intro h
    choose k hk huniq using h
    refine ⟨IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk (k Y.right Y.hom) (hk _ _)) fun Y m => ?_⟩
    ext
    exact huniq _ _ m.right (StructuredArrow.w m)
  · rintro ⟨hI⟩ Y f
    refine ⟨(hI.to (StructuredArrow.mk f)).right, StructuredArrow.w (hI.to _),
      fun h hh => ?_⟩
    exact congrArg (fun m => m.right)
      (hI.hom_ext (StructuredArrow.homMk (f' := StructuredArrow.mk f) h hh) (hI.to _))

/-- A functor `G` has a left adjoint exactly when each comma category `(X ↓ G)` has an initial
object.

In Lean: Mathlib's `isRightAdjoint_iff_hasInitial_structuredArrow`. -/
@[book "lem:aft-comma-initial"]
theorem isRightAdjoint_iff_hasInitial_commaUnder (G : D ⥤ C) :
    G.IsRightAdjoint ↔ ∀ X : C, HasInitial (StructuredArrow X G) :=
  isRightAdjoint_iff_hasInitial_structuredArrow

/-- If `D` is complete and `G` preserves limits, then `(X ↓ G)` is complete. -/
@[book "lem:aft-comma-complete"]
theorem hasLimits_commaUnder [HasLimits D] (G : D ⥤ C) [PreservesLimits G] (X : C) :
    HasLimits (StructuredArrow X G) :=
  inferInstance

/-- If `D` is complete and `G` preserves limits, then the forgetful functor `(X ↓ G) ⥤ D`
preserves limits. -/
@[book "lem:aft-comma-complete"]
theorem preservesLimits_commaUnder_proj [HasLimits D] (G : D ⥤ C) [PreservesLimits G] (X : C) :
    PreservesLimits (StructuredArrow.proj X G) :=
  inferInstance

/-- The solution set condition: each `X` has a family `f i : X ⟶ G(B i)`, indexed by a type in
`Type v`, through which each `f : X ⟶ G(Y)` factors as `f i ≫ G(h)`.

In Lean: Mathlib's `SolutionSetCondition.{v} G`. -/
@[book "def:aft-solution-set"]
abbrev SolutionSetConditionBook (G : D ⥤ C) : Prop :=
  SolutionSetCondition.{v} G

/-- A solution set at `X` is a weakly initial set of `(X ↓ G)`. -/
theorem solutionSetCondition_iff_weaklyInitial (G : D ⥤ C) :
    SolutionSetConditionBook G ↔
      ∀ X : C, ∃ (ι : Type v) (B : ι → StructuredArrow X G), IsWeaklyInitialFamily B := by
  constructor
  · intro h X
    obtain ⟨ι, B, f, hf⟩ := h X
    refine ⟨ι, fun i => StructuredArrow.mk (f i), fun Y => ?_⟩
    obtain ⟨i, g, hg⟩ := hf Y.right Y.hom
    exact ⟨i, ⟨StructuredArrow.homMk g hg⟩⟩
  · intro h X
    obtain ⟨ι, B, hB⟩ := h X
    refine ⟨ι, fun i => (B i).right, fun i => (B i).hom, fun Y f => ?_⟩
    obtain ⟨i, ⟨m⟩⟩ := hB (StructuredArrow.mk f)
    exact ⟨i, m.right, StructuredArrow.w m⟩

/-- The general adjoint functor theorem: for `D` complete, a functor `G : D ⥤ C` has a left
adjoint exactly when it preserves limits and satisfies the solution set condition. -/
@[book "thm:aft-general"]
theorem isRightAdjoint_iff_preservesLimits_solutionSet [HasLimits D] (G : D ⥤ C) :
    G.IsRightAdjoint ↔ PreservesLimits G ∧ SolutionSetConditionBook G := by
  constructor
  · intro _
    exact ⟨(Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits,
      solutionSetCondition_of_isRightAdjoint G⟩
  · rintro ⟨_, hG⟩
    exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hG

/-! ### Free groups and the abelianization -/

/-- The category of groups is complete, and the forgetful functor `Grp → Set` preserves
limits. -/
@[book "prop:aft-free-group"]
theorem grp_hasLimits_preservesLimits :
    HasLimits GrpCat.{u} ∧ PreservesLimits (forget GrpCat.{u}) :=
  ⟨inferInstance, inferInstance⟩

/-- The forgetful functor `Grp → Set` has a left adjoint.

The construction of the solution sets by the size bound on generated subgroups is not stated
here; the left adjoint is Mathlib's free group functor `GrpCat.free`. -/
@[book "prop:aft-free-group"]
theorem forget_grp_isRightAdjoint : (forget GrpCat.{u}).IsRightAdjoint :=
  ⟨⟨_, ⟨GrpCat.adj⟩⟩⟩

/-- The inclusion `Ab → Grp` has a left adjoint, the abelianization `GrpCat.abelianize`. -/
@[book "prop:aft-abelianization"]
theorem forget₂_ab_grp_isRightAdjoint : (forget₂ CommGrpCat.{u} GrpCat.{u}).IsRightAdjoint :=
  ⟨⟨_, ⟨GrpCat.abelianizeAdj⟩⟩⟩

/-! ### The Stone-Čech compactification -/

/-- The category of compact Hausdorff spaces is complete, and the inclusion `CHaus → Top`
preserves limits. -/
@[book "prop:aft-compact-complete"]
theorem compHaus_hasLimits_preservesLimits :
    HasLimits CompHaus.{u} ∧ PreservesLimits compHausToTop.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- The inclusion `CHaus → Top` has a left adjoint `β`.

The construction of the solution sets by the size bound on Hausdorff spaces is not stated
here; the left adjoint is Mathlib's reflector of the reflective inclusion. -/
@[book "prop:aft-stone-cech"]
theorem compHausToTop_isRightAdjoint : compHausToTop.{u}.IsRightAdjoint :=
  ⟨⟨_, ⟨reflectorAdjunction compHausToTop⟩⟩⟩

/-! ### The special adjoint functor theorem -/

/-- A subobject of `X`: a class of monomorphisms into `X` up to an isomorphism of the domains.

In Lean: Mathlib's `Subobject X`. -/
@[book "def:aft-subobject"]
abbrev SubobjectBook (X : C) : Type (max u v) :=
  Subobject X

/-- Two monomorphisms `f : A ⟶ X` and `g : B ⟶ X` give the same subobject exactly when
`f = u ≫ g` for an isomorphism `u : A ≅ B`. -/
theorem subobject_mk_eq_mk_iff {X A B : C} (f : A ⟶ X) (g : B ⟶ X) [Mono f] [Mono g] :
    Subobject.mk f = Subobject.mk g ↔ ∃ u : A ≅ B, u.hom ≫ g = f := by
  constructor
  · intro h
    exact ⟨Subobject.isoOfMkEqMk f g h, by simp [Subobject.isoOfMkEqMk_hom]⟩
  · rintro ⟨u, hu⟩
    exact Subobject.mk_eq_mk_of_comm f g u hu

/-- A category is well-powered when the subobjects of each object form a small type.

In Lean: Mathlib's `WellPowered.{v} C`. -/
@[book "def:aft-well-powered"]
abbrev WellPoweredBook (E : Type u) [Category.{v} E] : Prop :=
  WellPowered.{v} E

/-- A coseparating set `P`: two morphisms `f g : X ⟶ Y` with `f ≫ h = g ≫ h` for each
`h : Y ⟶ q` with `q` in `P` are equal.

In Lean: Mathlib's `ObjectProperty.IsCoseparating`. -/
@[book "def:aft-coseparating"]
abbrev IsCoseparatingBook (P : ObjectProperty C) : Prop :=
  P.IsCoseparating

/-- The form of the book: two different morphisms `f g : X ⟶ Y` are told apart by some
`h : Y ⟶ q` with `q` in `P`. -/
theorem isCoseparating_iff_ne (P : ObjectProperty C) :
    IsCoseparatingBook P ↔
      ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f ≠ g → ∃ (q : C) (_ : P q) (h : Y ⟶ q), f ≫ h ≠ g ≫ h := by
  constructor
  · intro hP X Y f g hfg
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hfg (hP f g hc)
  · intro hP X Y f g hfg
    by_contra hc
    obtain ⟨q, hq, h, hne⟩ := hP f g hc
    exact hne (hfg q hq h)

/-- For `D` complete and well-powered and `G` preserving limits, the comma category `(X ↓ G)`
is complete and well-powered, and the pairs `(q, f)` with `q` in a coseparating set `P` of `D`
form a coseparating set of `(X ↓ G)`.

That this family of pairs is small is not stated here. -/
@[book "lem:aft-comma-special"]
theorem commaUnder_special [HasLimits D] [WellPowered.{v} D] (G : D ⥤ C) [PreservesLimits G]
    (X : C) {P : ObjectProperty D} (hP : P.IsCoseparating) :
    HasLimits (StructuredArrow X G) ∧ WellPowered.{v} (StructuredArrow X G) ∧
      (P.inverseImage (StructuredArrow.proj X G)).IsCoseparating := by
  have := hasFiniteLimits_of_hasLimitsOfSize D
  have := PreservesLimitsOfSize.preservesFiniteLimits G
  exact ⟨inferInstance, inferInstance, StructuredArrow.isCoseparating_inverseImage_proj X G hP⟩

/-- A complete, well-powered category with a small coseparating set has an initial object.

In Lean: Mathlib's `hasInitial_of_isCoseparating`. -/
@[book "lem:aft-special-initial"]
theorem hasInitial_of_coseparating [HasLimits C] [WellPowered.{v} C] {P : ObjectProperty C}
    [ObjectProperty.Small.{v} P] (hP : P.IsCoseparating) : HasInitial C :=
  @hasInitial_of_isCoseparating _ _ _ ‹WellPowered.{v} C› _ _ _ hP

/-- The special adjoint functor theorem: for `D` complete and well-powered with a small
coseparating set, a functor `G : D ⥤ C` has a left adjoint exactly when it preserves limits. -/
@[book "thm:aft-special"]
theorem isRightAdjoint_iff_preservesLimits_of_coseparating [HasLimits D] [WellPowered.{v} D]
    {P : ObjectProperty D} [ObjectProperty.Small.{v} P] (hP : P.IsCoseparating) (G : D ⥤ C) :
    G.IsRightAdjoint ↔ PreservesLimits G :=
  ⟨fun _ => (Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits,
    fun _ => isRightAdjoint_of_preservesLimits_of_isCoseparating hP G⟩

/-! ### The representability theorem -/

/-- A corepresentable functor `H : C ⥤ Set` preserves limits, and its universal element
`x ∈ H(A)` gives the one pair `(A, x)` of the solution set: each `y ∈ H(B)` is `H(f)(x)` for
some `f : A ⟶ B`.

The converse, that such a functor on a complete category is corepresentable, is not stated
here. -/
@[book "thm:aft-representable"]
theorem preservesLimits_solutionSet_of_isCorepresentable (H : C ⥤ Type v)
    [H.IsCorepresentable] :
    PreservesLimits H ∧
      ∃ (A : C) (x : H.obj A), ∀ (B : C) (y : H.obj B), ∃ f : A ⟶ B, H.map f x = y := by
  refine ⟨inferInstance, H.coreprX, H.coreprx, fun B y =>
    ⟨H.corepresentableBy.homEquiv.symm y, ?_⟩⟩
  change H.map _ (H.corepresentableBy.homEquiv (𝟙 _)) = y
  rw [← Functor.CorepresentableBy.homEquiv_eq, Equiv.apply_symm_apply]

/-! ### Algorithms and size bounds -/

/-- If each element of a list `L` that passes a test `p` has a property `Q`, each element with
`Q` passes `p`, and at most one element has `Q`, then the search of `L` for `p` returns `a`
exactly when `a` has `Q`. -/
theorem find?_eq_some_iff_book {α : Type u} {L : List α} (hL : ∀ y, y ∈ L) {p : α → Bool}
    {Q : α → Prop} (hp : ∀ a, p a = true ↔ Q a) (huniq : ∀ a b, Q a → Q b → a = b) (a : α) :
    L.find? p = some a ↔ Q a := by
  constructor
  · intro h
    have hs := List.find?_some h
    exact (hp a).1 hs
  · intro ha
    cases h : L.find? p with
    | none => exact absurd ((hp a).2 ha) (List.find?_eq_none.1 h a (hL a))
    | some b =>
      have hs := List.find?_some h
      exact congrArg some (huniq b a ((hp b).1 hs) ha)

/-- **Algorithm (initial object of a finite poset from a weakly initial set).** Test that each
`x ∈ P` has some `w ∈ W` with `w ≤ x`, let `m` be the greatest lower bound of `W`, and test that
`m ≤ x` for each `x ∈ P`.

In Lean: for a list `L` of the elements of `P`, the search of `L` for an `m` that is the greatest
lower bound of `W` and is below each element of `L`. The greatest lower bound is unique, so
this one search gives the output of steps 3 and 4. -/
@[book "alg:aft-initial"]
def initialFromWeakBook {P : Type u} [PartialOrder P] [DecidableLE P] (L W : List P) :
    Option P :=
  if ∀ x ∈ L, ∃ w ∈ W, w ≤ x then
    L.find? fun m => decide (((∀ w ∈ W, m ≤ w) ∧ ∀ l ∈ L, (∀ w ∈ W, l ≤ w) → l ≤ m) ∧
      ∀ x ∈ L, m ≤ x)
  else none

/-- The output is `m` exactly when `W` is weakly initial and `m` is the least element of `P`. -/
@[book "alg:aft-initial"]
theorem initialFromWeakBook_spec {P : Type u} [PartialOrder P] [DecidableLE P] {L : List P}
    (hL : ∀ y, y ∈ L) (W : List P) (m : P) :
    initialFromWeakBook L W = some m ↔ (∀ x, ∃ w ∈ W, w ≤ x) ∧ IsLeast Set.univ m := by
  unfold initialFromWeakBook
  split_ifs with hw
  · have hw' : ∀ x, ∃ w ∈ W, w ≤ x := fun x => hw x (hL x)
    refine (find?_eq_some_iff_book hL (Q := fun m => IsLeast Set.univ m) (fun m => ?_)
      (fun a b ha hb => ha.unique hb) m).trans ⟨fun h => ⟨hw', h⟩, fun h => h.2⟩
    rw [decide_eq_true_iff]
    refine ⟨fun h => ⟨trivial, fun x _ => h.2 x (hL x)⟩,
      fun h => ⟨⟨fun w _ => h.2 trivial, fun l _ hl => ?_⟩, fun x _ => h.2 trivial⟩⟩
    obtain ⟨w, hwW, hwm⟩ := hw' m
    exact (hl w hwW).trans hwm
  · constructor
    · intro h
      cases h
    · intro h
      exact absurd (fun x _ => h.1 x) hw

/-- **Algorithm (left adjoint of a map between finite posets, by meets).** For each `x ∈ P`, let
`m` be the greatest lower bound of `T_x = {y ∈ Q | x ≤ G y}`, test that `x ≤ G m`, and put
`F x = m`.

In Lean: for a list `L` of the elements of `Q`, the search of `L` for the greatest lower bound
`m` of `T_x` with `x ≤ G m`, or `none` if there is none. -/
@[book "alg:aft-poset"]
def leftAdjointMeetBook {P : Type u} {Q : Type u'} [PartialOrder P] [PartialOrder Q]
    [DecidableLE P] [DecidableLE Q] (L : List Q) (G : Q → P) (x : P) : Option Q :=
  L.find? fun m => decide (((∀ y ∈ L, x ≤ G y → m ≤ y) ∧
    ∀ l ∈ L, (∀ y ∈ L, x ≤ G y → l ≤ y) → l ≤ m) ∧ x ≤ G m)

/-- The output at `x` is the least element of `T_x`, so it is the output of the search
`lowerAdjointBook` of Chapter 6, and for monotone `G` there is a lower adjoint exactly when
there is an output at each `x`. -/
@[book "alg:aft-poset"]
theorem leftAdjointMeetBook_spec {P : Type u} {Q : Type u'} [PartialOrder P] [PartialOrder Q]
    [DecidableLE P] [DecidableLE Q] {L : List Q} (hL : ∀ y, y ∈ L) {G : Q → P}
    (hG : Monotone G) :
    (∀ x m, leftAdjointMeetBook L G x = some m ↔ IsLeast {y | x ≤ G y} m) ∧
      (∀ x, leftAdjointMeetBook L G x = lowerAdjointBook L G x) ∧
      ((∃ F : P → Q, GaloisConnection F G) ↔ ∀ x, (leftAdjointMeetBook L G x).isSome) := by
  have h1 : ∀ x m, leftAdjointMeetBook L G x = some m ↔ IsLeast {y | x ≤ G y} m := by
    intro x m
    rw [leftAdjointMeetBook]
    refine find?_eq_some_iff_book hL (Q := fun m => IsLeast {y | x ≤ G y} m) (fun m => ?_)
      (fun a b ha hb => ha.unique hb) m
    rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨h.2, fun y hy => h.1.1 y (hL y) hy⟩,
      fun h => ⟨⟨fun y _ hy => h.2 hy, fun l _ hl => hl m (hL m) h.1⟩, h.1⟩⟩
  have h2 : ∀ x, leftAdjointMeetBook L G x = lowerAdjointBook L G x := fun x =>
    Option.ext fun m => (h1 x m).trans (lowerAdjointBook_eq_some_iff hL G x m).symm
  refine ⟨h1, h2, ?_⟩
  simp only [h2]
  exact (lowerAdjointBook_spec hL hG).2.1

/-- **Size of a generated subgroup.** For a subset `T` of a group `H`, the subgroup `⟨T⟩` has at
most `max(|T|, ℵ₀)` elements. -/
@[book "prop:aft-size-bound"]
theorem closure_card_le_book {H : Type u} [Group H] (T : Set H) :
    Cardinal.mk (Subgroup.closure T) ≤ max (Cardinal.mk T) Cardinal.aleph0 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [Subgroup.closure_empty]
    exact Cardinal.mk_le_aleph0.trans (le_max_right _ _)
  · have : Nonempty T := hT.to_subtype
    rw [FreeGroup.closure_eq_range]
    exact (Cardinal.mk_le_of_surjective (MonoidHom.rangeRestrict_surjective _)).trans
      (Cardinal.mk_freeGroup T).le

/-- **Algorithm (solution set of the maps from a finite set to a finite group).** For each map
`f : {1, ..., k} → G`, compute `H = ⟨f(1), ..., f(k)⟩`, and keep a list of the subgroups found, each
with the number of maps that give it.

In Lean: the `Finset` of the subgroups `Subgroup.closure (Set.range f)`. -/
@[book "alg:aft-solution-set"]
noncomputable def solutionSetBook (G : Type u) [Group G] [Fintype G] (k : ℕ) :
    Finset (Subgroup G) := by
  classical
  exact Finset.univ.image fun f : Fin k → G => Subgroup.closure (Set.range f)

/-- The count of a subgroup `H` in `alg:aft-solution-set`: the number of maps
`f : Fin k → G` with `⟨f(1), ..., f(k)⟩ = H`. -/
@[book "alg:aft-solution-set"]
noncomputable def solutionCountBook {G : Type u} [Group G] [Fintype G] (k : ℕ)
    (H : Subgroup G) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin k → G => Subgroup.closure (Set.range f) = H).card

/-- The listed subgroups are the subgroups generated by `k` elements, each listed subgroup has a
positive count, and the counts add up to the number `|G|^k` of maps.

Partial: the computation of each closure as the closure of `{e}` under left multiplication,
and the odometer order of the maps, are left out. -/
@[book "alg:aft-solution-set"]
theorem solutionSetBook_spec {G : Type u} [Group G] [Fintype G] (k : ℕ) :
    (∀ H, H ∈ solutionSetBook G k ↔ ∃ f : Fin k → G, Subgroup.closure (Set.range f) = H) ∧
      (∀ H, H ∈ solutionSetBook G k ↔ 0 < solutionCountBook k H) ∧
      ∑ H ∈ solutionSetBook G k, solutionCountBook k H = Fintype.card G ^ k := by
  classical
  have hmem : ∀ H, H ∈ solutionSetBook G k ↔
      ∃ f : Fin k → G, Subgroup.closure (Set.range f) = H := fun H => by
    simp [solutionSetBook]
  refine ⟨hmem, fun H => ?_, ?_⟩
  · rw [hmem, solutionCountBook, Finset.card_pos]
    simp [Finset.Nonempty]
  · have h := Finset.card_eq_sum_card_image (fun f : Fin k → G => Subgroup.closure (Set.range f))
      Finset.univ
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    rw [h]
    rfl

/-- **Size of a Hausdorff space.** A Hausdorff space `Y` with a dense subset `D` has at most
`2^(2^|D|)` points. -/
@[book "lem:aft-dense-bound"]
theorem hausdorff_card_le_book {Y : Type u} [TopologicalSpace Y] [T2Space Y] {D : Set Y}
    (hD : Dense D) : Cardinal.mk Y ≤ (2 : Cardinal) ^ (2 : Cardinal) ^ Cardinal.mk D := by
  let φ : Y → Set (Set D) := fun y =>
    {S | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ S = Subtype.val ⁻¹' U}
  have hφ : Function.Injective φ := by
    intro y z h
    by_contra hyz
    obtain ⟨U, V, hU, hV, hyU, hzV, hUV⟩ := t2_separation hyz
    have hz : Subtype.val ⁻¹' U ∈ φ z := by
      rw [← h]
      exact ⟨U, hU, hyU, rfl⟩
    obtain ⟨U', hU', hzU', hS⟩ := hz
    obtain ⟨d, ⟨hdU', hdV⟩, hdD⟩ := hD.inter_open_nonempty (U' ∩ V) (hU'.inter hV) ⟨z, hzU', hzV⟩
    have hdU : (⟨d, hdD⟩ : D) ∈ Subtype.val ⁻¹' U := by
      rw [hS]
      exact hdU'
    exact Set.disjoint_left.1 hUV (show d ∈ U from hdU) hdV
  calc Cardinal.mk Y ≤ Cardinal.mk (Set (Set D)) := Cardinal.mk_le_of_injective hφ
    _ = (2 : Cardinal) ^ (2 : Cardinal) ^ Cardinal.mk D := by
      rw [Cardinal.mk_set, Cardinal.mk_set]

end Math3.F6
