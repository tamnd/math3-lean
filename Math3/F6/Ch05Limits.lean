/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitType
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Math3.F6.Ch04Yoneda

/-!
# F6 Chapter 5: Limits and Colimits

The statements of Chapter 5 of F6 Category Theory. A cone over a diagram `D : J ⥤ C` is
Mathlib's `Cone D`, and a limit is a cone `c` with `IsLimit c`. Products, equalizers and
pullbacks are limits of special shapes: a fan `Fan X`, a fork `Fork f g`, and a square with
`IsPullback`. A complete category is one with `HasLimits C`.

These statements are not stated here: the limits of fields `prop:lim-fields`, which needs the
category of fields. The parts of the statements that are not stated are named in the docstring
of each declaration.
-/

universe w v u

namespace Math3.F6

open CategoryTheory Limits Opposite

/-! ### Terminal objects -/

/-- An object `T` is terminal when each object has exactly one morphism to `T`.

In Lean: Mathlib's `IsTerminal T`, which holds the morphisms to `T` and their uniqueness. -/
@[book "def:lim-terminal"]
abbrev IsTerminalBook {C : Type u} [Category.{v} C] (T : C) :=
  IsTerminal T

/-- An object `I` is initial when it has exactly one morphism to each object.

In Lean: Mathlib's `IsInitial I`. -/
@[book "def:lim-terminal"]
abbrev IsInitialBook {C : Type u} [Category.{v} C] (I : C) :=
  IsInitial I

/-- An object is terminal exactly when each object has exactly one morphism to it. -/
theorem nonempty_isTerminal_iff {C : Type u} [Category.{v} C] (T : C) :
    Nonempty (IsTerminal T) ↔ ∀ X : C, Nonempty (Unique (X ⟶ T)) := by
  constructor
  · rintro ⟨h⟩ X
    exact ⟨⟨⟨h.from X⟩, fun f => h.hom_ext _ _⟩⟩
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun X => (h X).some.default) (fun X m => (h X).some.uniq m)⟩

/-- **Proposition (terminal objects are unique).** For two terminal objects `T` and `T'`, there
is exactly one morphism `T → T'`, and it is an isomorphism. -/
@[book "prop:lim-terminal-unique"]
theorem terminal_unique {C : Type u} [Category.{v} C] {T T' : C} (hT : IsTerminal T)
    (hT' : IsTerminal T') : (∀ f g : T ⟶ T', f = g) ∧ IsIso (hT'.from T) :=
  ⟨fun f g => hT'.hom_ext f g, ⟨⟨hT.from T', hT.hom_ext _ _, hT'.hom_ext _ _⟩⟩⟩

/-- The same holds for two initial objects. -/
@[book "prop:lim-terminal-unique"]
theorem initial_unique {C : Type u} [Category.{v} C] {I I' : C} (hI : IsInitial I)
    (hI' : IsInitial I') : (∀ f g : I ⟶ I', f = g) ∧ IsIso (hI.to I') :=
  ⟨fun f g => hI.hom_ext f g, ⟨⟨hI'.to I, hI.hom_ext _ _, hI'.hom_ext _ _⟩⟩⟩

/-! ### Products, equalizers and pullbacks -/

/-- A product of a family `X` is an object `P` with projections `p_i : P → X_i`, such that each
family `f_i : T → X_i` factors as `p_i ∘ u` for exactly one `u : T → P`.

In Lean: a limit fan, `IsLimit c` for `c : Fan X`. The factorization is
`fan_existsUnique`. -/
@[book "def:lim-product"]
abbrev IsProductBook {C : Type u} [Category.{v} C] {β : Type w} {X : β → C} (c : Fan X) :=
  IsLimit c

/-- In a product, each family of morphisms `f_i : T → X_i` factors through the projections in
exactly one way. -/
theorem fan_existsUnique {C : Type u} [Category.{v} C] {β : Type w} {X : β → C} {c : Fan X}
    (hc : IsLimit c) (T : C) (f : ∀ i, T ⟶ X i) :
    ∃! u : T ⟶ c.pt, ∀ i, u ≫ c.proj i = f i :=
  ⟨Fan.IsLimit.lift hc f, Fan.IsLimit.fac hc f,
    fun u hu => Fan.IsLimit.hom_ext hc _ _ (fun i => by rw [hu, Fan.IsLimit.fac])⟩

/-- A coproduct of a family `X` is a colimit cofan, `IsColimit c` for `c : Cofan X`. -/
@[book "def:lim-product"]
abbrev IsCoproductBook {C : Type u} [Category.{v} C] {β : Type w} {X : β → C} (c : Cofan X) :=
  IsColimit c

/-- In a coproduct, each family of morphisms `f_i : X_i → T` factors through the inclusions in
exactly one way. -/
theorem cofan_existsUnique {C : Type u} [Category.{v} C] {β : Type w} {X : β → C} {c : Cofan X}
    (hc : IsColimit c) (T : C) (f : ∀ i, X i ⟶ T) :
    ∃! v : c.pt ⟶ T, ∀ i, c.inj i ≫ v = f i :=
  ⟨Cofan.IsColimit.desc hc f, Cofan.IsColimit.fac hc f,
    fun v hv => Cofan.IsColimit.hom_ext hc _ _ (fun i => by rw [hv, Cofan.IsColimit.fac])⟩

/-- An equalizer of `f, g : X → Y` is a morphism `e : E → X` with `f ∘ e = g ∘ e`, through which
each `h` with `f ∘ h = g ∘ h` factors in exactly one way.

In Lean: a limit fork, `IsLimit s` for `s : Fork f g`, whose morphism `s.ι` is `e`. -/
@[book "def:lim-equalizer"]
abbrev IsEqualizerBook {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y} (s : Fork f g) :=
  IsLimit s

/-- Through an equalizer, each `h` with `f ∘ h = g ∘ h` factors in exactly one way. -/
theorem fork_existsUnique {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y} {s : Fork f g}
    (hs : IsLimit s) {T : C} (h : T ⟶ X) (hh : h ≫ f = h ≫ g) :
    ∃! u : T ⟶ s.pt, u ≫ s.ι = h :=
  ⟨(Fork.IsLimit.lift' hs h hh).1, (Fork.IsLimit.lift' hs h hh).2,
    fun _ hu => Fork.IsLimit.hom_ext hs (hu.trans (Fork.IsLimit.lift' hs h hh).2.symm)⟩

/-- A coequalizer of `f, g : X → Y` is a colimit cofork, `IsColimit s` for `s : Cofork f g`. -/
@[book "def:lim-equalizer"]
abbrev IsCoequalizerBook {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y}
    (s : Cofork f g) :=
  IsColimit s

/-- **Proposition (the kernel is an equalizer).** For a homomorphism of groups `f : G → H`, the
inclusion of `ker f` has `f ∘ ι = 1`, and each homomorphism `h : T → G` with `f ∘ h = 1`
factors through it in exactly one way.

In Lean: the statement for monoid homomorphisms of groups. The statement for abelian groups and
`ker(f - g)` is not stated. -/
@[book "prop:lim-kernel-equalizer"]
theorem ker_equalizer {G H T : Type u} [Group G] [Group H] [Group T] (f : G →* H) :
    f.comp f.ker.subtype = 1 ∧
      ∀ h : T →* G, f.comp h = 1 → ∃! u : T →* f.ker, f.ker.subtype.comp u = h := by
  refine ⟨MonoidHom.ext fun x => x.2, fun h hh => ?_⟩
  have hx : ∀ x, h x ∈ f.ker := fun x => MonoidHom.mem_ker.mpr (by
    simpa using DFunLike.congr_fun hh x)
  refine ⟨h.codRestrict f.ker hx, rfl, fun u hu => ?_⟩
  subst hu
  rfl

/-- A pullback square of `f : X → Z` and `g : Y → Z` is an object `P` with `p₁ : P → X` and
`p₂ : P → Y` such that `f ∘ p₁ = g ∘ p₂`, through which each such pair factors in exactly one
way.

In Lean: Mathlib's `IsPullback p₁ p₂ f g`. -/
@[book "def:lim-pullback"]
abbrev IsPullbackBook {C : Type u} [Category.{v} C] {P X Y Z : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  IsPullback p₁ p₂ f g

/-- A pushout square of `f : A → B` and `g : A → C'` is Mathlib's `IsPushout f g j₁ j₂`. -/
@[book "def:lim-pullback"]
abbrev IsPushoutBook {C : Type u} [Category.{v} C] {A B C' S : C} (f : A ⟶ B) (g : A ⟶ C')
    (j₁ : B ⟶ S) (j₂ : C' ⟶ S) : Prop :=
  IsPushout f g j₁ j₂

/-- Through a pullback square, each pair `a : T → X`, `b : T → Y` with `f ∘ a = g ∘ b` factors
in exactly one way. -/
theorem isPullback_existsUnique {C : Type u} [Category.{v} C] {P X Y Z : C} {p₁ : P ⟶ X}
    {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hP : IsPullback p₁ p₂ f g) {T : C} (a : T ⟶ X)
    (b : T ⟶ Y) (w : a ≫ f = b ≫ g) : ∃! u : T ⟶ P, u ≫ p₁ = a ∧ u ≫ p₂ = b :=
  ⟨hP.lift a b w, ⟨hP.lift_fst a b w, hP.lift_snd a b w⟩,
    fun _ hu => hP.hom_ext (by rw [hu.1, hP.lift_fst]) (by rw [hu.2, hP.lift_snd])⟩

/-- **Proposition (the pasting lemma).** In two squares side by side whose right square is a
pullback, the left square is a pullback exactly when the outer rectangle is a pullback.

In Lean: Mathlib's `IsPullback.paste_horiz_iff`. -/
@[book "prop:lim-pasting"]
theorem pasting_book {C : Type u} [Category.{v} C] {X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ : C}
    {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃} {h₂₁ : X₂₁ ⟶ X₂₂} {h₂₂ : X₂₂ ⟶ X₂₃} {v₁₁ : X₁₁ ⟶ X₂₁}
    {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃} (s : IsPullback h₁₂ v₁₂ v₁₃ h₂₂)
    (e : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁) :
    IsPullback h₁₁ v₁₁ v₁₂ h₂₁ ↔ IsPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂) :=
  (IsPullback.paste_horiz_iff s e).symm

/-- **Proposition (pullbacks keep monomorphisms).** In a pullback square of `f` and a
monomorphism `g`, the morphism `p₁` is a monomorphism. -/
@[book "prop:lim-mono-pullback"]
theorem mono_of_isPullback {C : Type u} [Category.{v} C] {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hP : IsPullback p₁ p₂ f g) [Mono g] : Mono p₁ :=
  ⟨fun a b h => hP.hom_ext h (by
    rw [← cancel_mono g, Category.assoc, Category.assoc, ← hP.w, reassoc_of% h])⟩

/-! ### Limits of diagrams -/

/-- A diagram of shape `J` in `C` is a functor `J → C`.

In Lean: the functor type `J ⥤ C`. A finite diagram has `FinCategory J`. -/
@[book "def:lim-diagram"]
abbrev DiagramBook (J : Type w) [SmallCategory J] (C : Type u) [Category.{v} C] :=
  J ⥤ C

/-- A cone over `D` is an apex with morphisms to each `D(i)` that commute with the morphisms
of `D`.

In Lean: Mathlib's `Cone D`, with the apex `c.pt` and the components `c.π.app i`. -/
@[book "def:lim-cone"]
abbrev ConeBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C] (D : J ⥤ C) :=
  Cone D

/-- A cocone over `D` is Mathlib's `Cocone D`. -/
@[book "def:lim-cone"]
abbrev CoconeBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C] (D : J ⥤ C) :=
  Cocone D

/-- A limit of `D` is a cone through which each cone factors in exactly one way.

In Lean: Mathlib's `IsLimit c`. The factorization is `IsLimit.existsUnique`. -/
@[book "def:lim-limit"]
abbrev IsLimitBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C] {D : J ⥤ C}
    (c : Cone D) :=
  IsLimit c

/-- A colimit of `D` is Mathlib's `IsColimit c`, for a cocone `c`. -/
@[book "def:lim-limit"]
abbrev IsColimitBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C] {D : J ⥤ C}
    (c : Cocone D) :=
  IsColimit c

/-- Each cone over `D` factors through a limit in exactly one way. -/
theorem isLimit_existsUnique {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {D : J ⥤ C} {L : Cone D} (hL : IsLimit L) (T : Cone D) :
    ∃! u : T.pt ⟶ L.pt, ∀ i, u ≫ L.π.app i = T.π.app i :=
  hL.existsUnique T

/-- **Theorem (limits are unique).** For two limits `L` and `L'` of one diagram, there is
exactly one morphism `m : L' → L` that commutes with the projections, and it is an isomorphism.

In Lean: the morphism is `hL.lift L'`. Mathlib has the isomorphism as
`IsLimit.conePointUniqueUpToIso`. The statement for colimits is not stated. -/
@[book "thm:lim-unique"]
theorem limit_unique {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C] {D : J ⥤ C}
    {L L' : Cone D} (hL : IsLimit L) (hL' : IsLimit L') :
    (∃! m : L'.pt ⟶ L.pt, ∀ i, m ≫ L.π.app i = L'.π.app i) ∧ IsIso (hL.lift L') :=
  ⟨hL.existsUnique L', ⟨⟨hL'.lift L, hL'.hom_ext (fun i => by simp),
    hL.hom_ext (fun i => by simp)⟩⟩⟩

/-- **Proposition (a limit represents the cones).** For a limit `L` of `D`, the maps
`u ↦ p ∘ u` are bijections from `Hom(T, L)` to the cones over `D` with apex `T`.

In Lean: Mathlib's `IsLimit.homEquiv`, where a cone with apex `T` is a natural transformation
from the constant functor at `T` to `D`. The converse, that a universal element of
`Cone(-, D)` is a limit, is not stated. -/
noncomputable abbrev limitHomEquivBook {J : Type w} [SmallCategory J] {C : Type u}
    [Category.{v} C] {D : J ⥤ C} {L : Cone D} (hL : IsLimit L) (T : C) :
    (T ⟶ L.pt) ≃ ((Functor.const J).obj T ⟶ D) :=
  hL.homEquiv

/-- For a limit `L` of `D`, the map `u ↦ p ∘ u` is a bijection from `Hom(T, L)` to the cones
over `D` with apex `T`. -/
@[book "prop:lim-representation"]
theorem limit_comp_bijective {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {D : J ⥤ C} {L : Cone D} (hL : IsLimit L) (T : C) :
    Function.Bijective (fun u : T ⟶ L.pt => (Functor.const J).map u ≫ L.π) := by
  refine ⟨fun u u' h => hL.hom_ext fun j => ?_, fun α => ⟨hL.lift ⟨T, α⟩, ?_⟩⟩
  · simpa using NatTrans.congr_app h j
  · ext j
    simp

/-- **Proposition (limits and colimits of sets), part 1.** The point of a limit of a diagram of
sets is in bijection with the compatible families, the sections of the diagram.

In Lean: Mathlib's `Types.isLimitEquivSections`, where the compatible families are
`D.sections`. -/
noncomputable abbrev limitSetsEquivSections {J : Type v} [SmallCategory J] {D : J ⥤ Type v}
    {c : Cone D} (hc : IsLimit c) : c.pt ≃ D.sections :=
  Types.isLimitEquivSections hc

/-- For a limit `c` of a diagram `D` of sets, each compatible family `s` is the family of the
images `c.π.app j x` of exactly one point `x` of the limit. -/
@[book "prop:lim-set"]
theorem limitSets_existsUnique {J : Type v} [SmallCategory J] {D : J ⥤ Type v} {c : Cone D}
    (hc : IsLimit c) (s : ∀ j, D.obj j) (hs : s ∈ D.sections) :
    ∃! x : c.pt, ∀ j, c.π.app j x = s j := by
  refine ⟨(Types.isLimitEquivSections hc).symm ⟨s, hs⟩,
    fun j => Types.isLimitEquivSections_symm_apply hc ⟨s, hs⟩ j, fun y hy => ?_⟩
  apply (Types.isLimitEquivSections hc).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (funext hy)

/-- **Proposition (limits and colimits of sets), part 2.** The quotient of the disjoint union of
the sets `D(i)` by the equivalence relation generated by `(i, x) ∼ (j, D(u)(x))` is a colimit of
`D`.

In Lean: the quotient is Mathlib's `D.ColimitType`, and `D.coconeTypes` is the cocone with the
maps `D.ιColimitType i`. -/
@[book "prop:lim-set"]
theorem colimitType_isColimit {J : Type w} [SmallCategory J] (D : J ⥤ Type v) :
    D.coconeTypes.IsColimit :=
  D.isColimit_coconeTypes

/-- Two elements of the quotient `D.ColimitType` are equal exactly when they are related by the
equivalence relation generated by `(i, x) ∼ (j, D(u)(x))`. -/
@[book "prop:lim-set"]
theorem colimitType_eq_iff {J : Type w} [SmallCategory J] (D : J ⥤ Type v) {i j : J}
    (x : D.obj i) (y : D.obj j) :
    D.ιColimitType i x = D.ιColimitType j y ↔
      Relation.EqvGen D.ColimitTypeRel ⟨i, x⟩ ⟨j, y⟩ :=
  D.ιColimitType_eq_iff x y

/-! ### Complete categories -/

/-- A category is complete when each diagram with a small shape has a limit.

In Lean: Mathlib's class `HasLimits C`. -/
@[book "def:lim-complete"]
abbrev CompleteBook (C : Type u) [Category.{v} C] : Prop :=
  HasLimits C

/-- A category is cocomplete when each diagram with a small shape has a colimit.

In Lean: Mathlib's class `HasColimits C`. -/
@[book "def:lim-complete"]
abbrev CocompleteBook (C : Type u) [Category.{v} C] : Prop :=
  HasColimits C

/-- A category has finite limits when each finite diagram has a limit.

In Lean: Mathlib's class `HasFiniteLimits C`. -/
@[book "def:lim-complete"]
abbrev HasFiniteLimitsBook (C : Type u) [Category.{v} C] : Prop :=
  HasFiniteLimits C

/-- **Theorem (limits from products and equalizers).** A category with all products and all
equalizers is complete.

In Lean: Mathlib's `has_limits_of_hasEqualizers_and_products`. The explicit limit as an
equalizer of two morphisms between products is not stated. -/
@[book "thm:lim-products-equalizers"]
theorem complete_of_products_equalizers (C : Type u) [Category.{v} C] [HasProducts.{v} C]
    [HasEqualizers C] : HasLimits C :=
  has_limits_of_hasEqualizers_and_products

/-- A category with finite products and equalizers has finite limits. -/
@[book "thm:lim-products-equalizers"]
theorem finiteLimits_of_products_equalizers (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasEqualizers C] : HasFiniteLimits C :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- **Theorem (limits and colimits of spaces).** The category of topological spaces is complete
and cocomplete.

In Lean: Mathlib's instances for `TopCat`. The description of the limit by the initial topology
and of the colimit by the final topology is not stated. -/
@[book "thm:lim-top"]
theorem topCat_complete_cocomplete : HasLimits TopCat.{u} ∧ HasColimits TopCat.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- **Proposition (complete posets are complete lattices).** In a complete poset, as a
category, each subset `S` has a greatest lower bound, the product of the family `S`.

In Lean: the statement `1 ⇒ 2`. The statement `3 ⇒ 1, 4` is `completeLattice_complete`. The
other parts are not stated. -/
@[book "prop:lim-complete-lattice"]
theorem isGLB_piObj {P : Type u} [PartialOrder P] [HasLimits P] (S : Set P) :
    IsGLB S (∏ᶜ (fun s : S => (s : P))) := by
  constructor
  · rintro x hx
    exact leOfHom (Pi.π (fun s : S => (s : P)) ⟨x, hx⟩)
  · intro b hb
    exact leOfHom (Pi.lift (fun s : S => homOfLE (hb s.2)))

/-- A complete lattice, as a category, is complete and cocomplete. -/
@[book "prop:lim-complete-lattice"]
theorem completeLattice_complete (P : Type u) [CompleteLattice P] :
    HasLimits P ∧ HasColimits P :=
  ⟨inferInstance, inferInstance⟩

/-! ### Preservation of limits -/

/-- A functor `F` preserves the limit of `D` when it sends each limit of `D` to a limit of
`F ∘ D`.

In Lean: Mathlib's class `PreservesLimit D F`. For all diagrams, it is `PreservesLimits F`. -/
@[book "def:lim-preserves"]
abbrev PreservesLimitBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {E : Type u} [Category.{v} E] (D : J ⥤ C) (F : C ⥤ E) : Prop :=
  PreservesLimit D F

/-- A functor `F` reflects the limits of `D` when a cone over `D` is a limit whenever its image
is a limit.

In Lean: Mathlib's class `ReflectsLimit D F`. -/
@[book "def:lim-preserves"]
abbrev ReflectsLimitBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {E : Type u} [Category.{v} E] (D : J ⥤ C) (F : C ⥤ E) : Prop :=
  ReflectsLimit D F

/-- A functor `F` creates the limits of `D` when it reflects them and lifts each limit of
`F ∘ D` to a cone over `D`.

In Lean: Mathlib's class `CreatesLimit D F`, which holds the lifts. -/
@[book "def:lim-preserves"]
abbrev CreatesLimitBook {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {E : Type u} [Category.{v} E] (D : J ⥤ C) (F : C ⥤ E) :=
  CreatesLimit D F

/-- **Lemma (creation gives limits).** When `F` creates the limits of `D` and `F ∘ D` has a
limit, `D` has a limit and `F` preserves it.

In Lean: Mathlib's `hasLimit_of_created` and `preservesLimit_of_createsLimit_and_hasLimit`. -/
@[book "lem:lim-creates-preserves"]
theorem hasLimit_preservesLimit_of_creates {J : Type w} [SmallCategory J] {C : Type u}
    [Category.{v} C] {E : Type u} [Category.{v} E] (D : J ⥤ C) (F : C ⥤ E) [CreatesLimit D F]
    [HasLimit (D ⋙ F)] : HasLimit D ∧ PreservesLimit D F :=
  ⟨hasLimit_of_created D F, inferInstance⟩

/-- **Theorem (hom-functors preserve limits).** The functor `Hom(X, -)` preserves limits.

In Lean: `Hom(X, -)` is `coyoneda.obj (op X)`. The bijection
`Hom(X, lim D) ≃ lim Hom(X, D(i))` is the bijection of `limitHomEquivBook`. -/
@[book "thm:lim-hom-preserves"]
theorem coyoneda_preservesLimits {C : Type u} [Category.{v} C] (X : C) :
    PreservesLimits (coyoneda.obj (op X)) :=
  inferInstance

/-- **Proposition (the forgetful functor of groups creates limits).**

In Lean: Mathlib's instance `GrpCat.forget_createsLimitsOfSize`. -/
@[instance_reducible]
noncomputable def grpForgetCreatesLimits : CreatesLimits (forget GrpCat.{u}) :=
  inferInstance

/-- The forgetful functor `Grp → Set` creates limits. -/
@[book "prop:lim-grp-creates"]
theorem grpForget_createsLimits : Nonempty (CreatesLimits (forget GrpCat.{u})) :=
  ⟨grpForgetCreatesLimits⟩

/-- **Theorem (limits in a functor category).** When `E` has the limits of shape `J`, so does
the functor category `C ⥤ E`, and the evaluation at each object preserves them.

In Lean: Mathlib's instances `functorCategoryHasLimitsOfShape` and
`evaluation_preservesLimitsOfShape`. The uniqueness of the functor structure on the pointwise
limits is not stated. -/
@[book "thm:lim-pointwise"]
theorem functorCategory_limits {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]
    {E : Type u} [Category.{v} E] [HasLimitsOfShape J E] :
    HasLimitsOfShape J (C ⥤ E) ∧ ∀ X : C, PreservesLimitsOfShape J ((evaluation C E).obj X) :=
  ⟨inferInstance, fun _ => inferInstance⟩

/-- The functor category into a complete category is complete. -/
@[book "thm:lim-pointwise"]
theorem functorCategory_complete {C : Type v} [SmallCategory C] {E : Type u} [Category.{v} E]
    [HasLimits E] : HasLimits (C ⥤ E) :=
  inferInstance

/-- **Corollary (limits commute with limits).** For `D : I × J → E` with `E` complete, the limit
of `D` is the limit over `i` of the limits over `j`, and also the limit over `j` of the limits
over `i`.

In Lean: Mathlib's `limitIsoLimitCurryCompLim` and
`limitCurrySwapCompLimIsoLimitCurryCompLim`. -/
@[book "cor:lim-commute"]
theorem limits_commute {I J : Type v} [SmallCategory I] [SmallCategory J] {E : Type u}
    [Category.{v} E] [HasLimits E] (D : I × J ⥤ E) :
    Nonempty (limit (Functor.curry.obj D ⋙ lim) ≅ limit D) ∧
      Nonempty (limit (Functor.curry.obj (CategoryTheory.Prod.swap J I ⋙ D) ⋙ lim) ≅ limit D) :=
  ⟨⟨(limitIsoLimitCurryCompLim D).symm⟩,
    ⟨limitCurrySwapCompLimIsoLimitCurryCompLim D ≪≫ (limitIsoLimitCurryCompLim D).symm⟩⟩

/-! ### Filtered colimits -/

/-- A category `J` is filtered when it has an object, each two objects have morphisms to a
third object, and each two parallel morphisms are equalized by a morphism after them.

In Lean: Mathlib's class `IsFiltered J`. The three conditions are `isFiltered_iff_book`. -/
@[book "def:lim-filtered"]
abbrev IsFilteredBook (J : Type w) [Category.{v} J] : Prop :=
  IsFiltered J

/-- A category is filtered exactly when the three conditions of the book hold. -/
theorem isFiltered_iff_book (J : Type w) [Category.{v} J] :
    IsFiltered J ↔ Nonempty J ∧ (∀ i j : J, ∃ (k : J) (_ : i ⟶ k) (_ : j ⟶ k), True) ∧
      ∀ ⦃i j : J⦄ (u v : i ⟶ j), ∃ (k : J) (w : j ⟶ k), u ≫ w = v ≫ w := by
  constructor
  · intro h
    exact ⟨h.nonempty, IsFilteredOrEmpty.cocone_objs, IsFilteredOrEmpty.cocone_maps⟩
  · rintro ⟨h1, h2, h3⟩
    exact { toIsFilteredOrEmpty := ⟨h2, h3⟩, nonempty := h1 }

/-- **Lemma (finite diagrams in a filtered category).** Each finite diagram in a filtered
category has a cocone.

In Lean: Mathlib's `IsFiltered.cocone_nonempty`. -/
@[book "lem:lim-finite-cocone"]
theorem filtered_cocone_nonempty {J : Type v} [Category.{v} J] [IsFiltered J] {K : Type v}
    [SmallCategory K] [FinCategory K] (F : K ⥤ J) : Nonempty (Cocone F) :=
  IsFiltered.cocone_nonempty F

/-- **Proposition (filtered colimits of sets).** For a filtered diagram `D` of sets with a
colimit `t`, each element of the colimit is `s_i(x)` for some `i` and `x`, and
`s_i(x) = s_j(y)` exactly when `D(u)(x) = D(v)(y)` for some `u : i → k` and `v : j → k`.

In Lean: Mathlib's `Types.jointly_surjective` and `Types.FilteredColimit.isColimit_eq_iff`. -/
@[book "prop:lim-filtered-set"]
theorem filtered_colimit_set {J : Type v} [SmallCategory J] [IsFiltered J] {D : J ⥤ Type v}
    {t : Cocone D} (ht : IsColimit t) :
    (∀ x : t.pt, ∃ i y, t.ι.app i y = x) ∧
      ∀ {i j : J} (x : D.obj i) (y : D.obj j),
        t.ι.app i x = t.ι.app j y ↔ ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), D.map u x = D.map v y :=
  ⟨Types.jointly_surjective D ht, fun _ _ => Types.FilteredColimit.isColimit_eq_iff D ht⟩

/-- **Theorem (filtered colimits commute with finite limits).** For `D : K × J → Set` with `K`
finite and `J` small and filtered, the canonical map from the colimit over `J` of the limits over
`K` to the limit over `K` of the colimits over `J` is a bijection.

In Lean: Mathlib's instance `colimitLimitToLimitColimit_isIso`. -/
@[book "thm:lim-filtered-commute"]
theorem filtered_commute_finite {K J : Type v} [SmallCategory K] [SmallCategory J]
    [FinCategory K] [IsFiltered J] (D : K × J ⥤ Type v) :
    IsIso (colimitLimitToLimitColimit D) :=
  inferInstance

end Math3.F6
