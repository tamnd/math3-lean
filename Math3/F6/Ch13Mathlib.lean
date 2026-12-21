/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Yoneda
import Math3.F6.Ch12Sheaves

/-!
# F6 Chapter 13: Category theory in Mathlib

The statements of Chapter 13 of F6 Category Theory. The chapter reads the definitions of the
earlier chapters in Mathlib, so most statements here name a Mathlib declaration and check the
fact that the chapter says about it.
-/

universe w v u

namespace Math3.F6

open CategoryTheory Limits Opposite

/-- A category on a type `C`: a type `X ⟶ Y` of morphisms in `Type v` for all objects `X` and
`Y`, an identity `𝟙 X` and a composite `f ≫ g`, with the axioms `id_comp`, `comp_id` and
`assoc`.

In Lean: Mathlib's class `Category.{v} C`. -/
@[book "def:ctml-category"]
abbrev CategoryBook (C : Type u) : Type (max u (v + 1)) :=
  Category.{v} C

/-- In the category of a preorder there is a morphism `U ⟶ V` exactly when `U ≤ V`, and any two
morphisms `U ⟶ V` are equal. -/
@[book "prop:ctml-preorder-thin"]
theorem preorder_thin {α : Type u} [Preorder α] (U V : α) :
    (Nonempty (U ⟶ V) ↔ U ≤ V) ∧ Subsingleton (U ⟶ V) :=
  ⟨⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩, inferInstance⟩

/-- A bundled category for a class `c` of structures on types: an object packs a type with an
instance of `c`.

In Lean: Mathlib's `Bundled c`. The morphisms are given separately, for instance by
`BundledHom`. -/
@[book "def:ctml-bundled"]
abbrev BundledBook (c : Type u → Type u) : Type (u + 1) :=
  Bundled c

/-- The proposition `HasLimit F` says that there is a limit cone of `F`.

In Lean: Mathlib's class `HasLimit F`, with the field `exists_limit : Nonempty (LimitCone F)`. -/
@[book "def:ctml-has-limit"]
abbrev HasLimitBook {J : Type w} [Category.{v} J] {C : Type u} [Category.{v} C] (F : J ⥤ C) :
    Prop :=
  HasLimit F

/-- The vertex of the cone `Types.TypeMax.limitCone F` is the type `F.sections` of the
compatible families, its legs are the maps `x ↦ x j`, and it is a limit cone. -/
@[book "prop:ctml-types-limits"]
theorem types_limitCone {J : Type v} [SmallCategory J] (F : J ⥤ Type (max v u)) :
    (Types.TypeMax.limitCone F).pt = F.sections ∧
      (∀ (j : J) (x : F.sections), (Types.TypeMax.limitCone F).π.app j x = x.val j) ∧
      Nonempty (IsLimit (Types.TypeMax.limitCone F)) :=
  ⟨rfl, fun _ _ => rfl, ⟨Types.TypeMax.limitConeIsLimit F⟩⟩

/-- The functor `GrpCat.free` is left adjoint to the forgetful functor of `GrpCat`, by
`GrpCat.adj`. -/
@[book "thm:ctml-free-group-adjunction"]
theorem grpCat_free_adjunction : Nonempty (GrpCat.free ⊣ forget GrpCat.{u}) :=
  ⟨GrpCat.adj⟩

/-- The bijection `yonedaEquiv : (yoneda.obj X ⟶ F) ≃ F.obj (op X)` sends `η` to
`η.app (op X) (𝟙 X)`, and its inverse sends `ξ` to the transformation with the components
`f ↦ F.map f.op ξ`. -/
@[book "thm:ctml-yoneda"]
theorem yonedaEquiv_formulas {C : Type u} [Category.{v} C] (X : C) (F : Cᵒᵖ ⥤ Type v) :
    (∀ η : yoneda.obj X ⟶ F, yonedaEquiv η = η.app (op X) (𝟙 X)) ∧
      ∀ (ξ : F.obj (op X)) (Y : Cᵒᵖ) (f : Y.unop ⟶ X),
        (yonedaEquiv.symm ξ).app Y f = F.map f.op ξ :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- For a monotone map `f`, `Monotone.functor h` is a functor with the object map `f`, and it
sends the morphism `i ⟶ j` to the morphism `f i ⟶ f j`. -/
@[book "prop:ctml-functor-monotone"]
theorem monotone_functor {α β : Type u} [Preorder α] [Preorder β] {f : α → β}
    (h : Monotone f) :
    (∀ i, h.functor.obj i = f i) ∧ ∀ {i j : α} (g : i ⟶ j), h.functor.map g = homOfLE (h g.le) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- A Galois connection `gc : GaloisConnection l u` gives the adjunction
`gc.adjunction : gc.monotone_l.functor ⊣ gc.monotone_u.functor`. -/
@[book "thm:ctml-galois-adjunction"]
theorem galoisConnection_adjunction {α β : Type u} [PartialOrder α] [Preorder β] {l : α → β}
    {u : β → α} (gc : GaloisConnection l u) :
    Nonempty (gc.monotone_l.functor ⊣ gc.monotone_u.functor) :=
  ⟨gc.adjunction⟩

end Math3.F6
