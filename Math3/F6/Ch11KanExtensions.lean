/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Shapes.End
import Math3.F6.Ch10MonoidalClosed

/-!
# F6 Chapter 11: Kan extensions

The statements of Chapter 11 of F6 Category Theory. For functors `K : C ⥤ D` and `F : C ⥤ E`, a
left Kan extension of `F` along `K` is a functor `L : D ⥤ E` with `η : F ⟶ K ⋙ L` such that
`L.IsLeftKanExtension η`, and the right Kan extensions are dual. The functors `K.lan` and `K.ran`
send `F` to a chosen left and right Kan extension.

The induced and coinduced `G`-sets (`thm:kan-induced`, `prop:kan-counts`), colimits and limits as
Kan extensions along `C ⥤ 1` (`prop:kan-limits`), adjoints as Kan extensions
(`thm:kan-adjoints`), natural transformations as an end (`prop:kan-end-nat`) and the coend
formula (`prop:kan-coend-formula`) are not stated. The parts of the other statements that are not
stated are named in the docstring of each declaration.
-/

universe v u u₂

namespace Math3.F6

open CategoryTheory Limits Functor

section Kan

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A left Kan extension `(L, η)` of `F` along `K`: for each `S : D ⥤ E` and each
`α : F ⟶ K ⋙ S` there is exactly one `β : L ⟶ S` with `α = η ≫ K β`.

In Lean: Mathlib's `L.IsLeftKanExtension η`, which says that `(L, η)` is an initial object of the
category of left extensions. -/
@[book "def:kan-left"]
abbrev IsLeftKanExtensionBook {K : C ⥤ D} {F : C ⥤ E} (L : D ⥤ E) (η : F ⟶ K ⋙ L) : Prop :=
  L.IsLeftKanExtension η

/-- A right Kan extension `(R, ε)` of `F` along `K`: for each `S : D ⥤ E` and each
`α : K ⋙ S ⟶ F` there is exactly one `β : S ⟶ R` with `α = K β ≫ ε`.

In Lean: Mathlib's `R.IsRightKanExtension ε`. -/
@[book "def:kan-right"]
abbrev IsRightKanExtensionBook {K : C ⥤ D} {F : C ⥤ E} (R : D ⥤ E) (ε : K ⋙ R ⟶ F) : Prop :=
  R.IsRightKanExtension ε

/-- When each functor `C ⥤ E` has a left Kan extension along `K`, the left Kan extension functor
`K.lan` is left adjoint to the restriction `K^*`, with the units of the extensions as its unit.
Dually, `K^*` is left adjoint to `K.ran`, with the counits as its counit.

The uniqueness of the functor structure on `F ↦ Lan_K F` is not stated. -/
@[book "thm:kan-adjoint"]
theorem lan_adjoint (K : C ⥤ D) [∀ F : C ⥤ E, K.HasLeftKanExtension F]
    [∀ F : C ⥤ E, K.HasRightKanExtension F] :
    (∃ adj : K.lan ⊣ (whiskeringLeft C D E).obj K, adj.unit = K.lanUnit) ∧
      ∃ adj : (whiskeringLeft C D E).obj K ⊣ K.ran, adj.counit = K.ranCounit :=
  ⟨⟨K.lanAdjunction E, K.lanAdjunction_unit E⟩, ⟨K.ranAdjunction E, K.ranAdjunction_counit E⟩⟩

/-- A left extension `(L, η)` is a pointwise left Kan extension when for each `d`, the cocone of
the morphisms `L(a) ∘ η_c : F(c) ⟶ L(d)` over the comma category `(K ↓ d)` is a colimit.

In Lean: Mathlib's `IsPointwiseLeftKanExtension` of the extension. -/
@[book "def:kan-pointwise"]
abbrev IsPointwiseLeftKanExtensionBook {K : C ⥤ D} {F : C ⥤ E} (L : D ⥤ E) (η : F ⟶ K ⋙ L) :=
  (LeftExtension.mk L η).IsPointwiseLeftKanExtension

/-- A right extension `(R, ε)` is pointwise when for each `d`, the cone of the morphisms
`ε_c ∘ R(a)` over `(d ↓ K)` is a limit.

In Lean: Mathlib's `IsPointwiseRightKanExtension` of the extension. -/
@[book "def:kan-pointwise"]
abbrev IsPointwiseRightKanExtensionBook {K : C ⥤ D} {F : C ⥤ E} (R : D ⥤ E)
    (ε : K ⋙ R ⟶ F) :=
  (RightExtension.mk R ε).IsPointwiseRightKanExtension

/-- When each `F ∘ P_d` has a colimit, the colimits form a functor `L`, the pair `(L, η)` is a
pointwise left Kan extension of `F` along `K`, and so it is a left Kan extension. -/
@[book "thm:kan-pointwise"]
theorem pointwise_formula (K : C ⥤ D) (F : C ⥤ E) [K.HasPointwiseLeftKanExtension F] :
    Nonempty (IsPointwiseLeftKanExtensionBook (K.pointwiseLeftKanExtension F)
      (K.pointwiseLeftKanExtensionUnit F)) ∧
      (K.pointwiseLeftKanExtension F).IsLeftKanExtension (K.pointwiseLeftKanExtensionUnit F) :=
  ⟨⟨K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F⟩,
    (K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isLeftKanExtension⟩

/-- A left adjoint `A` preserves left Kan extensions: for a left Kan extension `(L, η)` of `F`
along `K`, the pair `(L ⋙ A, A η)` is a left Kan extension of `F ⋙ A`. Dually, right adjoints
preserve right Kan extensions. -/
@[book "prop:kan-preserve"]
theorem adjoint_preserves {E' : Type*} [Category* E'] {A : E ⥤ E'} {B : E' ⥤ E} (adj : A ⊣ B)
    (K : C ⥤ D) (F : C ⥤ E) (F' : C ⥤ E') :
    A.PreservesLeftKanExtension F K ∧ B.PreservesRightKanExtension F' K :=
  ⟨adj.preservesLeftKanExtension F K, adj.preservesRightKanExtension F' K⟩

end Kan

/-- The density theorem: the Yoneda embedding is dense, so each presheaf `P` is the colimit of the
representable presheaves `y(c)` over the elements `(c, p)` of `P`, the objects of the comma
category `(y ↓ P)`. -/
@[book "thm:kan-density"]
theorem density {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u) :
    (yoneda (C := C)).IsDense ∧ Nonempty ((yoneda (C := C)).DenseAt P) :=
  ⟨inferInstance, ⟨denseAtYoneda P⟩⟩

/-- The extension along the Yoneda embedding. Let `C` be small and let `E` be locally small and
cocomplete. For `F : C ⥤ E` the left Kan extension along the Yoneda embedding exists and is
pointwise, and its unit is an isomorphism. It is left adjoint to `restrictedULiftYoneda F`, which
sends `e` to the presheaf `E(F(-), e)`. Each functor `L` from the presheaves that preserves
colimits, with `y ⋙ L ≅ F`, is isomorphic to it.

Mathlib states this for `uliftYoneda.{u}`, which sends `c` to the presheaf `ULift (- ⟶ c)`; for a
small category in the universe `u` it is isomorphic to `yoneda`. -/
@[book "thm:kan-yoneda-extension"]
theorem yoneda_extension {C : Type u} [SmallCategory C] {E : Type u₂} [Category.{u} E]
    [HasColimitsOfSize.{u, u} E] (F : C ⥤ E) :
    uliftYoneda.{u}.HasPointwiseLeftKanExtension F ∧
      IsIso (uliftYoneda.{u}.leftKanExtensionUnit F) ∧
      Nonempty (uliftYoneda.{u}.leftKanExtension F ⊣ Presheaf.restrictedULiftYoneda.{u} F) ∧
      ∀ (L : (Cᵒᵖ ⥤ Type u) ⥤ E) [PreservesColimitsOfSize.{u, u} L],
        (uliftYoneda.{u} ⋙ L ≅ F) → Nonempty (L ≅ uliftYoneda.{u}.leftKanExtension F) := by
  refine ⟨inferInstance, inferInstance,
    ⟨Presheaf.restrictedULiftYonedaAdjunction (uliftYoneda.{u}.leftKanExtensionUnit F)⟩,
    fun L _ e => ?_⟩
  have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits e
  exact ⟨leftKanExtensionUnique _ e.inv _ (uliftYoneda.{u}.leftKanExtensionUnit F)⟩

section Ends

variable {J : Type u} [Category.{v} J] {C : Type*} [Category* C]

/-- A cowedge of `H : Jᵒᵖ ⥤ J ⥤ C`: an object `e` with morphisms `w_c : H(c, c) ⟶ e` such that
`w_c ∘ H(f, c) = w_c' ∘ H(c', f)` for each `f : c ⟶ c'`. A coend is a universal cowedge, a
cowedge with a term of `IsColimit`.

In Lean: Mathlib's `Cowedge H`. -/
@[book "def:kan-coend"]
abbrev CowedgeBook (H : Jᵒᵖ ⥤ J ⥤ C) : Type _ :=
  Cowedge H

/-- A wedge of `H : Jᵒᵖ ⥤ J ⥤ C`, the dual of a cowedge. An end is a universal wedge, and
`end_ H` is a chosen one.

In Lean: Mathlib's `Wedge H`. -/
@[book "def:kan-coend"]
abbrev WedgeBook (H : Jᵒᵖ ⥤ J ⥤ C) : Type _ :=
  Wedge H

end Ends

end Math3.F6
