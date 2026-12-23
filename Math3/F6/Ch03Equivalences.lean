/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Skeletal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Category.FinBoolAlg
import Math3.F6.Ch02Functors

/-!
# F6 Chapter 3: Equivalences of Categories

The statements of Chapter 3 of F6 Category Theory. An isomorphism of categories is Mathlib's
`IsoCat C D`, and a functor that is part of one is `F.IsIso`. An equivalence of categories is
Mathlib's `C ≌ D`, with the functors `e.functor` and `e.inverse` and the natural isomorphisms
`e.unitIso` and `e.counitIso`. A functor that is part of an equivalence is `F.IsEquivalence`.

These statements are not stated here: the self-duality of the finite abelian groups
`prop:eqv-finite-abelian`. Mathlib has the double dual bijection for one finite abelian group,
`AddChar.doubleDualEmb_bijective`, but no category of finite abelian groups with a dual functor
and no natural double dual isomorphism. The parts of the statements that are not stated are
named in the docstring of each declaration.
-/

universe w v v' v'' u u' u''

namespace Math3.F6

open CategoryTheory Limits

/-! ### Isomorphisms of categories -/

/-- A functor `F : C → D` is an isomorphism of categories when there is a functor `G : D → C`
with `G ∘ F = 1_C` and `F ∘ G = 1_D`.

In Lean: Mathlib's structure `IsoCat C D`, which holds `F`, `G` and the two equations of
functors. -/
@[book "def:eqv-isomorphism"]
abbrev IsoCatBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Type (max u u' v v') :=
  IsoCat C D

/-- An isomorphism of categories is a functor `F` with a functor `G` such that `G ∘ F = 1_C` and
`F ∘ G = 1_D`. -/
@[book "def:eqv-isomorphism"]
def IsIsoOfCategoriesBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D

/-- The condition of `IsIsoOfCategoriesBook` is the existence of an `IsoCat` with the functor
`F`. -/
theorem isIsoOfCategoriesBook_iff {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : IsIsoOfCategoriesBook F ↔ ∃ e : IsoCat C D, e.functor = F := by
  constructor
  · rintro ⟨G, h1, h2⟩
    exact ⟨⟨F, G, h1.symm, h2⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.inverse, e.unit_eq.symm, e.counit_eq⟩

/-- **Proposition (isomorphisms are bijective).** A functor `F : C → D` is an isomorphism of
categories exactly when it is a bijection on objects and fully faithful.

In Lean: Mathlib's class `F.IsIso` holds the three conditions, and `F.asIsomorphism` gives the
inverse functor. -/
@[book "prop:eqv-iso-bijective"]
theorem isIsoOfCategories_iff_bijective {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) :
    IsIsoOfCategoriesBook F ↔ Function.Bijective F.obj ∧ F.Full ∧ F.Faithful := by
  rw [isIsoOfCategoriesBook_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨Functor.IsIso.bijective_obj e.functor, inferInstance, inferInstance⟩
  · rintro ⟨h, _, _⟩
    have : F.IsIso := { bijective_obj := h }
    exact ⟨F.asIsomorphism, rfl⟩

/-- **Proposition (abelian groups are `ℤ`-modules).** The categories `Ab` and `Mod_ℤ` are
isomorphic.

In Lean: the forgetful functor from `ModuleCat ℤ` to `AddCommGrpCat` is a bijection on objects
and fully faithful. Mathlib has the equivalence `forget₂AddCommGroupIsEquivalence`. The bijection
on objects uses that an abelian group has exactly one structure of a `ℤ`-module. -/
@[book "prop:eqv-ab-zmod"]
theorem ab_zmod : (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).IsIso where
  bijective_obj := by
    refine ⟨?_, fun A => ⟨ModuleCat.of ℤ A, rfl⟩⟩
    rintro ⟨M, _, _⟩ ⟨N, _, _⟩ h
    injection h with h1 h2
    subst h1
    obtain rfl := eq_of_heq h2
    congr 1
    exact Subsingleton.elim _ _

/-- In the category of matrices, two isomorphic objects are equal. -/
theorem matBook_skeletal (K : Type u) [Field K] : Skeletal (MatBook K) := by
  rintro ⟨m⟩ ⟨n⟩ ⟨e⟩
  have e' : (Fin m → K) ≃ₗ[K] (Fin n → K) := ((matToModule K).mapIso e).toLinearEquiv
  have h := e'.finrank_eq
  simp only [Module.finrank_fin_fun] at h
  rw [h]

/-- An isomorphism of categories `C → D` makes `C` skeletal when `D` is skeletal. -/
theorem skeletal_of_isIsoOfCategories {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] {F : C ⥤ D} (hF : IsIsoOfCategoriesBook F) (hD : Skeletal D) :
    Skeletal C := by
  obtain ⟨G, h1, -⟩ := hF
  rintro X Y ⟨e⟩
  have h := hD ⟨F.mapIso e⟩
  calc X = G.obj (F.obj X) := (Functor.congr_obj h1 X).symm
    _ = G.obj (F.obj Y) := by rw [h]
    _ = Y := Functor.congr_obj h1 Y

/-- **Proposition (matrices and spaces are not isomorphic).** The categories `Mat_K` and
`FinVect_K` are not isomorphic.

In Lean: the two steps of the proof of the book. In `Mat_K` two isomorphic objects are equal, and an
isomorphism of categories to `Mat_K` makes the source category have the same property.

Partial: The last step, two different isomorphic objects of `FinVect_K`, is left out, and with it
the claim that the two categories are not isomorphic. -/
theorem mat_not_iso (K : Type u) [Field K] :
    Skeletal (MatBook K) ∧
      ∀ {C : Type u'} [Category.{v'} C] (F : C ⥤ MatBook K), IsIsoOfCategoriesBook F →
        Skeletal C :=
  ⟨matBook_skeletal K, fun _ hF => skeletal_of_isIsoOfCategories hF (matBook_skeletal K)⟩

/-! ### Equivalences of categories -/

/-- An equivalence of categories from `C` to `D` is a functor `F : C → D` with a functor
`G : D → C` and natural isomorphisms `η : 1_C ⇒ G ∘ F` and `ε : F ∘ G ⇒ 1_D`.

In Lean: Mathlib's `C ≌ D`. Mathlib also asks for one of the triangle laws, but
`Equivalence.mk` changes `η` to give an equivalence with the same `F` and `G`, see
`equivalence_mk`. -/
@[book "def:eqv-equivalence"]
abbrev EquivalenceBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Type (max u u' v v') :=
  C ≌ D

/-- The data `F`, `G`, `η` and `ε` of the book give an equivalence of Mathlib with the functors
`F` and `G`. -/
theorem equivalence_mk {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D) :
    ∃ e : C ≌ D, e.functor = F ∧ e.inverse = G :=
  ⟨CategoryTheory.Equivalence.mk F G η ε, rfl, rfl⟩

/-- The functor `Mat_K → FinVect_K` that sends `n` to `K^n` and the matrix `A` to `x ↦ Ax`. -/
noncomputable def matToFG (K : Type u) [Field K] : MatBook K ⥤ FGModuleCat.{u} K :=
  (ModuleCat.isFG K).lift (matToModule K) fun n =>
    (ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite K (Fin n.dim → K)))

/-- **Theorem (matrices and spaces are equivalent).** The functor `M : Mat_K → FinVect_K` that
sends `n` to `K^n` and `A` to `x ↦ Ax` is an equivalence of categories.

In Lean: `FinVect_K` is Mathlib's `FGModuleCat K`. -/
@[book "thm:eqv-mat-vect"]
theorem matToFG_isEquivalence (K : Type u) [Field K] : (matToFG K).IsEquivalence := by
  have := (matToModule_full_faithful K).1
  have := (matToModule_full_faithful K).2
  have : (matToFG K).Full := by unfold matToFG; infer_instance
  have : (matToFG K).Faithful := by unfold matToFG; infer_instance
  refine { essSurj := ⟨fun V => ⟨⟨Module.finrank K V⟩, ⟨?_⟩⟩⟩ }
  exact (Module.finBasis K V).equivFun.symm.toFGModuleCatIso

/-- **Proposition (inverse equivalences).** If `(F, G, η, ε)` is an equivalence from `C` to `D`,
then `(G, F, ε⁻¹, η⁻¹)` is an equivalence from `D` to `C`. Each identity functor is an
equivalence.

In Lean: Mathlib's `e.symm` and `Equivalence.refl`. -/
@[book "prop:eqv-inverse"]
theorem equivalence_inverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (e : C ≌ D) :
    (e.symm.functor = e.inverse ∧ e.symm.inverse = e.functor ∧ e.symm.unitIso = e.counitIso.symm ∧
      e.symm.counitIso = e.unitIso.symm) ∧
      (CategoryTheory.Equivalence.refl : C ≌ C).functor = 𝟭 C :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Proposition (composites of equivalences).** If `F` is an equivalence from `C` to `D` with
inverse `G`, and `F'` is an equivalence from `D` to `E` with inverse `G'`, then `F' ∘ F` is an
equivalence from `C` to `E` with inverse `G ∘ G'`.

In Lean: Mathlib's `e.trans e'`. -/
@[book "prop:eqv-compose"]
theorem equivalence_compose {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] (e : C ≌ D) (e' : D ≌ E) :
    (e.trans e').functor = e.functor ⋙ e'.functor ∧
      (e.trans e').inverse = e'.inverse ⋙ e.inverse :=
  ⟨rfl, rfl⟩

/-! ### The criterion -/

/-- A functor `F : C → D` has essential surjectivity when each object `Y` of `D` is isomorphic to
`F(X)` for some object `X` of `C`.

In Lean: Mathlib's class `F.EssSurj`, see `essSurj_iff`. -/
@[book "def:eqv-essentially-surjective"]
abbrev EssSurjBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : Prop :=
  F.EssSurj

/-- The class `F.EssSurj` says that each object of `D` is isomorphic to an object `F(X)`. -/
theorem essSurj_iff {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : EssSurjBook F ↔ ∀ Y : D, ∃ X : C, Nonempty (F.obj X ≅ Y) :=
  ⟨fun h Y => h.mem_essImage Y, fun h => ⟨h⟩⟩

/-- **Lemma (fully faithful functors reflect isomorphisms).** Let `F` be fully faithful and
`f : X → X'` a morphism such that `F(f)` is an isomorphism. Then `f` is an isomorphism. So
`F(X) ≅ F(X')` implies `X ≅ X'`. -/
@[book "lem:eqv-reflect"]
theorem reflect_iso {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {X X' : C} :
    (∀ f : X ⟶ X', IsIso (F.map f) → IsIso f) ∧
      (Nonempty (F.obj X ≅ F.obj X') → Nonempty (X ≅ X')) :=
  ⟨fun f _ => isIso_of_fully_faithful F f, fun ⟨e⟩ => ⟨F.preimageIso e⟩⟩

/-- **Theorem (criterion for an equivalence).** A functor `F : C → D` is part of an equivalence
of categories exactly when it is fully faithful and has essential surjectivity.

In Lean: Mathlib's class `F.IsEquivalence` holds the three conditions, and `F.asEquivalence`
gives the equivalence. -/
@[book "thm:eqv-criterion"]
theorem equivalence_criterion {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : (∃ e : C ≌ D, e.functor = F) ↔ F.Full ∧ F.Faithful ∧ F.EssSurj := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨_, _, _⟩
    have : F.IsEquivalence := {}
    exact ⟨F.asEquivalence, rfl⟩

/-! ### Skeletons -/

/-- A category is skeletal when any two isomorphic objects of it are equal. A skeleton of `C` is
a full subcategory `S` of `C` that is skeletal and contains an object isomorphic to each object
of `C`.

In Lean: Mathlib's `Skeletal C`. A full subcategory is given by a property `P` of the objects,
see `IsSkeletonBook`. -/
@[book "def:eqv-skeleton"]
abbrev SkeletalBook (C : Type u) [Category.{v} C] : Prop :=
  Skeletal C

/-- The full subcategory on the objects with the property `P` is a skeleton of `C`. -/
@[book "def:eqv-skeleton"]
def IsSkeletonBook {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Prop :=
  Skeletal P.FullSubcategory ∧ ∀ X : C, ∃ Y : C, P Y ∧ Nonempty (Y ≅ X)

/-- The inclusion of a skeleton is an equivalence of categories. -/
theorem IsSkeletonBook.isEquivalence {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    (h : IsSkeletonBook P) : P.ι.IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨Y, hY, ⟨e⟩⟩ := h.2 X
    exact ⟨⟨Y, hY⟩, ⟨e⟩⟩⟩

/-- The objects `fromSkeleton C` of the chosen representatives of the classes of isomorphic
objects form a skeleton. -/
theorem isSkeletonBook_skeleton (C : Type u) [Category.{v} C] :
    IsSkeletonBook (C := C) fun X => ∃ a : Skeleton C, (fromSkeleton C).obj a = X := by
  refine ⟨?_, fun X => ⟨(fromSkeleton C).obj (toSkeleton X), ⟨_, rfl⟩,
    ⟨fromSkeletonToSkeletonIso X⟩⟩⟩
  rintro ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩ ⟨e⟩
  obtain rfl : a = b :=
    skeleton_skeletal C ⟨(fromSkeleton C).preimageIso ((ObjectProperty.ι _).mapIso e)⟩
  rfl

/-- **Theorem (the skeleton theorem).** Each category `C` has a skeleton, and the inclusion of a
skeleton in `C` is an equivalence of categories. Any two skeletons of `C` are isomorphic.

In Lean: two skeletons `P` and `Q` are isomorphic by an `IsoCat`. Mathlib has the skeleton
`Skeleton C` with the equivalence `skeletonEquivalence C`. -/
@[book "thm:eqv-skeleton"]
theorem skeleton_theorem (C : Type u) [Category.{v} C] :
    (∃ P : ObjectProperty C, IsSkeletonBook P) ∧
      (∀ P : ObjectProperty C, IsSkeletonBook P → P.ι.IsEquivalence) ∧
      ∀ P Q : ObjectProperty C, IsSkeletonBook P → IsSkeletonBook Q →
        Nonempty (IsoCat P.FullSubcategory Q.FullSubcategory) := by
  refine ⟨⟨_, isSkeletonBook_skeleton C⟩, fun _ h => h.isEquivalence, fun P Q hP hQ => ?_⟩
  have := hP.isEquivalence
  have := hQ.isEquivalence
  let F : P.FullSubcategory ⥤ Q.FullSubcategory := P.ι ⋙ Q.ι.inv
  have : F.IsIso := (Functor.isEquivalence_iff_isIso_of_skeletal _ _ F hP.1 hQ.1).mp inferInstance
  exact ⟨F.asIsomorphism⟩

/-! ### Duality -/

/-- A dual equivalence between `C` and `D` is an equivalence of categories `Cᵒᵖ ≃ D`. -/
@[book "def:eqv-dual"]
abbrev DualEquivalenceBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Type (max u u' v v') :=
  Cᵒᵖ ≌ D

/-- The dual functor `FinVect_Kᵒᵖ → FinVect_K` sends `V` to the dual space `V*` and `T` to the
dual map `T'`. -/
noncomputable def dualFunctor (K : Type u) [Field K] :
    (FGModuleCat.{u} K)ᵒᵖ ⥤ FGModuleCat.{u} K where
  obj V := FGModuleCat.of K (Module.Dual K V.unop)
  map f := ConcreteCategory.ofHom (ConcreteCategory.hom f.unop).dualMap
  map_id _ := ConcreteCategory.hom_injective rfl
  map_comp _ _ := ConcreteCategory.hom_injective rfl

/-- **Theorem (the dual space is a duality).** The functor `V ↦ V*`, `T ↦ T'` is a dual
equivalence of `FinVect_K` with itself. So `FinVect_Kᵒᵖ ≃ FinVect_K`.

In Lean: `FinVect_K` is Mathlib's `FGModuleCat K`, and the functor is `dualFunctor K`. -/
@[book "thm:eqv-dual-vect"]
theorem dualFunctor_isEquivalence (K : Type u) [Field K] : (dualFunctor K).IsEquivalence := by
  have hfaith : (dualFunctor K).Faithful := ⟨fun {V W} f g h => by
    have h' := congrArg ConcreteCategory.hom h
    simp only [dualFunctor, ConcreteCategory.hom_ofHom] at h'
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_injective (LinearMap.ext fun w => ?_))
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := LinearMap.congr_fun (LinearMap.congr_fun h' φ) w
    simp only [LinearMap.dualMap_apply] at this
    rw [map_sub, this, sub_self]⟩
  have hfull : (dualFunctor K).Full := ⟨fun {V W} ψ => by
    refine ⟨(ConcreteCategory.ofHom ((Module.evalEquiv K V.unop).symm.toLinearMap ∘ₗ
      (ConcreteCategory.hom ψ).dualMap ∘ₗ Module.Dual.eval K W.unop) : W.unop ⟶ V.unop).op, ?_⟩
    refine ConcreteCategory.hom_injective (LinearMap.ext fun φ => LinearMap.ext fun w => ?_)
    exact LinearMap.congr_fun ((Module.evalEquiv K V.unop).apply_symm_apply
      ((ConcreteCategory.hom ψ).dualMap (Module.Dual.eval K W.unop w))) φ⟩
  refine { essSurj := ⟨fun V => ⟨Opposite.op (FGModuleCat.of K (Module.Dual K V)), ⟨?_⟩⟩⟩ }
  exact (Module.evalEquiv K V).toFGModuleCatIso.symm

/-- **Theorem (finite sets and finite Boolean algebras).** The contravariant functor
`P : FinSet → FinBool`, `X ↦ P(X)`, `f ↦ f⁻¹`, is a dual equivalence.

In Lean: the functor is Mathlib's `fintypeToFinBoolAlgOp`, which sends `X` to the Boolean algebra
`Set X` and `f` to the map of preimages.

Partial: That this functor is an equivalence is left out. -/
theorem powerset_functor {X Y : FintypeCat.{u}} (f : X ⟶ Y) (s : Set Y) :
    (fintypeToFinBoolAlgOp.obj X).unop.toBoolAlg = BoolAlg.of (Set X) ∧
      (fintypeToFinBoolAlgOp.map f).unop.hom.hom s = f ⁻¹' s :=
  ⟨rfl, rfl⟩

/-! ### Invariance -/

/-- **Proposition (equivalences keep the categorical properties).** Let `F : C → D` be part of
an equivalence, and let `f : X → Y` be a morphism of `C`. Then `f` is an isomorphism, a
monomorphism or an epimorphism exactly when `F(f)` is one. `X` is initial or terminal exactly when
`F(X)` is. -/
@[book "prop:eqv-preserves"]
theorem equivalence_preserves {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [F.IsEquivalence] {X Y : C} (f : X ⟶ Y) :
    (IsIso f ↔ IsIso (F.map f)) ∧ (Mono f ↔ Mono (F.map f)) ∧ (Epi f ↔ Epi (F.map f)) ∧
      (Nonempty (IsInitial X) ↔ Nonempty (IsInitial (F.obj X))) ∧
      (Nonempty (IsTerminal X) ↔ Nonempty (IsTerminal (F.obj X))) :=
  ⟨(isIso_iff_of_reflects_iso f F).symm, (F.mono_map_iff_mono f).symm,
    (F.epi_map_iff_epi f).symm, (IsInitial.isInitialIffObj F X).nonempty_congr,
    (IsTerminal.isTerminalIffObj F X).nonempty_congr⟩

/-! ### Algorithms -/

/-- **Algorithm (is a functor an equivalence?).** Test that `F` is faithful and full, and for
each object `y` of `D` search the objects `x` of `C` for a morphism `F(x) → y` that has an
inverse.

In Lean: the Bool test of the three conditions, for finite categories with decidable equality
of morphisms. -/
@[book "alg:eqv-check"]
def equivalenceCheckBook {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) : Bool :=
  decide ((∀ X Y : C, Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
    (∀ X Y : C, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
    ∀ Y : D, ∃ (X : C) (f : F.obj X ⟶ Y) (g : Y ⟶ F.obj X), f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _)

/-- The test is `true` exactly when `F` is an equivalence. -/
@[book "alg:eqv-check"]
theorem equivalenceCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) :
    equivalenceCheckBook F = true ↔ F.IsEquivalence := by
  rw [equivalenceCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : F.Faithful := ⟨fun {X Y} => h1 X Y⟩
    have : F.Full := ⟨fun {X Y} => h2 X Y⟩
    have : F.EssSurj := ⟨fun Y => by
      obtain ⟨X, f, g, hfg, hgf⟩ := h3 Y
      exact ⟨X, ⟨⟨f, g, hfg, hgf⟩⟩⟩⟩
    exact {}
  · intro _
    refine ⟨fun _ _ => F.map_injective, fun _ _ => F.map_surjective, fun Y => ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F Y
    exact ⟨X, e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- **Algorithm (skeleton of a finite category).** Sort the objects into classes of isomorphic
objects, keep the first object of each class, and keep the morphisms between kept objects.

In Lean: for a numbering `num` of the objects, the property of being the object with the least
number in its isomorphism class. The kept morphisms are the morphisms of the full subcategory
`(skeletonKeepBook num).FullSubcategory`. -/
@[book "alg:eqv-skeleton"]
def skeletonKeepBook {C : Type u} [Category.{v} C] (num : C → ℕ) : ObjectProperty C :=
  fun X => ∀ Y : C, Nonempty (Y ≅ X) → num X ≤ num Y

/-- For a finite category and an injective numbering, the kept objects form a skeleton in the
sense of `IsSkeletonBook`, and the inclusion of the full subcategory is an equivalence.

Partial: The new numbering of the kept morphisms is left out. -/
@[book "alg:eqv-skeleton"]
theorem skeletonKeepBook_spec {C : Type u} [Category.{v} C] [Finite C] {num : C → ℕ}
    (hnum : Function.Injective num) :
    IsSkeletonBook (skeletonKeepBook num) ∧ (skeletonKeepBook num).ι.IsEquivalence := by
  have h : IsSkeletonBook (skeletonKeepBook num) := by
    refine ⟨?_, fun X => ?_⟩
    · rintro ⟨X, hX⟩ ⟨Y, hY⟩ ⟨e⟩
      have e' : X ≅ Y := (skeletonKeepBook num).ι.mapIso e
      obtain rfl : X = Y := hnum (le_antisymm (hX Y ⟨e'.symm⟩) (hY X ⟨e'⟩))
      rfl
    · classical
      have := Fintype.ofFinite C
      obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun Y : C => Nonempty (Y ≅ X)) num
        ⟨X, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Iso.refl X⟩⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY hmin
      obtain ⟨e2⟩ := hY
      exact ⟨Y, fun Z ⟨e⟩ => hmin Z ⟨e ≪≫ e2⟩, ⟨e2⟩⟩
  exact ⟨h, h.isEquivalence⟩

/-- **Algorithm (inverse image on bit masks).** For each subset `S` of `{0, ..., n - 1}` and each
`i < m`, put `i` in `f⁻¹(S)` when `f(i) ∈ S`.

In Lean: the inverse image of a `Finset` of `Fin n` under `f : Fin m → Fin n`, as a filter of
`Fin m`. -/
@[book "alg:eqv-boolean"]
def preimageBook {m n : ℕ} (f : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i => f i ∈ S

/-- The output is the inverse image `f ⁻¹' S`.

Partial: The coding of subsets as bit masks from `0` to `2^n - 1` is left out. -/
@[book "alg:eqv-boolean"]
theorem preimageBook_spec {m n : ℕ} (f : Fin m → Fin n) (S : Finset (Fin n)) :
    (preimageBook f S : Set (Fin m)) = f ⁻¹' S := by
  ext i
  simp [preimageBook]

end Math3.F6
