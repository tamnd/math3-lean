/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.F6.Ch01Categories

/-!
# F6 Chapter 2: Functors and Natural Transformations

The statements of Chapter 2 of F6 Category Theory. A functor is Mathlib's `C ⥤ D`, with the
action `F.obj` on objects and `F.map` on morphisms. A natural transformation is
`NatTrans F G`, the morphisms `F ⟶ G` of the functor category. Mathlib writes the composite of
`F : C ⥤ D` and `G : D ⥤ E` as `F ⋙ G`. The book writes it as `G ∘ F`.

All the labelled statements of the chapter are stated here. The parts of the statements that are
not stated are named in the docstring of each declaration.
-/

universe w v v' v'' u u' u''

namespace Math3.F6

open CategoryTheory Opposite

/-! ### Functors -/

/-- A functor `F : C → D` sends objects to objects and morphisms to morphisms, with
`F(1_X) = 1_{F(X)}` and `F(g ∘ f) = F(g) ∘ F(f)`.

In Lean: Mathlib's `C ⥤ D`, with the two laws `Functor.map_id` and `Functor.map_comp`, see
`functor_laws`. -/
@[book "def:fnt-functor"]
abbrev FunctorBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Type (max v v' u u') :=
  C ⥤ D

/-- The two laws of a functor. -/
theorem functor_laws {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (𝟙 X) = 𝟙 (F.obj X) ∧ F.map (f ≫ g) = F.map f ≫ F.map g :=
  ⟨F.map_id X, F.map_comp f g⟩

/-- **Proposition (functors preserve isomorphisms).** If `f` is an isomorphism, then `F(f)` is an
isomorphism with `F(f)⁻¹ = F(f⁻¹)`. So `X ≅ Y` implies `F(X) ≅ F(Y)`. -/
@[book "prop:fnt-preserves-iso"]
theorem functor_preserves_iso {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsIso (F.map f) ∧ inv (F.map f) = F.map (inv f) ∧
      (Nonempty (X ≅ Y) → Nonempty (F.obj X ≅ F.obj Y)) :=
  ⟨inferInstance, (F.map_inv f).symm, fun ⟨e⟩ => ⟨F.mapIso e⟩⟩

/-- A contravariant functor from `C` to `D` is a functor `Cᵒᵖ → D`. -/
@[book "def:fnt-contravariant"]
abbrev ContravariantFunctorBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Type (max v v' u u') :=
  Cᵒᵖ ⥤ D

/-- The hom-functor `Hom(X, -)` sends `Y` to `Hom(X, Y)` and `g : Y ⟶ Y'` to `h ↦ g ∘ h`.

In Lean: Mathlib's `coyoneda.obj (op X)`. The hom-sets of `Category.{v} C` are in `Type v`, so
the functor goes to `Type v`. Its action on morphisms is in `hom_functors_map`. -/
@[book "def:fnt-hom-functors"]
abbrev homFromBook {C : Type u} [Category.{v} C] (X : C) : C ⥤ Type v :=
  coyoneda.obj (op X)

/-- The hom-functor `Hom(-, X)` sends `Y` to `Hom(Y, X)` and `f : Y' ⟶ Y` to `h ↦ h ∘ f`.

In Lean: Mathlib's `yoneda.obj X`, a functor on `Cᵒᵖ`. -/
@[book "def:fnt-hom-functors"]
abbrev homToBook {C : Type u} [Category.{v} C] (X : C) : Cᵒᵖ ⥤ Type v :=
  yoneda.obj X

/-- The action of the two hom-functors on morphisms. -/
theorem hom_functors_map {C : Type u} [Category.{v} C] (X : C) :
    (∀ {Y Y' : C} (g : Y ⟶ Y') (h : X ⟶ Y), (homFromBook X).map g h = h ≫ g) ∧
      ∀ {Y Y' : C} (f : Y' ⟶ Y) (h : Y ⟶ X), (homToBook X).map f.op h = f ≫ h :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A functor is faithful when each map `C(X, Y) → D(F(X), F(Y))` is injective, full when each of
these maps is surjective, and fully faithful when each of these maps is bijective.

In Lean: Mathlib's classes `F.Faithful` and `F.Full`, and the structure `F.FullyFaithful` that
holds the inverse maps. The three conditions are `full_faithful_iff`. -/
@[book "def:fnt-full-faithful"]
abbrev FullyFaithfulBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) :=
  F.FullyFaithful

/-- Faithful, full and fully faithful functors in terms of the maps on morphisms. -/
theorem full_faithful_iff {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) :
    (F.Faithful ↔ ∀ X Y : C, Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
      (F.Full ↔ ∀ X Y : C, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
      (Nonempty F.FullyFaithful ↔
        ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) := by
  refine ⟨⟨fun _ X Y => F.map_injective, fun h => ⟨fun {X Y} => h X Y⟩⟩,
    ⟨fun _ X Y => F.map_surjective, fun h => ⟨fun {X Y} => h X Y⟩⟩,
    ⟨fun ⟨e⟩ X Y => e.map_bijective X Y, fun h => ?_⟩⟩
  have : F.Faithful := ⟨fun {X Y} => (h X Y).1⟩
  have : F.Full := ⟨fun {X Y} => (h X Y).2⟩
  exact ⟨.ofFullyFaithful F⟩

/-- A concrete category is a category `C` with a faithful functor `U : C → Set`.

In Lean: a structure with the functor `U : C ⥤ Type w` and the proof that it is faithful. Mathlib
has the class `ConcreteCategory` with the forgetful functor `forget C`, see `grpConcrete`. -/
@[book "def:fnt-concrete"]
structure ConcreteBook (C : Type u) [Category.{v} C] where
  /-- The functor to the category of types. -/
  U : C ⥤ Type w
  /-- The functor is faithful. -/
  faithful : U.Faithful

/-- The category of groups with Mathlib's forgetful functor is a concrete category. -/
def grpConcrete : ConcreteBook GrpCat.{u} :=
  ⟨forget GrpCat, inferInstance⟩

/-- The functor `Mat_K → Vect_K` that sends `n` to `K^n` and the matrix `A` to the linear map
`x ↦ Ax`. -/
noncomputable def matToModule (K : Type u) [Field K] : MatBook K ⥤ ModuleCat.{u} K where
  obj n := ModuleCat.of K (Fin n.dim → K)
  map {m n} A := ModuleCat.ofHom (Matrix.toLin' (show Matrix (Fin n.dim) (Fin m.dim) K from A))
  map_id n := ModuleCat.hom_ext (Matrix.toLin'_one (R := K) (n := Fin n.dim))
  map_comp A B := ModuleCat.hom_ext (Matrix.toLin'_mul B A)

/-- **Proposition (matrices are linear maps).** The functor `Mat_K → Vect_K` that sends `n` to
`K^n` and `A` to `x ↦ Ax` is fully faithful. -/
@[book "prop:fnt-mat-vect"]
theorem matToModule_full_faithful (K : Type u) [Field K] :
    (matToModule K).Full ∧ (matToModule K).Faithful :=
  ⟨⟨fun f => ⟨Matrix.toLin'.symm f.hom, ModuleCat.hom_ext (Matrix.toLin'.apply_symm_apply _)⟩⟩,
    ⟨fun h => Matrix.toLin'.injective (congrArg ModuleCat.Hom.hom h)⟩⟩

/-- A functor `F : BG → Set` gives the action `g • x = F(g)(x)` of `G` on `F(∗)`. -/
@[instance_reducible]
def actionOfFunctor {G : Type u} [Group G] (F : SingleObj G ⥤ Type v) :
    MulAction G (F.obj (SingleObj.star G)) where
  smul g x := F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x
  one_smul x := by
    change F.map (𝟙 (SingleObj.star G)) x = x
    rw [F.map_id]
    rfl
  mul_smul g h x :=
    congrArg (fun k : F.obj (SingleObj.star G) ⟶ F.obj (SingleObj.star G) => k x)
      (F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g)

/-- An action of `G` on `X` gives the functor `F : BG → Set` with `F(∗) = X` and
`F(g) = (x ↦ g • x)`. -/
def functorOfAction (G : Type u) [Group G] (X : Type v) [MulAction G X] :
    SingleObj G ⥤ Type v where
  obj _ := X
  map g := TypeCat.ofHom fun x => (show G from g) • x
  map_id _ := by
    ext x
    exact one_smul G x
  map_comp f g := by
    ext x
    exact mul_smul g f x

/-- **Proposition (actions are functors).** An action of `G` on `X` gives the functor
`F : BG → Set` with `F(∗) = X` and `F(g) = (x ↦ g • x)`, and a functor `F : BG → Set` gives an
action of `G` on `F(∗)`.

In Lean: `BG` is Mathlib's `SingleObj G`. The two constructions are `actionOfFunctor` and
`functorOfAction`, and this theorem shows that the action of the functor of an action is the
action. -/
theorem functorOfAction_actionOfFunctor (G : Type u) [Group G] (X : Type v) [MulAction G X]
    (g : G) (x : X) :
    (actionOfFunctor (functorOfAction G X)).smul g x = g • x :=
  rfl

/-- **Proposition (actions are functors).** A functor `F : BG → Set` is the same as an action of
`G` on `F(∗)`: the action of the functor of an action is the action, and the functor of the
action of a functor `F` has the set `F(∗)` and the maps `F(g)`.

In Lean: `BG` is Mathlib's `SingleObj G`, and the two constructions are `actionOfFunctor` and
`functorOfAction`. -/
@[book "prop:fnt-actions"]
theorem fnt_actions_book (G : Type u) [Group G] :
    (∀ (X : Type v) [MulAction G X] (g : G) (x : X),
      (actionOfFunctor (functorOfAction G X)).smul g x = g • x) ∧
      ∀ F : SingleObj G ⥤ Type v,
        (@functorOfAction G _ _ (actionOfFunctor F)).obj (SingleObj.star G) =
            F.obj (SingleObj.star G) ∧
          ∀ (g : G) (x : F.obj (SingleObj.star G)),
            (@functorOfAction G _ _ (actionOfFunctor F)).map (X := SingleObj.star G)
              (Y := SingleObj.star G) g x =
              F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x :=
  ⟨fun _ _ _ _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-! ### Natural transformations -/

/-- A natural transformation `α : F ⇒ G` assigns to each `X` a morphism `α_X : F(X) → G(X)` with
`G(f) ∘ α_X = α_Y ∘ F(f)` for each `f : X → Y`.

In Lean: Mathlib's `NatTrans F G`, with the components `α.app X` and the naturality square
`α.naturality f`, see `naturality_square`. -/
@[book "def:fnt-natural"]
abbrev NatTransBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F G : C ⥤ D) : Type (max u v') :=
  NatTrans F G

/-- The naturality square of a morphism `f`. -/
theorem naturality_square {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F G : C ⥤ D} (α : NatTrans F G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ α.app Y = α.app X ≫ G.map f :=
  α.naturality f

/-- **Proposition (the quotient map is natural).** The quotient maps `q_G : G → G/G'` form a
natural transformation from the identity functor of `Grp` to `G ↦ G/G'`.

In Lean: the naturality square for each homomorphism `f : G →* H`, with Mathlib's abelianization
`Group.Abelianization G`, its quotient map `Group.Abelianization.of` and its action
`Group.Abelianization.map f` on homomorphisms. -/
@[book "prop:fnt-abelianization-natural"]
theorem abelianization_natural {G H : Type u} [Group G] [Group H] (f : G →* H) :
    (Group.Abelianization.map f).comp Group.Abelianization.of =
      Group.Abelianization.of.comp f :=
  MonoidHom.ext (Group.Abelianization.map_of f)

/-- **Theorem (the double dual is natural).** The maps `E_V : V → V**` form a natural
transformation from the identity functor of `Vect_K` to the double dual functor. On the spaces of
finite dimension each `E_V` is an isomorphism.

In Lean: `E_V` is Mathlib's `Module.Dual.eval K V`, and the double dual of `T` is
`T.dualMap.dualMap`. -/
@[book "thm:fnt-double-dual"]
theorem double_dual_natural (K : Type u) [Field K] {V W : Type v} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (T : V →ₗ[K] W) :
    T.dualMap.dualMap ∘ₗ Module.Dual.eval K V = Module.Dual.eval K W ∘ₗ T ∧
      (FiniteDimensional K V → Function.Bijective (Module.Dual.eval K V)) :=
  ⟨rfl, fun _ => (Module.evalEquiv K V).bijective⟩

/-- **Theorem (no natural isomorphism with the dual).** There is no family of isomorphisms
`θ_V : V → V*` of the spaces of finite dimension over `ℚ` with `T' ∘ θ_W ∘ T = θ_V` for each
isomorphism `T : V → W`.

In Lean: the spaces are the types of the universe `0` with a structure of a vector space of
finite dimension over `ℚ`. The condition is stated at each `v : V`. -/
@[book "thm:fnt-no-natural-dual"]
theorem no_natural_dual :
    ¬∃ θ : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
        V ≃ₗ[ℚ] Module.Dual ℚ V,
      ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W]
        [Module ℚ W] [FiniteDimensional ℚ W] (T : V ≃ₗ[ℚ] W) (v : V),
        (θ W (T v)) ∘ₗ T.toLinearMap = θ V v := by
  rintro ⟨θ, hθ⟩
  have h := LinearMap.congr_fun (hθ ℚ ℚ (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero) 1) 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, mul_one] at h
  have h2 : θ ℚ 2 = (2 : ℚ) • θ ℚ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h3 : θ ℚ 1 2 = 2 * θ ℚ 1 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h2, LinearMap.smul_apply, smul_eq_mul, h3] at h
  have h0 : θ ℚ 1 1 = 0 := by linarith
  have hz : θ ℚ 1 = 0 := LinearMap.ext_ring (by rw [h0, LinearMap.zero_apply])
  exact one_ne_zero ((θ ℚ).injective (hz.trans (map_zero (θ ℚ)).symm))

/-- **Proposition (the determinant is natural).** The maps `det_R : GL_n(R) → Rˣ` form a natural
transformation from `GL_n` to the functor of units.

In Lean: the naturality square for each ring homomorphism `f : R →+* S`, Mathlib's
`Matrix.GeneralLinearGroup.map_det`. -/
@[book "prop:fnt-determinant"]
theorem det_natural {n : Type u} [Fintype n] [DecidableEq n] {R S : Type v} [CommRing R]
    [CommRing S] (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f g) =
      Units.map f (Matrix.GeneralLinearGroup.det g) :=
  Matrix.GeneralLinearGroup.map_det f g

/-- A natural transformation `α` is a natural isomorphism when each component `α_X` is an
isomorphism.

In Lean: the condition on the components. It is the same as `IsIso α` in the functor category,
see `isNatIsoBook_iff`. Mathlib writes a natural isomorphism with its inverse as `F ≅ G`. -/
@[book "def:fnt-natural-iso"]
def IsNatIsoBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F G : C ⥤ D}
    (α : F ⟶ G) : Prop :=
  ∀ X : C, IsIso (α.app X)

/-- A natural isomorphism is an isomorphism of the functor category. -/
theorem isNatIsoBook_iff {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F G : C ⥤ D} (α : F ⟶ G) : IsNatIsoBook α ↔ IsIso α :=
  (NatTrans.isIso_iff_isIso_app α).symm

/-- **Theorem (inverses of natural isomorphisms).** `α : F ⇒ G` is a natural isomorphism exactly
when there is `β : G ⇒ F` with `β_X ∘ α_X = 1` and `α_X ∘ β_X = 1` for each `X`. -/
@[book "thm:fnt-componentwise-iso"]
theorem isNatIsoBook_iff_inverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    IsNatIsoBook α ↔
      ∃ β : G ⟶ F, ∀ X : C, α.app X ≫ β.app X = 𝟙 (F.obj X) ∧ β.app X ≫ α.app X = 𝟙 (G.obj X) := by
  constructor
  · intro h
    refine ⟨(NatIso.ofComponents (fun X => have := h X; asIso (α.app X))
      fun f => α.naturality f).inv,
      fun X => ⟨?_, ?_⟩⟩ <;> simp
  · rintro ⟨β, hβ⟩ X
    exact ⟨β.app X, hβ X⟩

/-- The functor category `[C, D]` has the functors `C → D` as objects and the natural
transformations as morphisms, with the vertical composite and the identity transformations.

In Lean: Mathlib's instance `Functor.category` on `C ⥤ D`, see `functorCategory_comp_id`. -/
@[book "def:fnt-functor-category"]
abbrev FunctorCategoryBook (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Category.{max u v'} (C ⥤ D) :=
  Functor.category

/-- The composite and the identities of the functor category are taken at each object. -/
theorem functorCategory_comp_id {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X ∧ (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X) :=
  ⟨NatTrans.comp_app α β X, NatTrans.id_app F X⟩

/-- The horizontal composite of `α : F ⇒ G` and `β : H ⇒ K` is `β ∗ α : H ∘ F ⇒ K ∘ G`, with
`(β ∗ α)_X = K(α_X) ∘ β_{F(X)}`.

In Lean: Mathlib's `α ◫ β`, with the components of `hcomp_book_app`. -/
@[book "def:fnt-horizontal"]
abbrev hcompBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] {F G : C ⥤ D} {H K : D ⥤ E} (α : F ⟶ G) (β : H ⟶ K) :
    F ⋙ H ⟶ G ⋙ K :=
  α ◫ β

/-- The components of the horizontal composite. -/
theorem hcomp_book_app {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] {F G : C ⥤ D} {H K : D ⥤ E} (α : F ⟶ G) (β : H ⟶ K)
    (X : C) : (hcompBook α β).app X = β.app (F.obj X) ≫ K.map (α.app X) :=
  NatTrans.hcomp_app α β X

/-- **Theorem (the interchange law).** `(δ ∘ γ) ∗ (β ∘ α) = (δ ∗ β) ∘ (γ ∗ α)`.

In Lean: Mathlib's `NatTrans.exchange`, with `α, β` the vertical pair in `[C, D]` and `γ, δ` the
vertical pair in `[D, E]`. -/
@[book "thm:fnt-interchange"]
theorem interchange {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] {F G H : C ⥤ D} {I J K : D ⥤ E} (α : F ⟶ G) (β : G ⟶ H)
    (γ : I ⟶ J) (δ : J ⟶ K) : (α ≫ β) ◫ (γ ≫ δ) = (α ◫ γ) ≫ (β ◫ δ) :=
  NatTrans.exchange α β γ δ

/-- **Theorem (functors of two variables).** Functors `L_X` and `M_Y` that agree on objects and
satisfy `L_{X'}(g) ∘ M_Y(f) = M_{Y'}(f) ∘ L_X(g)` come from exactly one functor
`F : C × D → E`, with `F(f, g) = L_{X'}(g) ∘ M_Y(f)`.

In Lean: the data `L_X` and `M_Y` with the condition are a functor `L : C ⥤ D ⥤ E`, with
`L_X = L.obj X` and `M_Y(f) = (L.map f).app Y`. The functor `F` is Mathlib's
`Functor.uncurry.obj L`, with the formula of the book. Each functor on `C × D` has the value
`F(f, 1) ∘ F(1, g)` at `(f, g)`, which gives the uniqueness.

Partial: The uniqueness is stated only as this splitting of each functor on `C × D`; the claim
that `F` is the only functor with `F(X, -) = L_X` and `F(-, Y) = M_Y` is left out. -/
@[book "thm:fnt-bifunctor"]
theorem bifunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] (L : C ⥤ D ⥤ E) {X X' : C} {Y Y' : D} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (Functor.uncurry.obj L).map (Prod.mkHom f g) = (L.map f).app Y ≫ (L.obj X').map g ∧
      ∀ F : C × D ⥤ E, F.map (Prod.mkHom f g) =
        F.map (Prod.mkHom f (𝟙 Y)) ≫ F.map (Prod.mkHom (𝟙 X') g) := by
  refine ⟨rfl, fun F => ?_⟩
  rw [← F.map_comp]
  congr 1
  ext <;> simp

/-! ### Algorithms -/

/-- **Algorithm (is a map of finite categories a functor?).** For each object `x` test
`F(1_x) = 1_{F(x)}`, and for each composable pair test `F(g ∘ f) = F(g) ∘ F(f)`.

In Lean: the Bool test of the two laws for a prefunctor `F : C ⥤q D` out of a finite category,
Mathlib's `FinCategory`. The test that `F(f)` goes from `F(x)` to `F(y)` is done by the type of
`F.map`. -/
@[book "alg:fnt-check"]
def functorCheckBook {C : Type v} [SmallCategory C] [FinCategory C] {D : Type u}
    [Category.{v'} D] [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤q D) : Bool :=
  decide ((∀ X : C, F.map (𝟙 X) = 𝟙 (F.obj X)) ∧
    ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) = F.map f ≫ F.map g)

/-- The test is `true` exactly when the prefunctor is the map of a functor `C ⥤ D`. -/
@[book "alg:fnt-check"]
theorem functorCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C] {D : Type u}
    [Category.{v'} D] [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤q D) :
    functorCheckBook F = true ↔ ∃ G : C ⥤ D, G.toPrefunctor = F := by
  rw [functorCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨{ obj := F.obj, map := F.map, map_id := h1,
             map_comp := fun f g => h2 _ _ _ f g }, rfl⟩
  · rintro ⟨G, rfl⟩
    exact ⟨G.map_id, fun _ _ _ f g => G.map_comp f g⟩

/-- **Algorithm (is a functor faithful? is it full?).** For each pair of objects `x, y`, test
whether two morphisms `x → y` have the same image, and whether the images fill
`D(F(x), F(y))`.

In Lean: the pair of Bool tests that each map `F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)` is
injective and that it is surjective, for finite categories with decidable equality of
morphisms. -/
@[book "alg:fnt-full-faithful"]
def fullFaithfulCheckBook {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v'} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) : Bool × Bool :=
  (decide (∀ X Y : C, Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))),
    decide (∀ X Y : C, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))))

/-- The first test is `true` exactly when `F` is faithful, and the second exactly when `F` is
full. -/
@[book "alg:fnt-full-faithful"]
theorem fullFaithfulCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v'} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) :
    ((fullFaithfulCheckBook F).1 = true ↔ F.Faithful) ∧
      ((fullFaithfulCheckBook F).2 = true ↔ F.Full) := by
  simp only [fullFaithfulCheckBook, decide_eq_true_iff]
  exact ⟨⟨fun h => ⟨fun {X Y} => h X Y⟩, fun h _ _ => h.map_injective⟩,
    ⟨fun h => ⟨fun {X Y} => h X Y⟩, fun h _ _ => h.map_surjective⟩⟩

/-- **Algorithm (list the natural transformations from `F` to `G`).** For each choice of a
component `a_x : F(x) → G(x)` for each object `x`, output `(a_x)` when
`G(f) ∘ a_x = a_y ∘ F(f)` for each `f : x → y`.

In Lean: the `Finset` of the families of components that pass the test, for a finite category
`C` and finite hom-sets of `D` with decidable equality. -/
@[book "alg:fnt-natural"]
def natTransListBook {C : Type v} [SmallCategory C] [FinCategory C] [DecidableEq C] {D : Type u}
    [Category.{v'} D] [∀ X Y : D, Fintype (X ⟶ Y)] [∀ X Y : D, DecidableEq (X ⟶ Y)]
    (F G : C ⥤ D) : Finset (∀ X : C, F.obj X ⟶ G.obj X) :=
  Finset.univ.filter fun a => ∀ (X Y : C) (f : X ⟶ Y), F.map f ≫ a Y = a X ≫ G.map f

/-- The listed families are exactly the families of components of the natural transformations
`F ⟶ G`, and a natural transformation is fixed by its components. -/
@[book "alg:fnt-natural"]
theorem natTransListBook_spec {C : Type v} [SmallCategory C] [FinCategory C] [DecidableEq C]
    {D : Type u} [Category.{v'} D] [∀ X Y : D, Fintype (X ⟶ Y)] [∀ X Y : D, DecidableEq (X ⟶ Y)]
    (F G : C ⥤ D) :
    (∀ a, a ∈ natTransListBook F G ↔ ∃ τ : NatTrans F G, τ.app = a) ∧
      Function.Injective (NatTrans.app : NatTrans F G → ∀ X, F.obj X ⟶ G.obj X) := by
  refine ⟨fun a => ?_, fun _ _ h => NatTrans.ext h⟩
  simp only [natTransListBook, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨⟨a, fun X Y f => h X Y f⟩, rfl⟩
  · rintro ⟨τ, rfl⟩ X Y f
    exact τ.naturality f

end Math3.F6
