/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Separation.Hausdorff
import Math3.F6.Ch05Limits

/-!
# F6 Chapter 6: Adjunctions

The statements of Chapter 6 of F6 Category Theory. An adjunction `F ⊣ G` is Mathlib's structure
`Adjunction F G`, given by its unit and its counit with the triangle identities, and its
bijection of hom-sets is `adj.homEquiv X Y`. A Galois connection between posets is Mathlib's
`GaloisConnection f g`.

The parts of the statements that are not stated are named in the docstring of each declaration.
-/

universe w w' v₁ v₂ v₃ u₁ u₂ u₃ u v

namespace Math3.F6

open CategoryTheory Limits

/-! ### The free group -/

/-- The bijection `h ↦ h ∘ η` from the homomorphisms `F(S) → G` to the maps `S → G`, where
`η = FreeGroup.of` sends a letter to its word. -/
@[book "prop:adj-free-group"]
theorem freeGroup_restrict_bijective (S : Type u) (H : Type v) [Group H] :
    Function.Bijective (fun h : FreeGroup S →* H => (h : FreeGroup S → H) ∘ FreeGroup.of) :=
  FreeGroup.lift.symm.bijective

/-- The bijection of the free group is natural in the set and in the group. -/
@[book "prop:adj-free-group"]
theorem freeGroup_restrict_natural {S S' : Type u} {H H' : Type v} [Group H] [Group H']
    (u : S' → S) (h : FreeGroup S →* H) (k : H →* H') :
    ((k.comp (h.comp (FreeGroup.map u)) : FreeGroup S' →* H') : FreeGroup S' → H') ∘
        FreeGroup.of =
      k ∘ ((h : FreeGroup S → H) ∘ FreeGroup.of) ∘ u := by
  funext x
  simp

/-- The free group functor is left adjoint to the forgetful functor `Grp → Set`.

In Lean: Mathlib's `GrpCat.adj`. -/
def freeGroupAdj : GrpCat.free ⊣ forget GrpCat.{u} :=
  GrpCat.adj

/-- The free group functor is left adjoint to the forgetful functor `Grp → Set`. -/
@[book "prop:adj-free-group"]
theorem freeGroup_leftAdjoint : Nonempty (GrpCat.free ⊣ forget GrpCat.{u}) :=
  ⟨freeGroupAdj⟩

/-! ### Adjunctions -/

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- An adjunction `F ⊣ G`.

In Lean: Mathlib's `F ⊣ G`, a structure with the unit and the counit; its bijection of hom-sets
is `adj.homEquiv X Y : (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)`. -/
@[book "def:adj-adjunction"]
abbrev AdjunctionBook (F : C ⥤ D) (G : D ⥤ C) :=
  F ⊣ G

/-- The bijection of an adjunction is natural in both variables. -/
theorem homEquiv_natural {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X X' : C} {Y Y' : D}
    (u : X' ⟶ X) (h : F.obj X ⟶ Y) (k : Y ⟶ Y') :
    adj.homEquiv X' Y' (F.map u ≫ h ≫ k) = u ≫ adj.homEquiv X Y h ≫ G.map k := by
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]

/-- The unit `η : 1_C ⇒ G F` of an adjunction.

In Lean: Mathlib's `adj.unit`. Its component `η_X` is the transpose of the identity of `F(X)`,
by `unit_app_eq`. -/
@[book "def:adj-unit-counit"]
abbrev unitBook {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : 𝟭 C ⟶ F ⋙ G :=
  adj.unit

/-- The counit `ε : F G ⇒ 1_D` of an adjunction.

In Lean: Mathlib's `adj.counit`. Its component `ε_Y` is the inverse transpose of the identity
of `G(Y)`, by `counit_app_eq`. -/
@[book "def:adj-unit-counit"]
abbrev counitBook {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : G ⋙ F ⟶ 𝟭 D :=
  adj.counit

/-- The unit `η_X` is the transpose of the identity of `F(X)`. -/
theorem unit_app_eq {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) :
    adj.homEquiv X (F.obj X) (𝟙 _) = adj.unit.app X :=
  adj.homEquiv_id X

/-- The counit `ε_Y` is the inverse transpose of the identity of `G(Y)`. -/
theorem counit_app_eq {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (Y : D) :
    (adj.homEquiv (G.obj Y) Y).symm (𝟙 _) = adj.counit.app Y :=
  adj.homEquiv_symm_id Y

/-- The unit and the counit of an adjunction satisfy the triangle identities. -/
@[book "thm:adj-unit-counit"]
theorem triangle_identities {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    (∀ X : C, F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = 𝟙 (F.obj X)) ∧
      ∀ Y : D, adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 (G.obj Y) :=
  ⟨adj.left_triangle_components, adj.right_triangle_components⟩

/-- The bijection of an adjunction and its inverse, written with the unit and the counit. -/
@[book "thm:adj-unit-counit"]
theorem homEquiv_eq_unit_counit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D}
    (h : F.obj X ⟶ Y) (f : X ⟶ G.obj Y) :
    adj.homEquiv X Y h = adj.unit.app X ≫ G.map h ∧
      (adj.homEquiv X Y).symm f = F.map f ≫ adj.counit.app Y :=
  ⟨adj.homEquiv_unit X Y h, adj.homEquiv_counit X Y f⟩

/-- Two natural transformations `η` and `ε` with the triangle identities form an adjunction
with the unit `η` and the counit `ε`. -/
def adjunctionOfUnitCounit {F : C ⥤ D} {G : D ⥤ C} (η : 𝟭 C ⟶ F ⋙ G) (ε : G ⋙ F ⟶ 𝟭 D)
    (left : ∀ X : C, F.map (η.app X) ≫ ε.app (F.obj X) = 𝟙 (F.obj X))
    (right : ∀ Y : D, η.app (G.obj Y) ≫ G.map (ε.app Y) = 𝟙 (G.obj Y)) : F ⊣ G where
  unit := η
  counit := ε
  left_triangle_components := left
  right_triangle_components := right

/-- Two natural transformations `η` and `ε` with the triangle identities are the unit and the
counit of an adjunction `F ⊣ G`. -/
@[book "thm:adj-unit-counit"]
theorem exists_adjunction_of_unit_counit {F : C ⥤ D} {G : D ⥤ C} (η : 𝟭 C ⟶ F ⋙ G)
    (ε : G ⋙ F ⟶ 𝟭 D) (left : ∀ X : C, F.map (η.app X) ≫ ε.app (F.obj X) = 𝟙 (F.obj X))
    (right : ∀ Y : D, η.app (G.obj Y) ≫ G.map (ε.app Y) = 𝟙 (G.obj Y)) :
    ∃ adj : F ⊣ G, adj.unit = η ∧ adj.counit = ε :=
  ⟨adjunctionOfUnitCounit η ε left right, rfl, rfl⟩

/-! ### Universal arrows -/

/-- A universal arrow `η : X ⟶ G(A)` from `X` to `G`: each `f : X ⟶ G(Y)` is `η ≫ G(h)` for
exactly one `h : A ⟶ Y`. -/
@[book "def:adj-universal-arrow"]
def IsUniversalArrowBook (G : D ⥤ C) {X : C} {A : D} (η : X ⟶ G.obj A) : Prop :=
  ∀ (Y : D) (f : X ⟶ G.obj Y), ∃! h : A ⟶ Y, η ≫ G.map h = f

/-- A universal arrow `ε : F(B) ⟶ Y` from `F` to `Y`: each `f : F(X) ⟶ Y` is `F(h) ≫ ε` for
exactly one `h : X ⟶ B`. -/
@[book "def:adj-universal-arrow"]
def IsCouniversalArrowBook (F : C ⥤ D) {Y : D} {B : C} (ε : F.obj B ⟶ Y) : Prop :=
  ∀ (X : C) (f : F.obj X ⟶ Y), ∃! h : X ⟶ B, F.map h ≫ ε = f

/-- Each component of the unit of an adjunction is a universal arrow. -/
@[book "thm:adj-universal-arrows"]
theorem isUniversalArrow_unit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) :
    IsUniversalArrowBook G (A := F.obj X) (adj.unit.app X) := by
  intro Y f
  refine ⟨(adj.homEquiv X Y).symm f, ?_, fun h hh => ?_⟩
  · exact (adj.homEquiv X Y).apply_symm_apply f
  · rw [← hh]
    exact ((adj.homEquiv X Y).symm_apply_apply h).symm

/-- A functor `G` with a universal arrow from each object has a left adjoint.

Partial: The construction of the left adjoint with the unit `η` is left out. -/
@[book "thm:adj-universal-arrows"]
theorem isRightAdjoint_of_universalArrows (G : D ⥤ C)
    (hG : ∀ X : C, ∃ (A : D) (η : X ⟶ G.obj A), IsUniversalArrowBook G η) :
    G.IsRightAdjoint := by
  choose A η hη using hG
  let e : ∀ X Y, (A X ⟶ Y) ≃ (X ⟶ G.obj Y) := fun X Y =>
    Equiv.ofBijective (fun k => η X ≫ G.map k)
      ⟨fun k k' hk => (hη X Y _).unique hk rfl, fun f => (hη X Y f).exists⟩
  have he : ∀ X Y Y' (g : Y ⟶ Y') (k : A X ⟶ Y), e X Y' (k ≫ g) = e X Y k ≫ G.map g := by
    intro X Y Y' g k
    change η X ≫ G.map (k ≫ g) = (η X ≫ G.map k) ≫ G.map g
    simp
  exact ⟨⟨_, ⟨Adjunction.adjunctionOfEquivLeft e he⟩⟩⟩

/-! ### A gallery of adjunctions -/

/-- The abelianization is left adjoint to the inclusion `Ab → Grp`.

In Lean: Mathlib's `GrpCat.abelianizeAdj`. -/
def abelianizationAdj : GrpCat.abelianize ⊣ forget₂ CommGrpCat.{u} GrpCat.{u} :=
  GrpCat.abelianizeAdj

/-- The abelianization is left adjoint to the inclusion `Ab → Grp`. -/
@[book "prop:adj-abelianization"]
theorem abelianization_leftAdjoint :
    Nonempty (GrpCat.abelianize ⊣ forget₂ CommGrpCat.{u} GrpCat.{u}) :=
  ⟨abelianizationAdj⟩

/-- The bijection `h ↦ h ∘ π_G` from the homomorphisms `G^ab → A` to the homomorphisms
`G → A`. -/
@[book "prop:adj-abelianization"]
theorem abelianization_restrict_bijective (G : Type u) (A : Type v) [Group G] [CommGroup A] :
    Function.Bijective (fun h : Group.Abelianization G →* A => h.comp Group.Abelianization.of) :=
  Group.Abelianization.lift.symm.bijective

/-- The discrete space functor is left adjoint to the forgetful functor `Top → Set`.

In Lean: Mathlib's `TopCat.adj₁`. -/
def discreteAdj : TopCat.discrete ⊣ forget TopCat.{u} :=
  TopCat.adj₁

/-- The forgetful functor `Top → Set` is left adjoint to the indiscrete space functor.

In Lean: Mathlib's `TopCat.adj₂`. -/
def indiscreteAdj : forget TopCat.{u} ⊣ TopCat.trivial :=
  TopCat.adj₂

/-- The discrete space functor is left adjoint to the forgetful functor `Top → Set`, and the
forgetful functor is left adjoint to the indiscrete space functor. -/
@[book "prop:adj-discrete-indiscrete"]
theorem discrete_indiscrete_adjunctions :
    Nonempty (TopCat.discrete ⊣ forget TopCat.{u}) ∧
      Nonempty (forget TopCat.{u} ⊣ TopCat.trivial) :=
  ⟨⟨discreteAdj⟩, ⟨indiscreteAdj⟩⟩

/-- The exponential law for sets: the maps `X × Y → Z` are the maps `X → Z^Y`. -/
def curryEquivBook (X Y Z : Type u) : (X × Y → Z) ≃ (X → Y → Z) :=
  Equiv.curry X Y Z

/-- The currying `f ↦ (x ↦ (y ↦ f(x, y)))` is a bijection from the maps `X × Y → Z` to the
maps `X → Z^Y`. -/
@[book "prop:adj-exponential"]
theorem curry_bijective (X Y Z : Type u) :
    Function.Bijective (Function.curry : (X × Y → Z) → X → Y → Z) :=
  (curryEquivBook X Y Z).bijective

/-- The currying of sets is natural in `X` and in `Z`. -/
@[book "prop:adj-exponential"]
theorem curry_natural {X X' Y Z Z' : Type u} (u : X' → X) (f : X × Y → Z) (k : Z → Z') :
    Function.curry (k ∘ f ∘ Prod.map u id) = fun x y => k (Function.curry f (u x) y) :=
  rfl

/-- The exponential law for spaces: for a locally compact space `Y`, the continuous maps
`X × Y → Z` are the continuous maps `X → C(Y, Z)`.

The book asks `Y` to be a locally compact Hausdorff space; here `Y` is locally compact. -/
def continuousCurryEquiv (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Y] : C(X × Y, Z) ≃ C(X, C(Y, Z)) where
  toFun f := f.curry
  invFun g := g.uncurry
  left_inv f := by
    ext ⟨x, y⟩
    rfl
  right_inv g := by
    ext x y
    rfl

/-- The currying `f ↦ f.curry` is a bijection from the continuous maps `X × Y → Z` to the
continuous maps `X → C(Y, Z)`, for a locally compact space `Y`. -/
@[book "prop:adj-exponential"]
theorem continuousCurry_bijective (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Y] :
    Function.Bijective (fun f : C(X × Y, Z) => f.curry) :=
  (continuousCurryEquiv X Y Z).bijective

/-! ### Reflective subcategories -/

/-- A reflective subcategory: the inclusion `i` is fully faithful and has a left adjoint.

In Lean: Mathlib's class `Reflective i`. -/
@[book "def:adj-reflective"]
abbrev ReflectiveBook (i : D ⥤ C) :=
  Reflective i

/-- The right adjoint `G` is fully faithful exactly when the counit is an isomorphism. -/
@[book "thm:adj-reflective"]
theorem fullyFaithful_right_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    Nonempty G.FullyFaithful ↔ IsIso adj.counit := by
  constructor
  · rintro ⟨hG⟩
    have := hG.full
    have := hG.faithful
    exact Adjunction.counit_isIso_of_R_fully_faithful adj
  · intro _
    exact ⟨adj.fullyFaithfulROfIsIsoCounit⟩

/-- The left adjoint `F` is fully faithful exactly when the unit is an isomorphism. -/
@[book "thm:adj-reflective"]
theorem fullyFaithful_left_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    Nonempty F.FullyFaithful ↔ IsIso adj.unit := by
  constructor
  · rintro ⟨hF⟩
    have := hF.full
    have := hF.faithful
    exact Adjunction.unit_isIso_of_L_fully_faithful adj
  · intro _
    exact ⟨adj.fullyFaithfulLOfIsIsoUnit⟩

/-- The largest Hausdorff quotient `T2Quotient X` of a space `X` is a Hausdorff space. -/
@[book "prop:adj-hausdorff"]
theorem t2Quotient_t2Space (X : Type u) [TopologicalSpace X] : T2Space (T2Quotient X) :=
  inferInstance

/-- Each continuous map from `X` to a Hausdorff space factors through `T2Quotient X` by
exactly one continuous map.

The construction of the quotient as the intersection of the relations with a Hausdorff
quotient is Mathlib's own, `T2Quotient X`. -/
@[book "prop:adj-hausdorff"]
theorem t2Quotient_existsUnique {X : Type u} {H : Type v} [TopologicalSpace X]
    [TopologicalSpace H] [T2Space H] {f : X → H} (hf : Continuous f) :
    ∃! g : T2Quotient X → H, Continuous g ∧ g ∘ T2Quotient.mk = f :=
  ⟨T2Quotient.lift hf, ⟨T2Quotient.continuous_lift hf, funext (T2Quotient.lift_mk hf)⟩,
    fun _ hg => T2Quotient.unique_lift hf hg.2⟩

/-- Each continuous map from `X` to a compact Hausdorff space factors through the Stone-Čech
compactification `βX` by exactly one continuous map.

Partial: The construction of `βX` as a closure in a cube `[0, 1]^J` is left out. -/
@[book "prop:adj-stone-cech"]
theorem stoneCech_existsUnique {X : Type u} {K : Type v} [TopologicalSpace X]
    [TopologicalSpace K] [T2Space K] [CompactSpace K] {f : X → K} (hf : Continuous f) :
    ∃! g : StoneCech X → K, Continuous g ∧ g ∘ stoneCechUnit = f :=
  ⟨stoneCechExtend hf, ⟨continuous_stoneCechExtend hf, stoneCechExtend_extends hf⟩,
    fun _ hg => stoneCech_hom_ext hg.1 (continuous_stoneCechExtend hf)
      (hg.2.trans (stoneCechExtend_extends hf).symm)⟩

/-- The compact Hausdorff spaces form a reflective subcategory of `Top`. -/
@[book "prop:adj-stone-cech"]
theorem compHaus_reflective : Nonempty (Reflective compHausToTop.{u}) :=
  ⟨inferInstance⟩

/-! ### Uniqueness and composition -/

/-- Two left adjoints `F` and `F'` of `G` are related by exactly one natural isomorphism `θ` with
`η ≫ G(θ) = η'`. -/
@[book "thm:adj-unique"]
theorem leftAdjoint_existsUnique {F F' : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G) :
    ∃! θ : F ⟶ F', IsIso θ ∧ ∀ X : C, adj.unit.app X ≫ G.map (θ.app X) = adj'.unit.app X := by
  refine ⟨(Adjunction.leftAdjointUniq adj adj').hom,
    ⟨inferInstance, Adjunction.unit_leftAdjointUniq_hom_app adj adj'⟩, fun θ hθ => ?_⟩
  ext X
  apply (adj.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, hθ.2 X, Adjunction.unit_leftAdjointUniq_hom_app]

/-- Two right adjoints of a functor are naturally isomorphic.

In Lean: Mathlib's `Adjunction.rightAdjointUniq`. -/
def rightAdjointUniqBook {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F ⊣ G') :
    G ≅ G' :=
  Adjunction.rightAdjointUniq adj adj'

/-- Two right adjoints of a functor are naturally isomorphic. -/
@[book "thm:adj-unique"]
theorem rightAdjoint_unique {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F ⊣ G') :
    Nonempty (G ≅ G') :=
  ⟨rightAdjointUniqBook adj adj'⟩

/-- The composite of two adjunctions `F ⊣ G` and `F' ⊣ G'` is an adjunction `F ⋙ F' ⊣ G' ⋙ G`.

In Lean: Mathlib's `Adjunction.comp`. -/
def adjunctionComp {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E}
    {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G') : F ⋙ F' ⊣ G' ⋙ G :=
  adj.comp adj'

/-- The composite of two adjunctions `F ⊣ G` and `F' ⊣ G'` is an adjunction `F ⋙ F' ⊣ G' ⋙ G`. -/
@[book "prop:adj-compose"]
theorem adjunction_comp {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E}
    {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G') : Nonempty (F ⋙ F' ⊣ G' ⋙ G) :=
  ⟨adjunctionComp adj adj'⟩

/-- The bijection of the composite adjunction is the composite of the two bijections. -/
@[book "prop:adj-compose"]
theorem adjunctionComp_homEquiv {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C}
    {F' : D ⥤ E} {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G') (X : C) (Z : E)
    (h : F'.obj (F.obj X) ⟶ Z) :
    (adj.comp adj').homEquiv X Z h = adj.homEquiv X (G'.obj Z) (adj'.homEquiv (F.obj X) Z h) := by
  rw [Adjunction.comp_homEquiv]
  rfl

/-! ### Adjoints and limits -/

/-- A right adjoint preserves all limits. -/
@[book "thm:adj-preserves-limits"]
theorem rightAdjoint_preservesLimits {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    PreservesLimitsOfSize.{w, w'} G :=
  adj.rightAdjoint_preservesLimits

/-- A left adjoint preserves all colimits. -/
@[book "thm:adj-preserves-limits"]
theorem leftAdjoint_preservesColimits {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    PreservesColimitsOfSize.{w, w'} F :=
  adj.leftAdjoint_preservesColimits

/-! ### Galois connections -/

/-- A Galois connection: `f x ≤ y ↔ x ≤ g y` for all `x` and `y`.

In Lean: Mathlib's `GaloisConnection f g`. -/
@[book "def:adj-galois"]
abbrev GaloisConnectionBook {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (f : P → Q)
    (g : Q → P) : Prop :=
  GaloisConnection f g

/-- The two maps of a Galois connection are monotone. -/
theorem galoisConnection_monotone {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) : Monotone f ∧ Monotone g :=
  ⟨gc.monotone_l, gc.monotone_u⟩

/-- For a Galois connection, `f ∘ g ∘ f = f` and `g ∘ f ∘ g = g`. -/
@[book "prop:adj-galois-closure"]
theorem galois_comp_eq {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) : f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g :=
  ⟨funext fun x => le_antisymm (gc.l_u_le (f x)) (gc.monotone_l (gc.le_u_l x)),
    gc.u_l_u_eq_u'⟩

/-- For a Galois connection, `c = g ∘ f` is a closure operator: it is monotone, `x ≤ c(x)` and
`c(c(x)) = c(x)`. -/
@[book "prop:adj-galois-closure"]
theorem galois_closure {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    Monotone (g ∘ f) ∧ (∀ x, x ≤ g (f x)) ∧ ∀ x, g (f (g (f x))) = g (f x) :=
  ⟨gc.monotone_u.comp gc.monotone_l, gc.le_u_l, fun x => gc.u_l_u_eq_u (f x)⟩

/-- For a Galois connection, the elements `x` with `g (f x) = x` are the values of `g`, the
elements `y` with `f (g y) = y` are the values of `f`, and `f` and `g` restrict to inverse order
isomorphisms between these two sets. -/
@[book "prop:adj-galois-closure"]
theorem galois_closed_iso {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    (∀ x, g (f x) = x ↔ ∃ y, x = g y) ∧ (∀ y, f (g y) = y ↔ ∃ x, y = f x) ∧
      ∃ e : {x // g (f x) = x} ≃o {y // f (g y) = y},
        (∀ x, (e x : Q) = f x) ∧ ∀ y, (e.symm y : P) = g y := by
  refine ⟨fun x => ⟨fun h => ⟨f x, h.symm⟩, ?_⟩, fun y => ⟨fun h => ⟨g y, h.symm⟩, ?_⟩, ?_⟩
  · rintro ⟨y, rfl⟩
    exact gc.u_l_u_eq_u y
  · rintro ⟨x, rfl⟩
    exact gc.l_u_l_eq_l x
  · refine ⟨{ toFun := fun x => ⟨f x, gc.l_u_l_eq_l x⟩
              invFun := fun y => ⟨g y, gc.u_l_u_eq_u y⟩
              left_inv := fun x => Subtype.ext x.2
              right_inv := fun y => Subtype.ext y.2
              map_rel_iff' := fun {x x'} => ?_ }, fun _ => rfl, fun _ => rfl⟩
    change f x ≤ f x' ↔ x ≤ x'
    refine ⟨fun h => ?_, fun h => gc.monotone_l h⟩
    exact Subtype.coe_le_coe.1 ((x.2.symm.trans_le (gc.monotone_u h)).trans_eq x'.2)

/-- For a Galois connection, `g y` is the greatest `x` with `f x ≤ y` and `f x` is the least `y`
with `x ≤ g y`. So each of `f` and `g` determines the other. -/
@[book "prop:adj-galois-closure"]
theorem galois_greatest_least {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    (∀ y, IsGreatest {x | f x ≤ y} (g y)) ∧ (∀ x, IsLeast {y | x ≤ g y} (f x)) ∧
      (∀ g' : Q → P, GaloisConnection f g' → g' = g) ∧
      ∀ f' : P → Q, GaloisConnection f' g → f' = f :=
  ⟨fun y => ⟨gc.l_u_le y, fun _ hx => gc.le_u hx⟩, fun x => ⟨gc.le_u_l x, fun _ hy => gc.l_le hy⟩,
    fun _ gc' => funext fun _ => (gc.u_unique gc' fun _ => rfl).symm,
    fun _ gc' => funext fun _ => (gc.l_unique gc' fun _ => rfl).symm⟩

/-- A monotone map between complete lattices that preserves all greatest lower bounds has the
lower adjoint `x ↦ ⨅ {y | x ≤ g y}`. -/
@[book "prop:adj-galois-meets"]
theorem galoisConnection_of_sInf {P : Type u} {Q : Type v} [CompleteLattice P]
    [CompleteLattice Q] {g : Q → P} (hmono : Monotone g)
    (hg : ∀ s : Set Q, g (sInf s) = sInf (g '' s)) :
    GaloisConnection (fun x => sInf {y | x ≤ g y}) g := by
  intro x y
  change sInf {y | x ≤ g y} ≤ y ↔ x ≤ g y
  constructor
  · intro h
    refine le_trans ?_ (hmono h)
    rw [hg]
    exact le_sInf (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  · intro h
    exact sInf_le h

/-! ### Adjoint equivalences -/

/-- An adjoint equivalence: an adjunction whose unit and counit are isomorphisms. -/
@[book "def:adj-adjoint-equivalence"]
def IsAdjointEquivalenceBook {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : Prop :=
  IsIso adj.unit ∧ IsIso adj.counit

/-- Two adjunctions `F ⊣ G` with the same unit have the same counit. -/
theorem counit_eq_of_unit_eq {F : C ⥤ D} {G : D ⥤ C} (adj adj' : F ⊣ G)
    (h : adj.unit = adj'.unit) : adj.counit = adj'.counit := by
  ext Y
  have : adj.homEquiv (G.obj Y) Y = adj'.homEquiv (G.obj Y) Y := by
    ext k
    simp [Adjunction.homEquiv_unit, h]
  rw [← counit_app_eq adj, ← counit_app_eq adj', this]

/-- For an equivalence with the natural isomorphisms `η` and `ε`, there is exactly one `ε'` such
that `η` and `ε'` are the unit and the counit of an adjunction, and this `ε'` is an
isomorphism. -/
@[book "thm:adj-adjoint-equivalence"]
theorem adjointEquivalence_existsUnique {F : C ⥤ D} {G : D ⥤ C} (η : 𝟭 C ≅ F ⋙ G)
    (ε : G ⋙ F ≅ 𝟭 D) :
    ∃! ε' : G ⋙ F ⟶ 𝟭 D, ∃ adj : F ⊣ G, adj.unit = η.hom ∧ adj.counit = ε' ∧ IsIso ε' := by
  let e : C ≌ D := (CategoryTheory.Equivalence.mk G F ε.symm η.symm).symm
  refine ⟨e.toAdjunction.counit, ⟨e.toAdjunction, rfl, rfl, ?_⟩, ?_⟩
  · exact show IsIso e.counitIso.hom from inferInstance
  · rintro ε' ⟨adj, hη, hε, -⟩
    rw [← hε]
    exact counit_eq_of_unit_eq adj e.toAdjunction hη

/-- An equivalence of categories gives an adjoint equivalence. -/
@[book "thm:adj-adjoint-equivalence"]
theorem isAdjointEquivalence_toAdjunction (e : C ≌ D) :
    IsAdjointEquivalenceBook e.toAdjunction :=
  ⟨show IsIso e.unitIso.hom from inferInstance, show IsIso e.counitIso.hom from inferInstance⟩

/-- If `η_X` is an isomorphism then `ε_{F(X)}` is an isomorphism.

Partial: The adjoint equivalence of the two full subcategories is left out. -/
theorem isIso_counit_app_of_isIso_unit_app {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C)
    [IsIso (adj.unit.app X)] : IsIso (adj.counit.app (F.obj X)) := by
  have : IsIso (F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)) := by
    rw [show F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = 𝟙 _ from
      adj.left_triangle_components X]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (adj.unit.app X)) _

/-- If `ε_Y` is an isomorphism then `η_{G(Y)}` is an isomorphism. -/
theorem isIso_unit_app_of_isIso_counit_app {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (Y : D)
    [IsIso (adj.counit.app Y)] : IsIso (adj.unit.app (G.obj Y)) := by
  have : IsIso (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) := by
    rw [show adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 _ from
      adj.right_triangle_components Y]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (G.map (adj.counit.app Y))

/-! ### Algorithms -/

/-- **Algorithm (triangle identities of an adjunction between finite categories).** Check the
naturality of `η` and of `ε` on each morphism, and the two triangle identities
`ε_{F(x)} ∘ F(η_x) = 1_{F(x)}` and `G(ε_y) ∘ η_{G(y)} = 1_{G(y)}`.

In Lean: the Bool test of the four conditions for families `η` and `ε` of morphisms. The check
that `F` and `G` are functors and that the components have the right ends is done by the types
of `F`, `G`, `η` and `ε`. -/
@[book "alg:adj-triangles"]
def adjunctionCheckBook {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) (G : D ⥤ C)
    (η : ∀ X : C, X ⟶ G.obj (F.obj X)) (ε : ∀ Y : D, F.obj (G.obj Y) ⟶ Y) : Bool :=
  decide ((∀ (X X' : C) (f : X ⟶ X'), f ≫ η X' = η X ≫ G.map (F.map f)) ∧
    (∀ (Y Y' : D) (g : Y ⟶ Y'), F.map (G.map g) ≫ ε Y' = ε Y ≫ g) ∧
    (∀ X : C, F.map (η X) ≫ ε (F.obj X) = 𝟙 (F.obj X)) ∧
    ∀ Y : D, η (G.obj Y) ≫ G.map (ε Y) = 𝟙 (G.obj Y))

/-- The test is `true` exactly when there is an adjunction `F ⊣ G` with unit `η` and counit
`ε`. -/
@[book "alg:adj-triangles"]
theorem adjunctionCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {D : Type v} [SmallCategory D] [FinCategory D]
    [∀ X Y : D, DecidableEq (X ⟶ Y)] (F : C ⥤ D) (G : D ⥤ C)
    (η : ∀ X : C, X ⟶ G.obj (F.obj X)) (ε : ∀ Y : D, F.obj (G.obj Y) ⟶ Y) :
    adjunctionCheckBook F G η ε = true ↔
      ∃ adj : F ⊣ G, (∀ X, adj.unit.app X = η X) ∧ ∀ Y, adj.counit.app Y = ε Y := by
  rw [adjunctionCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨{ unit := { app := η, naturality := h1 }
             counit := { app := ε, naturality := h2 }
             left_triangle_components := h3
             right_triangle_components := h4 }, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨adj, hu, hc⟩
    obtain rfl : η = fun X => adj.unit.app X := funext fun X => (hu X).symm
    obtain rfl : ε = fun Y => adj.counit.app Y := funext fun Y => (hc Y).symm
    exact ⟨fun _ _ f => adj.unit.naturality f, fun _ _ g => adj.counit.naturality g,
      adj.left_triangle_components, adj.right_triangle_components⟩

/-- **Algorithm (lower adjoint of a monotone map between finite posets).** For each `x ∈ P`, find
the least element of `T_x = {y ∈ Q | x ≤ G y}`; if some `T_x` has no least element, there is no
lower adjoint.

In Lean: for a list `L` of the elements of `Q`, the first `l` in `L` that is in `T_x` and is below
each element of `T_x` in `L`, or `none` if there is none. -/
@[book "alg:adj-galois"]
def lowerAdjointBook {P : Type u} {Q : Type w'} [PartialOrder P] [PartialOrder Q]
    [∀ a b : P, Decidable (a ≤ b)] [∀ a b : Q, Decidable (a ≤ b)] (L : List Q) (G : Q → P)
    (x : P) : Option Q :=
  L.find? fun l => decide (x ≤ G l ∧ ∀ y ∈ L, x ≤ G y → l ≤ y)

/-- The output at `x` is `l` exactly when `l` is the least element of `T_x`. -/
theorem lowerAdjointBook_eq_some_iff {P : Type u} {Q : Type w'} [PartialOrder P]
    [PartialOrder Q] [∀ a b : P, Decidable (a ≤ b)] [∀ a b : Q, Decidable (a ≤ b)] {L : List Q}
    (hL : ∀ y, y ∈ L) (G : Q → P) (x : P) (l : Q) :
    lowerAdjointBook L G x = some l ↔ IsLeast {y | x ≤ G y} l := by
  have key : ∀ l, (decide (x ≤ G l ∧ ∀ y ∈ L, x ≤ G y → l ≤ y) = true) ↔
      IsLeast {y | x ≤ G y} l := fun l => by
    rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨h.1, fun y hy => h.2 y (hL y) hy⟩, fun h => ⟨h.1, fun y _ hy => h.2 hy⟩⟩
  constructor
  · intro h
    rw [lowerAdjointBook] at h
    have hs := List.find?_some h
    exact (key l).1 hs
  · intro hl
    cases h : lowerAdjointBook L G x with
    | none =>
      exact absurd ((key l).2 hl) (List.find?_eq_none.1 h l (hL l))
    | some l' =>
      rw [lowerAdjointBook] at h
      have hs := List.find?_some h
      exact congrArg some (((key l').1 hs).unique hl)

/-- For monotone `G`, the output at `x` is the least element of `T_x`, `G` has a lower adjoint
exactly when there is an output at each `x`, and the outputs then form a lower adjoint.

Partial: The scan that keeps the least element seen so far is left out; the search here gives the
same output. -/
@[book "alg:adj-galois"]
theorem lowerAdjointBook_spec {P : Type u} {Q : Type w'} [PartialOrder P] [PartialOrder Q]
    [∀ a b : P, Decidable (a ≤ b)] [∀ a b : Q, Decidable (a ≤ b)] {L : List Q}
    (hL : ∀ y, y ∈ L) {G : Q → P} (hG : Monotone G) :
    (∀ x l, lowerAdjointBook L G x = some l ↔ IsLeast {y | x ≤ G y} l) ∧
      ((∃ F : P → Q, GaloisConnection F G) ↔ ∀ x, (lowerAdjointBook L G x).isSome) ∧
      ∀ F : P → Q, (∀ x, lowerAdjointBook L G x = some (F x)) → GaloisConnection F G := by
  have h1 := lowerAdjointBook_eq_some_iff hL G
  have gc : ∀ F : P → Q, (∀ x, lowerAdjointBook L G x = some (F x)) → GaloisConnection F G :=
    fun F hF x y => by
      have hx := (h1 x (F x)).1 (hF x)
      exact ⟨fun h => hx.1.trans (hG h), fun h => hx.2 h⟩
  refine ⟨h1, ⟨?_, fun h => ?_⟩, gc⟩
  · rintro ⟨F, hF⟩ x
    rw [(h1 x (F x)).2 hF.isLeast_l]
    rfl
  · exact ⟨fun x => (lowerAdjointBook L G x).get (h x),
      gc _ fun x => (Option.some_get (h x)).symm⟩

end Math3.F6
