/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.PUnit
import Math3.F6.Ch10MonoidalClosed

/-!
# F6 Chapter 11: Kan extensions

The statements of Chapter 11 of F6 Category Theory. For functors `K : C ⥤ D` and `F : C ⥤ E`, a
left Kan extension of `F` along `K` is a functor `L : D ⥤ E` with `η : F ⟶ K ⋙ L` such that
`L.IsLeftKanExtension η`, and the right Kan extensions are dual. The functors `K.lan` and `K.ran`
send `F` to a chosen left and right Kan extension.

These statements are not stated here: the induced and coinduced `G`-sets `thm:kan-induced`, since
Mathlib has induction and coinduction for linear representations but not for `G`-sets, and the
quotient `G ×_H X`, the coinduced set and the two natural bijections are long; the sizes of these
`G`-sets `prop:kan-counts` and the induced `G`-set algorithm `alg:kan-induced`, which count and
compute the constructions of `thm:kan-induced`; and the coend formula `prop:kan-coend-formula`,
since Mathlib has no link between the coend and the pointwise left Kan extension, and the comparison
of the two colimits is long. The parts of the statements that are not stated are named in the
docstring of each declaration.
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

Partial: The uniqueness of the functor structure on `F ↦ Lan_K F` is left out. -/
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
pointwise left Kan extension of `F` along `K`, and so it is a left Kan extension. The dual part is
`pointwise_formula_right`.

Partial: That `L` is the only functor with these values and with `L(g) ∘ λ^d = λ^{d'}` for each
`g : d → d'` is left out. -/
@[book "thm:kan-pointwise"]
theorem pointwise_formula (K : C ⥤ D) (F : C ⥤ E) [K.HasPointwiseLeftKanExtension F] :
    Nonempty (IsPointwiseLeftKanExtensionBook (K.pointwiseLeftKanExtension F)
      (K.pointwiseLeftKanExtensionUnit F)) ∧
      (K.pointwiseLeftKanExtension F).IsLeftKanExtension (K.pointwiseLeftKanExtensionUnit F) :=
  ⟨⟨K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F⟩,
    (K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isLeftKanExtension⟩

/-- When each `F ∘ P_d` has a limit, the limits form a functor `R`, the pair `(R, ε)` is a
pointwise right Kan extension of `F` along `K`, and so it is a right Kan extension. -/
@[book "thm:kan-pointwise"]
theorem pointwise_formula_right (K : C ⥤ D) (F : C ⥤ E) [K.HasPointwiseRightKanExtension F] :
    Nonempty (IsPointwiseRightKanExtensionBook (K.pointwiseRightKanExtension F)
      (K.pointwiseRightKanExtensionCounit F)) ∧
      (K.pointwiseRightKanExtension F).IsRightKanExtension (K.pointwiseRightKanExtensionCounit F) :=
  ⟨⟨K.pointwiseRightKanExtensionIsPointwiseRightKanExtension F⟩,
    (K.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isRightKanExtension⟩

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

universe w

section KanTies

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- The universal property of a left Kan extension, as an `∃!` statement: `(L, η)` is a left Kan
extension of `F` along `K` exactly when each `α : F ⟶ K ⋙ S` is `η ≫ K β` for exactly one
`β : L ⟶ S`. -/
theorem isLeftKanExtension_iff_book {K : C ⥤ D} {F : C ⥤ E} (L : D ⥤ E) (η : F ⟶ K ⋙ L) :
    L.IsLeftKanExtension η ↔
      ∀ (S : D ⥤ E) (α : F ⟶ K ⋙ S), ∃! β : L ⟶ S, η ≫ Functor.whiskerLeft K β = α := by
  constructor
  · intro h S α
    have := h
    refine ⟨L.descOfIsLeftKanExtension η S α, L.descOfIsLeftKanExtension_fac η S α, ?_⟩
    intro β hβ
    exact L.hom_ext_of_isLeftKanExtension η β _ (by rw [hβ, descOfIsLeftKanExtension_fac])
  · intro h
    exact ⟨⟨IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk (h Y.right Y.hom).exists.choose
        (h Y.right Y.hom).exists.choose_spec)
      (fun Y m => StructuredArrow.hom_ext _ _
        ((h Y.right Y.hom).unique (StructuredArrow.w m) (h Y.right Y.hom).exists.choose_spec))⟩⟩

/-- The cocone of `F` with the vertex `L(*)` and the legs `η_c : F(c) ⟶ L(*)`, for a functor
`L` from the one object category and `η : F ⟶ ! ⋙ L`. -/
def starCoconeBook {F : C ⥤ E} (L : Discrete PUnit.{w + 1} ⥤ E)
    (η : F ⟶ Functor.star C ⋙ L) : Cocone F where
  pt := L.obj ⟨⟨⟩⟩
  ι :=
    { app := η.app
      naturality := fun X _ f => by
        have h := η.naturality f
        rw [h]
        exact congrArg (fun g => η.app X ≫ g) (L.map_id ⟨⟨⟩⟩) }

/-- Colimits as Kan extensions: a pair `(T, η)` of an object `T = L(*)` and `η : F ⟶ Δ T` is a
left Kan extension of `F` along `! : C ⥤ 1` exactly when the morphisms `η_c : F(c) ⟶ T` form a
colimit of `F`.

Partial: The dual statement, that the right Kan extensions along `!` are the limits, is left out. -/
@[book "prop:kan-limits"]
theorem isLeftKanExtension_star_iff_book {F : C ⥤ E} (L : Discrete PUnit.{w + 1} ⥤ E)
    (η : F ⟶ Functor.star C ⋙ L) :
    L.IsLeftKanExtension η ↔ Nonempty (IsColimit (starCoconeBook L η)) := by
  rw [isLeftKanExtension_iff_book]
  constructor
  · intro h
    refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
    obtain ⟨β, hβ, hu⟩ := h ((Functor.const _).obj s.pt)
      { app := s.ι.app, naturality := fun _ _ f => s.ι.naturality f }
    refine ⟨β.app ⟨⟨⟩⟩, fun j => NatTrans.congr_app hβ j, fun d hd => ?_⟩
    have h2 := hu (Discrete.natTrans fun _ => d) (by ext j; exact hd j)
    exact NatTrans.congr_app h2 ⟨⟨⟩⟩
  · rintro ⟨hc⟩ S α
    refine ⟨Discrete.natTrans fun _ => hc.desc (starCoconeBook S α), ?_, ?_⟩
    · ext j
      exact hc.fac (starCoconeBook S α) j
    · intro β hβ
      ext j
      rcases j with ⟨⟨⟩⟩
      exact hc.uniq (starCoconeBook S α) (β.app ⟨⟨⟩⟩) fun c => NatTrans.congr_app hβ c

/-- The whiskered unit `A η : A ⟶ F ⋙ G ⋙ A` of an adjunction `F ⊣ G` with unit `η`. -/
def adjUnitWhiskerBook {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (A : C ⥤ E) :
    A ⟶ F ⋙ G ⋙ A :=
  (Functor.leftUnitor A).inv ≫ Functor.whiskerRight adj.unit A ≫ (Functor.associator F G A).hom

/-- Adjoints are Kan extensions: for `F ⊣ G` with unit `η` and each `A : C ⥤ E`, the pair
`(A G, A η)` is a left Kan extension of `A` along `F`. The maps `A G ⟶ S` match the maps
`A ⟶ S F` by the adjunction of whiskering with `G` and with `F`.

Partial: The isomorphisms `G ≅ Lan_F 1` and `F ≅ Ran_G 1` are left out. -/
@[book "thm:kan-adjoints"]
theorem adjoint_isLeftKanExtension_book {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (A : C ⥤ E) :
    (G ⋙ A).IsLeftKanExtension (adjUnitWhiskerBook adj A) := by
  rw [isLeftKanExtension_iff_book]
  intro S α
  have he : ∀ β : G ⋙ A ⟶ S, (adj.whiskerLeft E).homEquiv A S β =
      adjUnitWhiskerBook adj A ≫ Functor.whiskerLeft F β := fun β => by
    rw [Adjunction.homEquiv_unit]
    rfl
  refine ⟨((adj.whiskerLeft E).homEquiv A S).symm α, ?_, fun β hβ => ?_⟩
  · exact (he _).symm.trans (Equiv.apply_symm_apply _ α)
  · apply ((adj.whiskerLeft E).homEquiv A S).injective
    rw [he, Equiv.apply_symm_apply]
    exact hβ

/-- **Algorithm (Comma category of a finite functor).** Add an object `(c, a)` for each `c` and
each `a : K c ⟶ d`, add a morphism `h` from `(c_i, a_i)` to `(c_j, a_j)` for each
`h : c_i ⟶ c_j` with `a_j ∘ K h = a_i`, and compose as in `C`.

In Lean: the objects are the pairs `(c, a)`. -/
@[book "alg:kan-comma"]
abbrev commaObjBook (K : C ⥤ D) (d : D) : Type _ :=
  Σ c : C, K.obj c ⟶ d

/-- The morphisms of `alg:kan-comma`: the `h : c_i ⟶ c_j` with `a_j ∘ K h = a_i`. -/
@[book "alg:kan-comma"]
abbrev commaHomBook {K : C ⥤ D} {d : D} (x y : commaObjBook K d) : Type _ :=
  { h : x.1 ⟶ y.1 // K.map h ≫ y.2 = x.2 }

/-- The composite of `alg:kan-comma`, the composite in `C`. -/
@[book "alg:kan-comma"]
def commaCompBook {K : C ⥤ D} {d : D} {x y z : commaObjBook K d} (f : commaHomBook x y)
    (g : commaHomBook y z) : commaHomBook x z :=
  ⟨f.1 ≫ g.1, by rw [K.map_comp, Category.assoc, g.2, f.2]⟩

/-- The objects and morphisms of `alg:kan-comma` match those of the comma category `(K ↓ d)`,
Mathlib's `CostructuredArrow K d`, and the composites match. -/
@[book "alg:kan-comma"]
theorem commaBook_spec (K : C ⥤ D) (d : D) :
    ∃ (e : commaObjBook K d ≃ CostructuredArrow K d)
      (h : ∀ x y : commaObjBook K d, commaHomBook x y ≃ (e x ⟶ e y)),
      ∀ (x y z : commaObjBook K d) (f : commaHomBook x y) (g : commaHomBook y z),
        h x z (commaCompBook f g) = h x y f ≫ h y z g := by
  refine ⟨⟨fun x => CostructuredArrow.mk x.2, fun X => ⟨X.left, X.hom⟩, fun _ => rfl,
    fun _ => rfl⟩, fun x y => ⟨fun f => CostructuredArrow.homMk f.1 f.2,
      fun m => ⟨m.left, CostructuredArrow.w m⟩, fun _ => rfl,
      fun _ => CostructuredArrow.hom_ext _ _ rfl⟩, ?_⟩
  exact fun _ _ _ _ _ => CostructuredArrow.hom_ext _ _ rfl

/-- **Algorithm (Left Kan extension by the pointwise formula).** For each `d`, build `(K ↓ d)`
by `alg:kan-comma`, let `L(d)` be the colimit of `F ∘ P_d`, the classes `[(c, a), x]` with
`x ∈ F(c)`, set `L(g)[(c, a), x] = [(c, g ∘ a), x]` and `η_c(x) = [(c, 1), x]`.

In Lean: the value `L(d)`, the quotient `ColimitType` of `F ∘ P_d`. -/
@[book "alg:kan-lan"]
abbrev lanValueBook (K : C ⥤ D) (F : C ⥤ Type w) (d : D) : Type _ :=
  (CostructuredArrow.proj K d ⋙ F).ColimitType

/-- The value `L(d)` of `alg:kan-lan` is the value at `d` of the pointwise left Kan extension.

Partial: The action of `L` on morphisms and the unit `η` are left out. -/
@[book "alg:kan-lan"]
theorem lanValueBook_spec (K : C ⥤ D) (F : C ⥤ Type w) [K.HasPointwiseLeftKanExtension F]
    (d : D) : Nonempty ((K.pointwiseLeftKanExtension F).obj d ≃ lanValueBook K F d) :=
  ⟨Types.colimitEquivColimitType (CostructuredArrow.proj K d ⋙ F)⟩

/-- **Algorithm (Right Kan extension by the pointwise formula).** For each `d`, build
`(d ↓ K)`, let `R(d)` be the set of the families `(x_(c, a))` in the limit of `F ∘ P_d`, let
`R(g)(t)` have the entry `t_(c, a ∘ g)` at `(c, a)`, and let `ε_c(t) = t_(c, 1)`.

In Lean: the value `R(d)`, the set of the sections of `F ∘ P_d`. -/
@[book "alg:kan-ran"]
abbrev ranValueBook (K : C ⥤ D) (F : C ⥤ Type w) (d : D) : Type _ :=
  (StructuredArrow.proj d K ⋙ F).sections

/-- The value `R(d)` of `alg:kan-ran` is the value at `d` of the pointwise right Kan extension.

Partial: The action of `R` on morphisms and the counit `ε` are left out. -/
@[book "alg:kan-ran"]
theorem ranValueBook_spec (K : C ⥤ D) (F : C ⥤ Type w) [K.HasPointwiseRightKanExtension F]
    (d : D) : Nonempty ((K.pointwiseRightKanExtension F).obj d ≃ ranValueBook K F d) :=
  ⟨Types.limitEquivSections (StructuredArrow.proj d K ⋙ F)⟩

end KanTies

section EndNat

variable {C : Type v} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The functor `(c', c) ↦ D(F(c'), G(c))` on `Cᵒᵖ × C`. -/
abbrev homBifunctorBook (F G : C ⥤ D) : Cᵒᵖ ⥤ C ⥤ Type v :=
  F.op ⋙ coyoneda ⋙ (whiskeringLeft C D (Type v)).obj G

/-- Natural transformations as an end: for a small `C` and a locally small `D`, the end of
`(c', c) ↦ D(F(c'), G(c))` is the set of the families `x_c : F(c) ⟶ G(c)` with the wedge
condition, and these are the natural transformations from `F` to `G`. -/
@[book "prop:kan-end-nat"]
theorem natTrans_end_book (F G : C ⥤ D) :
    Nonempty (IsLimit (Types.wedge.{v, v, v} (homBifunctorBook F G))) ∧
      Nonempty (Types.end_.{v, v, v} (homBifunctorBook F G) ≃ (F ⟶ G)) :=
  ⟨⟨Types.wedgeIsLimit _⟩,
    ⟨{ toFun := fun x => { app := x.1, naturality := fun _ _ f => (x.2 f).symm }
       invFun := fun α => ⟨α.app, fun _ _ f => (α.naturality f).symm⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩⟩

end EndNat

end Math3.F6
