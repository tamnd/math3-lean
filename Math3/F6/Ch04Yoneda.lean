/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Sets.Opens
import Math3.F6.Ch03Equivalences

/-!
# F6 Chapter 4: The Yoneda Lemma

The statements of Chapter 4 of F6 Category Theory. A presheaf on `C` is a functor
`Cᵒᵖ ⥤ Type v`, and the Yoneda embedding is Mathlib's `yoneda : C ⥤ Cᵒᵖ ⥤ Type v`. The bijection
of the Yoneda lemma is `yonedaEquiv`, and a representation of a presheaf `F` by an object `X` is
the structure `F.RepresentableBy X`. The category of elements of a functor `G : C ⥤ Type w` is
`G.Elements`.

Each statement of the chapter has a declaration here. The parts of the statements that are not
stated are named in the docstring of each declaration.
-/

universe w v u

namespace Math3.F6

open CategoryTheory Limits Opposite

/-! ### Cayley's theorem and down-sets -/

/-- **Theorem (Cayley's theorem, exact form).** A bijection `σ` of a group `G` commutes with
every right multiplication exactly when `σ` is the left multiplication by `σ 1`.

In Lean: the bijection is an `Equiv.Perm G`.

Partial: The group isomorphism from `G` onto the group of these bijections is left out. -/
@[book "thm:yon-cayley"]
theorem perm_commute_mul_right_iff {G : Type u} [Group G] (σ : Equiv.Perm G) :
    (∀ k x : G, σ (x * k) = σ x * k) ↔ ∀ x, σ x = σ 1 * x := by
  constructor
  · intro h x
    simpa using h x 1
  · intro h k x
    rw [h (x * k), h x, mul_assoc]

/-- **Proposition (the down-set embedding).** In a poset, `x ≤ x'` exactly when the down-set of
`x` is contained in the down-set of `x'`.

In Lean: the down-set of `x` is `Set.Iic x`, and this is Mathlib's `Set.Iic_subset_Iic`. -/
@[book "prop:yon-down-sets"]
theorem le_iff_Iic_subset {P : Type u} [PartialOrder P] (x x' : P) :
    x ≤ x' ↔ Set.Iic x ⊆ Set.Iic x' :=
  Set.Iic_subset_Iic.symm

/-! ### Representable functors -/

/-- A presheaf on `C` is a functor `Cᵒᵖ → Set`, and a morphism of presheaves is a natural
transformation.

In Lean: the functor category `Cᵒᵖ ⥤ Type v`, for a category `C` with morphisms in `Type v`. -/
@[book "def:yon-presheaf"]
abbrev PresheafBook (C : Type u) [Category.{v} C] :=
  Cᵒᵖ ⥤ Type v

/-- A presheaf `F` is representable by `A` when there is a natural isomorphism
`Hom(-, A) ⇒ F`.

In Lean: Mathlib's structure `F.RepresentableBy A`, which holds bijections
`(X ⟶ A) ≃ F.obj (op X)` natural in `X`. -/
@[book "def:yon-representable"]
abbrev RepresentableByBook {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) (A : C) :=
  F.RepresentableBy A

/-- A presheaf is representable when it has a representation.

In Lean: Mathlib's class `F.IsRepresentable`. The covariant form is `G.IsCorepresentable`. -/
@[book "def:yon-representable"]
abbrev IsRepresentableBook {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) : Prop :=
  F.IsRepresentable

/-- A presheaf is representable exactly when it is isomorphic to `Hom(-, A)` for some `A`. -/
theorem isRepresentable_iff_exists_iso {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) :
    F.IsRepresentable ↔ ∃ A : C, Nonempty (yoneda.obj A ≅ F) := by
  constructor
  · rintro ⟨⟨A, ⟨R⟩⟩⟩
    exact ⟨A, ⟨R.toIso⟩⟩
  · rintro ⟨A, ⟨e⟩⟩
    exact Functor.IsRepresentable.mk' e

/-- **Proposition (the power set is representable).** For a set `X`, the maps `X → {0, 1}`
match the subsets of `X`, by `χ ↦ χ⁻¹(1)`.

In Lean: the set `{0, 1}` is `Bool`. The naturality is `powerSetEquiv_naturality`. -/
noncomputable def powerSetEquiv (X : Type u) : (X → Bool) ≃ Set X where
  toFun χ := χ ⁻¹' {true}
  invFun s x := @decide (x ∈ s) (Classical.dec _)
  left_inv χ := by
    funext x
    cases h : χ x <;> simp [h]
  right_inv s := by
    ext x
    simp

/-- The map `χ ↦ χ⁻¹(1)` is a bijection from the maps `X → {0, 1}` to the subsets of `X`. -/
@[book "prop:yon-power-set"]
theorem powerSet_bijective (X : Type u) : Function.Bijective (fun χ : X → Bool => χ ⁻¹' {true}) :=
  (powerSetEquiv X).bijective

/-- The bijections `powerSetEquiv` are natural: for `f : Y → X`, the subset of `χ ∘ f` is the
preimage under `f` of the subset of `χ`. -/
@[book "prop:yon-power-set"]
theorem powerSetEquiv_naturality {X Y : Type u} (f : Y → X) (χ : X → Bool) :
    powerSetEquiv Y (χ ∘ f) = f ⁻¹' powerSetEquiv X χ :=
  rfl

/-- **Proposition (open sets are maps to the Sierpiński space).** For a space `X`, the
continuous maps `X → S` to the Sierpiński space match the open sets of `X`.

In Lean: the Sierpiński space is `Prop` with its topology, and the bijection sends `χ` to the
open set `{x | χ x}`. The naturality is `opensEquiv_naturality`. -/
def opensEquiv (X : Type u) [TopologicalSpace X] : C(X, Prop) ≃ TopologicalSpace.Opens X where
  toFun χ := ⟨{x | χ x}, continuous_Prop.mp χ.continuous⟩
  invFun U := ⟨(· ∈ U), continuous_Prop.mpr U.isOpen⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `χ ↦ {x | χ x}` is a bijection from the continuous maps `X → S` to the open sets
of `X`. -/
@[book "prop:yon-sierpinski"]
theorem opens_bijective (X : Type u) [TopologicalSpace X] :
    Function.Bijective (fun χ : C(X, Prop) =>
      (⟨{x | χ x}, continuous_Prop.mp χ.continuous⟩ : TopologicalSpace.Opens X)) :=
  (opensEquiv X).bijective

/-- The bijections `opensEquiv` are natural: for a continuous `g : Y → X`, the open set of
`χ ∘ g` is the preimage under `g` of the open set of `χ`. -/
@[book "prop:yon-sierpinski"]
theorem opensEquiv_naturality {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Y, X)) (χ : C(X, Prop)) :
    (opensEquiv Y (χ.comp g) : Set Y) = g ⁻¹' opensEquiv X χ :=
  rfl

open LaurentPolynomial in
/-- **Proposition (the units are representable).** For a commutative ring `R` and a unit `u` of
`R`, there is exactly one ring homomorphism `φ : ℤ[x, x⁻¹] → R` with `φ(x) = u`.

In Lean: the ring of Laurent polynomials is `ℤ[T;T⁻¹]` with the variable `T 1`, and the
homomorphism is `LaurentPolynomial.eval₂`. -/
@[book "prop:yon-ring-units"]
theorem existsUnique_laurent_hom {R : Type u} [CommRing R] (u : Rˣ) :
    ∃! φ : ℤ[T;T⁻¹] →+* R, φ (T 1) = u := by
  refine ⟨eval₂ (Int.castRingHom R) u, by simp, fun ψ hψ => ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ))
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · exact RingHom.congr_fun (RingHom.ext_int
      ((ψ.comp (algebraMap (Polynomial ℤ) ℤ[T;T⁻¹])).comp Polynomial.C)
      (((eval₂ (Int.castRingHom R) u).comp (algebraMap (Polynomial ℤ) ℤ[T;T⁻¹])).comp
        Polynomial.C)) a
  · simp only [RingHom.comp_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_X, hψ,
      eval₂_T, zpow_one]

/-! ### The Yoneda lemma -/

/-- **Theorem (the Yoneda lemma), part 1.** For a presheaf `F` and an object `X`, the map
`α ↦ α_X(1_X)` is a bijection from the natural transformations `Hom(-, X) ⇒ F` to `F(X)`.

In Lean: Mathlib's `yonedaEquiv`. The formulas of the map and of its inverse are
`yonedaEquiv_book_apply` and `yonedaEquiv_book_symm_app`. -/
abbrev yonedaEquivBook {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v} :
    (yoneda.obj X ⟶ F) ≃ F.obj (op X) :=
  yonedaEquiv

/-- The map `α ↦ α_X(1_X)` is a bijection from the natural transformations `Hom(-, X) ⇒ F` to
`F(X)`. -/
@[book "thm:yon-lemma"]
theorem yoneda_app_id_bijective {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v} :
    Function.Bijective (fun α : yoneda.obj X ⟶ F => α.app (op X) (𝟙 X)) :=
  yonedaEquiv.bijective

/-- The bijection of the Yoneda lemma sends `α` to `α_X(1_X)`. -/
@[book "thm:yon-lemma"]
theorem yonedaEquiv_book_apply {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v}
    (α : yoneda.obj X ⟶ F) : yonedaEquiv α = α.app (op X) (𝟙 X) :=
  rfl

/-- The inverse of the bijection of the Yoneda lemma sends `x` to the transformation with the
components `f ↦ F(f)(x)`. -/
@[book "thm:yon-lemma"]
theorem yonedaEquiv_book_symm_app {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v}
    (x : F.obj (op X)) (Y : C) (f : Y ⟶ X) : (yonedaEquiv.symm x).app (op Y) f = F.map f.op x :=
  rfl

/-- **Theorem (the Yoneda lemma), part 2.** The bijection of the Yoneda lemma is natural in `X`
and in `F`. -/
@[book "thm:yon-lemma"]
theorem yonedaEquiv_book_natural {C : Type u} [Category.{v} C] {X X' : C}
    {F G : Cᵒᵖ ⥤ Type v} (h : X' ⟶ X) (α : yoneda.obj X ⟶ F) (β : F ⟶ G) :
    yonedaEquiv (yoneda.map h ≫ α) = F.map h.op (yonedaEquiv α) ∧
      yonedaEquiv (α ≫ β) = β.app (op X) (yonedaEquiv α) :=
  ⟨(yonedaEquiv_naturality α h).symm, yonedaEquiv_comp α β⟩

/-- **Corollary (transformations between hom-functors).** Each natural transformation
`α : Hom(-, X) ⇒ Hom(-, Y)` is `Hom(-, h)` for exactly one `h : X → Y`.

In Lean: `Hom(-, h)` is `yoneda.map h`, and the morphism is `yonedaEquiv α`, which is
`α.app (op X) (𝟙 X)`. -/
@[book "cor:yon-hom"]
theorem existsUnique_yoneda_map {C : Type u} [Category.{v} C] {X Y : C}
    (α : yoneda.obj X ⟶ yoneda.obj Y) : ∃! h : X ⟶ Y, yoneda.map h = α := by
  refine ⟨yonedaEquiv α, ?_, fun h hh => ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  · rw [← hh, yonedaEquiv_yoneda_map]

/-- **Corollary (the covariant Yoneda lemma).** For a functor `G : C → Set` and an object `A`,
the map `α ↦ α_A(1_A)` is a bijection from the natural transformations `Hom(A, -) ⇒ G` to
`G(A)`.

In Lean: Mathlib's `coyonedaEquiv`, where `Hom(A, -)` is `coyoneda.obj (op A)`. -/
abbrev coyonedaEquivBook {C : Type u} [Category.{v} C] {A : C} {G : C ⥤ Type v} :
    (coyoneda.obj (op A) ⟶ G) ≃ G.obj A :=
  coyonedaEquiv

/-- The map `α ↦ α_A(1_A)` is a bijection from the natural transformations `Hom(A, -) ⇒ G` to
`G(A)`. -/
@[book "cor:yon-covariant"]
theorem coyoneda_app_id_bijective {C : Type u} [Category.{v} C] {A : C} {G : C ⥤ Type v} :
    Function.Bijective (fun α : coyoneda.obj (op A) ⟶ G => α.app A (𝟙 A)) :=
  coyonedaEquiv.bijective

/-- The covariant bijection sends `α` to `α_A(1_A)`, and its inverse sends `a` to the
transformation with the components `f ↦ G(f)(a)`. -/
@[book "cor:yon-covariant"]
theorem coyonedaEquiv_book {C : Type u} [Category.{v} C] {A : C} {G : C ⥤ Type v}
    (α : coyoneda.obj (op A) ⟶ G) (a : G.obj A) (Y : C) (f : A ⟶ Y) :
    coyonedaEquiv α = α.app A (𝟙 A) ∧ (coyonedaEquiv.symm a).app Y f = G.map f a :=
  ⟨rfl, rfl⟩

/-! ### The Yoneda embedding -/

/-- The Yoneda embedding sends `X` to `Hom(-, X)` and `h` to `Hom(-, h)`.

In Lean: Mathlib's `yoneda : C ⥤ Cᵒᵖ ⥤ Type v`. -/
@[book "def:yon-embedding"]
abbrev yonedaBook (C : Type u) [Category.{v} C] : C ⥤ Cᵒᵖ ⥤ Type v :=
  yoneda

/-- The Yoneda embedding sends `h : X → X'` to the composite with `h`. -/
theorem yoneda_map_app_book {C : Type u} [Category.{v} C] {X X' Y : C} (h : X ⟶ X')
    (g : Y ⟶ X) : (yoneda.map h).app (op Y) g = g ≫ h :=
  rfl

/-- **Theorem (the Yoneda embedding is fully faithful).**

In Lean: Mathlib's `Yoneda.fullyFaithful`. -/
def yonedaFullyFaithfulBook (C : Type u) [Category.{v} C] :
    (yoneda : C ⥤ Cᵒᵖ ⥤ Type v).FullyFaithful :=
  Yoneda.fullyFaithful

/-- The Yoneda embedding is full and faithful. -/
@[book "thm:yon-embedding"]
theorem yoneda_full_faithful (C : Type u) [Category.{v} C] :
    (yoneda : C ⥤ Cᵒᵖ ⥤ Type v).Full ∧ (yoneda : C ⥤ Cᵒᵖ ⥤ Type v).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- The map `h ↦ Hom(-, h)` is a bijection from `Hom(X, X')` to the natural transformations
`Hom(-, X) ⇒ Hom(-, X')`. -/
@[book "thm:yon-embedding"]
theorem yoneda_map_bijective {C : Type u} [Category.{v} C] (X X' : C) :
    Function.Bijective (fun h : X ⟶ X' => yoneda.map h) :=
  ⟨fun _ _ h => yoneda.map_injective h, fun α => ⟨yoneda.preimage α, yoneda.map_preimage α⟩⟩

/-- **Corollary (objects with isomorphic hom-functors).** Two objects are isomorphic exactly
when their hom-functors are isomorphic. -/
@[book "cor:yon-iso"]
theorem nonempty_iso_iff_yoneda {C : Type u} [Category.{v} C] {X X' : C} :
    Nonempty (X ≅ X') ↔ Nonempty (yoneda.obj X ≅ yoneda.obj X') :=
  ⟨fun ⟨e⟩ => ⟨yoneda.mapIso e⟩, fun ⟨e⟩ => ⟨Yoneda.fullyFaithful.preimageIso e⟩⟩

/-- Each natural isomorphism `Hom(-, X) ⇒ Hom(-, X')` is `Hom(-, h)` for exactly one
isomorphism `h : X → X'`. -/
@[book "cor:yon-iso"]
theorem existsUnique_iso_yoneda {C : Type u} [Category.{v} C] {X X' : C}
    (e : yoneda.obj X ≅ yoneda.obj X') : ∃! h : X ≅ X', yoneda.mapIso h = e := by
  refine ⟨Yoneda.fullyFaithful.preimageIso e, ?_, fun h hh => ?_⟩
  · ext1
    simp
  · subst hh
    ext1
    exact Yoneda.fullyFaithful.map_injective (by simp)

/-! ### Universal elements -/

/-- A universal element of a presheaf `F` is a pair `(A, a)` with `a ∈ F(A)` such that for each
`Y` and each `y ∈ F(Y)` there is exactly one `f : Y → A` with `F(f)(a) = y`. -/
@[book "def:yon-universal-element"]
def IsUniversalElementBook {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (A : C)
    (a : F.obj (op A)) : Prop :=
  ∀ (Y : C) (y : F.obj (op Y)), ∃! f : Y ⟶ A, F.map f.op a = y

/-- A universal element of a functor `G : C → Set` is a pair `(A, a)` with `a ∈ G(A)` such that
for each `Y` and each `y ∈ G(Y)` there is exactly one `f : A → Y` with `G(f)(a) = y`. -/
@[book "def:yon-universal-element"]
def IsCouniversalElementBook {C : Type u} [Category.{v} C] (G : C ⥤ Type w) (A : C)
    (a : G.obj A) : Prop :=
  ∀ (Y : C) (y : G.obj Y), ∃! f : A ⟶ Y, G.map f a = y

/-- The representation of a presheaf given by a universal element. -/
noncomputable def representableByOfUniversal {C : Type u} [Category.{v} C]
    {F : Cᵒᵖ ⥤ Type v} {A : C} {a : F.obj (op A)} (h : IsUniversalElementBook F A a) :
    F.RepresentableBy A where
  homEquiv {Y} := Equiv.ofBijective (fun f : Y ⟶ A => F.map f.op a)
    ((Function.bijective_iff_existsUnique _).mpr (h Y))
  homEquiv_comp f g := by simp

/-- **Proposition (universal elements are representations).** A pair `(A, a)` is a universal
element of a presheaf `F` exactly when there is a representation of `F` by `A` that sends `1_A`
to `a`.

In Lean: a representation is a structure `F.RepresentableBy A`.

Partial: The covariant form is left out. -/
@[book "prop:yon-universal"]
theorem isUniversalElement_iff {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) (A : C)
    (a : F.obj (op A)) :
    IsUniversalElementBook F A a ↔ ∃ R : F.RepresentableBy A, R.homEquiv (𝟙 A) = a := by
  constructor
  · intro h
    exact ⟨representableByOfUniversal h, by simp [representableByOfUniversal]⟩
  · rintro ⟨R, rfl⟩ Y y
    refine ⟨R.homEquiv.symm y, ?_, fun f hf => ?_⟩
    · beta_reduce
      rw [← R.homEquiv_eq, Equiv.apply_symm_apply]
    · exact R.homEquiv.injective (by rw [Equiv.apply_symm_apply, R.homEquiv_eq]; exact hf)

/-- **Theorem (universal elements are unique).** For two universal elements `(A, a)` and
`(B, b)` of a presheaf `F`, there is exactly one `h : A → B` with `F(h)(b) = a`, and it is an
isomorphism.

In Lean: the statement is for a presheaf, that is a contravariant functor to `Set`.

Partial: The covariant form is left out. -/
@[book "thm:yon-unique"]
theorem universalElement_unique {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {A B : C}
    {a : F.obj (op A)} {b : F.obj (op B)} (ha : IsUniversalElementBook F A a)
    (hb : IsUniversalElementBook F B b) :
    (∃! h : A ⟶ B, F.map h.op b = a) ∧ ∀ h : A ⟶ B, F.map h.op b = a → IsIso h := by
  refine ⟨hb A a, fun h hh => ?_⟩
  obtain ⟨k, hk, -⟩ := ha B b
  refine ⟨⟨k, ?_, ?_⟩⟩
  · exact (ha A a).unique (by simp [hk, hh]) (by simp)
  · exact (hb B b).unique (by simp [hk, hh]) (by simp)

/-! ### The category of elements -/

/-- The category of elements of a functor `G : C → Set` has the pairs `(X, x)` with `x ∈ G(X)`
as objects, and a morphism `(X, x) → (Y, y)` is an `f : X → Y` with `G(f)(x) = y`.

In Lean: Mathlib's `G.Elements`. -/
@[book "def:yon-elements"]
abbrev ElementsBook {C : Type u} [Category.{v} C] (G : C ⥤ Type w) :=
  G.Elements

/-- The category of elements of a presheaf `F`, where a morphism `(Y, y) → (X, x)` is an
`f : Y → X` with `F(f)(x) = y`.

In Lean: the opposite of Mathlib's `F.Elements`, whose morphisms go the other way. -/
@[book "def:yon-elements"]
abbrev PresheafElementsBook {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) :=
  F.Elementsᵒᵖ

/-- **Theorem (representations are terminal elements), covariant form.** For a functor
`G : C → Set`, the initial objects of the category of elements of `G` are exactly the universal
elements of `G`.

In Lean: the statement is for a functor from `C` to `Set`.

Partial: The form for a presheaf and the criterion for representability are left out. -/
theorem nonempty_isInitial_elements_iff {C : Type u} [Category.{v} C] (G : C ⥤ Type w) (A : C)
    (a : G.obj A) : Nonempty (IsInitial (G.elementsMk A a)) ↔ IsCouniversalElementBook G A a := by
  constructor
  · rintro ⟨h⟩ Y y
    refine ⟨(h.to (G.elementsMk Y y)).hom, (h.to (G.elementsMk Y y)).map_val, fun f hf => ?_⟩
    exact congrArg Functor.Elements.Hom.hom
      (h.hom_ext (⟨f, hf⟩ : G.elementsMk A a ⟶ G.elementsMk Y y) _)
  · intro hu
    refine ⟨IsInitial.ofUniqueHom
      (fun Y => ⟨(hu Y.obj Y.val).exists.choose, (hu Y.obj Y.val).exists.choose_spec⟩)
      (fun Y m => Functor.Elements.Hom.ext ?_)⟩
    exact (hu Y.obj Y.val).unique m.map_val (hu Y.obj Y.val).exists.choose_spec

/-! ### Algorithms -/

/-- The prefunctor `Cᵒᵖ ⥤q Type` given by a table: the set `Fin (n x)` at each object `x`, and
a map `P f : Fin (n y) → Fin (n x)` for each morphism `f : x ⟶ y`. -/
def presheafTableBook {C : Type v} [SmallCategory C] (n : C → ℕ)
    (P : ∀ {X Y : C}, (X ⟶ Y) → Fin (n Y) → Fin (n X)) : Cᵒᵖ ⥤q Type where
  obj X := Fin (n X.unop)
  map f := TypeCat.ofHom (P f.unop)

/-- **Algorithm (check a presheaf).** For each object `x` check that `F(1_x)` is the identity,
and for each composable pair `f`, `g` check `F(g ∘ f)(i) = F(f)(F(g)(i))` for each `i`.

In Lean: the Bool test of the two laws for a table `presheafTableBook n P` on a finite
category. The check that `F(f)` has one entry in `F(x)` for each element of `F(y)` is done by
the type of `P f`. -/
@[book "alg:yon-presheaves"]
def presheafCheckBook {C : Type v} [SmallCategory C] [FinCategory C] (n : C → ℕ)
    (P : ∀ {X Y : C}, (X ⟶ Y) → Fin (n Y) → Fin (n X)) : Bool :=
  decide ((∀ (X : C) (i : Fin (n X)), P (𝟙 X) i = i) ∧
    ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin (n Z)), P (f ≫ g) i = P f (P g i))

/-- The test is `true` exactly when the table is the map of a presheaf `Cᵒᵖ ⥤ Type`. -/
@[book "alg:yon-presheaves"]
theorem presheafCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C] (n : C → ℕ)
    (P : ∀ {X Y : C}, (X ⟶ Y) → Fin (n Y) → Fin (n X)) :
    presheafCheckBook n P = true ↔ ∃ F : Cᵒᵖ ⥤ Type, F.toPrefunctor = presheafTableBook n P := by
  rw [presheafCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨{ obj := (presheafTableBook n P).obj, map := (presheafTableBook n P).map,
               map_id := fun X => ?_, map_comp := fun f g => ?_ }, rfl⟩
    · ext i
      exact h1 X.unop i
    · ext i
      exact h2 _ _ _ g.unop f.unop i
  · rintro ⟨G, hG⟩
    have key : ∀ Q : Cᵒᵖ ⥤q Type, G.toPrefunctor = Q →
        (∀ X, Q.map (𝟙 X) = 𝟙 (Q.obj X)) ∧
          ∀ {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z), Q.map (f ≫ g) = Q.map f ≫ Q.map g := by
      rintro Q rfl
      exact ⟨G.map_id, fun f g => G.map_comp f g⟩
    obtain ⟨hid, hcomp⟩ := key _ hG
    exact ⟨fun X i => types_congr_hom (hid (op X)) i,
      fun X Y Z f g i => types_congr_hom (hcomp g.op f.op) i⟩

/-- **Algorithm (the transformation of an element).** For each object `y` and each morphism
`h : y → x`, send `h` to `F(h)(e)`.

In Lean: the family `h ↦ F.map h.op e`. -/
@[book "alg:yon-nat"]
def yonedaFamilyBook {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v}
    (e : F.obj (op X)) (Y : C) (h : Y ⟶ X) : F.obj (op Y) :=
  F.map h.op e

/-- The family is the transformation `yoneda.obj X ⟶ F` that the Yoneda lemma gives for `e`. -/
@[book "alg:yon-nat"]
theorem yonedaFamilyBook_spec {C : Type u} [Category.{v} C] {X : C} {F : Cᵒᵖ ⥤ Type v}
    (e : F.obj (op X)) (Y : C) (h : Y ⟶ X) :
    yonedaFamilyBook e Y h = (yonedaEquiv.symm e).app (op Y) h :=
  (yonedaEquiv_symm_app_apply e (op Y) h).symm

/-- **Algorithm (category of elements).** The objects are the pairs `(x, i)` with `i ∈ F(x)`.
For each object `(x, i)` and each morphism `f : y → x`, add a morphism `(y, F(f)(i)) → (x, i)`
over `f`, and compose over `g ∘ f`.

In Lean: the morphism over `f` in `PresheafElementsBook F`, Mathlib's category of elements
`F.Elementsᵒᵖ`. -/
@[book "alg:yon-elements"]
def presheafElementsHomBook {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) {X Y : C}
    (f : Y ⟶ X) (i : F.obj (op X)) :
    (op (F.elementsMk (op Y) (F.map f.op i)) : PresheafElementsBook F) ⟶
      op (F.elementsMk (op X) i) :=
  Quiver.Hom.op (⟨f.op, rfl⟩ : F.elementsMk (op X) i ⟶ F.elementsMk (op Y) (F.map f.op i))

/-- The morphism lies over `f`, the composite of the morphisms over `g` and `f` lies over
`g ≫ f`, and the morphisms `(y, j) → (x, i)` are the morphisms `f : y ⟶ x` with
`F(f)(i) = j`.

Partial: The numbering of the objects and of the morphisms is left out. -/
@[book "alg:yon-elements"]
theorem presheafElementsHomBook_spec {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) :
    (∀ {X Y : C} (f : Y ⟶ X) (i : F.obj (op X)),
      (presheafElementsHomBook F f i).unop.hom.unop = f) ∧
    (∀ {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (i : F.obj (op X)),
      (presheafElementsHomBook F g (F.map f.op i) ≫ presheafElementsHomBook F f i).unop.hom.unop =
        g ≫ f) ∧
    ∀ p q : PresheafElementsBook F, Nonempty ((p ⟶ q) ≃
      {f : p.unop.obj.unop ⟶ q.unop.obj.unop // F.map f.op q.unop.val = p.unop.val}) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun p q => ⟨{
    toFun := fun u => ⟨u.unop.hom.unop, u.unop.map_val⟩
    invFun := fun f => Quiver.Hom.op (⟨f.1.op, f.2⟩ : q.unop ⟶ p.unop)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }⟩⟩

end Math3.F6
