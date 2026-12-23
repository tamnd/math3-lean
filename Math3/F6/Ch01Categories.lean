/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.DenseEmbedding
import Math3.Core

/-!
# F6 Chapter 1: Categories

The statements of Chapter 1 of F6 Category Theory. A category is Mathlib's class `Category`.
Mathlib writes the composite of `f : X ⟶ Y` and `g : Y ⟶ Z` as `f ≫ g`, first `f` and then `g`.
The book writes it as `g ∘ f`. The identity of `X` is `𝟙 X`.

These statements are not stated here: the duality principle `thm:cat-duality`, a statement about
all statements of category theory, while Lean has no object for such statements, only the
opposite category `Cᵒᵖ`. The parts of the statements that are not stated are named in the
docstring of each declaration.
-/

universe w v u

namespace Math3.F6

open CategoryTheory

/-! ### The definition -/

/-- A category consists of objects, the sets of morphisms `C(X, Y)`, a composition and the
identities `1_X`. The composition is associative, and the identities are neutral.

In Lean: Mathlib's class `Category.{v} C`, with the objects in the type `C` and the morphisms
`X ⟶ Y` in the universe `v`. The two axioms are `category_axioms`. -/
@[book "def:cat-category"]
abbrev CategoryBook (C : Type u) : Type (max u (v + 1)) := Category.{v} C

/-- The axioms of a category: associativity and the two identity laws. -/
theorem category_axioms {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (f ≫ g) ≫ h = f ≫ (g ≫ h) ∧ 𝟙 W ≫ f = f ∧ f ≫ 𝟙 X = f :=
  ⟨Category.assoc f g h, Category.id_comp f, Category.comp_id f⟩

/-- A commutative diagram is a diagram in which any two paths with the same start and the same
end have the same composite.

In Lean: the commutative square, Mathlib's `CommSq f g h i`, which says `f ≫ h = g ≫ i`.

Partial: The commutative diagrams of other shapes are left out. -/
abbrev CommSquareBook {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : W ⟶ Y)
    (h : X ⟶ Z) (i : Y ⟶ Z) : Prop :=
  CommSq f g h i

/-- **Proposition (identities are unique).** If `e : X ⟶ X` and `e' : X ⟶ X` both satisfy the
identity laws, then `e = e'`. -/
@[book "prop:cat-identity-unique"]
theorem identity_unique {C : Type u} [Category.{v} C] {X : C} {e e' : X ⟶ X}
    (he : (∀ (Y : C) (f : X ⟶ Y), e ≫ f = f) ∧ ∀ (W : C) (g : W ⟶ X), g ≫ e = g)
    (he' : (∀ (Y : C) (f : X ⟶ Y), e' ≫ f = f) ∧ ∀ (W : C) (g : W ⟶ X), g ≫ e' = g) :
    e = e' :=
  (he'.2 X e).symm.trans (he.1 X e')

/-! ### Small examples -/

/-- A monoid is a set with an associative product and a neutral element `1`.

In Lean: Mathlib's class `Monoid M`. A monoid homomorphism is `M →* N`. The monoid as a category
with one object is Mathlib's `SingleObj M`, see `singleObj_comp`. -/
@[book "def:cat-monoid"]
abbrev MonoidBook (M : Type u) : Type u := Monoid M

/-- In the category `SingleObj M` of a monoid, the composite of two morphisms is their product.
Mathlib writes `f ≫ g` as `g * f`. -/
theorem singleObj_comp (M : Type u) [Monoid M] (f g : SingleObj.star M ⟶ SingleObj.star M) :
    f ≫ g = g * f :=
  SingleObj.comp_as_mul M f g

/-- A preorder on a set `P` is a reflexive and transitive relation `≤`.

In Lean: Mathlib's class `Preorder P`. Mathlib makes each preorder a category, with a morphism
`x ⟶ y` exactly when `x ≤ y`, see `preorder_hom_nonempty`. -/
@[book "def:cat-preorder"]
abbrev PreorderBook (P : Type u) : Type u := Preorder P

/-- In the category of a preorder, there is a morphism `x ⟶ y` exactly when `x ≤ y`. -/
theorem preorder_hom_nonempty {P : Type u} [Preorder P] (x y : P) :
    Nonempty (x ⟶ y) ↔ x ≤ y :=
  ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

/-- **Proposition (thin categories are preorders).** Let `C` be a thin category, and write
`X ≤ Y` when `C(X, Y)` is not empty. Then `≤` is a preorder, and `C` is the category of this
preorder.

In Lean: the relation is reflexive and transitive, and each hom-set `X ⟶ Y` is in bijection with
the proofs of `X ≤ Y`, as the hom-sets of the category of a preorder. -/
@[book "prop:cat-thin"]
theorem thin_preorder {C : Type u} [Category.{v} C] [Quiver.IsThin C] :
    (∀ X : C, Nonempty (X ⟶ X)) ∧
      (∀ X Y Z : C, Nonempty (X ⟶ Y) → Nonempty (Y ⟶ Z) → Nonempty (X ⟶ Z)) ∧
      ∀ X Y : C, Nonempty ((X ⟶ Y) ≃ PLift (Nonempty (X ⟶ Y))) :=
  ⟨fun X => ⟨𝟙 X⟩, fun _ _ _ ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩, fun _ _ =>
    ⟨{ toFun := fun f => ⟨⟨f⟩⟩
       invFun := fun h => h.down.some
       left_inv := fun _ => Subsingleton.elim _ _
       right_inv := fun _ => rfl }⟩⟩

/-- The objects of the category of matrices over a field `K` are the natural numbers. The
object with the number `n` is `⟨n⟩`. -/
structure MatBook (K : Type u) where
  /-- The natural number of the object. -/
  dim : ℕ

/-- The category of matrices `Mat_K` has the natural numbers as objects. A morphism `A : m ⟶ n`
is an `n × m` matrix over `K`. The composite of `A : m ⟶ n` and `B : n ⟶ p` is the product `BA`,
and the identity of `n` is the identity matrix.

In Lean: the category on `MatBook K`. Mathlib's `A ≫ B` is the product `B * A`. -/
@[book "def:cat-matrices"]
instance MatBook.category (K : Type u) [Field K] : Category.{u} (MatBook K) where
  Hom m n := Matrix (Fin n.dim) (Fin m.dim) K
  id n := (1 : Matrix (Fin n.dim) (Fin n.dim) K)
  comp A B := B * A
  id_comp A := Matrix.mul_one A
  comp_id A := Matrix.one_mul A
  assoc A B C := (Matrix.mul_assoc C B A).symm

/-- The composite in `Mat_K` is the product of matrices. -/
theorem matBook_comp {K : Type u} [Field K] {m n p : MatBook K} (A : m ⟶ n) (B : n ⟶ p) :
    A ≫ B = (show Matrix (Fin p.dim) (Fin n.dim) K from B) *
      (show Matrix (Fin n.dim) (Fin m.dim) K from A) :=
  rfl

/-- A discrete category is a category whose only morphisms are the identities. Each set `S`
gives the discrete category with the objects `S`.

In Lean: Mathlib's `Discrete S`. A morphism `x ⟶ y` exists exactly when `x = y`, and there is
at most one, see `discrete_hom`. -/
@[book "def:cat-discrete"]
abbrev DiscreteBook (S : Type u) : Type u := Discrete S

/-- In `Discrete S` there is a morphism from `x` to `y` exactly when `x = y`, and there is at
most one. -/
theorem discrete_hom {S : Type u} (x y : Discrete S) :
    (Nonempty (x ⟶ y) ↔ x.as = y.as) ∧ Subsingleton (x ⟶ y) :=
  ⟨⟨fun ⟨f⟩ => Discrete.eq_of_hom f, fun h => ⟨eqToHom (Discrete.ext h)⟩⟩, inferInstance⟩

/-! ### Isomorphisms -/

/-- A morphism `f : X ⟶ Y` is an isomorphism when there is `g : Y ⟶ X` with `g ∘ f = 1_X` and
`f ∘ g = 1_Y`. Two objects with an isomorphism between them are isomorphic.

In Lean: Mathlib's class `IsIso f`, see `isIsoBook_iff`. An isomorphism together with its inverse
is Mathlib's structure `X ≅ Y`, and `X` and `Y` are isomorphic when `Nonempty (X ≅ Y)`. -/
@[book "def:cat-isomorphism"]
abbrev IsIsoBook {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop := IsIso f

/-- `IsIso f` is the existence of an inverse. -/
theorem isIsoBook_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsIsoBook f ↔ ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

/-- **Proposition (inverses are unique).** An isomorphism `f : X ⟶ Y` has exactly one inverse.

In Lean: two inverses of `f` are equal. Mathlib writes the inverse as `inv f`. -/
@[book "prop:cat-inverse-unique"]
theorem inverse_unique {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y} {g g' : Y ⟶ X}
    (hg : f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) (hg' : f ≫ g' = 𝟙 X ∧ g' ≫ f = 𝟙 Y) : g = g' :=
  calc g = g ≫ f ≫ g' := by rw [hg'.1, Category.comp_id]
    _ = g' := by rw [← Category.assoc, hg.2, Category.id_comp]

/-- **Proposition (composites of isomorphisms).** `1_X` is an isomorphism, `f⁻¹` is an
isomorphism with inverse `f`, and `g ∘ f` is an isomorphism with inverse `f⁻¹ ∘ g⁻¹`. So `≅` is
an equivalence relation on the objects.

In Lean: the inverse of `f ≫ g` is `inv g ≫ inv f`. -/
@[book "prop:cat-iso-compose"]
theorem iso_compose {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f]
    [IsIso g] :
    IsIso (𝟙 X) ∧ (IsIso (inv f) ∧ inv (inv f) = f) ∧
      (IsIso (f ≫ g) ∧ inv (f ≫ g) = inv g ≫ inv f) ∧
      Equivalence fun X Y : C => Nonempty (X ≅ Y) :=
  ⟨inferInstance, ⟨inferInstance, IsIso.inv_inv⟩, ⟨inferInstance, IsIso.inv_comp⟩,
    ⟨fun X => ⟨Iso.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩⟩

/-- **Proposition (isomorphisms in a preorder).** In the category of a preorder, `x ≅ y` exactly
when `x ≤ y` and `y ≤ x`. -/
@[book "prop:cat-poset-iso"]
theorem preorder_iso_iff {P : Type u} [Preorder P] (x y : P) :
    Nonempty (x ≅ y) ↔ x ≤ y ∧ y ≤ x :=
  ⟨fun ⟨e⟩ => ⟨leOfHom e.hom, leOfHom e.inv⟩, fun h =>
    ⟨⟨homOfLE h.1, homOfLE h.2, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

/-- **Proposition (isomorphisms in a preorder).** In the category of a partial order, the only
isomorphisms are the identities.

In Lean: an isomorphism `e : x ≅ y` has `x = y`, and then `e.hom` is the identity, written as
`eqToHom`. -/
@[book "prop:cat-poset-iso"]
theorem partialOrder_iso_eq {P : Type u} [PartialOrder P] {x y : P} (e : x ≅ y) :
    ∃ h : x = y, e.hom = eqToHom h :=
  ⟨le_antisymm (leOfHom e.hom) (leOfHom e.inv), Subsingleton.elim _ _⟩

/-- A groupoid is a category in which every morphism is an isomorphism.

In Lean: Mathlib's class `Groupoid C`, which holds the inverses as data. Each morphism of a
groupoid is an isomorphism, see `groupoid_isIso`. -/
@[book "def:cat-groupoid"]
abbrev GroupoidBook (C : Type u) : Type (max u (v + 1)) := Groupoid.{v} C

/-- Each morphism of a groupoid is an isomorphism. -/
theorem groupoid_isIso {C : Type u} [Groupoid.{v} C] {X Y : C} (f : X ⟶ Y) : IsIso f :=
  inferInstance

/-! ### Monomorphisms and epimorphisms -/

/-- A morphism `m` is a monomorphism when `m ∘ g = m ∘ h` implies `g = h`. A morphism `e` is an
epimorphism when `g ∘ e = h ∘ e` implies `g = h`.

In Lean: Mathlib's classes `Mono m` and `Epi e`, see `mono_epi_iff`. -/
@[book "def:cat-mono-epi"]
abbrev MonoBook {C : Type u} [Category.{v} C] {X Y : C} (m : X ⟶ Y) : Prop := Mono m

/-- The epimorphism of the book is Mathlib's class `Epi e`. -/
@[book "def:cat-mono-epi"]
abbrev EpiBook {C : Type u} [Category.{v} C] {X Y : C} (e : X ⟶ Y) : Prop := Epi e

/-- The two classes are the two cancellation laws. -/
theorem mono_epi_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (MonoBook f ↔ ∀ (W : C) (g h : W ⟶ X), g ≫ f = h ≫ f → g = h) ∧
      (EpiBook f ↔ ∀ (Z : C) (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h) :=
  ⟨⟨fun h _ => h.right_cancellation, fun h => ⟨fun g k => h _ g k⟩⟩,
    ⟨fun h _ => h.left_cancellation, fun h => ⟨fun g k => h _ g k⟩⟩⟩

/-- **Theorem (monomorphisms are injective maps).** In `Set`, `Grp`, `Ab`, `Ring`, `Vect_K`, `Mod_R`
and `Top`, a morphism is a monomorphism exactly when it is injective.

In Lean: `Set` is the category of the types of a universe, `Ab` is `AddCommGrpCat` and `Mod_R` is
`ModuleCat R`. The category `Vect_K` is the case of a field `R = K`. -/
@[book "thm:cat-mono-concrete"]
theorem mono_iff_injective_concrete :
    (∀ {X Y : Type u} (f : X ⟶ Y), Mono f ↔ Function.Injective f) ∧
      (∀ {A B : GrpCat.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
      (∀ {A B : AddCommGrpCat.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
      (∀ {A B : RingCat.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
      (∀ (R : Type u) [Ring R] {M N : ModuleCat.{v} R} (f : M ⟶ N),
        Mono f ↔ Function.Injective f) ∧
      ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), Mono f ↔ Function.Injective f :=
  ⟨mono_iff_injective, GrpCat.mono_iff_injective, AddCommGrpCat.mono_iff_injective,
    fun f => ConcreteCategory.mono_iff_injective_of_preservesPullback f,
    fun _ _ _ _ => ModuleCat.mono_iff_injective, TopCat.mono_iff_injective⟩

/-- The inclusion `ℤ → ℚ` as a morphism of `Ring`. -/
noncomputable def intToRat : RingCat.of ℤ ⟶ RingCat.of ℚ :=
  RingCat.ofHom (Int.castRingHom ℚ)

/-- **Theorem (the inclusion of `ℤ` in `ℚ` is an epimorphism).** In `Ring` the inclusion
`i : ℤ → ℚ` is a monomorphism and an epimorphism, and it is not an isomorphism. -/
@[book "thm:cat-epi-ring"]
theorem intToRat_mono_epi : Mono intToRat ∧ Epi intToRat ∧ ¬IsIso intToRat := by
  refine ⟨⟨fun g h w => ?_⟩, ⟨fun g h _ => RingCat.hom_ext (RingHom.ext_rat _ _)⟩, ?_⟩
  · ext x
    have hx := congrArg (fun k => k.hom x) w
    exact Int.cast_injective (α := ℚ) hx
  · intro h
    have h2 : (inv intToRat).hom (1 / 2) * 2 = 1 := by
      have := map_mul (inv intToRat).hom (1 / 2 : ℚ) 2
      rw [map_ofNat, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one] at this
      exact this.symm
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x * 2 = 1 := ⟨_, h2⟩
    omega

/-- **Proposition (dense image gives an epimorphism).** In `Haus`, a continuous map `e : X → Y`
with a dense image is an epimorphism. So the inclusion `ℚ → ℝ` is an epimorphism of `Haus`, and it
is not surjective.

In Lean: the cancellation law of an epimorphism for continuous maps to a Hausdorff space, and the
dense image of `ℚ` in `ℝ` that misses `√2`. -/
@[book "prop:cat-epi-hausdorff"]
theorem denseRange_epi :
    (∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
        {e : X → Y}, DenseRange e → Continuous e →
        ∀ {g h : Y → Z}, Continuous g → Continuous h → g ∘ e = h ∘ e → g = h) ∧
      DenseRange ((↑) : ℚ → ℝ) ∧ ¬Function.Surjective ((↑) : ℚ → ℝ) :=
  ⟨fun he _ _ _ hg hh w => he.equalizer hg hh w, Rat.denseRange_cast,
    fun hs => irrational_sqrt_two (hs √2)⟩

/-- **Theorem (epimorphisms of groups are surjective).** In `Grp` a morphism is an epimorphism
exactly when it is surjective. -/
@[book "thm:cat-epi-grp"]
theorem grp_epi_iff_surjective {A B : GrpCat.{u}} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective f :=
  GrpCat.epi_iff_surjective f

/-- A morphism `m : X ⟶ Y` is a split monomorphism when there is `r` with `r ∘ m = 1_X`. A
morphism `e : X ⟶ Y` is a split epimorphism when there is `s` with `e ∘ s = 1_Y`.

In Lean: Mathlib's classes `IsSplitMono m` and `IsSplitEpi e`, with the structures `SplitMono m`
and `SplitEpi e` that hold the retraction and the section, see `isSplit_iff`. -/
@[book "def:cat-split"]
abbrev IsSplitMonoBook {C : Type u} [Category.{v} C] {X Y : C} (m : X ⟶ Y) : Prop :=
  IsSplitMono m

/-- The split epimorphism of the book is Mathlib's class `IsSplitEpi e`. -/
@[book "def:cat-split"]
abbrev IsSplitEpiBook {C : Type u} [Category.{v} C] {X Y : C} (e : X ⟶ Y) : Prop :=
  IsSplitEpi e

/-- A split monomorphism has a retraction, and a split epimorphism has a section. -/
theorem isSplit_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (IsSplitMonoBook f ↔ ∃ r : Y ⟶ X, f ≫ r = 𝟙 X) ∧
      (IsSplitEpiBook f ↔ ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y) :=
  ⟨⟨fun ⟨⟨s⟩⟩ => ⟨s.retraction, s.id⟩, fun ⟨r, hr⟩ => ⟨⟨⟨r, hr⟩⟩⟩⟩,
    ⟨fun ⟨⟨s⟩⟩ => ⟨s.section_, s.id⟩, fun ⟨s, hs⟩ => ⟨⟨⟨s, hs⟩⟩⟩⟩⟩

/-- **Proposition (splitting in `Set`).** In `Set`, every injective function with a nonempty
source is a split monomorphism, and every surjective function is a split epimorphism.

In Lean: the second statement holds, since the axiom of choice is part of the logic of Lean.

Partial: The equivalence of the second statement with the axiom of choice is left out. -/
@[book "prop:cat-split-choice"]
theorem types_split {X Y : Type u} (f : X ⟶ Y) :
    (Function.Injective f → Nonempty X → IsSplitMono f) ∧
      (Function.Surjective f → IsSplitEpi f) := by
  refine ⟨fun hf hX => ?_, fun hf => (isSplitEpi_iff_surjective f).mpr hf⟩
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  exact ⟨⟨⟨TypeCat.ofHom g, by ext x; exact hg x⟩⟩⟩

/-- **Theorem (a split epimorphism that is mono is an isomorphism).** A monomorphism that is a
split epimorphism is an isomorphism, and an epimorphism that is a split monomorphism is an
isomorphism. -/
@[book "thm:cat-split-iso"]
theorem isIso_of_split {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (Mono f → IsSplitEpi f → IsIso f) ∧ (Epi f → IsSplitMono f → IsIso f) :=
  ⟨fun _ _ => isIso_of_mono_of_isSplitEpi f, fun _ _ => isIso_of_epi_of_isSplitMono f⟩

/-! ### New categories from old -/

/-- The opposite category `Cᵒᵖ` has the objects of `C` and the hom-sets `Cᵒᵖ(X, Y) = C(Y, X)`.
The composite is `fᵒᵖ ∘ gᵒᵖ = (g ∘ f)ᵒᵖ`, and the identity is `1_Xᵒᵖ`.

In Lean: Mathlib's `Cᵒᵖ`, with the objects `op X` and the morphisms `f.op`, see `opposite_hom`. -/
@[book "def:cat-opposite"]
abbrev OppositeBook (C : Type u) : Type u := Cᵒᵖ

/-- The hom-sets, the composite and the identities of `Cᵒᵖ`. -/
theorem opposite_hom {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty ((Opposite.op Y ⟶ Opposite.op X) ≃ (X ⟶ Y)) ∧ (f ≫ g).op = g.op ≫ f.op ∧
      (𝟙 X).op = 𝟙 (Opposite.op X) :=
  ⟨⟨(opEquiv (Opposite.op Y) (Opposite.op X))⟩, op_comp, op_id⟩

/-- The product category `C × D` has the pairs `(X, Y)` as objects and the pairs `(f, g)` as
morphisms. Composition and identities are taken in each coordinate.

In Lean: Mathlib's instance `CategoryTheory.prod'` on `C × D`, see `prod_comp_id`. A morphism
`(f, g)` is `Prod.mkHom f g`. -/
@[book "def:cat-product-category"]
abbrev ProductCategoryBook (C : Type u) [Category.{v} C] (D : Type u) [Category.{v} D] :
    Category.{v} (C × D) :=
  CategoryTheory.prod' C D

/-- The composite and the identities of `C × D` are taken in each coordinate. -/
theorem prod_comp_id {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] {X X' X'' : C}
    {Y Y' Y'' : D} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Prod.mkHom f g ≫ Prod.mkHom f' g' = Prod.mkHom (f ≫ f') (g ≫ g') ∧
      𝟙 (X, Y) = Prod.mkHom (𝟙 X) (𝟙 Y) :=
  ⟨rfl, rfl⟩

/-- The slice category `C/X` has the morphisms `p : A ⟶ X` as objects. A morphism from `p` to `q`
is a morphism `f` of `C` with `q ∘ f = p`.

In Lean: Mathlib's `Over X`, see `over_w`. -/
@[book "def:cat-slice"]
abbrev SliceBook {C : Type u} [Category.{v} C] (X : C) : Type (max u v) := Over X

/-- A morphism of `Over X` from `p` to `q` is a morphism `f` with `f ≫ q = p`. -/
theorem over_w {C : Type u} [Category.{v} C] {X : C} {p q : Over X} (f : p ⟶ q) :
    f.left ≫ q.hom = p.hom :=
  Over.w f

/-- A subcategory `D` of `C` is a class of objects of `C` and subsets `D(X, Y) ⊆ C(X, Y)` that
contain the identities of the objects and the composites of composable morphisms. It is full
when `D(X, Y) = C(X, Y)`.

In Lean: a structure with the objects, the morphisms and the two conditions. The morphisms of
`D` have their source and their target in `D`. -/
@[book "def:cat-subcategory"]
structure SubcategoryBook (C : Type u) [Category.{v} C] where
  /-- The objects of the subcategory. -/
  obj : Set C
  /-- The morphisms of the subcategory. -/
  hom : ∀ X Y : C, Set (X ⟶ Y)
  /-- The source and the target of a morphism are objects of the subcategory. -/
  mem_obj : ∀ ⦃X Y : C⦄ ⦃f : X ⟶ Y⦄, f ∈ hom X Y → X ∈ obj ∧ Y ∈ obj
  /-- The identities of the objects are morphisms of the subcategory. -/
  id_mem : ∀ X ∈ obj, 𝟙 X ∈ hom X X
  /-- The composites of composable morphisms are morphisms of the subcategory. -/
  comp_mem : ∀ ⦃X Y Z : C⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, f ∈ hom X Y → g ∈ hom Y Z →
    f ≫ g ∈ hom X Z

/-- A subcategory is full when it has all the morphisms of `C` between its objects. -/
@[book "def:cat-subcategory"]
def SubcategoryBook.IsFull {C : Type u} [Category.{v} C] (D : SubcategoryBook C) : Prop :=
  ∀ X ∈ D.obj, ∀ Y ∈ D.obj, ∀ f : X ⟶ Y, f ∈ D.hom X Y

/-- The full subcategory on the objects with a property `P` is Mathlib's `P.FullSubcategory`. Its
inclusion `P.ι` is fully faithful. -/
@[book "def:cat-subcategory"]
abbrev FullSubcategoryBook {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Type u :=
  P.FullSubcategory

/-! ### Size -/

/-- **Proposition (the sets do not form a set).** The objects of `Set` do not form a set.

In Lean: the types of the universe `u` do not form a type of the universe `u`, Mathlib's
`not_small_type`.

Partial: The cases of `Grp`, `Ring`, `Vect_K` and `Top` are left out. -/
@[book "prop:cat-no-set-of-sets"]
theorem not_small_types : ¬Small.{u} (Type u) :=
  not_small_type.{u, u}

/-- A category is small when its objects form a set, and locally small when each hom-set is a
set.

In Lean: Mathlib's `SmallCategory C`, a category with the objects and the morphisms in the same
universe `u`. A category that is not small is large, as Mathlib's `LargeCategory`. Each
`Category.{v} C` is locally small in the universe `v`, see `locallySmall_category`. -/
@[book "def:cat-small"]
abbrev SmallCategoryBook (C : Type u) : Type (u + 1) := SmallCategory C

/-- A large category has the objects in `Type (u + 1)` and the morphisms in `Type u`. -/
@[book "def:cat-small"]
abbrev LargeCategoryBook (C : Type (u + 1)) : Type (u + 1) := LargeCategory C

/-- Each hom-set of a category `Category.{v} C` is a type of the universe `v`. -/
theorem locallySmall_category (C : Type u) [Category.{v} C] : LocallySmall.{v} C :=
  inferInstance

/-! ### Algorithms -/

/-- A finite table of a category with `n` objects and `m` morphisms: the source and the target
of each morphism, the identity of each object, and the composite `comp g f` of `g ∘ f`, which is
`none` where it is not defined. -/
structure CatTableBook (n m : ℕ) where
  /-- The source of each morphism. -/
  src : Fin m → Fin n
  /-- The target of each morphism. -/
  tgt : Fin m → Fin n
  /-- The identity of each object. -/
  ident : Fin n → Fin m
  /-- The composite `g ∘ f` of `g` and `f`, or `none` where it is not defined. -/
  comp : Fin m → Fin m → Option (Fin m)

/-- The axioms of a category for a finite table: the identity of `x` goes from `x` to `x`; the
composite `g ∘ f` is defined exactly when the target of `f` is the source of `g`, and then it goes
from the source of `f` to the target of `g`; the identities are neutral; and the composite is
associative. -/
def CatTableBook.Axioms {n m : ℕ} (T : CatTableBook n m) : Prop :=
  (∀ x, T.src (T.ident x) = x ∧ T.tgt (T.ident x) = x) ∧
  (∀ g f, (T.comp g f).isSome ↔ T.tgt f = T.src g) ∧
  (∀ g f h, T.comp g f = some h → T.src h = T.src f ∧ T.tgt h = T.tgt g) ∧
  (∀ f, T.comp f (T.ident (T.src f)) = some f ∧ T.comp (T.ident (T.tgt f)) f = some f) ∧
  ∀ h g f, T.tgt f = T.src g → T.tgt g = T.src h →
    ((T.comp g f).bind fun k => T.comp h k) = (T.comp h g).bind fun k => T.comp k f

instance {n m : ℕ} : DecidablePred (CatTableBook.Axioms (n := n) (m := m)) := fun T => by
  unfold CatTableBook.Axioms; infer_instance

/-- **Algorithm (check the axioms of a finite category).** For each object check the ends of its
identity; for each pair `(g, f)` of morphisms check that `g ∘ f` is defined exactly when the ends
match, and then its ends, the identity laws and the associative law.

In Lean: the Bool `decide T.Axioms` on a table `CatTableBook n m`. The check that each source
and each target is an object is done by the types `Fin n` and `Fin m`. -/
@[book "alg:cat-check"]
def catCheckBook {n m : ℕ} (T : CatTableBook n m) : Bool := decide T.Axioms

/-- The check of a finite table is `true` exactly when the table satisfies the axioms of a
category.

In Lean: `catCheckBook T = true ↔ T.Axioms`.

Partial: The step that makes a Mathlib `Category` from a table that passes the check is left out. -/
@[book "alg:cat-check"]
theorem catCheckBook_spec {n m : ℕ} (T : CatTableBook n m) :
    catCheckBook T = true ↔ T.Axioms :=
  decide_eq_true_iff

/-- **Algorithm (the category of a finite monoid).** Make one object and one morphism `a` for
each element `a` of `M`, let the identity be the unit `e`, and let `g ∘ f` be the product `g f`.

In Lean: the table `CatTableBook 1 m` of a product table `mul` on `Fin m` with the unit `e`. The
one object category of a monoid is Mathlib's `SingleObj M`, see `singleObj_comp`. -/
@[book "alg:cat-monoid"]
def monoidTableBook {m : ℕ} (mul : Fin m → Fin m → Fin m) (e : Fin m) : CatTableBook 1 m where
  src _ := 0
  tgt _ := 0
  ident _ := e
  comp g f := some (mul g f)

/-- The check of the table of `M` is `true` exactly when the product table is a monoid: `e` is
neutral and the product is associative. -/
@[book "alg:cat-monoid"]
theorem monoidTableBook_spec {m : ℕ} (mul : Fin m → Fin m → Fin m) (e : Fin m) :
    catCheckBook (monoidTableBook mul e) = true ↔
      (∀ a, mul a e = a ∧ mul e a = a) ∧ ∀ a b c, mul a (mul b c) = mul (mul a b) c := by
  rw [catCheckBook_spec]
  simp only [CatTableBook.Axioms, monoidTableBook, Option.isSome_some, Option.bind_some,
    Option.some.injEq, Subsingleton.elim _ (0 : Fin 1), forall_const, and_self, true_and,
    implies_true]

/-- **Algorithm (the category of a finite preorder).** Make one morphism `x → y` for each pair
with `x ≤ y`; the identity of `x` needs `x ≤ x`, and the composite of `x ≤ y` and `y ≤ z` needs
`x ≤ z`.

In Lean: the Bool test that a relation table `le` on `Fin n` is reflexive and transitive. -/
@[book "alg:cat-poset"]
def preorderCheckBook {n : ℕ} (le : Fin n → Fin n → Bool) : Bool :=
  decide ((∀ x, le x x = true) ∧ ∀ x y z, le x y = true → le y z = true → le x z = true)

/-- The test is `true` exactly when the table is a preorder. Then the category is the category
of this preorder, with a morphism `x ⟶ y` exactly when `x ≤ y`, see `preorder_hom_nonempty`. -/
@[book "alg:cat-poset"]
theorem preorderCheckBook_spec {n : ℕ} (le : Fin n → Fin n → Bool) :
    preorderCheckBook le = true ↔ ∃ P : Preorder (Fin n), ∀ x y, P.le x y ↔ le x y = true := by
  rw [preorderCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨hr, ht⟩
    exact ⟨{ le := fun x y => le x y = true
             lt := fun x y => le x y = true ∧ ¬le y x = true
             le_refl := hr
             le_trans := ht }, fun _ _ => Iff.rfl⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun x => (hP x x).1 (P.le_refl x), fun x y z hxy hyz => ?_⟩
    exact (hP x z).1 (P.le_trans x y z ((hP x y).2 hxy) ((hP y z).2 hyz))

/-- **Algorithm (is a morphism a monomorphism?).** For each pair `g ≠ h` of morphisms with the
same source and with target the source of `m`, test whether `m ∘ g = m ∘ h`.

In Lean: the Bool test over a finite category, Mathlib's `FinCategory`, with decidable equality
of morphisms. -/
@[book "alg:cat-mono-epi"]
def monoCheckBook {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {X Y : C} (m : X ⟶ Y) : Bool :=
  decide (∀ (W : C) (g h : W ⟶ X), g ≫ m = h ≫ m → g = h)

/-- The test is `true` exactly when `m` is a monomorphism. -/
@[book "alg:cat-mono-epi"]
theorem monoCheckBook_spec {C : Type v} [SmallCategory C] [FinCategory C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] {X Y : C} (m : X ⟶ Y) :
    monoCheckBook m = true ↔ Mono m := by
  rw [monoCheckBook, decide_eq_true_iff]
  exact ⟨fun h => ⟨fun g k => h _ g k⟩, fun h _ => h.right_cancellation⟩

end Math3.F6
