/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Ext
import Mathlib.CategoryTheory.Category.PartialFun
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Adjunctions
import Math3.F6.Ch07AdjointFunctorTheorems

/-!
# F6 Chapter 8: Monads

The statements of Chapter 8 of F6 Category Theory. A monad `(T, η, μ)` is Mathlib's structure
`Monad C`, an algebra for it is `Monad.Algebra T`, the Eilenberg-Moore category is the category
of these algebras, and the Kleisli category is `Kleisli T`. The monad of an adjunction `adj` is
`adj.toMonad`, and its comparison functor is `Monad.comparison adj`.

These statements are not stated here: the algebras of the power set monad
`prop:mnd-power-set-algebras`, since the order from the algebra map, the least upper bounds, the
converse and the morphisms each need their own argument with the associative law on families of
sets, over 150 lines in all, and the monadicity of groups, rings and modules `prop:mnd-grp-monadic`,
since Mathlib has Beck's theorem but not its hypotheses for these categories, and each needs the
creation of split coequalizers. The parts of the statements that are not stated are named in the
docstring of each declaration.
-/

universe v u u'

namespace Math3.F6

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]

/-! ### Monads -/

/-- A monad on `C`: a functor `T : C ⥤ C` with a unit `η : 1 ⟶ T` and a multiplication
`μ : T T ⟶ T`.

In Lean: Mathlib's `Monad C`. -/
@[book "def:mnd-monad"]
abbrev MonadBook (E : Type u) [Category.{v} E] : Type (max u v) :=
  Monad E

/-- The associative law and the two unit laws of a monad. -/
theorem monad_laws (T : Monad C) (X : C) :
    T.map (T.μ.app X) ≫ T.μ.app X = T.μ.app (T.obj X) ≫ T.μ.app X ∧
      T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) ∧
        T.map (T.η.app X) ≫ T.μ.app X = 𝟙 (T.obj X) :=
  ⟨T.assoc X, T.left_unit X, T.right_unit X⟩

/-- A monad on a poset `P` is a closure operator: a monotone map `c` with `x ≤ c(x)` and
`c(c(x)) = c(x)`. -/
@[book "prop:mnd-closure-operator"]
theorem closure_of_monad {P : Type u} [PartialOrder P] (T : Monad P) :
    Monotone T.obj ∧ (∀ x, x ≤ T.obj x) ∧ ∀ x, T.obj (T.obj x) = T.obj x :=
  ⟨fun _ _ h => leOfHom (T.map (homOfLE h)), fun x => leOfHom (T.η.app x),
    fun x => le_antisymm (leOfHom (T.μ.app x)) (leOfHom (T.η.app (T.obj x)))⟩

/-- A monotone map `c` on a poset with `x ≤ c(x)` and `c(c(x)) ≤ c(x)` is a monad. -/
def monadOfClosure {P : Type u} [PartialOrder P] (c : P →o P) (hle : ∀ x, x ≤ c x)
    (hidem : ∀ x, c (c x) ≤ c x) : Monad P where
  toFunctor := c.monotone.functor
  η := { app := fun x => homOfLE (hle x), naturality := fun _ _ _ => Subsingleton.elim _ _ }
  μ := { app := fun x => homOfLE (hidem x), naturality := fun _ _ _ => Subsingleton.elim _ _ }
  assoc _ := Subsingleton.elim _ _
  left_unit _ := Subsingleton.elim _ _
  right_unit _ := Subsingleton.elim _ _

/-- The monad of a closure operator `c` has the functor `c`. -/
@[book "prop:mnd-closure-operator"]
theorem monadOfClosure_obj {P : Type u} [PartialOrder P] (c : P →o P) (hle : ∀ x, x ≤ c x)
    (hidem : ∀ x, c (c x) ≤ c x) (x : P) : (monadOfClosure c hle hidem).obj x = c x :=
  rfl

/-- The monad `G F` of an adjunction `F ⊣ G`.

In Lean: Mathlib's `Adjunction.toMonad`. -/
def monadOfAdjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : Monad C :=
  adj.toMonad

/-- The monad of `F ⊣ G` is `G F`, with the unit `η` and the multiplication
`μ_X = G(ε_{F(X)})`. -/
@[book "thm:mnd-from-adjunction"]
theorem monadOfAdjunction_spec {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) :
    (monadOfAdjunction adj).obj X = G.obj (F.obj X) ∧
      (monadOfAdjunction adj).η.app X = adj.unit.app X ∧
        (monadOfAdjunction adj).μ.app X = G.map (adj.counit.app (F.obj X)) :=
  ⟨rfl, rfl, rfl⟩

/-- Dually, the comonad of `F ⊣ G` is `F G`, with the counit `ε` and the comultiplication
`δ_Y = F(η_{G(Y)})`.

In Lean: Mathlib's `Adjunction.toComonad`. -/
@[book "thm:mnd-from-adjunction"]
theorem toComonad_spec {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (Y : D) :
    adj.toComonad.obj Y = F.obj (G.obj Y) ∧ adj.toComonad.ε.app Y = adj.counit.app Y ∧
      adj.toComonad.δ.app Y = F.map (adj.unit.app (G.obj Y)) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Algebras -/

/-- An algebra `(X, a)` for a monad `T`, with the structure map `a : T(X) ⟶ X`.

In Lean: Mathlib's `Monad.Algebra T`. -/
@[book "def:mnd-algebra"]
abbrev AlgebraBook (T : Monad C) : Type (max u v) :=
  T.Algebra

/-- The two laws of an algebra: `η_X ≫ a = 1` and `μ_X ≫ a = T(a) ≫ a`. -/
theorem algebra_laws {T : Monad C} (A : T.Algebra) :
    T.η.app A.A ≫ A.a = 𝟙 A.A ∧ T.μ.app A.A ≫ A.a = T.map A.a ≫ A.a :=
  ⟨A.unit, A.assoc⟩

/-- A morphism of algebras `f : (X, a) ⟶ (Y, b)` satisfies `T(f) ≫ b = a ≫ f`. -/
theorem algebra_hom_comm {T : Monad C} {A B : T.Algebra} (f : A ⟶ B) :
    T.map f.f ≫ B.a = A.a ≫ f.f :=
  f.h

/-! ### The Kleisli and the Eilenberg-Moore categories -/

/-- The Kleisli category of `T`: its morphisms `X ⟶ Y` are the morphisms `X ⟶ T(Y)` of `C`.

In Lean: Mathlib's `Kleisli T`. -/
@[book "def:mnd-kleisli"]
abbrev KleisliBook (T : Monad C) : Type u :=
  Kleisli T

/-- The composite in the Kleisli category is `f ≫ T(g) ≫ μ_Z`, and the identity is `η_X`. -/
theorem kleisli_comp_id {T : Monad C} {X Y Z : Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ T.map g.of ≫ T.μ.app Z.of ∧ (𝟙 X : X ⟶ X).of = T.η.app X.of :=
  ⟨rfl, rfl⟩

/-- The Eilenberg-Moore category `C^T`: the algebras of `T` and their morphisms, with the
forgetful functor `U^T : C^T ⥤ C`.

In Lean: the category `T.Algebra` and Mathlib's `Monad.forget T`. -/
@[book "def:mnd-eilenberg-moore"]
abbrev eilenbergMooreForgetBook (T : Monad C) : T.Algebra ⥤ C :=
  T.forget

/-- The forgetful functor of the Eilenberg-Moore category sends `(X, a)` to `X` and a morphism
of algebras to its underlying morphism. -/
theorem eilenbergMoore_forget {T : Monad C} {A B : T.Algebra} (f : A ⟶ B) :
    T.forget.obj A = A.A ∧ T.forget.map f = f.f :=
  ⟨rfl, rfl⟩

/-- The free algebra functor `F^T` is left adjoint to the forgetful functor `U^T`.

In Lean: Mathlib's `Monad.adj`. -/
def eilenbergMooreAdj (T : Monad C) : T.free ⊣ T.forget :=
  T.adj

/-- The free algebra on `X` is `(T(X), μ_X)`, the unit of `F^T ⊣ U^T` is `η`, the counit at
`(Y, b)` is `b`, and the monad of `F^T ⊣ U^T` is `T`. -/
@[book "thm:mnd-eilenberg-moore"]
theorem eilenbergMooreAdj_spec (T : Monad C) (X : C) (Y : T.Algebra) :
    (T.free.obj X).A = T.obj X ∧ (T.free.obj X).a = T.μ.app X ∧
      T.adj.unit.app X = T.η.app X ∧ (T.adj.counit.app Y).f = Y.a ∧
        T.adj.toMonad.obj X = T.obj X ∧ T.adj.toMonad.μ.app X = T.μ.app X := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, ?_⟩
  · simp
  · simp
  · simp
    rfl

/-- The functor `F_T : C ⥤ C_T` is left adjoint to `G_T : C_T ⥤ C`.

In Lean: Mathlib's `Kleisli.Adjunction.adj`. -/
def kleisliAdj (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⊣ Kleisli.Adjunction.fromKleisli T :=
  Kleisli.Adjunction.adj T

/-- The functor `G_T F_T` of the Kleisli adjunction is `T`.

In Lean: Mathlib's `Kleisli.Adjunction.toKleisliCompFromKleisliIsoSelf`. -/
def kleisliCompIso (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⋙ Kleisli.Adjunction.fromKleisli T ≅ T :=
  Kleisli.Adjunction.toKleisliCompFromKleisliIsoSelf T

/-- The free algebra functor is left adjoint to the forgetful functor of the Eilenberg-Moore
category, the functor `F_T` is left adjoint to `G_T` on the Kleisli category, and `G_T F_T` is
`T`. -/
@[book "thm:mnd-eilenberg-moore"]
theorem eilenbergMoore_kleisli_adjunctions (T : Monad C) :
    Nonempty (T.free ⊣ T.forget) ∧
      Nonempty (Kleisli.Adjunction.toKleisli T ⊣ Kleisli.Adjunction.fromKleisli T) ∧
        Nonempty (Kleisli.Adjunction.toKleisli T ⋙ Kleisli.Adjunction.fromKleisli T ≅ T) :=
  ⟨⟨eilenbergMooreAdj T⟩, ⟨kleisliAdj T⟩, ⟨kleisliCompIso T⟩⟩

/-- The comparison functor `K : D ⥤ C^T` of `F ⊣ G` sends `Y` to `(G(Y), G(ε_Y))`, and it
satisfies `U^T K = G` and `K F = F^T`.

The uniqueness of `K`, and the comparison functor from the Kleisli category, are not stated
here. -/
@[book "thm:mnd-initial-terminal"]
theorem comparison_spec {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (Y : D) :
    ((Monad.comparison adj).obj Y).A = G.obj Y ∧
      ((Monad.comparison adj).obj Y).a = G.map (adj.counit.app Y) ∧
        Monad.comparison adj ⋙ adj.toMonad.forget = G ∧
          F ⋙ Monad.comparison adj = adj.toMonad.free :=
  ⟨rfl, rfl, rfl, Monad.left_comparison adj⟩

/-! ### Beck's theorem -/

/-- A split coequalizer: `f g : A ⟶ B`, `e : B ⟶ Z`, `s : Z ⟶ B` and `t : B ⟶ A` with
`f ≫ e = g ≫ e`, `s ≫ e = 1`, `t ≫ f = 1` and `t ≫ g = e ≫ s`.

In Lean: Mathlib's `IsSplitCoequalizer g f e`, with the two morphisms in the other order. -/
@[book "def:mnd-split-coequalizer"]
abbrev IsSplitCoequalizerBook {A B Z : C} (f g : A ⟶ B) (e : B ⟶ Z) : Type v :=
  IsSplitCoequalizer g f e

/-- The four equations of a split coequalizer, with `s` the right section and `t` the left
section. -/
theorem isSplitCoequalizerBook_eqns {A B Z : C} {f g : A ⟶ B} {e : B ⟶ Z}
    (h : IsSplitCoequalizerBook f g e) :
    f ≫ e = g ≫ e ∧ h.rightSection ≫ e = 𝟙 Z ∧ h.leftSection ≫ f = 𝟙 B ∧
      h.leftSection ≫ g = e ≫ h.rightSection :=
  ⟨h.condition.symm, h.rightSection_π, h.leftSection_bottom, h.leftSection_top⟩

/-- A split coequalizer is a coequalizer. -/
theorem isSplitCoequalizerBook_isColimit {A B Z : C} {f g : A ⟶ B} {e : B ⟶ Z}
    (h : IsSplitCoequalizerBook f g e) : Nonempty (IsColimit h.asCofork) :=
  ⟨h.isCoequalizer⟩

/-- A functor `G` is monadic when it has a left adjoint `F` whose comparison functor is an
equivalence. -/
@[book "def:mnd-monadic"]
def IsMonadicBook (G : D ⥤ C) : Prop :=
  ∃ (F : C ⥤ D) (adj : F ⊣ G), (Monad.comparison adj).IsEquivalence

/-- The monadic functors of the book are the functors with Mathlib's class
`MonadicRightAdjoint`. -/
theorem isMonadicBook_iff (G : D ⥤ C) : IsMonadicBook G ↔ Nonempty (MonadicRightAdjoint G) := by
  constructor
  · rintro ⟨F, adj, h⟩
    exact ⟨{ L := F, adj := adj, eqv := h }⟩
  · rintro ⟨M⟩
    exact ⟨M.L, M.adj, M.eqv⟩

/-- Beck's monadicity theorem: a functor `G` with a left adjoint is monadic exactly when it
creates the coequalizers of the `G`-split pairs. -/
@[book "thm:mnd-beck"]
theorem isMonadicBook_iff_creates {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsMonadicBook G ↔ ∀ ⦃A B : D⦄ (f g : A ⟶ B) [G.IsSplitPair f g],
      Nonempty (CreatesColimit (parallelPair f g) G) := by
  rw [isMonadicBook_iff]
  constructor
  · rintro ⟨_⟩ A B f g _
    exact ⟨Monad.createsGSplitCoequalizersOfMonadic G f g⟩
  · intro h
    let _ : Monad.CreatesColimitOfIsSplitPair G := ⟨fun f g _ => Classical.choice (h f g)⟩
    exact ⟨Monad.monadicOfCreatesGSplitCoequalizers adj⟩

/-- The forgetful functor `Top → Set` has a left adjoint, the discrete topology.

That this functor is not monadic is not stated here. -/
@[book "prop:mnd-top-not-monadic"]
theorem forget_top_isRightAdjoint : (forget TopCat.{u}).IsRightAdjoint :=
  ⟨⟨_, ⟨TopCat.adj₁⟩⟩⟩

/-! ### The ultrafilter monad -/

/-- Manes: the algebras for the ultrafilter monad are the compact Hausdorff spaces. Mathlib's
`Compactum` is the category of these algebras, and its functor to `CHaus` is an equivalence. -/
@[book "thm:mnd-manes"]
theorem compactumToCompHaus_isEquivalence : compactumToCompHaus.{u}.IsEquivalence :=
  inferInstance

/-- The structure map of an algebra for the ultrafilter monad sends an ultrafilter to its limit
in the compact Hausdorff topology. -/
@[book "thm:mnd-manes"]
theorem compactum_str_eq_lim (X : Compactum.{u}) (F : Ultrafilter X) : X.str F = F.lim :=
  (Compactum.lim_eq_str F).symm

/-- Each morphism of algebras for the ultrafilter monad is continuous. -/
@[book "thm:mnd-manes"]
theorem compactum_continuous_of_hom {X Y : Compactum.{u}} (f : X ⟶ Y) : Continuous f :=
  Compactum.continuous_of_hom f

/-! ### Algorithms -/

/-- **Algorithm (the monad laws on a finite set).** Compute the tables of `η_X`, `μ_X`,
`η_{T X}`, `T η_X`, `μ_{T X}` and `T μ_X`. Test the left unit law `μ_X ∘ η_{T X} = 1` and the
right unit law `μ_X ∘ T η_X = 1` on the elements of `T X`, and the associative law
`μ_X ∘ T μ_X = μ_X ∘ μ_{T X}` on the elements of `T (T (T X))`.

In Lean: the Bool test of the three laws at `X` for a functor `T` on types with natural maps
`η` and `μ`, when `T X` and `T (T (T X))` are finite. -/
@[book "alg:mnd-laws"]
def monadLawsCheckBook (T : Type u ⥤ Type u) (η : 𝟭 (Type u) ⟶ T) (μ : T ⋙ T ⟶ T) (X : Type u)
    [Fintype (T.obj X)] [DecidableEq (T.obj X)] [Fintype (T.obj (T.obj (T.obj X)))] : Bool :=
  decide ((∀ t : T.obj X, μ.app X (η.app (T.obj X) t) = t) ∧
    (∀ t : T.obj X, μ.app X (T.map (η.app X) t) = t) ∧
      ∀ s : T.obj (T.obj (T.obj X)), μ.app X (T.map (μ.app X) s) = μ.app X (μ.app (T.obj X) s))

/-- The test is `true` exactly when the two unit laws and the associative law hold at `X`. -/
@[book "alg:mnd-laws"]
theorem monadLawsCheckBook_spec (T : Type u ⥤ Type u) (η : 𝟭 (Type u) ⟶ T) (μ : T ⋙ T ⟶ T)
    (X : Type u) [Fintype (T.obj X)] [DecidableEq (T.obj X)]
    [Fintype (T.obj (T.obj (T.obj X)))] :
    monadLawsCheckBook T η μ X = true ↔
      η.app (T.obj X) ≫ μ.app X = 𝟙 (T.obj X) ∧ T.map (η.app X) ≫ μ.app X = 𝟙 (T.obj X) ∧
        T.map (μ.app X) ≫ μ.app X = μ.app (T.obj X) ≫ μ.app X := by
  rw [monadLawsCheckBook, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · ext t
      exact h1 t
    · ext t
      exact h2 t
    · ext s
      exact h3 s
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun t => types_congr_hom h1 t, fun t => types_congr_hom h2 t,
      fun s => types_congr_hom h3 s⟩

/-- The test is `true` for each monad on types. -/
@[book "alg:mnd-laws"]
theorem monadLawsCheckBook_monad (T : Monad (Type u)) (X : Type u) [Fintype (T.obj X)]
    [DecidableEq (T.obj X)] [Fintype (T.obj (T.obj (T.obj X)))] :
    monadLawsCheckBook T.toFunctor T.η T.μ X = true :=
  (monadLawsCheckBook_spec _ _ _ X).2 ⟨T.left_unit X, T.right_unit X, T.assoc X⟩

/-- The monoid of an algebra `a : List X → X` of the list monad: the unit is `a []` and the
product of `x` and `y` is `a [x, y]`. The two laws of the algebra are the unit law `a [x] = x`
and the associative law `a (L.map a) = a L.flatten` for a list of lists `L`. -/
@[instance_reducible]
def listAlgMonoidBook {X : Type u} (a : List X → X) (h1 : ∀ x, a [x] = x)
    (h2 : ∀ L : List (List X), a (L.map a) = a L.flatten) : Monoid X where
  mul x y := a [x, y]
  one := a []
  mul_assoc x y z := by
    have e1 := h2 [[x, y], [z]]
    have e2 := h2 [[x], [y, z]]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append, h1] at e1 e2
    exact e1.trans e2.symm
  one_mul x := by
    have e := h2 [[], [x]]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.nil_append, h1] at e
    exact e
  mul_one x := by
    have e := h2 [[x], []]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      h1] at e
    exact e

/-- The monoid of a list algebra `a` has the unit `a []` and the product `a [x, y]`, and `a l`
is the product of the list `l`.

Partial: the statement that the morphisms of algebras are the monoid homomorphisms is left
out. -/
@[book "thm:mnd-list-monoids"]
theorem listAlgMonoidBook_spec {X : Type u} (a : List X → X) (h1 : ∀ x, a [x] = x)
    (h2 : ∀ L : List (List X), a (L.map a) = a L.flatten) :
    letI := listAlgMonoidBook a h1 h2
    (a [] = 1 ∧ ∀ x y, a [x, y] = x * y) ∧ ∀ l, a l = l.prod := by
  let := listAlgMonoidBook a h1 h2
  refine ⟨⟨rfl, fun _ _ => rfl⟩, fun l => ?_⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e := h2 [[x], l]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append, h1] at e
    rw [List.prod_cons, ← ih]
    exact e.symm

/-- The product of the products of the lists in `L` is the product of the flattened list. -/
theorem prod_flatten_book {X : Type u} [Monoid X] (L : List (List X)) :
    (L.map List.prod).prod = L.flatten.prod := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.map_cons, List.prod_cons, List.flatten_cons, List.prod_append, ih]

/-- Each monoid comes from the list algebra `List.prod`. -/
@[book "thm:mnd-list-monoids"]
theorem listAlgMonoidBook_prod (X : Type u) [M : Monoid X] :
    listAlgMonoidBook (fun l : List X => l.prod) (fun _ => by simp)
      (fun L => prod_flatten_book L) = M := by
  refine Monoid.ext (funext fun x => funext fun y => ?_)
  change [x, y].prod = x * y
  simp

/-- Two list algebras with the same monoid are equal, so each monoid comes from exactly one
algebra. -/
@[book "thm:mnd-list-monoids"]
theorem listAlgMonoidBook_injective {X : Type u} (a b : List X → X) (ha1 : ∀ x, a [x] = x)
    (ha2 : ∀ L : List (List X), a (L.map a) = a L.flatten) (hb1 : ∀ x, b [x] = x)
    (hb2 : ∀ L : List (List X), b (L.map b) = b L.flatten)
    (h : listAlgMonoidBook a ha1 ha2 = listAlgMonoidBook b hb1 hb2) : a = b := by
  funext l
  have ea := (listAlgMonoidBook_spec a ha1 ha2).2 l
  have eb := (listAlgMonoidBook_spec b hb1 hb2).2 l
  rw [h] at ea
  exact ea.trans eb.symm

/-- An algebra of Mathlib's list monad `ofTypeMonad List` has the two laws of
`listAlgMonoidBook`, so it gives a monoid. -/
@[book "thm:mnd-list-monoids"]
theorem listAlgebra_laws_book (A : (ofTypeMonad List.{u}).Algebra) :
    (∀ x : A.A, A.a [x] = x) ∧ ∀ L : List (List A.A), A.a (L.map A.a) = A.a L.flatten := by
  refine ⟨fun x => types_congr_hom A.unit x, fun L => ?_⟩
  have e := types_congr_hom A.assoc L
  change A.a (L.flatMap id) = A.a (L.map A.a) at e
  rw [List.flatMap_id] at e
  exact e.symm

/-- The algebra `List.prod` of the list monad on a monoid. -/
def listMonoidAlgebraBook (X : Type u) [Monoid X] : (ofTypeMonad List.{u}).Algebra where
  A := X
  a := TypeCat.ofHom List.prod
  unit := by
    ext x
    change ([x] : List X).prod = x
    simp
  assoc := by
    ext L
    have key : ∀ L : List (List X), (L.flatMap id).prod = (L.map List.prod).prod := fun L => by
      rw [List.flatMap_id]
      exact (prod_flatten_book L).symm
    exact key L

/-- **Algorithm (algebras of a monad on a finite set).** Set `a (η_X x) = x` for each `x ∈ X`.
For each choice of the other values of `a : T X → X`, compute the table of `T a` and record `a`
if `a (μ_X s) = a (T a s)` for each `s ∈ T (T X)`. Return the recorded maps.

In Lean: the finset of the maps `a : T X → X` with `a (η_X x) = x` for each `x` and
`a (μ_X s) = a (T a s)` for each `s`, for a monad `T` on types with `X`, `T X` and `T (T X)`
finite. -/
@[book "alg:mnd-algebras"]
def monadAlgebrasBook (T : Monad (Type u)) (X : Type u) [Fintype X] [DecidableEq X]
    [Fintype (T.obj X)] [DecidableEq (T.obj X)] [Fintype (T.obj (T.obj X))] :
    Finset (T.obj X → X) :=
  Finset.univ.filter fun a => (∀ x : X, a (T.η.app X x) = x) ∧
    ∀ s : T.obj (T.obj X), a (T.μ.app X s) = a (T.map (TypeCat.ofHom a) s)

/-- A map `a : T X → X` is recorded exactly when it is the structure map of an algebra: the
unit law `η_X ≫ a = 1` and the associative law `T a ≫ a = μ_X ≫ a` hold. -/
@[book "alg:mnd-algebras"]
theorem monadAlgebrasBook_spec (T : Monad (Type u)) (X : Type u) [Fintype X] [DecidableEq X]
    [Fintype (T.obj X)] [DecidableEq (T.obj X)] [Fintype (T.obj (T.obj X))] (a : T.obj X → X) :
    a ∈ monadAlgebrasBook T X ↔
      T.η.app X ≫ TypeCat.ofHom a = 𝟙 X ∧
        T.map (TypeCat.ofHom a) ≫ TypeCat.ofHom a = T.μ.app X ≫ TypeCat.ofHom a := by
  rw [monadAlgebrasBook, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext x
      exact h1 x
    · ext s
      exact (h2 s).symm
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => types_congr_hom h1 x, fun s => (types_congr_hom h2 s).symm⟩

/-- The algebra of a recorded map. -/
def algebraOfMemBook (T : Monad (Type u)) (X : Type u) [Fintype X] [DecidableEq X]
    [Fintype (T.obj X)] [DecidableEq (T.obj X)] [Fintype (T.obj (T.obj X))] {a : T.obj X → X}
    (h : a ∈ monadAlgebrasBook T X) : T.Algebra where
  A := X
  a := TypeCat.ofHom a
  unit := ((monadAlgebrasBook_spec T X a).1 h).1
  assoc := ((monadAlgebrasBook_spec T X a).1 h).2.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The functor from the Kleisli category of the maybe monad `Option` to the category of sets
and partial functions. It is the identity on objects, and it reads `f : X → Option Y` as the
partial function defined at the `x` with `f x ≠ none`. -/
def maybeToPartialBook : KleisliCat Option.{u} ⥤ PartialFun.{u} where
  obj X := PartialFun.of X
  map {X Y} f := (fun x => Part.ofOption (f x) : X →. Y)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    change (fun x => Part.ofOption (f x >>= g)) =
      fun x => (Part.ofOption (f x)).bind fun y => Part.ofOption (g y)
    funext x
    cases f x with
    | none =>
      change Part.ofOption none = (Part.ofOption none).bind fun y => Part.ofOption (g y)
      simp
    | some y =>
      change Part.ofOption (g y) = (Part.ofOption (some y)).bind fun y => Part.ofOption (g y)
      simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The functor `maybeToPartialBook` is the identity on objects and a bijection on each set of
morphisms, so it is an isomorphism of categories. -/
@[book "prop:mnd-maybe-partial"]
theorem maybeToPartialBook_spec :
    (∀ X : KleisliCat Option.{u}, (maybeToPartialBook.obj X : Type u) = (X : Type u)) ∧
      ∀ X Y : KleisliCat Option.{u},
        Function.Bijective fun f : X ⟶ Y => maybeToPartialBook.map f := by
  refine ⟨fun _ => rfl, fun X Y => ⟨fun f g h => ?_, fun p => ?_⟩⟩
  · funext x
    have hx := congrFun h x
    exact Part.equivOption.symm.injective (a₁ := f x) (a₂ := g x) hx
  · refine ⟨fun x => Part.equivOption (p x), ?_⟩
    change (fun x => Part.ofOption (Part.equivOption (p x))) = (p : X → Part Y)
    funext x
    exact Part.equivOption.symm_apply_apply (p x)

/-- **Algorithm (Kleisli composite on finite sets).** Compute the table of `T g : T Y → T (T Z)`
and the table of `μ_Z`. For each `x ∈ X`, let `h x = μ_Z (T g (f x))`, and return `h`.

In Lean: the function `h` for a monad `T` on types and maps `f : X → T Y` and
`g : Y → T Z`. -/
@[book "alg:mnd-kleisli"]
def kleisliCompBook (T : Monad (Type u)) {X Y Z : Type u} (f : X → T.obj Y) (g : Y → T.obj Z) :
    X → T.obj Z :=
  fun x => T.μ.app Z (T.map (TypeCat.ofHom g) (f x))

/-- The function `kleisliCompBook T f g` is the composite of `f` and `g` in Mathlib's Kleisli
category `Kleisli T`. -/
@[book "alg:mnd-kleisli"]
theorem kleisliCompBook_spec (T : Monad (Type u)) {X Y Z : Type u} (f : X → T.obj Y)
    (g : Y → T.obj Z) :
    Kleisli.Hom.of (CategoryStruct.comp (X := Kleisli.mk T X) (Y := Kleisli.mk T Y)
        (Z := Kleisli.mk T Z) ⟨TypeCat.ofHom f⟩ ⟨TypeCat.ofHom g⟩) =
      TypeCat.ofHom (kleisliCompBook T f g) :=
  rfl

/-- **Algorithm (ultrafilters on a finite set).** For each family `𝓕` of subsets of `X`: reject
`𝓕` if `∅ ∈ 𝓕` or `X ∉ 𝓕`, reject it unless exactly one of `A` and `X \ A` is in `𝓕` for each
`A ⊆ X`, and reject it unless `A ∩ B ∈ 𝓕` and `B ∈ 𝓕` for `A, B ∈ 𝓕` and each `B ⊇ A`.
Return the families that pass.

In Lean: the Bool test on a finset `F` of finsets of a finite type `X`. -/
@[book "alg:mnd-ultrafilter"]
def ultrafilterTestBook {X : Type u} [Fintype X] [DecidableEq X] (F : Finset (Finset X)) :
    Bool :=
  decide (∅ ∉ F ∧ Finset.univ ∈ F ∧ (∀ A : Finset X, A ∈ F ↔ Aᶜ ∉ F) ∧
    ∀ A ∈ F, ∀ B : Finset X, (B ∈ F → A ∩ B ∈ F) ∧ (A ⊆ B → B ∈ F))

/-- The families of finsets of `X` that pass `ultrafilterTestBook`. -/
@[book "alg:mnd-ultrafilter"]
def ultrafiltersBook (X : Type u) [Fintype X] [DecidableEq X] : Finset (Finset (Finset X)) :=
  Finset.univ.filter fun F => ultrafilterTestBook F = true

/-- The filter on a finite type `X` of the sets that are a member of `F`, for a family `F` that
contains `X` and is closed under supersets and intersections. -/
def familyFilterBook {X : Type u} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (hu : Finset.univ ∈ F) (hup : ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F)
    (hi : ∀ A B : Finset X, A ∈ F → B ∈ F → A ∩ B ∈ F) : Filter X where
  sets := {s | ∃ A ∈ F, (A : Set X) = s}
  univ_sets := ⟨Finset.univ, hu, Finset.coe_univ⟩
  sets_of_superset := by
    rintro s t ⟨A, hA, rfl⟩ hst
    obtain ⟨B, rfl⟩ := (Set.toFinite t).exists_finset_coe
    exact ⟨B, hup A B hA (Finset.coe_subset.1 hst), rfl⟩
  inter_sets := by
    rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ∩ B, hi A B hA hB, by rw [Finset.coe_inter]⟩

theorem mem_familyFilterBook {X : Type u} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (hu : Finset.univ ∈ F) (hup : ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F)
    (hi : ∀ A B : Finset X, A ∈ F → B ∈ F → A ∩ B ∈ F) (A : Finset X) :
    (A : Set X) ∈ familyFilterBook F hu hup hi ↔ A ∈ F := by
  constructor
  · rintro ⟨B, hB, e⟩
    rwa [← Finset.coe_injective e]
  · exact fun h => ⟨A, h, rfl⟩

/-- A family is recorded exactly when it is the family of the members of an ultrafilter on
`X`. -/
@[book "alg:mnd-ultrafilter"]
theorem ultrafiltersBook_spec (X : Type u) [Fintype X] [DecidableEq X] (F : Finset (Finset X)) :
    F ∈ ultrafiltersBook X ↔ ∃ U : Ultrafilter X, ∀ A : Finset X, (A : Set X) ∈ U ↔ A ∈ F := by
  rw [ultrafiltersBook, Finset.mem_filter, ultrafilterTestBook, decide_eq_true_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, hu, hc, hi⟩
    have hup : ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F := fun A B hA hAB => (hi A hA B).2 hAB
    have hin : ∀ A B : Finset X, A ∈ F → B ∈ F → A ∩ B ∈ F := fun A B hA hB =>
      (hi A hA B).1 hB
    refine ⟨Ultrafilter.ofComplNotMemIff (familyFilterBook F hu hup hin) fun s => ?_,
      fun A => mem_familyFilterBook F hu hup hin A⟩
    obtain ⟨A, rfl⟩ := (Set.toFinite s).exists_finset_coe
    rw [← Finset.coe_compl, mem_familyFilterBook, mem_familyFilterBook]
    exact (hc A).symm
  · rintro ⟨U, hU⟩
    refine ⟨fun h => ?_, (hU _).1 ?_, fun A => ?_,
      fun A hA B => ⟨fun hB => (hU _).1 ?_, fun hAB => (hU _).1 ?_⟩⟩
    · have h0 := (hU ∅).2 h
      rw [Finset.coe_empty] at h0
      exact Ultrafilter.empty_notMem h0
    · rw [Finset.coe_univ]
      exact Ultrafilter.mem_coe.1 Filter.univ_mem
    · rw [← hU, ← hU, Finset.coe_compl]
      exact Ultrafilter.compl_notMem_iff.symm
    · rw [Finset.coe_inter]
      exact Ultrafilter.mem_coe.1 (Filter.inter_mem (Ultrafilter.mem_coe.2 ((hU A).2 hA))
        (Ultrafilter.mem_coe.2 ((hU B).2 hB)))
    · exact Ultrafilter.mem_coe.1 (Filter.mem_of_superset
        (Ultrafilter.mem_coe.2 ((hU A).2 hA)) (Finset.coe_subset.2 hAB))

end Math3.F6
