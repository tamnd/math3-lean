/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Adjunctions
import Math3.F6.Ch07AdjointFunctorTheorems

/-!
# F6 Chapter 8: Monads

The statements of Chapter 8 of F6 Category Theory. A monad `(T, η, μ)` is Mathlib's structure
`Monad C`, an algebra for it is `Monad.Algebra T`, the Eilenberg-Moore category is the category
of these algebras, and the Kleisli category is `Kleisli T`. The monad of an adjunction `adj` is
`adj.toMonad`, and its comparison functor is `Monad.comparison adj`.

The algebras of the list monad (`thm:mnd-list-monoids`) and of the power set monad
(`prop:mnd-power-set-algebras`), the Kleisli category of the maybe monad
(`prop:mnd-maybe-partial`) and the monadicity of groups, rings and modules
(`prop:mnd-grp-monadic`) are not stated. The parts of the other statements that are not stated
are named in the docstring of each declaration.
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

end Math3.F6
