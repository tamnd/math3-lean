/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Distributive.Monoidal
import Mathlib.CategoryTheory.Monad.EquivMon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.CompactOpen
import Math3.F6.Ch09AbelianCategories

/-!
# F6 Chapter 10: Monoidal and closed categories

The statements of Chapter 10 of F6 Category Theory. A monoidal category is Mathlib's class
`MonoidalCategory C`, a lax monoidal functor is `F.LaxMonoidal` and a strong monoidal functor is
`F.Monoidal`. A monoid object is `MonObj X`, and the category of monoid objects is `Mon C`.

Mathlib's closed monoidal categories ask for a right adjoint of `A ⊗ -`, the functor
`tensorLeft A`, where the book asks for a right adjoint of `- ⊗ A`. In a symmetric monoidal
category, such as a cartesian one, the two agree through the braiding. A cartesian closed category
is a closed monoidal category whose monoidal structure is cartesian, given by
`CartesianMonoidalCategory C`.

These statements are not stated here: the failure of `- × ℚ` to have a right adjoint
`prop:mcc-top-not-ccc`, since the proof that `q` times the identity of `ℚ` is not a quotient map
needs the explicit construction of an open saturated set, which is long, and the `β` and `η` rules
of the typed lambda calculus `prop:mcc-beta-eta`, since Mathlib has no simply typed lambda calculus,
no substitution and no interpretation of terms in a cartesian closed category. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

universe v u u'

namespace Math3.F6

open CategoryTheory Limits MonoidalCategory

/-! ### Monoidal categories and coherence -/

/-- A monoidal category: a category with a monoidal product `⊗`, a unit object `𝟙_ C`, and the
associator `α_`, the left unitor `λ_` and the right unitor `ρ_`, such that the pentagon and the
triangle commute.

In Lean: Mathlib's class `MonoidalCategory C`. -/
@[book "def:mcc-monoidal"]
abbrev MonoidalCategoryBook (C : Type u) [Category.{v} C] : Type (max u v) :=
  MonoidalCategory C

/-- The coherence theorem: two formal morphisms between the same two words, built from the
associators, the unitors and their inverses, give the same morphism of a monoidal category `D`
for each choice of objects `c` for the variables. The formal morphisms are the morphisms of the
free monoidal category `FreeMonoidalCategory C`, and `FreeMonoidalCategory.project c` sends them
to `D`.

The equivalence with a strict monoidal category is not stated. -/
@[book "thm:mcc-coherence"]
theorem coherence {C : Type u} {D : Type u'} [Category.{v} D] [MonoidalCategory D] (c : C → D)
    {X Y : FreeMonoidalCategory C} (f g : X ⟶ Y) :
    (FreeMonoidalCategory.project c).map f = (FreeMonoidalCategory.project c).map g := by
  rw [Subsingleton.elim f g]

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v} D] [MonoidalCategory D]

/-- A lax monoidal functor `(F, φ, φ₀)`: a functor `F` with a morphism `ε : 𝟙_ D ⟶ F(𝟙_ C)` and
a natural transformation `μ : F(A) ⊗ F(B) ⟶ F(A ⊗ B)` that satisfy the associativity and the two
unit conditions.

In Lean: Mathlib's class `F.LaxMonoidal`. -/
@[book "def:mcc-monoidal-functor"]
abbrev LaxMonoidalBook (F : C ⥤ D) : Type (max u v) :=
  F.LaxMonoidal

/-- A strong monoidal functor: a lax monoidal functor whose `ε` and `μ` are isomorphisms.

In Lean: Mathlib's class `F.Monoidal`. -/
@[book "def:mcc-monoidal-functor"]
abbrev MonoidalFunctorBook (F : C ⥤ D) : Type (max u v) :=
  F.Monoidal

end Functors

/-- The free module functor `X ↦ R^(X)` is a strong monoidal functor from `(Type, ×, 1)` to the
`R`-modules, and its `μ` sends `e_x ⊗ e_y` to `e_(x, y)`.

The book states this for a field `K`; here `R` is a commutative ring. -/
@[book "prop:mcc-free-strong"]
theorem free_strongMonoidal (R : Type u) [CommRing R] :
    Nonempty (ModuleCat.free R).Monoidal ∧
      ∀ {X Y : Type u} (x : X) (y : Y),
        Functor.LaxMonoidal.μ (ModuleCat.free R) X Y
          (ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk y) = ModuleCat.freeMk (x, y) :=
  ⟨⟨inferInstance⟩, fun x y => ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk R x y⟩

/-! ### Braided and symmetric monoidal categories -/

section Braided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A braided monoidal category: a monoidal category with a natural isomorphism
`β_ A B : A ⊗ B ≅ B ⊗ A` such that the two hexagons commute.

In Lean: Mathlib's class `BraidedCategory C`. -/
@[book "def:mcc-braided"]
abbrev BraidedCategoryBook : Type (max u v) :=
  BraidedCategory C

/-- A symmetric monoidal category: a braided monoidal category with
`(β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B)`.

In Lean: Mathlib's class `SymmetricCategory C`. -/
@[book "def:mcc-braided"]
abbrev SymmetricCategoryBook : Type (max u v) :=
  SymmetricCategory C

end Braided

/-! ### Monoid objects -/

/-- A monoid object `(M, μ, η)`: an object `M` with morphisms `μ : M ⊗ M ⟶ M` and
`η : 𝟙_ C ⟶ M` that satisfy the associativity and the two unit laws.

In Lean: Mathlib's class `MonObj M`. The morphisms of monoid objects are the morphisms of the
category `Mon C`. -/
@[book "def:mcc-monoid-object"]
abbrev MonObjBook {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) : Type v :=
  MonObj M

/-- The monoid objects of `(Type, ×, 1)` are the monoids, and the monoid objects of the
`R`-modules are the `R`-algebras, with the homomorphisms as morphisms in both cases. With
`R = ℤ`, the monoid objects of the abelian groups, as `ℤ`-modules, are the rings.

The topological monoids of part 4 are not stated. -/
@[book "thm:mcc-monoid-objects"]
theorem monObj_equivalences (R : Type u) [CommRing R] :
    Nonempty (Mon (Type u) ≌ MonCat.{u}) ∧ Nonempty (Mon (ModuleCat.{u} R) ≌ AlgCat.{u} R) :=
  ⟨⟨monTypeEquivalenceMon⟩, ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩

attribute [local instance] endofunctorMonoidalCategory in
/-- The monads on `C` are the monoid objects of the endofunctors `C ⥤ C`, with the composition
as the monoidal product. -/
@[book "thm:mcc-endofunctor-monads"]
theorem monad_equiv_mon (C : Type u) [Category.{v} C] : Nonempty (Monad C ≌ Mon (C ⥤ C)) :=
  ⟨Monad.monadMonEquiv C⟩

/-! ### Closed categories -/

/-- A closed monoidal category: for each object `A` the functor `A ⊗ -` has a right adjoint
`ihom A`, the internal hom, and the counit is the evaluation `ihom.ev A`.

In Lean: Mathlib's class `MonoidalClosed C`, with `A ⊗ -` in place of the book's `- ⊗ A`. -/
@[book "def:mcc-closed"]
abbrev MonoidalClosedBook (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type (max u v) :=
  MonoidalClosed C

/-- The `R`-modules form a closed monoidal category. The internal hom `[M, N]` is the module of
the linear maps, and the evaluation sends `m ⊗ f` to `f(m)`. -/
@[book "thm:mcc-vect-closed"]
theorem moduleCat_closed (R : Type u) [CommRing R] :
    Nonempty (MonoidalClosed (ModuleCat.{u} R)) ∧
      ∀ {M N P : ModuleCat.{u} R} (f : N ⟶ (ihom M).obj P) (m : M) (n : N),
        MonoidalClosed.uncurry f (m ⊗ₜ n) = (f n).hom m :=
  ⟨⟨inferInstance⟩, fun f m n => ModuleCat.monoidalClosed_uncurry f m n⟩

/-- A cartesian closed category: a category with finite products, as a cartesian monoidal
category, in which each functor `A × -` has a right adjoint. Its value at `B` is the exponential
object.

In Lean: Mathlib's `MonoidalClosed C` for a `CartesianMonoidalCategory C`. -/
@[book "def:mcc-cartesian-closed"]
abbrev CartesianClosedBook (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    Type (max u v) :=
  MonoidalClosed C

/-- The category of types is cartesian closed. The exponential `B^A` is the type of the maps
`A ⟶ B`, and the evaluation sends `(a, g)` to `g a`. -/
@[book "thm:mcc-set-ccc"]
theorem types_cartesianClosed :
    Nonempty (MonoidalClosed (Type u)) ∧
      ∀ {A B : Type u} (a : A) (g : (ihom A).obj B),
        (ihom.ev A).app B (a, g) = (show A ⟶ B from g).hom a :=
  ⟨⟨inferInstance⟩, fun _ _ => rfl⟩

/-- The presheaves on a small category form a cartesian closed category.

The formula for the exponential `G^F` is not stated. -/
@[book "thm:mcc-presheaf-ccc"]
theorem presheaf_cartesianClosed (C : Type v) [SmallCategory C] :
    Nonempty (MonoidalClosed (Cᵒᵖ ⥤ Type v)) :=
  ⟨FunctorToTypes.monoidalClosed.{v}⟩

/-- For a locally compact space `A`, the evaluation `C(A, B) × A → B` is continuous, and each
continuous map `f : X × A → B` is `ev ∘ (f̂ × 1)` for exactly one continuous map
`f̂ : X → C(A, B)`. So `C(A, -)`, with the compact-open topology, is right adjoint to `- × A`.

The book asks `A` to be Hausdorff too; here it is not needed. -/
@[book "prop:mcc-exponential-law"]
theorem exponential_law (X A B : Type u) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [LocallyCompactSpace A] :
    Continuous (fun p : C(A, B) × A => p.1 p.2) ∧
      ∀ f : C(X × A, B), ∃! g : C(X, C(A, B)), ∀ x a, g x a = f (x, a) :=
  ⟨continuous_eval, fun f =>
    ⟨f.curry, fun _ _ => rfl, fun _ hg => ContinuousMap.ext fun x =>
      ContinuousMap.ext fun a => hg x a⟩⟩

/-- In a cartesian closed category with binary coproducts, the morphism
`(X × A) + (X × B) ⟶ X × (A + B)` given by `1 × i₁` and `1 × i₂` is an isomorphism, and
`X × 0` is an initial object for an initial object `0`.

The book puts the factor `X` on the right; the two forms agree through the symmetry. -/
@[book "prop:mcc-distributive"]
theorem distributive {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [HasBinaryCoproducts C] (X A B : C) {I : C} (t : IsInitial I) :
    IsIso (coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr) : (X ⊗ A) ⨿ (X ⊗ B) ⟶ X ⊗ (A ⨿ B)) ∧
      Nonempty (IsInitial (X ⊗ I)) := by
  refine ⟨?_, ⟨t.ofIso (zeroMul t).symm⟩⟩
  have : (leftDistrib X A B).hom = coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr) := by
    ext <;> simp [leftDistrib_hom]
  rw [← this]
  infer_instance

/-! ### Algorithms on matrices and finite sets, and the sign rule -/

/-- **Algorithm (tensor product of two matrices).** For an `n × m` matrix `A` and a `p × q`
matrix `B`, set `c (i p + k) (j q + l) = a i j * b k l`.

In Lean: the index `i p + k` is `finProdFinEquiv (i, k)`, so the entry at `(r, s)` is read off
from the pairs `finProdFinEquiv.symm r` and `finProdFinEquiv.symm s`. -/
@[book "alg:mcc-kronecker"]
def kroneckerBook {R : Type u} [Mul R] {n m p q : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin (n * p)) (Fin (m * q)) R :=
  fun r s => A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 *
    B (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2

/-- The output is Mathlib's Kronecker product `Matrix.kronecker A B` with its rows and columns
renumbered by `finProdFinEquiv`, and its entry at `(i p + k, j q + l)` is `a i j * b k l`. -/
@[book "alg:mcc-kronecker"]
theorem kroneckerBook_spec {R : Type u} [Mul R] {n m p q : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin p) (Fin q) R) :
    kroneckerBook A B =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B) ∧
      ∀ i j k l, kroneckerBook A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
        A i j * B k l := by
  refine ⟨?_, fun i j k l => ?_⟩
  · ext r s
    rfl
  · simp only [kroneckerBook, Equiv.symm_apply_apply]

/-- The renumbering `Fin (a c) ≃ Fin (b d)` of the basis of a tensor product for renumberings
`e` and `f` of the bases of the factors: the index map of `e ⊗ f`. -/
def tensorIdxBook {a b c d : ℕ} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) :
    Fin (a * c) ≃ Fin (b * d) :=
  finProdFinEquiv.symm.trans ((e.prodCongr f).trans finProdFinEquiv)

/-- The index map of the associator `α_{U, V, W}`, which sends the basis vector with index
`((i, j), k)` to the one with index `(i, (j, k))`. -/
def assocIdxBook (u v w : ℕ) : Fin (u * v * w) ≃ Fin (u * (v * w)) :=
  finProdFinEquiv.symm.trans <| (finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin w))).trans <|
    (Equiv.prodAssoc (Fin u) (Fin v) (Fin w)).trans <|
      ((Equiv.refl (Fin u)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- **Algorithm (the pentagon for four spaces).** For spaces `U, V, W, X` of dimensions
`u, v, w, x`, compare `P = α_{U, V, W ⊗ X} α_{U ⊗ V, W, X}` with
`Q = (1_U ⊗ α_{V, W, X}) α_{U, V ⊗ W, X} (α_{U, V, W} ⊗ 1_X)`.

In Lean: each associator is a permutation matrix, so `P` and `Q` are compared through their
index maps, built with `assocIdxBook` and `tensorIdxBook`. -/
@[book "alg:mcc-pentagon"]
def pentagonCheckBook (u v w x : ℕ) : Bool :=
  decide (∀ s, ((assocIdxBook (u * v) w x).trans (assocIdxBook u v (w * x))) s =
    ((tensorIdxBook (assocIdxBook u v w) (Equiv.refl (Fin x))).trans
      ((assocIdxBook u (v * w) x).trans
        (tensorIdxBook (Equiv.refl (Fin u)) (assocIdxBook v w x)))) s)

/-- The test is `true` for all dimensions.

Partial: the permutation matrices themselves and the link to the associator of `ModuleCat` are
left out. -/
@[book "alg:mcc-pentagon"]
theorem pentagonCheckBook_spec (u v w x : ℕ) : pentagonCheckBook u v w x = true := by
  rw [pentagonCheckBook, decide_eq_true_iff]
  intro s
  obtain ⟨⟨r, l⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨r', k⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r'
  simp only [assocIdxBook, tensorIdxBook, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodAssoc_apply, Equiv.refl_apply]

section GradedSymmetry

open DirectSum (lof)

variable (R : Type u) [CommRing R] (𝒜 ℬ : ZMod 2 → Type u) [∀ i, AddCommGroup (𝒜 i)]
  [∀ i, AddCommGroup (ℬ i)] [∀ i, Module R (𝒜 i)] [∀ i, Module R (ℬ i)]

/-- **The sign rule.** On `ℤ/2`-graded modules, the map with
`σ (v ⊗ w) = (-1)^(|v| |w|) w ⊗ v` on homogeneous `v` and `w` sends `v ⊗ w` to `-(w ⊗ v)` when
both are odd, and `σ_{W, V} σ_{V, W} = 1`.

In Lean: the graded modules are `⨁ i, 𝒜 i` and `⨁ i, ℬ i` over a commutative ring `R`, and `σ`
is Mathlib's `TensorProduct.gradedComm`.

Partial: the hexagon identities, and that `σ` is not the swap when the characteristic is not
`2`, are left out. -/
@[book "prop:mcc-graded-symmetric"]
theorem gradedComm_sign_rule_book :
    (∀ (i j : ZMod 2) (a : 𝒜 i) (b : ℬ j),
      TensorProduct.gradedComm R 𝒜 ℬ (TensorProduct.tmul R (lof R _ 𝒜 i a) (lof R _ ℬ j b)) =
        (-1 : ℤˣ) ^ (j * i) • TensorProduct.tmul R (lof R _ ℬ j b) (lof R _ 𝒜 i a)) ∧
    (∀ (a : 𝒜 1) (b : ℬ 1),
      TensorProduct.gradedComm R 𝒜 ℬ (TensorProduct.tmul R (lof R _ 𝒜 1 a) (lof R _ ℬ 1 b)) =
        -TensorProduct.tmul R (lof R _ ℬ 1 b) (lof R _ 𝒜 1 a)) ∧
    (TensorProduct.gradedComm R 𝒜 ℬ).trans (TensorProduct.gradedComm R ℬ 𝒜) =
      LinearEquiv.refl R _ := by
  refine ⟨fun i j a b => TensorProduct.gradedComm_of_tmul_of R 𝒜 ℬ i j a b, fun a b => ?_,
    LinearEquiv.ext fun t => (TensorProduct.gradedComm R 𝒜 ℬ).symm_apply_apply t⟩
  rw [TensorProduct.gradedComm_of_tmul_of, mul_one, uzpow_one, Units.neg_smul, one_smul]

end GradedSymmetry

/-- **Algorithm (currying).** For the table `f` of a map `X × Y → Z`, with `f (x, y)` at the
place `x |Y| + y`, let `curryBook f x` be the code `∑ y, f (x, y) |Z|^y` of the map
`y ↦ f (x, y)`.

In Lean: sets are `Fin X`, `Fin Y` and `Fin Z`, the place `x |Y| + y` is
`finProdFinEquiv (x, y)`, and the code is `finFunctionFinEquiv`. -/
@[book "alg:mcc-curry"]
def curryBook {X Y Z : ℕ} (f : Fin (X * Y) → Fin Z) (x : Fin X) : Fin (Z ^ Y) :=
  finFunctionFinEquiv fun y => f (finProdFinEquiv (x, y))

/-- **Algorithm (uncurrying).** For `g : X → Z^Y`, list `ev (g x, y)` at the place `x |Y| + y`.

In Lean: `ev (g x, y)` is the value at `y` of the map with code `g x`. -/
@[book "alg:mcc-curry"]
def uncurryBook {X Y Z : ℕ} (g : Fin X → Fin (Z ^ Y)) (r : Fin (X * Y)) : Fin Z :=
  finFunctionFinEquiv.symm (g (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- The code of `curryBook f x` is `∑ y, f (x, y) |Z|^y`, and currying and uncurrying are
inverse to each other. -/
@[book "alg:mcc-curry"]
theorem curryBook_spec {X Y Z : ℕ} :
    (∀ (f : Fin (X * Y) → Fin Z) (x : Fin X),
      (curryBook f x : ℕ) = ∑ y : Fin Y, (f (finProdFinEquiv (x, y)) : ℕ) * Z ^ (y : ℕ)) ∧
    (∀ f : Fin (X * Y) → Fin Z, uncurryBook (curryBook f) = f) ∧
    ∀ g : Fin X → Fin (Z ^ Y), curryBook (uncurryBook g) = g := by
  refine ⟨fun _ _ => finFunctionFinEquiv_apply _, fun f => ?_, fun g => ?_⟩
  · funext r
    simp only [curryBook, uncurryBook, Equiv.symm_apply_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
  · funext x
    simp only [curryBook, uncurryBook, Equiv.symm_apply_apply]
    exact finFunctionFinEquiv.apply_symm_apply (g x)

end Math3.F6
