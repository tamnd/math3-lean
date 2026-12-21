/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.FreydMitchell
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Math3.F6.Ch08Monads

/-!
# F6 Chapter 9: Abelian categories

The statements of Chapter 9 of F6 Category Theory. A preadditive category is Mathlib's class
`Preadditive C`, an additive functor is `Functor.Additive F`, an abelian category is
`Abelian C`, a left exact functor is one that preserves finite limits, and a right exact functor
is one that preserves finite colimits.

The free abelian groups of finite rank as a non-abelian additive category
(`prop:abc-free-not-abelian`) and the three by three lemma (`lem:abc-three-by-three`) are not
stated. The parts of the other statements that are not stated are named in the docstring of
each declaration.
-/

universe w v u v' u'

namespace Math3.F6

open CategoryTheory Limits ZeroObject

variable {C : Type u} [Category.{v} C]

/-! ### Zero objects and preadditive categories -/

/-- A zero object: an object that is both initial and terminal.

In Lean: Mathlib's `IsZero X`, and the class `HasZeroObject C` gives a chosen zero object `0`. -/
@[book "def:abc-zero"]
abbrev IsZeroBook (X : C) : Prop :=
  IsZero X

/-- The zero morphism `X ⟶ Y` is the composite `X ⟶ 0 ⟶ Y` through a zero object. -/
@[book "def:abc-zero"]
noncomputable def zeroMorphismBook [HasZeroObject C] (X Y : C) : X ⟶ Y :=
  (isZero_zero C).from_ X ≫ (isZero_zero C).to_ Y

/-- The composite `X ⟶ 0 ⟶ Y` is the zero morphism of Mathlib. -/
theorem zeroMorphismBook_eq_zero [HasZeroObject C] [HasZeroMorphisms C] (X Y : C) :
    zeroMorphismBook X Y = 0 := by
  rw [zeroMorphismBook, (isZero_zero C).eq_zero_of_src ((isZero_zero C).to_ Y), comp_zero]

/-- A zero object `0` is both initial and terminal. -/
theorem zero_isInitial_isTerminal [HasZeroObject C] :
    Nonempty (IsInitial (0 : C)) ∧ Nonempty (IsTerminal (0 : C)) :=
  ⟨⟨(isZero_zero C).isInitial⟩, ⟨(isZero_zero C).isTerminal⟩⟩

/-- The zero morphism `X ⟶ Y` is the composite `X ⟶ 0 ⟶ Y`. -/
theorem zero_eq_comp_zero [HasZeroObject C] [HasZeroMorphisms C] (X Y : C) :
    (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ (0 : 0 ⟶ Y) := by
  simp

/-- A preadditive category: each hom-set is an abelian group and composition is bilinear.

In Lean: Mathlib's class `Preadditive E`. -/
@[book "def:abc-preadditive"]
abbrev PreadditiveBook (E : Type u) [Category.{v} E] :=
  Preadditive E

/-- In a preadditive category composition is bilinear: `k ≫ (f + g) = k ≫ f + k ≫ g` and
`(f + g) ≫ h = f ≫ h + g ≫ h`. -/
theorem preadditive_bilinear [Preadditive C] {W X Y Z : C} (k : W ⟶ X) (f g : X ⟶ Y)
    (h : Y ⟶ Z) : k ≫ (f + g) = k ≫ f + k ≫ g ∧ (f + g) ≫ h = f ≫ h + g ≫ h :=
  ⟨Preadditive.comp_add _ _ _ _ _ _, Preadditive.add_comp _ _ _ _ _ _⟩

/-- A biproduct `(P, i₁, i₂, p₁, p₂)`, given by a bicone with `p₁ ≫ i₁ + p₂ ≫ i₂ = 1`, is a
product with the projections `p₁, p₂` and a coproduct with the injections `i₁, i₂`. -/
@[book "thm:abc-biproduct"]
theorem binaryBicone_isLimit_isColimit [Preadditive C] {X Y : C} (b : BinaryBicone X Y)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) :
    Nonempty (IsLimit b.toCone) ∧ Nonempty (IsColimit b.toCocone) :=
  ⟨⟨(isBinaryBilimitOfTotal b total).isLimit⟩, ⟨(isBinaryBilimitOfTotal b total).isColimit⟩⟩

/-- A bicone whose projections form a product is a biproduct. -/
@[book "thm:abc-biproduct"]
theorem binaryBicone_isBilimit_of_isLimit [Preadditive C] {X Y : C} (b : BinaryBicone X Y)
    (h : IsLimit b.toCone) : Nonempty b.IsBilimit :=
  ⟨isBinaryBilimitOfIsLimit b h⟩

/-- A bicone whose injections form a coproduct is a biproduct. -/
@[book "thm:abc-biproduct"]
theorem binaryBicone_isBilimit_of_isColimit [Preadditive C] {X Y : C} (b : BinaryBicone X Y)
    (h : IsColimit b.toCocone) : Nonempty b.IsBilimit :=
  ⟨isBinaryBilimitOfIsColimit b h⟩

/-- An additive category: a preadditive category with a zero object and the binary
biproducts. -/
@[book "def:abc-additive"]
def IsAdditiveBook (E : Type u) [Category.{v} E] [Preadditive E] : Prop :=
  HasZeroObject E ∧ HasBinaryBiproducts E

/-- An additive functor: a functor `F` between preadditive categories with
`F(f + g) = F(f) + F(g)`.

In Lean: Mathlib's class `Functor.Additive F`. -/
@[book "def:abc-additive"]
abbrev IsAdditiveFunctorBook {D : Type u'} [Category.{v'} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) : Prop :=
  F.Additive

/-- An additive functor `F` satisfies `F(f + g) = F(f) + F(g)`. -/
theorem additive_map_add {D : Type u'} [Category.{v'} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X Y : C} (f g : X ⟶ Y) : F.map (f + g) = F.map f + F.map g :=
  F.map_add

/-- A morphism `⨁ f ⟶ ⨁ g` of finite biproducts is the same as its matrix of components
`ι_j ≫ m ≫ π_k`, and the components of a sum are the sums of the components. -/
@[book "prop:abc-matrices"]
theorem biproduct_components_bijective_add [Preadditive C] [HasFiniteBiproducts C] {J K : Type}
    [Finite J] [Finite K] {f : J → C} {g : K → C} :
    Function.Bijective (biproduct.components : (⨁ f ⟶ ⨁ g) → ∀ j k, f j ⟶ g k) ∧
      ∀ (m m' : ⨁ f ⟶ ⨁ g) (j : J) (k : K),
        biproduct.components (m + m') j k =
          biproduct.components m j k + biproduct.components m' j k := by
  refine ⟨biproduct.matrixEquiv.bijective, fun m m' j k => ?_⟩
  simp [biproduct.components]

/-! ### Kernels and abelian categories -/

/-- A kernel of `f` is a morphism `k` with `k ≫ f = 0` such that each `g` with `g ≫ f = 0` is
`u ≫ k` for exactly one `u`. -/
@[book "def:abc-kernel"]
def IsKernelBook [HasZeroMorphisms C] {X Y K : C} (f : X ⟶ Y) (k : K ⟶ X) : Prop :=
  k ≫ f = 0 ∧ ∀ (W : C) (g : W ⟶ X), g ≫ f = 0 → ∃! u : W ⟶ K, u ≫ k = g

/-- The kernels of the book are the limit kernel forks of Mathlib.

The dual statement for cokernels is not stated here. -/
theorem isKernelBook_iff [HasZeroMorphisms C] {X Y K : C} (f : X ⟶ Y) (k : K ⟶ X)
    (w : k ≫ f = 0) : IsKernelBook f k ↔ Nonempty (IsLimit (KernelFork.ofι k w)) := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨KernelFork.IsLimit.ofι k w (fun g hg => (h _ g hg).choose)
      (fun g hg => (h _ g hg).choose_spec.1) (fun g hg m hm => (h _ g hg).choose_spec.2 m hm)⟩
  · rintro ⟨hl⟩
    refine ⟨w, fun W g hg => ?_⟩
    obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hl g hg
    refine ⟨u, hu, fun v hv => Fork.IsLimit.hom_ext hl ?_⟩
    change v ≫ k = u ≫ k
    rw [hv]
    exact hu.symm

/-- If `f` is a monomorphism, then `0 ⟶ X` is a kernel of `f`. -/
@[book "prop:abc-mono-kernel"]
theorem zero_isKernel_of_mono [HasZeroMorphisms C] [HasZeroObject C] {X Y : C} (f : X ⟶ Y)
    [Mono f] : IsKernelBook f (0 : 0 ⟶ X) := by
  rw [isKernelBook_iff f _ (by simp)]
  exact ⟨KernelFork.IsLimit.ofMonoOfIsZero _ inferInstance (isZero_zero C)⟩

/-- In a preadditive category, `f` is a monomorphism exactly when each `g` with `g ≫ f = 0` is
`0`, exactly when `0 ⟶ X` is a kernel of `f`. -/
@[book "prop:abc-mono-kernel"]
theorem mono_iff_cancel_zero_iff_kernel [Preadditive C] [HasZeroObject C] {X Y : C}
    (f : X ⟶ Y) :
    (Mono f ↔ ∀ (Z : C) (g : Z ⟶ X), g ≫ f = 0 → g = 0) ∧
      ((∀ (Z : C) (g : Z ⟶ X), g ≫ f = 0 → g = 0) ↔ IsKernelBook f (0 : 0 ⟶ X)) := by
  refine ⟨Preadditive.mono_iff_cancel_zero f, ?_⟩
  rw [isKernelBook_iff f _ (by simp)]
  constructor
  · intro h
    exact ⟨zeroKernelOfCancelZero f h⟩
  · rintro ⟨hl⟩ Z g hg
    obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hl g hg
    rw [← hu]
    simp

/-- An abelian category.

In Lean: Mathlib's class `Abelian C`, a preadditive category with the finite products, the
kernels and the cokernels, in which each monomorphism is a normal monomorphism and each
epimorphism is a normal epimorphism. -/
@[book "def:abc-abelian"]
abbrev AbelianBook (E : Type u) [Category.{v} E] : Type (max u v) :=
  Abelian E

/-- An abelian category has a zero object, the binary biproducts, the kernels and the
cokernels, and each monomorphism (epimorphism) is a kernel (cokernel). -/
theorem abelian_conditions [Abelian C] :
    IsAdditiveBook C ∧ HasKernels C ∧ HasCokernels C ∧ IsNormalMonoCategory C ∧
      IsNormalEpiCategory C :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- In an abelian category, the comparison `coim f ⟶ im f` is an isomorphism. -/
@[book "thm:abc-coimage-image"]
theorem isIso_coimageImageComparison [Abelian C] {X Y : C} (f : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison f) :=
  inferInstance

/-- Conversely, a preadditive category with the finite products, the kernels and the cokernels,
in which each comparison `coim f ⟶ im f` is an isomorphism, is abelian.

In Lean: Mathlib's `Abelian.ofCoimageImageComparisonIsIso`. -/
@[book "thm:abc-coimage-image"]
theorem nonempty_abelian_of_isIso_coimageImageComparison [Preadditive C] [HasFiniteProducts C]
    [HasKernels C] [HasCokernels C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)) :
    Nonempty (Abelian C) :=
  ⟨Abelian.ofCoimageImageComparisonIsIso⟩

/-- For a small category `E` and an abelian category `A`, the functor category `E ⥤ A` is
abelian.

That the operations are computed at each object is not stated here. -/
@[book "prop:abc-functor-category"]
theorem nonempty_abelian_functor (E : Type u) [SmallCategory E] (A : Type u') [Category.{u} A]
    [Abelian A] : Nonempty (Abelian (E ⥤ A)) :=
  ⟨inferInstance⟩

/-! ### Exact functors -/

section Exact

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- An additive functor `F` is left exact when it sends each short exact sequence
`0 → X → Y → Z → 0` to an exact sequence `0 → F(X) → F(Y) → F(Z)`. -/
@[book "def:abc-exact-functor"]
def IsLeftExactBook (F : A ⥤ B) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → (S.map F).Exact ∧ Mono (F.map S.f)

/-- An additive functor `F` is right exact when it sends each short exact sequence
`0 → X → Y → Z → 0` to an exact sequence `F(X) → F(Y) → F(Z) → 0`. -/
@[book "def:abc-exact-functor"]
def IsRightExactBook (F : A ⥤ B) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g)

/-- An additive functor is left exact exactly when it preserves finite limits, and right exact
exactly when it preserves finite colimits. -/
theorem isLeftExactBook_iff_isRightExactBook_iff (F : A ⥤ B) [F.Additive] :
    (IsLeftExactBook F ↔ PreservesFiniteLimits F) ∧
      (IsRightExactBook F ↔ PreservesFiniteColimits F) := by
  unfold IsLeftExactBook IsRightExactBook
  exact ⟨(F.preservesFiniteLimits_iff_forall_exact_map_and_mono).symm,
    (F.preservesFiniteColimits_iff_forall_exact_map_and_epi).symm⟩

/-- The functors `Hom(X, -)` and `Hom(-, X)` to abelian groups are left exact. -/
@[book "thm:abc-hom-left-exact"]
theorem preadditiveCoyoneda_yoneda_leftExact (X : A) :
    PreservesFiniteLimits (preadditiveCoyoneda.obj (Opposite.op X)) ∧
      PreservesFiniteLimits (preadditiveYoneda.obj X) :=
  ⟨PreservesLimitsOfSize.preservesFiniteLimits _, PreservesLimitsOfSize.preservesFiniteLimits _⟩

omit [Abelian A] [Abelian B] in
/-- For `F ⊣ G`, the right adjoint `G` is left exact and the left adjoint `F` is right exact. -/
@[book "prop:abc-adjoint-exact"]
theorem adjoint_exact {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) :
    PreservesFiniteLimits G ∧ PreservesFiniteColimits F := by
  have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  exact ⟨PreservesLimitsOfSize.preservesFiniteLimits G,
    PreservesColimitsOfSize.preservesFiniteColimits F⟩

end Exact

/-! ### Diagram chases -/

section Five

variable {R : Type*} [CommRing R]
variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
variable [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
variable [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄] [Module R A₅]
variable [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
variable [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄] [Module R B₅]

/-- The five lemma for modules. In a commutative diagram with exact rows
`A₁ → A₂ → A₃ → A₄ → A₅` and `B₁ → B₂ → B₃ → B₄ → B₅` and vertical maps `aᵢ`:
if `a₁` is onto and `a₂, a₄` are one to one, then `a₃` is one to one; if `a₂, a₄` are onto and
`a₅` is one to one, then `a₃` is onto; and if `a₁` is onto, `a₂, a₄` are bijective and `a₅` is
one to one, then `a₃` is bijective. -/
@[book "thm:abc-five"]
theorem five_lemma (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
    (a₁ : A₁ →ₗ[R] B₁) (a₂ : A₂ →ₗ[R] B₂) (a₃ : A₃ →ₗ[R] B₃) (a₄ : A₄ →ₗ[R] B₄)
    (a₅ : A₅ →ₗ[R] B₅)
    (hc₁ : g₁.comp a₁ = a₂.comp f₁) (hc₂ : g₂.comp a₂ = a₃.comp f₂)
    (hc₃ : g₃.comp a₃ = a₄.comp f₃) (hc₄ : g₄.comp a₄ = a₅.comp f₄)
    (hf₁ : Function.Exact f₁ f₂) (hf₂ : Function.Exact f₂ f₃) (hf₃ : Function.Exact f₃ f₄)
    (hg₁ : Function.Exact g₁ g₂) (hg₂ : Function.Exact g₂ g₃) (hg₃ : Function.Exact g₃ g₄) :
    (Function.Surjective a₁ → Function.Injective a₂ → Function.Injective a₄ →
        Function.Injective a₃) ∧
      (Function.Surjective a₂ → Function.Surjective a₄ → Function.Injective a₅ →
        Function.Surjective a₃) ∧
      (Function.Surjective a₁ → Function.Bijective a₂ → Function.Bijective a₄ →
        Function.Injective a₅ → Function.Bijective a₃) :=
  ⟨fun h₁ h₂ h₄ => LinearMap.injective_of_surjective_of_injective_of_injective f₁ f₂ f₃ g₁ g₂ g₃
      a₁ a₂ a₃ a₄ hc₁ hc₂ hc₃ hf₁ hf₂ hg₁ h₁ h₂ h₄,
    fun h₂ h₄ h₅ => LinearMap.surjective_of_surjective_of_surjective_of_injective f₂ f₃ f₄ g₂ g₃
      g₄ a₂ a₃ a₄ a₅ hc₂ hc₃ hc₄ hf₃ hg₂ hg₃ h₂ h₄ h₅,
    fun h₁ h₂ h₄ h₅ => LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ a₁ a₂ a₃ a₄ a₅ hc₁ hc₂ hc₃ hc₄ hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ h₁ h₂ h₄ h₅⟩

end Five

/-- The five lemma in an abelian category, for a morphism `φ` between two exact sequences of
five objects.

In Lean: Mathlib's `Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono`. -/
@[book "thm:abc-five"]
theorem five_lemma_abelian [Abelian C] {R₁ R₂ : ComposableArrows C 4} (hR₁ : R₁.Exact)
    (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂) (h₀ : Epi (ComposableArrows.app' φ 0))
    (h₁ : IsIso (ComposableArrows.app' φ 1)) (h₃ : IsIso (ComposableArrows.app' φ 3))
    (h₄ : Mono (ComposableArrows.app' φ 4)) : IsIso (ComposableArrows.app' φ 2) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ h₀ h₁ h₃ h₄

/-- The snake lemma: for a snake input `S` in an abelian category, the sequence
`ker a → ker b → ker c → coker a → coker b → coker c` is exact, and its first map is a
monomorphism when `i` is one, and its last map is an epimorphism when `p'` is one.

In Lean: Mathlib's `ShortComplex.SnakeInput.snake_lemma`, for any abelian category in place of
the modules over a ring. -/
@[book "thm:abc-snake"]
theorem snake_lemma [Abelian C] (S : ShortComplex.SnakeInput C) :
    S.composableArrows.Exact ∧ (Mono S.L₁.f → Mono S.L₀.f) ∧ (Epi S.L₂.g → Epi S.L₃.g) :=
  ⟨S.snake_lemma, fun _ => inferInstance, fun _ => inferInstance⟩

/-! ### The embedding theorem -/

/-- The Freyd-Mitchell embedding theorem: a small abelian category has a fully faithful exact
functor to the modules over a ring.

In Lean: Mathlib's `Abelian.freyd_mitchell`. -/
@[book "thm:abc-freyd-mitchell"]
theorem freyd_mitchell (E : Type u) [SmallCategory E] [Abelian E] :
    ∃ (R : Type u) (_ : Ring R) (F : E ⥤ ModuleCat.{u} R),
      F.Full ∧ F.Faithful ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  Abelian.freyd_mitchell E

end Math3.F6
