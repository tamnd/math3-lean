/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Math3.F6.Ch08Monads

/-!
# F6 Chapter 9: Abelian categories

The statements of Chapter 9 of F6 Category Theory. A preadditive category is Mathlib's class
`Preadditive C`, an additive functor is `Functor.Additive F`, an abelian category is
`Abelian C`, a left exact functor is one that preserves finite limits, and a right exact functor
is one that preserves finite colimits.

These statements are not stated here: the kernel and cokernel of an integer matrix `alg:abc-kernel`,
since Mathlib has only the existence of a Smith normal form, `Submodule.smithNormalForm`, with no
computation of the matrices `P`, `Q` and `D` that the other steps read off, and the three by three
lemma `lem:abc-three-by-three`, since its proof is three diagram chases with nine objects and twelve
maps, over 150 lines. The parts of the statements that are not stated are named in the docstring of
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
theorem biproduct_components_bijective_add [Preadditive C] [HasFiniteBiproducts C] {J K : Type}
    [Finite J] [Finite K] {f : J → C} {g : K → C} :
    Function.Bijective (biproduct.components : (⨁ f ⟶ ⨁ g) → ∀ j k, f j ⟶ g k) ∧
      ∀ (m m' : ⨁ f ⟶ ⨁ g) (j : J) (k : K),
        biproduct.components (m + m') j k =
          biproduct.components m j k + biproduct.components m' j k := by
  refine ⟨biproduct.matrixEquiv.bijective, fun m m' j k => ?_⟩
  simp [biproduct.components]

/-- **Proposition (morphisms between biproducts are matrices).** A morphism `m : ⨁ f ⟶ ⨁ g` of
finite biproducts is the sum of the morphisms `π_j ≫ m_jk ≫ ι_k`, where `m_jk = ι_j ≫ m ≫ π_k`
are its components. So `m ↦ (m_jk)` is a bijection onto the matrices, it sends a sum to the sum
of the matrices, and the components of a composite `m ≫ n` are `∑_k m_jk ≫ n_kl`.

In Lean: the components are Mathlib's `biproduct.components`, and morphisms compose from left to
right, so the indices are in the other order. -/
@[book "prop:abc-matrices"]
theorem biproduct_matrix_book [Preadditive C] [HasFiniteBiproducts C] {J K L : Type}
    [Fintype J] [Fintype K] [Finite L] {f : J → C} {g : K → C} {h : L → C} :
    (∀ m : ⨁ f ⟶ ⨁ g,
      m = ∑ j, ∑ k, biproduct.π f j ≫ biproduct.components m j k ≫ biproduct.ι g k) ∧
      Function.Bijective (biproduct.components : (⨁ f ⟶ ⨁ g) → ∀ j k, f j ⟶ g k) ∧
      (∀ (m m' : ⨁ f ⟶ ⨁ g) (j : J) (k : K),
        biproduct.components (m + m') j k =
          biproduct.components m j k + biproduct.components m' j k) ∧
      ∀ (m : ⨁ f ⟶ ⨁ g) (n : ⨁ g ⟶ ⨁ h) (j : J) (l : L),
        biproduct.components (m ≫ n) j l =
          ∑ k, biproduct.components m j k ≫ biproduct.components n k l := by
  refine ⟨fun m => ?_, biproduct_components_bijective_add.1, biproduct_components_bijective_add.2,
    fun m n j l => ?_⟩
  · conv_lhs => rw [← Category.id_comp m, ← Category.comp_id m, ← biproduct.total (f := f),
      ← biproduct.total (f := g)]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.components, Category.assoc]
    exact Finset.sum_comm
  · conv_lhs => rw [biproduct.components, ← Category.id_comp n, ← biproduct.total (f := g)]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.components, Category.assoc]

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

Partial: That kernels, cokernels and the other operations are computed at each object is left
out. -/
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

/-! ### Free abelian groups of finite rank and algorithms on finite abelian groups -/

/-- The free abelian groups of finite rank: the groups `A` with `Module.Free ℤ A` and
`Module.Finite ℤ A`. -/
abbrev freeFinRankPropBook : ObjectProperty AddCommGrpCat.{0} :=
  fun A => Module.Free ℤ A ∧ Module.Finite ℤ A

/-- The full subcategory `𝓕` of `Ab` of the free abelian groups of finite rank. -/
abbrev FreeFinRankBook : Type 1 :=
  freeFinRankPropBook.FullSubcategory

/-- The category `𝓕` has no abelian structure: multiplication by `2` on `ℤ` is a monomorphism
and an epimorphism of `𝓕`, but it is not an isomorphism, while an abelian category is
balanced.

Partial: The additive structure of `𝓕` and its kernels and cokernels are left out. -/
@[book "prop:abc-free-not-abelian"]
theorem freeFinRankBook_not_abelian : IsEmpty (Abelian FreeFinRankBook) := by
  refine ⟨fun hA => ?_⟩
  let Z : FreeFinRankBook := ⟨AddCommGrpCat.of ℤ, inferInstance, inferInstance⟩
  let t : Z ⟶ Z := ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ)))
  have hm : Mono t := by
    refine ⟨fun g h e => ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun x => ?_)⟩
    have e' : (2 : ℤ) * g.hom.hom x = 2 * h.hom.hom x := congrArg (fun k => k.hom.hom x) e
    exact mul_left_cancel₀ two_ne_zero e'
  have he : Epi t := by
    refine ⟨fun {W} g h e => ObjectProperty.hom_ext _ (AddCommGrpCat.hom_ext
      (AddMonoidHom.ext_int ?_))⟩
    have e' : g.hom.hom ((2 : ℤ) • (1 : ℤ)) = h.hom.hom ((2 : ℤ) • (1 : ℤ)) :=
      congrArg (fun k => k.hom.hom (1 : ℤ)) e
    rw [map_zsmul, map_zsmul] at e'
    have : Module.Free ℤ W.obj := W.property.1
    exact (smul_right_inj (M := W.obj) (two_ne_zero (α := ℤ))).1 e'
  let _ : HasZeroMorphisms FreeFinRankBook :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  have hi : IsIso t := isIso_of_mono_of_epi t
  have e : (2 : ℤ) * (inv t).hom.hom (1 : ℤ) = 1 :=
    congrArg (fun k => k.hom.hom (1 : ℤ)) (IsIso.inv_hom_id t)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * n = 1 := ⟨_, e⟩
  omega

/-- **Algorithm (exactness of a pair of maps of finite abelian groups).** Let `I` be the image of
`f` and `N` the kernel of `g`, and return whether `I = N`.

In Lean: the Bool test that the `Finset` image of `f` is the `Finset` of the `y` with
`g y = 0`. -/
@[book "alg:abc-exact"]
def exactPairBook {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] (f : A →+ B) (g : B →+ C) : Bool :=
  decide (Finset.univ.image f = Finset.univ.filter fun y => g y = 0)

/-- The test is `true` exactly when the pair is exact at `B`. -/
@[book "alg:abc-exact"]
theorem exactPairBook_spec {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] (f : A →+ B) (g : B →+ C) :
    exactPairBook f g = true ↔ Function.Exact f g := by
  rw [exactPairBook, decide_eq_true_iff, Finset.ext_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Function.Exact,
    Set.mem_range]
  exact ⟨fun h y => (h y).symm, fun h y => (h y).symm⟩

/-- **Algorithm (exactness of a sequence of finite abelian groups).** For each pair `f k`,
`f (k + 1)` of consecutive maps, test the pair by `exactPairBook`, and return `false` at the
first pair that fails.

In Lean: the groups are indexed by `ℕ`, and the test looks at the pairs with `k < n`, so at the
groups `A 0, ..., A (n + 1)`. -/
@[book "alg:abc-exact"]
def exactSeqBook (A : ℕ → Type u) [∀ k, AddCommGroup (A k)] [∀ k, Fintype (A k)]
    [∀ k, DecidableEq (A k)] (f : ∀ k, A k →+ A (k + 1)) (n : ℕ) : Bool :=
  decide (∀ k < n, exactPairBook (f k) (f (k + 1)) = true)

/-- The test is `true` exactly when the sequence is exact at each inner group. -/
@[book "alg:abc-exact"]
theorem exactSeqBook_spec (A : ℕ → Type u) [∀ k, AddCommGroup (A k)] [∀ k, Fintype (A k)]
    [∀ k, DecidableEq (A k)] (f : ∀ k, A k →+ A (k + 1)) (n : ℕ) :
    exactSeqBook A f n = true ↔ ∀ k < n, Function.Exact (f k) (f (k + 1)) := by
  rw [exactSeqBook, decide_eq_true_iff]
  exact forall₂_congr fun k _ => exactPairBook_spec (f k) (f (k + 1))

/-- The classes `[x] ∈ A' / im a` of the pairs `(y, x)` with `p y = z` and `i' x = b y`, the
values of `e` in steps 2 to 5 of `alg:abc-snake`. -/
@[book "alg:abc-snake"]
def snakeClassesBook {A B C A' B' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [Fintype B] [Fintype A']
    [DecidableEq C] [DecidableEq B'] (p : B →+ C) (i' : A' →+ B') (a : A →+ A') (b : B →+ B')
    [DecidableEq (A' ⧸ a.range)] (z : C) : Finset (A' ⧸ a.range) :=
  (Finset.univ.filter fun yx : B × A' => p yx.1 = z ∧ i' yx.2 = b yx.1).image
    fun yx => (yx.2 : A' ⧸ a.range)

/-- **Algorithm (the connecting map on finite groups).** For `z ∈ ker c`, for each `y ∈ B` with
`p y = z`, find the `x ∈ A'` with `i' x = b y`, fail if there is none, and fail if two such `y`
give two classes `[x] ∈ A' / im a`. Return the class.

In Lean: `none` for a failure, and `some e` when each `y` has an `x` and the classes found are
the one class `e`. -/
@[book "alg:abc-snake"]
noncomputable def snakeBook {A B C A' B' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [Fintype B] [Fintype A']
    [DecidableEq C] [DecidableEq B'] (p : B →+ C) (i' : A' →+ B') (a : A →+ A') (b : B →+ B')
    [DecidableEq (A' ⧸ a.range)] (z : C) : Option (A' ⧸ a.range) :=
  if (∀ y, p y = z → ∃ x, i' x = b y) ∧ (snakeClassesBook p i' a b z).card = 1 then
    (snakeClassesBook p i' a b z).toList.head?
  else none

/-- For the snake diagram with exact rows `A → B → C` and `A' → B' → C'`, `i'` injective and
commuting squares, the algorithm does not fail at `z ∈ ker c`, and its output is the class of
any `x` with `i' x = b y` for a `y` with `p y = z`.

Partial: The link to Mathlib's connecting map `ShortComplex.SnakeInput.δ` is left out. -/
@[book "alg:abc-snake"]
theorem snakeBook_spec {A B C A' B' C' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [Fintype B]
    [Fintype A'] [DecidableEq C] [DecidableEq B'] (i : A →+ B) (p : B →+ C) (i' : A' →+ B')
    (p' : B' →+ C') (a : A →+ A') (b : B →+ B') (c : C →+ C') [DecidableEq (A' ⧸ a.range)]
    (hi' : Function.Injective i') (hip : Function.Exact i p) (hip' : Function.Exact i' p')
    (h1 : ∀ u, b (i u) = i' (a u)) (h2 : ∀ y, c (p y) = p' (b y)) {z : C} (hz : c z = 0)
    {y : B} (hy : p y = z) {x : A'} (hx : i' x = b y) :
    snakeBook p i' a b z = some (x : A' ⧸ a.range) := by
  have lift : ∀ y', p y' = z → ∃ x', i' x' = b y' := fun y' hy' =>
    (hip' (b y')).1 (by rw [← h2, hy', hz])
  have key : ∀ y' x', p y' = z → i' x' = b y' → (x' : A' ⧸ a.range) = x := by
    intro y' x' hy' hx'
    obtain ⟨u, hu⟩ := (hip (y' - y)).1 (by rw [map_sub, hy', hy, sub_self])
    rw [QuotientAddGroup.eq_iff_sub_mem, AddMonoidHom.mem_range]
    refine ⟨u, hi' ?_⟩
    rw [← h1, hu, map_sub, map_sub, hx, hx']
  have hE : snakeClassesBook p i' a b z = {(x : A' ⧸ a.range)} := by
    ext e
    simp only [snakeClassesBook, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.exists]
    constructor
    · rintro ⟨y', x', ⟨hy', hx'⟩, rfl⟩
      exact key y' x' hy' hx'
    · rintro rfl
      exact ⟨y, x, ⟨hy, hx⟩, rfl⟩
  rw [snakeBook, hE, Finset.card_singleton, ite_eq_left ⟨lift, rfl⟩, Finset.toList_singleton,
    List.head?_cons]

end Math3.F6
