/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
import Math3.F1.Ch04Sets

/-!
# F1 Chapter 5: Functions

This module states and proves the results of Chapter 5 of the volume F1.

* A function from `A` to `B` is a Lean function `f : α → β` between types. The domain and the
  codomain are part of its type, as the book asks. The definitions of the book (graph, range,
  image, preimage, composition, identity, injective, surjective, bijective, inverse, left and
  right inverse) are given in the words of the book, and each one is proved equal to the Mathlib
  form.
* The graph is a subset of the Cartesian product `cartProd` of Chapter 4, and the third law of
  preimages uses the set difference of Chapter 4.
* The inverse of a bijection `f` is `inverse f hf`, built with Mathlib's `Function.surjInv`. An
  inverse function is unique, and the inverse of a composite is the composite of the inverses in
  the other order.
* The number of functions between finite types is Mathlib's `Fintype.card_fun`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

variable {α β γ δ : Type*}

/-! ### Functions and graphs -/

/-- Let `A` and `B` be sets. A function `f` from `A` to `B` is a rule that assigns to each
element `a` of `A` exactly one element `f(a)` of `B`. We write `f : A → B`. The set `A` is the
domain of `f`, and the set `B` is the codomain of `f`.

In Lean: the sets are types `α` and `β`, and a function is a term of the type `α → β`. Its
domain and its codomain are part of its type. -/
@[book "def:function"]
abbrev Func (α β : Type*) :=
  α → β

theorem func_eq (α β : Type*) : Func α β = (α → β) :=
  rfl

/-- The graph of a function `f : A → B` is the set of pairs `Γ_f = {(a, f(a)) | a ∈ A}`, a
subset of the Cartesian product `A × B`. -/
@[book "def:graph-of-function"]
def graph (f : α → β) : Set (α × β) :=
  {p | ∃ a, (a, f a) = p}

theorem graph_eq (f : α → β) : graph f = Set.graphOn f Set.univ := by
  ext p
  simp [graph, Set.graphOn]

theorem mem_graph_iff (f : α → β) (a : α) (b : β) : (a, b) ∈ graph f ↔ f a = b := by
  simp [graph]

/-- The graph of `f : A → B` is a subset of `A × B`. -/
theorem graph_subset_cartProd (f : α → β) : graph f ⊆ cartProd Set.univ Set.univ :=
  fun _ _ => ⟨trivial, trivial⟩

/-- Two functions `f : A → B` and `g : A → B` with the same domain and the same codomain are
equal if and only if `f(a) = g(a)` for each `a ∈ A`.

In Lean: Mathlib's `funext_iff`. -/
@[book "prop:fun-equal-functions"]
theorem eq_iff_forall_apply_eq (f g : α → β) : f = g ↔ ∀ a, f a = g a :=
  funext_iff

/-- The range of a function `f : A → B` is the set of its values,
`f(A) = {f(a) | a ∈ A} = {b ∈ B | b = f(a) for some a ∈ A}`. It is a subset of the codomain
`B`. -/
@[book "def:fun-range"]
def funRange (f : α → β) : Set β :=
  {b | ∃ a, f a = b}

theorem funRange_eq (f : α → β) : funRange f = Set.range f :=
  rfl

/-! ### Image and preimage -/

/-- Let `f : A → B` and let `S ⊆ A`. The image of `S` under `f` is the set
`f(S) = {f(s) | s ∈ S} = {b ∈ B | b = f(s) for some s ∈ S}`. -/
@[book "def:fun-image"]
def funImage (f : α → β) (S : Set α) : Set β :=
  {b | ∃ s, s ∈ S ∧ f s = b}

theorem funImage_eq (f : α → β) (S : Set α) : funImage f S = f '' S :=
  rfl

/-- The range of `f` is the image of the whole domain. -/
theorem funRange_eq_funImage_univ (f : α → β) : funRange f = funImage f Set.univ := by
  ext b
  simp [funRange, funImage]

/-- Let `f : A → B` and let `T ⊆ B`. The preimage of `T` under `f` is the set
`f⁻¹(T) = {a ∈ A | f(a) ∈ T}`. -/
@[book "def:preimage"]
def funPreimage (f : α → β) (T : Set β) : Set α :=
  {a | f a ∈ T}

theorem funPreimage_eq (f : α → β) (T : Set β) : funPreimage f T = f ⁻¹' T :=
  rfl

/-- Laws of preimages. Let `f : A → B` and let `T` and `U` be subsets of `B`. Then

1. `f⁻¹(T ∪ U) = f⁻¹(T) ∪ f⁻¹(U)`;
2. `f⁻¹(T ∩ U) = f⁻¹(T) ∩ f⁻¹(U)`;
3. `f⁻¹(B \ T) = A \ f⁻¹(T)`;
4. if `T ⊆ U`, then `f⁻¹(T) ⊆ f⁻¹(U)`.

In Lean: `A` and `B` are the sets `Set.univ` of all the elements of `α` and `β`. -/
@[book "prop:preimage-laws"]
theorem preimage_laws (f : α → β) (T U : Set β) :
    f ⁻¹' (T ∪ U) = f ⁻¹' T ∪ f ⁻¹' U ∧
      f ⁻¹' (T ∩ U) = f ⁻¹' T ∩ f ⁻¹' U ∧
      f ⁻¹' (Set.univ \ T) = Set.univ \ f ⁻¹' T ∧
      (T ⊆ U → f ⁻¹' T ⊆ f ⁻¹' U) :=
  ⟨Set.preimage_union, Set.preimage_inter, Set.preimage_sdiff f Set.univ T,
    fun h => Set.preimage_mono h⟩

/-- Let `f : A → B`, `S ⊆ A` and `T ⊆ B`. Then `f(f⁻¹(T)) ⊆ T` and `S ⊆ f⁻¹(f(S))`. -/
@[book "prop:fun-image-preimage"]
theorem image_preimage_subsets (f : α → β) (S : Set α) (T : Set β) :
    f '' (f ⁻¹' T) ⊆ T ∧ S ⊆ f ⁻¹' (f '' S) :=
  ⟨Set.image_preimage_subset f T, Set.subset_preimage_image f S⟩

/-! ### Composition -/

/-- Let `f : A → B` and `g : B → C`. The composition of `g` and `f` is the function
`g ∘ f : A → C`, `(g ∘ f)(a) = g(f(a))`. We read `g ∘ f` as "g after f". -/
@[book "def:composition"]
def comp (g : β → γ) (f : α → β) : α → γ :=
  fun a => g (f a)

theorem comp_eq (g : β → γ) (f : α → β) : comp g f = g ∘ f :=
  rfl

/-- Let `f : A → B`, `g : B → C` and `h : C → D`. Then `h ∘ (g ∘ f) = (h ∘ g) ∘ f`. -/
@[book "prop:fun-comp-assoc"]
theorem comp_assoc (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f :=
  rfl

/-- The identity function of a set `A` is the function `id_A : A → A` with `id_A(a) = a` for
each `a ∈ A`. -/
@[book "def:fun-identity"]
def identity (α : Type*) : α → α :=
  fun a => a

theorem identity_eq (α : Type*) : identity α = id :=
  rfl

/-! ### Injective, surjective and bijective functions -/

/-- A function `f : A → B` is injective if different elements of `A` have different values: for
all `a, a' ∈ A`, `f(a) = f(a')` implies `a = a'`. -/
@[book "def:injective"]
def IsInjective (f : α → β) : Prop :=
  ∀ a a', f a = f a' → a = a'

theorem isInjective_iff (f : α → β) : IsInjective f ↔ Function.Injective f :=
  Iff.rfl

/-- A function `f : A → B` is surjective if each element of `B` is a value of `f`: for each
`b ∈ B` there is an `a ∈ A` with `f(a) = b`. In other words, the range `f(A)` is all of `B`. -/
@[book "def:surjective"]
def IsSurjective (f : α → β) : Prop :=
  ∀ b, ∃ a, f a = b

theorem isSurjective_iff (f : α → β) : IsSurjective f ↔ Function.Surjective f :=
  Iff.rfl

/-- A function is surjective exactly when its range is the whole codomain. -/
theorem isSurjective_iff_funRange (f : α → β) : IsSurjective f ↔ funRange f = Set.univ :=
  Set.range_eq_univ.symm

/-- A function is bijective if it is both injective and surjective. -/
@[book "def:bijective"]
def IsBijective (f : α → β) : Prop :=
  IsInjective f ∧ IsSurjective f

theorem isBijective_iff (f : α → β) : IsBijective f ↔ Function.Bijective f :=
  Iff.rfl

/-- If `f : A → B` and `g : B → C` are injective, then `g ∘ f` is injective. -/
@[book "prop:comp-injective"]
theorem comp_injective {f : α → β} {g : β → γ} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro a b h
  apply hf
  apply hg
  exact h

/-- If `f : A → B` and `g : B → C` are surjective, then `g ∘ f` is surjective. -/
@[book "prop:comp-surjective"]
theorem comp_surjective {f : α → β} {g : β → γ} (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro c
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  exact ⟨a, by rw [Function.comp_apply, ha, hb]⟩

/-- If `f : A → B` and `g : B → C` are bijective, then `g ∘ f` is bijective. -/
@[book "cor:fun-comp-bijective"]
theorem comp_bijective {f : α → β} {g : β → γ} (hf : Function.Bijective f)
    (hg : Function.Bijective g) :
    Function.Bijective (g ∘ f) :=
  ⟨comp_injective hf.1 hg.1, comp_surjective hf.2 hg.2⟩

/-! ### Inverse functions -/

/-- Let `f : A → B`. A function `g : B → A` is an inverse function of `f` if `g ∘ f = id_A` and
`f ∘ g = id_B`, that is, `g(f(a)) = a` for each `a ∈ A` and `f(g(b)) = b` for each `b ∈ B`. -/
@[book "def:inverse-function"]
def IsInverseFun (g : β → α) (f : α → β) : Prop :=
  g ∘ f = id ∧ f ∘ g = id

/-- A function that has an inverse is called invertible. -/
@[book "def:inverse-function"]
def IsInvertible (f : α → β) : Prop :=
  ∃ g : β → α, IsInverseFun g f

theorem isInverseFun_iff (g : β → α) (f : α → β) :
    IsInverseFun g f ↔ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  simp only [IsInverseFun, funext_iff, Function.comp_apply, id_eq]
  rfl

/-- A function has at most one inverse. -/
theorem isInverseFun_unique {f : α → β} {g h : β → α} (hg : IsInverseFun g f)
    (hh : IsInverseFun h f) : g = h :=
  calc g = g ∘ (f ∘ h) := by rw [hh.2]; rfl
    _ = (g ∘ f) ∘ h := rfl
    _ = h := by rw [hg.1]; rfl

/-- A function `f : A → B` has an inverse function if and only if `f` is bijective.

In Lean: Mathlib's `Function.bijective_iff_has_inverse`. -/
@[book "thm:bijective-iff-inverse"]
theorem isInvertible_iff_bijective (f : α → β) : IsInvertible f ↔ Function.Bijective f := by
  simp only [IsInvertible, isInverseFun_iff]
  exact Function.bijective_iff_has_inverse.symm

/-- The inverse `f⁻¹` of a bijection `f`, built with Mathlib's `Function.surjInv`. -/
noncomputable def inverse (f : α → β) (hf : Function.Bijective f) : β → α :=
  Function.surjInv hf.2

theorem isInverseFun_inverse (f : α → β) (hf : Function.Bijective f) :
    IsInverseFun (inverse f hf) f :=
  (isInverseFun_iff _ _).2 ⟨Function.leftInverse_surjInv hf, Function.rightInverse_surjInv hf.2⟩

/-- An inverse of `f` is the inverse `f⁻¹`. -/
theorem eq_inverse_of_isInverseFun {f : α → β} (hf : Function.Bijective f) {g : β → α}
    (hg : IsInverseFun g f) : g = inverse f hf :=
  isInverseFun_unique hg (isInverseFun_inverse f hf)

/-- If `f'` is an inverse of `f` and `g'` is an inverse of `g`, then `f' ∘ g'` is an inverse of
`g ∘ f`. -/
theorem isInverseFun_comp {f : α → β} {g : β → γ} {f' : β → α} {g' : γ → β}
    (hf : IsInverseFun f' f) (hg : IsInverseFun g' g) : IsInverseFun (f' ∘ g') (g ∘ f) := by
  constructor
  · calc (f' ∘ g') ∘ (g ∘ f) = f' ∘ (g' ∘ g) ∘ f := rfl
      _ = id := by rw [hg.1]; exact hf.1
  · calc (g ∘ f) ∘ (f' ∘ g') = g ∘ (f ∘ f') ∘ g' := rfl
      _ = id := by rw [hf.2]; exact hg.2

/-- If `f : A → B` and `g : B → C` are bijective, then `(g ∘ f)⁻¹ = f⁻¹ ∘ g⁻¹`.

In Lean: the inverses are `inverse f hf`, `inverse g hg` and the inverse of `g ∘ f`, which is
bijective by `comp_bijective`. -/
@[book "prop:fun-inverse-composite"]
theorem inverse_comp {f : α → β} {g : β → γ} (hf : Function.Bijective f)
    (hg : Function.Bijective g) :
    inverse (g ∘ f) (comp_bijective hf hg) = inverse f hf ∘ inverse g hg :=
  (eq_inverse_of_isInverseFun _
    (isInverseFun_comp (isInverseFun_inverse f hf) (isInverseFun_inverse g hg))).symm

/-- Let `f : A → B`. A function `g : B → A` is a left inverse of `f` if `g ∘ f = id_A`. -/
@[book "def:left-inverse"]
def IsLeftInverse (g : β → α) (f : α → β) : Prop :=
  g ∘ f = id

/-- Let `f : A → B`. A function `h : B → A` is a right inverse of `f` if `f ∘ h = id_B`. -/
@[book "def:left-inverse"]
def IsRightInverse (h : β → α) (f : α → β) : Prop :=
  f ∘ h = id

theorem isLeftInverse_iff (g : β → α) (f : α → β) :
    IsLeftInverse g f ↔ Function.LeftInverse g f := by
  simp only [IsLeftInverse, funext_iff, Function.comp_apply, id_eq]
  rfl

theorem isRightInverse_iff (h : β → α) (f : α → β) :
    IsRightInverse h f ↔ Function.RightInverse h f := by
  simp only [IsRightInverse, funext_iff, Function.comp_apply, id_eq]
  rfl

/-- One-sided inverses. Let `f : A → B`.

1. If `f` has a left inverse, then `f` is injective.
2. If `f` has a right inverse, then `f` is surjective. -/
@[book "prop:left-inverse-injective"]
theorem one_sided_inverses (f : α → β) :
    ((∃ g, IsLeftInverse g f) → Function.Injective f) ∧
      ((∃ h, IsRightInverse h f) → Function.Surjective f) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ((isLeftInverse_iff g f).1 hg).injective
  · rintro ⟨h, hh⟩
    exact ((isRightInverse_iff h f).1 hh).surjective

/-! ### Sequences and counting -/

/-- A sequence in a set `A` is a function `a : ℕ → A`. We write `a_n` for the value `a(n)`, the
term with index `n`. -/
@[book "def:sequence"]
abbrev Sequence (α : Type*) :=
  ℕ → α

/-- If `|A| = m` and `|B| = n`, then there are `n ^ m` functions from `A` to `B`.

In Lean: `A` and `B` are finite types, and the count is Mathlib's `Fintype.card_fun`. -/
@[book "prop:fun-count-functions"]
theorem card_functions [Fintype α] [DecidableEq α] [Fintype β] {m n : ℕ}
    (hA : Fintype.card α = m) (hB : Fintype.card β = n) : Fintype.card (α → β) = n ^ m := by
  rw [Fintype.card_fun, hA, hB]

end Math3.F1
