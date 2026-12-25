/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Math3.Core

/-!
# A6 Chapter 2: Exact sequences

This module states and proves results of Chapter 2 of the volume A6.

* Commutative squares, the short five lemma and the five lemma.
* The snake lemma and the formula for its connecting map.
* Short exact sequences over a division ring split. Extensions of modules.
* The index of a map, and the orders in a short exact sequence of finite modules.
* Chain complexes, homology and the long exact sequence of homology.

Not stated here: the long alternating product of `lem:exsq-alternating-product` (only the
short exact case is stated), the exactness of the snake sequence at `ker a`, `ker b`,
`coker b` and `coker c`, the search steps of the algorithm `alg:exsq-snake`, and the five rows
of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function

section Diagrams

variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- **Definition (commutative diagram).** A diagram of modules and homomorphisms is a
commutative diagram when any two paths with the same start and the same end give the same
composite.

In Lean: the basic case of a square `A → B → D` and `A → C → D`, which commutes when
`g ∘ f = k ∘ h`. A larger diagram commutes when each of its squares does. -/
@[book "def:exsq-commutative-diagram"]
def SquareCommutesBook (f : A →ₗ[R] B) (g : B →ₗ[R] D) (h : A →ₗ[R] C) (k : C →ₗ[R] D) :
    Prop :=
  g ∘ₗ f = k ∘ₗ h

end Diagrams

section Five

variable {R : Type*} [Ring R]
  {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
  [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅] [Module R A₅]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
  [AddCommGroup B₄] [Module R B₄] [AddCommGroup B₅] [Module R B₅]

/-- **Theorem (the five lemma).** Let a commutative diagram of left `R`-modules with exact rows
`A_1 → A_2 → A_3 → A_4 → A_5` (maps `f_i`) and `B_1 → B_2 → B_3 → B_4 → B_5` (maps `g_i`) be
given, with the vertical maps `α, β, γ, δ, ε`. 1. If `β` and `δ` are one to one and `α` is onto,
then `γ` is one to one. 2. If `β` and `δ` are onto and `ε` is one to one, then `γ` is onto. So
if `α`, `β`, `δ` and `ε` are isomorphisms, then `γ` is an isomorphism.

In Lean: the two four lemmas of Mathlib for additive maps, applied to the additive maps of the
linear maps, so that `R` may be any ring. -/
@[book "thm:exsq-five"]
theorem five_book (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
    (α : A₁ →ₗ[R] B₁) (β : A₂ →ₗ[R] B₂) (γ : A₃ →ₗ[R] B₃) (δ : A₄ →ₗ[R] B₄) (ε : A₅ →ₗ[R] B₅)
    (hc₁ : g₁ ∘ₗ α = β ∘ₗ f₁) (hc₂ : g₂ ∘ₗ β = γ ∘ₗ f₂) (hc₃ : g₃ ∘ₗ γ = δ ∘ₗ f₃)
    (hc₄ : g₄ ∘ₗ δ = ε ∘ₗ f₄)
    (hf₁ : Exact f₁ f₂) (hf₂ : Exact f₂ f₃) (hf₃ : Exact f₃ f₄)
    (hg₁ : Exact g₁ g₂) (hg₂ : Exact g₂ g₃) (hg₃ : Exact g₃ g₄) :
    (Injective β → Injective δ → Surjective α → Injective γ) ∧
    (Surjective β → Surjective δ → Injective ε → Surjective γ) := by
  refine ⟨fun hβ hδ hα => ?_, fun hβ hδ hε => ?_⟩
  · exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
      f₁.toAddMonoidHom f₂.toAddMonoidHom f₃.toAddMonoidHom g₁.toAddMonoidHom g₂.toAddMonoidHom
      g₃.toAddMonoidHom α.toAddMonoidHom β.toAddMonoidHom γ.toAddMonoidHom δ.toAddMonoidHom
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₁ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₂ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₃ x) hf₁ hf₂ hg₁ hα hβ hδ
  · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      f₂.toAddMonoidHom f₃.toAddMonoidHom f₄.toAddMonoidHom g₂.toAddMonoidHom g₃.toAddMonoidHom
      g₄.toAddMonoidHom β.toAddMonoidHom γ.toAddMonoidHom δ.toAddMonoidHom ε.toAddMonoidHom
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₂ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₃ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₄ x) hf₃ hg₂ hg₃ hβ hδ hε

/-- **Theorem (the five lemma), the closing sentence.** In the diagram of `five_book`, if `α`,
`β`, `δ` and `ε` are isomorphisms, then `γ` is an isomorphism. -/
@[book "thm:exsq-five"]
theorem five_iso_book (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄)
    (f₄ : A₄ →ₗ[R] A₅) (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄)
    (g₄ : B₄ →ₗ[R] B₅) (α : A₁ →ₗ[R] B₁) (β : A₂ →ₗ[R] B₂) (γ : A₃ →ₗ[R] B₃)
    (δ : A₄ →ₗ[R] B₄) (ε : A₅ →ₗ[R] B₅)
    (hc₁ : g₁ ∘ₗ α = β ∘ₗ f₁) (hc₂ : g₂ ∘ₗ β = γ ∘ₗ f₂) (hc₃ : g₃ ∘ₗ γ = δ ∘ₗ f₃)
    (hc₄ : g₄ ∘ₗ δ = ε ∘ₗ f₄)
    (hf₁ : Exact f₁ f₂) (hf₂ : Exact f₂ f₃) (hf₃ : Exact f₃ f₄)
    (hg₁ : Exact g₁ g₂) (hg₂ : Exact g₂ g₃) (hg₃ : Exact g₃ g₄) :
    Function.Bijective α → Function.Bijective β → Function.Bijective δ →
      Function.Bijective ε → Function.Bijective γ := fun hα hβ hδ hε =>
  have h := five_book f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α β γ δ ε hc₁ hc₂ hc₃ hc₄ hf₁ hf₂ hf₃ hg₁ hg₂ hg₃
  ⟨h.1 hβ.1 hδ.1 hα.2, h.2 hβ.2 hδ.2 hε.1⟩

variable {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']

/-- **Proposition (the short five lemma).** In a map of short exact sequences
`0 → A → B → C → 0` to `0 → A' → B' → C' → 0` with the vertical maps `a, b, c`, if `a` and `c`
are isomorphisms, then so is `b`.

In Lean: the five lemma `five_book` with the zero module at both ends. -/
@[book "prop:exsq-short-five"]
theorem short_five_book (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) (ha : Bijective a) (hc : Bijective c) :
    Bijective b := by
  have H := five_book (0 : PUnit.{1} →ₗ[R] A) f g (0 : C →ₗ[R] PUnit.{1})
    (0 : PUnit.{1} →ₗ[R] A') f' g' (0 : C' →ₗ[R] PUnit.{1})
    (0 : PUnit.{1} →ₗ[R] PUnit.{1}) a b c (0 : PUnit.{1} →ₗ[R] PUnit.{1})
    (by simp) h₁ h₂ (by simp)
    ((LinearMap.exact_zero_iff_injective _ f).mpr hf) hfg
    ((LinearMap.exact_zero_iff_surjective _ g).mpr hg)
    ((LinearMap.exact_zero_iff_injective _ f').mpr hf') hfg'
    ((LinearMap.exact_zero_iff_surjective _ g').mpr hg')
  exact ⟨H.1 ha.1 hc.1 (fun _ => ⟨0, Subsingleton.elim _ _⟩),
    H.2 ha.2 hc.2 (fun _ _ _ => Subsingleton.elim _ _)⟩

end Five

section Snake

variable {R : Type*} [CommRing R] {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

/-- The map `ker b → ker c` made by `g`. -/
def snakeKerMapBook (b : B →ₗ[R] B') (c : C →ₗ[R] C') (g : B →ₗ[R] C) (g' : B' →ₗ[R] C')
    (h₂ : g' ∘ₗ b = c ∘ₗ g) : LinearMap.ker b →ₗ[R] LinearMap.ker c :=
  g.restrict fun x hx => by
    simpa [LinearMap.mem_ker.mp hx] using (LinearMap.congr_fun h₂ x).symm

/-- The map `coker a → coker b` made by `f'`. -/
def snakeCokerMapBook (a : A →ₗ[R] A') (b : B →ₗ[R] B') (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) : (A' ⧸ LinearMap.range a) →ₗ[R] (B' ⧸ LinearMap.range b) :=
  (LinearMap.range a).mapQ (LinearMap.range b) f' fun _ hx => by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨f y, (LinearMap.congr_fun h₁ y).symm⟩)

/-- The connecting map `δ : ker c → coker a` of the snake lemma, Mathlib's `SnakeLemma.δ'`. -/
noncomputable def snakeDeltaBook (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) :
    LinearMap.ker c →ₗ[R] A' ⧸ LinearMap.range a :=
  SnakeLemma.δ' (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf) (g₁ := f')
    (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi)

/-- **Theorem (the snake lemma).** Let a commutative diagram of left `R`-modules with exact rows
`A → B → C → 0` (maps `f, g`) and `0 → A' → B' → C'` (maps `f', g'`) be given, with the vertical
maps `a, b, c`. There is a homomorphism `δ : ker c → coker a` such that
`ker a → ker b → ker c → coker a → coker b → coker c` (the maps `f`, `g`, `δ`, `f̄'`, `ḡ'`) is
exact. If `f` is one to one, so is `ker a → ker b`. If `g'` is onto, so is
`coker b → coker c`.

In Lean: over a commutative ring as in Mathlib's `SnakeLemma`. The map `δ = snakeDeltaBook` makes
the sequence exact at `ker c` and at `coker a`, the two places where `δ` enters.

Partial: Rings that are not commutative, the exactness at the other places and the two last
claims are left out. -/
@[book "thm:exsq-snake"]
theorem snake_book (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) :
    Exact (snakeKerMapBook b c g g' h₂) (snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂) ∧
      Exact (snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂)
        (snakeCokerMapBook a b f f' h₁) := by
  refine ⟨?_, ?_⟩
  · exact SnakeLemma.exact_δ'_right (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf)
      (g₁ := f') (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₂ := (LinearMap.ker b).subtype)
      (hι₂ := LinearMap.exact_subtype_ker_map b) (ι₃ := (LinearMap.ker c).subtype)
      (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
      (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi)
      (F := snakeKerMapBook b c g g' h₂) (hF := LinearMap.ext fun _ => rfl)
      (h := Subtype.val_injective)
  · exact SnakeLemma.exact_δ'_left (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf)
      (g₁ := f') (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
      (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
      (hπ₁ := LinearMap.exact_map_mkQ_range a) (π₂ := (LinearMap.range b).mkQ)
      (hπ₂ := LinearMap.exact_map_mkQ_range b) (hf₂ := hg) (hg₁ := hi)
      (G := snakeCokerMapBook a b f f' h₁) (hF := LinearMap.ext fun _ => rfl)
      (h := Submodule.mkQ_surjective _)

/-- **Algorithm (the snake of finite abelian groups).** Input: finite abelian groups
`A, B, C, A', B', C'`, written as sums of cyclic groups, and the homomorphisms of a map of short
exact sequences, each given by the images of the generators. Output: the six terms of the snake
sequence and the map `δ`. 1. Check that the rows are short exact and that the squares commute.
2. List the kernels of `a`, `b`, `c` by testing each element, and list the cokernels by the
least element of each coset of the image. 3. For each `z ∈ ker c`, search `B` for `y` with
`g(y) = z`, and search `A'` for `x` with `f'(x) = b(y)`. Let `δ(z)` be the least element of
`x + im a`. 4. Check exactness at each of the six terms.

In Lean: step 3 is the formula for `δ`: if `g y = z` and `f' x = b y`, then `δ z` is the class of
`x` in `coker a` (Mathlib's `SnakeLemma.δ'_eq`).

Partial: The search steps and the checks are left out. -/
@[book "alg:exsq-snake"]
theorem snakeDeltaBook_eq (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) (z : LinearMap.ker c) (y : B)
    (hy : g y = z) (x : A') (hx : f' x = b y) :
    snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂ z = Submodule.Quotient.mk x :=
  SnakeLemma.δ'_eq (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf) (g₁ := f')
    (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi) (x := z) (y := y)
    (hy := hy) (z := x) (hz := hx)

end Snake

section Split

variable {D N M P : Type*} [DivisionRing D] [AddCommGroup N] [Module D N] [AddCommGroup M]
  [Module D M] [AddCommGroup P] [Module D P]

/-- **Proposition (sequences over a division ring split).** Let `D` be a division ring. Every
short exact sequence `0 → N → M → P → 0` of left `D`-modules splits.

In Lean: there is a linear equivalence `M ≃ N × P` that turns `f` into the inclusion of `N` and
`g` into the projection to `P`. The proof takes a left inverse of `f`
(`LinearMap.exists_leftInverse_of_injective`) and uses the splitting lemma
`Function.Exact.split_tfae`. -/
@[book "prop:exsq-division-ring-splits"]
theorem division_ring_splits_book (f : N →ₗ[D] M) (g : M →ₗ[D] P) (h : Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    ∃ e : M ≃ₗ[D] N × P, f = e.symm ∘ₗ LinearMap.inl D N P ∧ g = LinearMap.snd D N P ∘ₗ e :=
  ((h.split_tfae hf hg).out 2 3).mp
    (f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf))

end Split

section Extensions

variable {R : Type*} [Ring R]

/-- **Definition (extension of modules).** Let `A` and `C` be left `R`-modules. An extension of
modules of `C` by `A` is a short exact sequence `0 → A → E → C → 0` (maps `f, g`). Two
extensions `E` and `E'` of `C` by `A` are equivalent if there is a homomorphism `φ : E → E'`
with `φ f = f'` and `g' φ = g`.

In Lean: the structure `ExtensionBook R A E C` holds `f`, `g` and the three conditions of a
short exact sequence. The relation `ExtensionBook.Equiv` is the equivalence of extensions. -/
@[book "def:exsq-module-extension"]
structure ExtensionBook (R A E C : Type*) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup E] [Module R E] [AddCommGroup C] [Module R C] where
  /-- The map `A → E`. -/
  f : A →ₗ[R] E
  /-- The map `E → C`. -/
  g : E →ₗ[R] C
  injective : Injective f
  surjective : Surjective g
  exact : Exact f g

/-- Two extensions of `C` by `A` are equivalent when a map `φ : E → E'` has `φ f = f'` and
`g' φ = g`. -/
def ExtensionBook.Equiv {A E E' C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup E]
    [Module R E] [AddCommGroup E'] [Module R E'] [AddCommGroup C] [Module R C]
    (X : ExtensionBook R A E C) (Y : ExtensionBook R A E' C) : Prop :=
  ∃ φ : E →ₗ[R] E', φ ∘ₗ X.f = Y.f ∧ Y.g ∘ₗ φ = X.g

end Extensions

section Index

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **Definition (index of a map).** Let `f : M → N` be a homomorphism of modules whose kernel
and cokernel are finite. The index of a map `f` is the rational number
`i(f) = |coker f| / |ker f|`.

In Lean: `Nat.card (N ⧸ range f) / Nat.card (ker f)` in `ℚ`. -/
@[book "def:exsq-index"]
noncomputable def IndexBook (f : M →ₗ[R] N) : ℚ :=
  (Nat.card (N ⧸ LinearMap.range f) : ℚ) / Nat.card (LinearMap.ker f)

/-- **Lemma (alternating product of orders).** Let `0 → A_1 → A_2 → ⋯ → A_k → 0` be an exact
sequence of finite modules. Then `|A_1| |A_2|⁻¹ |A_3| ⋯ |A_k|^{(-1)^{k+1}} = 1`.

In Lean: a partial tie. The short exact case `k = 3`, in the form `|A_2| = |A_1| |A_3|`. The
sequences of other lengths are not stated. -/
theorem alternating_product_book {P : Type*} [AddCommGroup P] [Module R P] (f : M →ₗ[R] N)
    (g : N →ₗ[R] P) (h : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Nat.card N = Nat.card M * Nat.card P := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range f),
    Nat.card_congr (h.linearEquivOfSurjective hg).toEquiv,
    ← Nat.card_congr (LinearEquiv.ofInjective f hf).toEquiv]

theorem indexBook_eq [Finite M] [Finite N] (f : M →ₗ[R] N) :
    IndexBook f = (Nat.card N : ℚ) / Nat.card M := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  have h3 : Nat.card (M ⧸ LinearMap.ker f) = Nat.card (LinearMap.range f) :=
    Nat.card_congr f.quotKerEquivRange.toEquiv
  have hr : (Nat.card (LinearMap.range f) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [IndexBook, h2, h1, h3, Nat.cast_mul, Nat.cast_mul,
    mul_comm (Nat.card (LinearMap.ker f) : ℚ), mul_div_mul_left _ _ hr]

/-- **Proposition (index on finite modules).** Let `f : M → N` be a homomorphism of finite
modules. Then `i(f) = |N| / |M|`. In particular every endomorphism of a finite module has
index `1`.

In Lean: both claims, from `|M| = |ker f| |im f|` and `|N| = |im f| |coker f|`. -/
@[book "prop:exsq-index-endomorphism"]
theorem index_endomorphism_book [Finite M] [Finite N] (f : M →ₗ[R] N) :
    IndexBook f = (Nat.card N : ℚ) / Nat.card M ∧ ∀ e : M →ₗ[R] M, IndexBook e = 1 := by
  refine ⟨indexBook_eq f, fun e => ?_⟩
  rw [indexBook_eq e, div_self]
  exact_mod_cast Nat.card_pos.ne'

end Index

section Homology

open CategoryTheory

universe u v

/-- **Definition (chain complex and homology).** A chain complex `C` of left `R`-modules is a
sequence of modules and homomorphisms `⋯ → C_{k+1} → C_k → C_{k-1} → ⋯` (maps `d_k`) with
`d_k d_{k+1} = 0` for every `k`. The maps `d_k` are the boundary maps. Since
`im d_{k+1} ⊆ ker d_k`, we can form the quotient `H_k(C) = ker d_k / im d_{k+1}`, the homology
of a complex `C` in degree `k`. A chain map `f : A → B` of complexes is a family of
homomorphisms `f_k : A_k → B_k` with `d_k f_k = f_{k-1} d_k` for every `k`.

In Lean: Mathlib's `ChainComplex (ModuleCat R) ℤ`. Its maps satisfy `C.d_comp_d`, the homology
is `ChainComplexBook.homologyBook` (Mathlib's `HomologicalComplex.homology`), and the chain maps
are the morphisms of complexes. -/
@[book "def:exsq-chain-complex"]
abbrev ChainComplexBook (R : Type u) [Ring R] := ChainComplex (ModuleCat.{v} R) ℤ

/-- The homology of a chain complex in degree `k`. -/
noncomputable abbrev ChainComplexBook.homologyBook {R : Type u} [Ring R]
    (C : ChainComplexBook.{u, v} R) (k : ℤ) : ModuleCat.{v} R :=
  C.homology k

/-- **Theorem (the long exact sequence of homology).** A short exact sequence of complexes
`0 → A → B → C → 0` (maps `f, g`) gives an exact sequence
`⋯ → H_k(A) → H_k(B) → H_k(C) → H_{k-1}(A) → H_{k-1}(B) → H_{k-1}(C) → ⋯`, where the map
`H_k(C) → H_{k-1}(A)` is `δ` and the unnamed maps are `H(f)` and `H(g)`.

In Lean: for complexes in an abelian category (such as `ModuleCat R`), Mathlib's connecting
map `hS.δ i j hij` makes the sequence exact at `H_i(B)`, at `H_i(C)` and at `H_j(A)`, where
`j` is the degree after `i`. -/
@[book "thm:exsq-long-exact"]
theorem long_exact_book {C ι : Type*} [Category C] [Abelian C] {c : ComplexShape ι}
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (i j : ι)
    (hij : c.Rel i j) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f i)
      (HomologicalComplex.homologyMap S.g i) (by rw [← HomologicalComplex.homologyMap_comp,
        S.zero, HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ (hS.comp_δ i j hij)).Exact ∧
    (ShortComplex.mk _ _ (hS.δ_comp i j hij)).Exact :=
  ⟨hS.homology_exact₂ i, hS.homology_exact₃ i j hij, hS.homology_exact₁ i j hij⟩

end Homology

end Math3.A6
