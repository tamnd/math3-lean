/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Flat.Tensor
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 5: Ext and Tor

This file states the chapter on the functors Ext and Tor. It covers:

* the functor Tor and flatness by injectivity on ideals;
* the functor Ext and the projective dimension by the vanishing of Ext;
* the class of an extension and its naturality.

Not stated here: the balance of Tor and of Ext, Tor of abelian groups, Ext over a principal
ideal domain, the extension of the rationals by the integers, the class by a resolution, the
bijection between extensions and Ext, the Baer sum, Yoneda extensions and the Yoneda product,
the Koszul complex, the global dimension, Auslander's test, polynomial rings and Morita
invariance, graded resolutions and Hilbert's syzygy theorem, the Künneth theorem and the
universal coefficients. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe w v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

/-- **Tor functor.** Let $M$ be a right $R$-module and $N$ a left $R$-module. The Tor functor
of degree $i$ is the left derived functor of $M \otimes_R -$:
$\operatorname{Tor}_i^R(M, N) = L_i(M \otimes_R -)(N) = H_i(M \otimes_R Q)$, where $Q \to N$
is a projective resolution.

In Lean: Mathlib's `CategoryTheory.Tor` for a monoidal abelian category, here the category of
modules over a commutative ring $R$. Partial: the ring is commutative. -/
@[book "def:exto-tor"]
noncomputable abbrev TorBook (R : Type u) [CommRing R] (i : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  Tor (ModuleCat.{u} R) i

/-- **Flatness by Tor.** For a left $R$-module $N$ the following are equivalent. (1) $N$ is
flat. (4) The map $I \otimes_R N \to N$, $r \otimes n \mapsto rn$, is injective for every
finitely generated right ideal $I$.

In Lean: Mathlib's `Module.Flat.iff_rTensor_injective`, with the map
$I \otimes_R N \to R \otimes_R N$. Partial: the ring is commutative, and the conditions (2) and
(3) with Tor are left out. -/
@[book "thm:exto-flat"]
theorem exto_flat (R : Type u) [CommRing R] (N : Type v) [AddCommGroup N] [Module R N] :
    Module.Flat R N ↔
      ∀ ⦃I : Ideal R⦄, I.FG → Function.Injective (LinearMap.rTensor N I.subtype) :=
  Module.Flat.iff_rTensor_injective

/-- **Ext functor.** The Ext functor of degree $i$ is the right derived functor of
$\operatorname{Hom}(M, -)$: $\operatorname{Ext}^i(M, N) = R^i\operatorname{Hom}(M, -)(N) =
H^i(\operatorname{Hom}(M, I))$, where $N \to I$ is an injective resolution.

In Lean: Mathlib's `Abelian.Ext M N i`, defined by the morphisms $M \to N[i]$ in the derived
category; this agrees with the book by the balance of Ext. -/
@[book "def:exto-ext"]
abbrev ExtBook [Abelian V] [HasExt.{w} V] (M N : V) (i : ℕ) : Type w :=
  Abelian.Ext M N i

/-- **Dimension and the vanishing of Ext.** Let $M$ be a module and $n \geq 0$. (1)
$\operatorname{pd} M \leq n$ exactly when $\operatorname{Ext}^{n+1}(M, X) = 0$ for all modules
$X$. Then $\operatorname{Ext}^i(M, X) = 0$ for all $i > n$.

In Lean: Mathlib's `hasProjectiveDimensionLT_iff`, in any abelian category. Mathlib defines
$\operatorname{pd} M \leq n$ by the vanishing of $\operatorname{Ext}^i(M, -)$ for all $i > n$.
Partial: the test by the single degree $n + 1$ and part (2) are left out. -/
@[book "prop:exto-dimension"]
theorem exto_dimension [Abelian V] [HasExt.{w} V] (M : V) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔
      ∀ (i : ℕ) (_ : n + 1 ≤ i) ⦃X : V⦄ (e : Abelian.Ext M X i), e = 0 :=
  hasProjectiveDimensionLT_iff M (n + 1)

/-- **Class of an extension.** The class of the extension $\xi$ is
$c(\xi) = \delta(1_A) \in \operatorname{Ext}^1(A, B)$.

In Lean: Mathlib's `ShortComplex.ShortExact.extClass` for a short exact sequence
$0 \to B \to E \to A \to 0$. -/
@[book "def:exto-class"]
noncomputable abbrev ExtClassBook [Abelian V] [HasExt.{w} V] {S : ShortComplex V}
    (hS : S.ShortExact) : Abelian.Ext S.X₃ S.X₁ 1 :=
  hS.extClass

/-- **Morphisms of extensions.** Let $(b, e, a)$ be a morphism from an extension $\xi$ of $A$
by $B$ to an extension $\xi'$ of $A'$ by $B'$. Then $b_\ast c(\xi) = a^\ast c(\xi')$ in
$\operatorname{Ext}^1(A, B')$.

In Lean: Mathlib's `ShortComplex.ShortExact.extClass_naturality`, where `Ext.comp` writes the
composites from left to right. Partial: the extensions $b_\ast\xi$ and $a^\ast\xi$ are left
out. -/
@[book "prop:exto-morphism"]
theorem exto_morphism [Abelian V] [HasExt.{w} V] {S₁ S₂ : ShortComplex V}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    h₁.extClass.comp (Abelian.Ext.mk₀ f.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ f.τ₃).comp h₂.extClass (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality h₁ h₂ f

end Math3.A10
