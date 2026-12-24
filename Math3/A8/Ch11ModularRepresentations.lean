/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 11: modular representations

This file states the chapter on representations in characteristic `p`. It covers:

* `p`-regular elements and classes;
* Brauer characters and the reduction of a representation modulo `p`;
* the blocks of a group algebra.

Not stated here: the modules of `C_p` in characteristic `p`, groups of order a power of `p`,
Brauer's count of simple modules, the Brauer character of a reduction, the theorem of Brauer and
Nesbitt, the basis of Brauer characters, the decomposition matrix, the small decomposition
matrices, the coprime case, the Cartan matrix, Brauer reciprocity and the blocks of defect zero.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A8

/-- **p-regular elements.** Let $p$ be a prime. An element $g \in G$ is a p-regular element if $p$
does not divide its order. A class is $p$-regular if its elements are.

In Lean: `IsPRegularBook p g` for the element, and `IsPRegularClassBook p c` for the class. -/
@[book "def:modr-p-regular"]
def IsPRegularBook {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ¬ p ∣ orderOf g

/-- A `p`-regular class: each element of the class is `p`-regular. -/
def IsPRegularClassBook {G : Type*} [Group G] (p : ℕ) (c : ConjClasses G) : Prop :=
  ∀ g : G, ConjClasses.mk g = c → IsPRegularBook p g

/-- **Brauer character.** The Brauer character of $V$ is the function
$\varphi_V(g) = \iota(\lambda_1) + \dots + \iota(\lambda_d)$ on the $p$-regular elements of $G$.

In Lean: $\lambda_1, \dots, \lambda_d$ are the roots in `k` of the characteristic polynomial of
`ρ g`, with multiplicity, and `ι` is the map of the book from the roots of unity of order prime
to `p` in `k` to those in `ℂ`. It is a parameter here. -/
@[book "def:modr-brauer-character"]
noncomputable def brauerCharacterBook {G k V : Type*} [Group G] [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (p : ℕ) (ι : k → ℂ) (ρ : Representation k G V)
    (g : {g : G // IsPRegularBook p g}) : ℂ :=
  ((LinearMap.charpoly (ρ g)).roots.map ι).sum

/-- **Reduction modulo p.** Let $\rho$ have its matrices in $\mathrm{GL}_d(R)$. Then
$\bar\rho = \theta \circ \rho: G \to \mathrm{GL}_d(F)$ is a reduction modulo p of a
representation $\rho$. Its module is $F^d$, or $k^d$ for $k \supseteq F$.

In Lean: `θ : R →+* F` is the map onto the residue field, and $\theta$ acts on matrices entry by
entry through Mathlib's `Matrix.GeneralLinearGroup.map`. -/
@[book "def:modr-reduction"]
def reductionBook {G R F : Type*} [Group G] [CommRing R] [CommRing F] {d : ℕ} (θ : R →+* F)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) R) : G →* Matrix.GeneralLinearGroup (Fin d) F :=
  (Matrix.GeneralLinearGroup.map θ).comp ρ

/-- A block idempotent $f$ of `k[G]`: a nonzero central idempotent that is not the sum of two
nonzero central idempotents with product `0`. -/
def IsBlockIdempotentBook {k G : Type*} [Field k] [Group G] (f : MonoidAlgebra k G) : Prop :=
  f * f = f ∧ f ≠ 0 ∧ (∀ x, f * x = x * f) ∧
    ∀ e₁ e₂ : MonoidAlgebra k G, (∀ x, e₁ * x = x * e₁) → (∀ x, e₂ * x = x * e₂) →
      e₁ * e₁ = e₁ → e₂ * e₂ = e₂ → e₁ * e₂ = 0 → f = e₁ + e₂ → e₁ = 0 ∨ e₂ = 0

/-- **Block.** The block of a group algebra $k[G]$ for $f_i$ is the two-sided ideal
$B_i = k[G]f_i$. Then $k[G] = B_1 \times \dots \times B_s$ as rings.

In Lean: the set `k[G] f` as a left ideal of `MonoidAlgebra k G`, for a block idempotent `f`.

Partial: The second sentence, that `k[G]` is the product of its blocks as a ring, is not proved
here. -/
@[book "def:modr-block"]
noncomputable def blockBook {k G : Type*} [Field k] [Group G] (f : MonoidAlgebra k G)
    (_hf : IsBlockIdempotentBook f) : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G) :=
  Submodule.span (MonoidAlgebra k G) {f}

end Math3.A8
