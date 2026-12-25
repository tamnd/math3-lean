/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Math3.Core

/-!
# G13 Schemes, Chapter 8: quasi-coherent sheaves

This file states the chapter on sheaves of modules and quasi-coherent sheaves. It covers:

* sheaves of modules on a scheme and their abelian category;
* the pullback and its adjunction with the direct image, and the pullback of a composite;
* the sheaf `M^~` of a module, its sections and the functor `M ↦ M^~`;
* quasi-coherent sheaves and the equivalence with modules on an affine scheme;
* closed subschemes from quasi-coherent sheaves of ideals;
* the support of a sheaf of modules.

Not stated here: the tensor product and the sheaf of homomorphisms, locally free sheaves, the
rules for `M^~` and for locally free modules, the global presentation, the sections over a
basic open set, exact sequences of sections, the operations with quasi-coherent sheaves, direct
images, sheaves of finite type and coherent sheaves, the extension of sections and of coherent
sheaves, sheaves of ideals as such, the relative spectrum, the fibre and the rank, Nakayama's
lemma for sheaves, the rank on closed sets, the sheaves on `ℙⁿ` and their twists and sections,
globally generated sheaves and Serre's theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

/-- **Sheaf of modules.** Let $X$ be a ringed space. A **sheaf of modules** on $X$, or an
$\mathcal{O}_X$-*module*, is a sheaf $\mathcal{F}$ of abelian groups together with the
structure of an $\mathcal{O}_X(U)$-module on $\mathcal{F}(U)$ for each open set $U$, such that
$(as)|_V = a|_V \, s|_V$. A *morphism* of $\mathcal{O}_X$-modules is a morphism of sheaves such
that each $\varphi_U$ is $\mathcal{O}_X(U)$-linear.

In Lean: Mathlib's category `X.Modules` of sheaves of modules over the sheaf of rings of a scheme
`X`.

Partial: Ringed spaces that are not schemes and the submodules are left out. -/
@[book "def:qcoh-module"]
abbrev ModulesBook (X : Scheme.{u}) : Type (u + 1) := X.Modules

/-- **Kernels, cokernels, exact sequences.** Let $X$ be a ringed space. The kernel, the image
and the cokernel of a morphism of $\mathcal{O}_X$-modules are $\mathcal{O}_X$-modules. The
$\mathcal{O}_X$-modules form an abelian category. A sequence of $\mathcal{O}_X$-modules is
exact exactly when the sequences of the stalks at all points are exact.

In Lean: Mathlib's instance `Abelian X.Modules`.

Partial: Ringed spaces that are not schemes and the test with the stalks are left out. -/
@[book "prop:qcoh-abelian"]
theorem qcoh_abelian (X : Scheme.{u}) : Nonempty (Abelian X.Modules) :=
  ⟨inferInstance⟩

/-- **Pullback.** The **pullback of a sheaf of modules** $\mathcal{G}$ on $Y$ under
$f : X \to Y$ is the $\mathcal{O}_X$-module
$f^\ast \mathcal{G} = \mathcal{O}_X \otimes_{f^{-1}\mathcal{O}_Y} f^{-1}\mathcal{G}$.

In Lean: Mathlib's functor `Scheme.Modules.pullback f`, which is defined as the left adjoint of
the direct image, not by the formula. -/
@[book "def:qcoh-pullback"]
noncomputable abbrev pullbackBook {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Modules ⥤ X.Modules :=
  Scheme.Modules.pullback f

/-- **Pullback and direct image.** Let $f : X \to Y$ be a morphism of ringed spaces,
$\mathcal{F}$ an $\mathcal{O}_X$-module and $\mathcal{G}$ an $\mathcal{O}_Y$-module. There is a
bijection, natural in $\mathcal{F}$ and $\mathcal{G}$,
$\operatorname{Hom}_{\mathcal{O}_X}(f^\ast \mathcal{G}, \mathcal{F}) \cong
\operatorname{Hom}_{\mathcal{O}_Y}(\mathcal{G}, f_\ast \mathcal{F})$. It sends $\varphi$ to the
morphism $t \mapsto \varphi(f^\ast t)$.

In Lean: Mathlib's adjunction `Scheme.Modules.pullbackPushforwardAdjunction`.

Partial: Ringed spaces that are not schemes and the formula for the bijection are left out. -/
@[book "prop:qcoh-adjunction"]
theorem qcoh_adjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Nonempty (Scheme.Modules.pullback f ⊣ Scheme.Modules.pushforward f) :=
  ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩

/-- **Rules for the pullback.** Let $f : X \to Y$ be a morphism of ringed spaces. (1)
$f^\ast \mathcal{O}_Y = \mathcal{O}_X$. The functor $f^\ast$ keeps cokernels and direct sums.
(2) $f^\ast(\mathcal{G} \otimes \mathcal{G}') \cong f^\ast\mathcal{G} \otimes
f^\ast\mathcal{G}'$, and $(g \circ f)^\ast \cong f^\ast g^\ast$ for $g : Y \to Z$. (3) If
$\mathcal{G}$ is locally free of rank $r$, then so is $f^\ast\mathcal{G}$.

In Lean: Mathlib's `Scheme.Modules.pullbackComp`, and the colimits that a left adjoint keeps.

Partial: The equality $f^\ast {O}_Y = {O}_X$, the tensor product in part (2) and part (3) are
left out. The statement is for schemes. -/
@[book "prop:qcoh-pullback-rules"]
theorem qcoh_pullback_rules {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback (f ≫ g)) ∧
    Limits.PreservesColimitsOfSize.{u, u} (Scheme.Modules.pullback f) :=
  ⟨⟨Scheme.Modules.pullbackComp f g⟩,
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits⟩

section

variable {R : CommRingCat.{u}}

/-- **The sheaf of a module.** Let $M$ be a module over a ring $A$, and $X =
\operatorname{Spec} A$. (1) There is an $\mathcal{O}_X$-module $\widetilde{M}$ with
$\widetilde{M}(D(f)) = M_f$ for each $f \in A$. For $D(g) \subseteq D(f)$ the restriction is
the canonical map $M_f \to M_g$. (2) It is unique up to a unique isomorphism. (3)
$\Gamma(X, \widetilde{M}) = M$, and the stalk at a point $\mathfrak{p}$ is $M_{\mathfrak{p}}$.

In Lean: Mathlib's `tilde M`, the instance that the map `tilde.toOpen M (D(f))` is a localization at
`f`, and `tilde.isoTop`.

Partial: The uniqueness and the stalks are left out. -/
@[book "thm:qcoh-tilde"]
theorem qcoh_tilde (M : ModuleCat.{u} R) :
    (∀ f : R, IsLocalizedModule.Away f (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom) ∧
    Nonempty (M ≅ (modulesSpecToSheaf.obj (tilde M)).presheaf.obj (.op ⊤)) :=
  ⟨fun _ => inferInstance, ⟨tilde.isoTop M⟩⟩

/-- **Morphisms from the sheaf of a module.** Let $X = \operatorname{Spec} A$, let $M$ be an
$A$-module and $\mathcal{F}$ any $\mathcal{O}_X$-module. The map
$\operatorname{Hom}_{\mathcal{O}_X}(\widetilde{M}, \mathcal{F}) \to \operatorname{Hom}_A(M,
\Gamma(X, \mathcal{F}))$, $\varphi \mapsto \varphi_X$, is bijective. In particular
$\operatorname{Hom}_{\mathcal{O}_X}(\widetilde{M}, \widetilde{N}) = \operatorname{Hom}_A(M, N)$.

In Lean: Mathlib's adjunction `tilde.adjunction` of `M ↦ M^~` with the global sections, and
`tilde.fullyFaithfulFunctor`.

Partial: The adjunction is given only as an element of `Nonempty`, so it is not shown that its
bijection is the map `φ ↦ φ_X`. -/
@[book "prop:qcoh-tilde-functor"]
theorem qcoh_tilde_functor :
    Nonempty (tilde.functor R ⊣ moduleSpecΓFunctor) ∧
    Nonempty (tilde.functor R).FullyFaithful :=
  ⟨⟨tilde.adjunction⟩, ⟨tilde.fullyFaithfulFunctor⟩⟩

end

/-- **Quasi-coherent sheaf.** Let $X$ be a scheme. A **quasi-coherent sheaf** on $X$ is an
$\mathcal{O}_X$-module $\mathcal{F}$ with the following property. Each point has an open
neighbourhood $U$ with an exact sequence $\mathcal{O}_U^{(J)} \to \mathcal{O}_U^{(I)} \to
\mathcal{F}|_U \to 0$ for some sets $I$ and $J$.

In Lean: Mathlib's class `SheafOfModules.IsQuasicoherent`, which asks for such presentations on
the pieces of a cover. -/
@[book "def:qcoh-quasi-coherent"]
abbrev IsQuasicoherentBook {X : Scheme.{u}} (M : X.Modules) : Prop :=
  M.IsQuasicoherent

/-- **Quasi-coherent sheaves on affine schemes.** (1) Let $X = \operatorname{Spec} A$, and let
$\mathcal{F}$ be quasi-coherent on $X$. With $M = \Gamma(X, \mathcal{F})$ the canonical
morphism $\widetilde{M} \to \mathcal{F}$ is an isomorphism. (2) The functor $M \mapsto
\widetilde{M}$ is an equivalence between the $A$-modules and the quasi-coherent sheaves on
$\operatorname{Spec} A$. (3) An $\mathcal{O}_X$-module $\mathcal{F}$ on a scheme $X$ is
quasi-coherent exactly when for each affine open set $U$ and each $f \in \mathcal{O}_X(U)$ the
canonical map $\Gamma(U, \mathcal{F})_f \to \Gamma(U_f, \mathcal{F})$ is bijective.

In Lean: Mathlib's `isQuasicoherent_iff_isIso_fromTildeΓ` and `tildeEquiv`.

Partial: Part (3) is left out. -/
@[book "thm:qcoh-affine"]
theorem qcoh_affine (R : CommRingCat.{u}) :
    (∀ M : (Spec R).Modules, M.IsQuasicoherent ↔ IsIso M.fromTildeΓ) ∧
    Nonempty (ModuleCat.{u} R ≌
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory) :=
  ⟨isQuasicoherent_iff_isIso_fromTildeΓ, ⟨tildeEquiv⟩⟩

/-- **Closed subschemes and ideals.** Let $X$ be a scheme. The map $Z \mapsto \mathcal{I}_Z$ is
a bijection between the closed subschemes of $X$ and the quasi-coherent sheaves of ideals on
$X$. The set $Z$ consists of the points $x$ with $\mathcal{I}_{Z, x} \ne \mathcal{O}_{X, x}$.
Moreover $Z \subseteq Z'$ as subschemes exactly when $\mathcal{I}_{Z'} \subseteq
\mathcal{I}_Z$.

In Lean: Mathlib's quasi-coherent sheaves of ideals `X.IdealSheafData`, the closed immersion
`I.subschemeι`, its kernel `ker_subschemeι` and its image `range_subschemeι`. Partial: one
direction of the bijection, with the support as the image; the order is left out. -/
theorem qcoh_closed {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsClosedImmersion I.subschemeι ∧ I.subschemeι.ker = I ∧
      Set.range I.subschemeι = (I.support : Set X) :=
  ⟨inferInstance, I.ker_subschemeι, I.range_subschemeι⟩

/-- **Support of a sheaf.** The **support of a sheaf** $\mathcal{F}$ of modules is the set
$\operatorname{Supp}\mathcal{F}$ of the points $x$ with $\mathcal{F}_x \ne 0$.

In Lean: the points where the stalk of the underlying presheaf of abelian groups is
nontrivial. -/
@[book "def:qcoh-support"]
def supportBook {X : Scheme.{u}} (M : X.Modules) : Set X :=
  {x | Nontrivial (M.presheaf.stalk x)}

end Math3.G13
