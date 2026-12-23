/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.MayerVietoris
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 4: derived functors

This file states the chapter on right and left derived functors and sheaf cohomology. It covers:

* the right and the left derived functors, and their vanishing on injective objects;
* the Mittag-Leffler condition;
* sheaf cohomology, flasque sheaves and flasque kernels;
* the Mayer-Vietoris sequence for two open sets.

Not stated here: the long exact sequence of derived functors, delta functors, effaceable
functors and universality, acyclic objects and dimension shifting, acyclic resolutions,
composition with an exact functor, the derived functors of the limit of a tower and the Milnor
sequence, the pullback of classes, local vanishing, the acyclicity of flasque sheaves, closed
subsets, finite spaces, the interval and the circle. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe w v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V] {W : Type*} [Category W]

/-- **Right derived functor.** For each object $A$ of $\mathcal{A}$ choose an injective
resolution $A \to I$. The right derived functor of $F$ of degree $i$ has the value
$R^iF(A) = H^i(F(I))$, and it sends $a\colon A \to A'$ to $H^i(F(\tilde a))$, where
$\tilde a\colon I \to I'$ is a lift of $a$ to the chosen resolutions.

In Lean: Mathlib's `Functor.rightDerived`, built from the chosen injective resolutions. -/
@[book "def:drvf-right"]
noncomputable abbrev RightDerivedBook [Abelian V] [HasInjectiveResolutions V] [Abelian W]
    (F : V ⥤ W) [F.Additive] (i : ℕ) : V ⥤ W :=
  F.rightDerived i

/-- **Left derived functor.** Let $\mathcal{A}$ have enough projectives. The left derived
functor of $F$ of degree $i$ has the value $L_iF(A) = H_i(F(P))$, where $P \to A$ is a chosen
projective resolution, and it sends $a$ to $H_i(F(\tilde a))$ for a lift
$\tilde a\colon P \to P'$.

In Lean: Mathlib's `Functor.leftDerived`, built from the chosen projective resolutions. -/
@[book "def:drvf-left"]
noncomputable abbrev LeftDerivedBook [Abelian V] [HasProjectiveResolutions V] [Abelian W]
    (F : V ⥤ W) [F.Additive] (i : ℕ) : V ⥤ W :=
  F.leftDerived i

/-- **Independence of the resolution.** Let $F\colon \mathcal{A} \to \mathcal{B}$ be additive,
and let $\mathcal{A}$ have enough injectives. (3) If $A$ is injective, then $R^iF(A) = 0$ for
all $i > 0$. (4) A natural transformation $F \to G$ induces natural transformations
$R^iF \to R^iG$.

In Lean: Mathlib's `Functor.isZero_rightDerived_obj_injective_succ` and
`NatTrans.rightDerived`. Partial: parts (1) and (2) are left out; the isomorphism
$R^0F \cong F$ is the Lean exercise of this chapter. -/
theorem drvf_independent [Abelian V] [HasInjectiveResolutions V] [Abelian W] (F G : V ⥤ W)
    [F.Additive] [G.Additive] :
    (∀ (A : V) [Injective A] (i : ℕ), IsZero ((F.rightDerived (i + 1)).obj A)) ∧
    ∀ (_ : F ⟶ G) (i : ℕ), Nonempty (F.rightDerived i ⟶ G.rightDerived i) :=
  ⟨fun A _ i => F.isZero_rightDerived_obj_injective_succ i A,
    fun α i => ⟨NatTrans.rightDerived α i⟩⟩

/-- **Mittag-Leffler condition.** A tower $M$ satisfies the Mittag-Leffler condition when for
each $n$ there is an $m \geq n$ such that $M_k \to M_n$ and $M_m \to M_n$ have the same image
for all $k \geq m$.

In Lean: Mathlib's `Functor.IsMittagLeffler` for a functor from a cofiltered category to types, here
for a tower indexed by `ℕᵒᵖ`. It asks for the inclusion of the images, which for a tower is the same
condition.

Partial: The module structure of the tower is left out. The condition is stated for a tower of
sets. -/
@[book "def:drvf-mittag-leffler"]
abbrev IsMittagLefflerBook (M : ℕᵒᵖ ⥤ Type u) : Prop :=
  M.IsMittagLeffler

/-- **Sheaf cohomology.** The sheaf cohomology of a space $X$ with values in a sheaf
$\mathcal{F}$ of abelian groups is $H^i(X, \mathcal{F}) = R^i\Gamma(X, -)(\mathcal{F})$.

In Lean: Mathlib's `Sheaf.H`, defined as the group
$\operatorname{Ext}^i(\underline{\mathbb{Z}}, \mathcal{F})$ in the category of sheaves on the
site of open sets, which is $R^i\Gamma(X, \mathcal{F})$. -/
@[book "def:drvf-sheaf-cohomology"]
abbrev SheafCohomologyBook {X : Type u} [TopologicalSpace X]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (i : ℕ) :
    Type w :=
  F.H i

/-- **Flasque sheaf.** A sheaf $\mathcal{F}$ on $X$ is flasque when the restriction
$\mathcal{F}(X) \to \mathcal{F}(U)$ is onto for every open set $U \subseteq X$.

In Lean: Mathlib's class `TopCat.Sheaf.IsFlasque`, which asks that every restriction
$\mathcal{F}(V) \to \mathcal{F}(U)$ is epi; this is the same condition. -/
@[book "def:drvf-flasque"]
abbrev IsFlasqueBook {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Prop :=
  F.IsFlasque

/-- **Flasque kernels.** Let $0 \to \mathcal{F} \to \mathcal{G} \xrightarrow{p} \mathcal{H}
\to 0$ be an exact sequence of sheaves on $X$ with $\mathcal{F}$ flasque. (1) For each open set
$U$ the map $\mathcal{G}(U) \to \mathcal{H}(U)$ is onto. (2) If $\mathcal{G}$ is flasque, then
$\mathcal{H}$ is flasque.

In Lean: Mathlib's `TopCat.Sheaf.IsFlasque.epi_of_shortExact` and
`TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂`.

Partial: Part (3), that injective sheaves are flasque, is left out. -/
@[book "lem:drvf-flasque-sequence"]
theorem drvf_flasque_sequence {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) [S.X₁.IsFlasque] :
    (∀ U : TopologicalSpace.Opens X, Epi (S.g.1.app (Opposite.op U))) ∧
    (S.X₂.IsFlasque → S.X₃.IsFlasque) :=
  ⟨fun _ => TopCat.Sheaf.IsFlasque.epi_of_shortExact hS,
    fun _ => TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS⟩

/-- **Mayer-Vietoris for two open sets.** Let $X = U \cup V$ with $U$ and $V$ open, and let
$\mathcal{F}$ be a sheaf of abelian groups on $X$. There is a long exact sequence
$\cdots \to H^i(X, \mathcal{F}) \to H^i(U, \mathcal{F}) \oplus H^i(V, \mathcal{F}) \to
H^i(U \cap V, \mathcal{F}) \xrightarrow{\delta} H^{i+1}(X, \mathcal{F}) \to \cdots$.

In Lean: Mathlib's `GrothendieckTopology.MayerVietorisSquare.sequence_exact` for the square
`Opens.mayerVietorisSquare U V`, with the space replaced by $U \cup V$.

Partial: The formulas for the maps are left out. -/
@[book "thm:drvf-mayer-vietoris"]
theorem drvf_mayer_vietoris {X : Type u} [TopologicalSpace X]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (U V : TopologicalSpace.Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    ((Opens.mayerVietorisSquare U V).sequence F n₀ n₁ h).Exact :=
  (Opens.mayerVietorisSquare U V).sequence_exact F n₀ n₁ h

end Math3.A10
