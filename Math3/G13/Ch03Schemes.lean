/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Sober
import Math3.Core

/-!
# G13 Schemes, Chapter 3: schemes and gluing

This file states the chapter on schemes, their points and their gluing. It covers:

* schemes and the basis of affine open sets;
* generic points of irreducible closed sets;
* points with values in a ring;
* the gluing of schemes;
* affine communication;
* reduced and integral schemes, and the function field;
* quasi-compact and quasi-separated schemes, the functions on $X_f$, and the criterion for
  affine schemes.

Not stated here: the two maps of a point, projective space over a ring with its functions, its
morphisms of unimodular vectors, its points over a local ring and over a finite ring, the three
properties of the examples, the test of quasi-separation on one cover, closed points, and
prevarieties. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace Math3.G13

/-- **Scheme.** A **scheme** is a locally ringed space $(X, \mathcal{O}_X)$ in which every point
has an open neighbourhood $U$ such that $(U, \mathcal{O}_X|_U)$ is an affine scheme. A
morphism of schemes is a morphism of locally ringed spaces.

In Lean: Mathlib's `AlgebraicGeometry.Scheme`. -/
@[book "def:schm-scheme"]
abbrev SchemeBook : Type (u + 1) :=
  Scheme.{u}

/-- **Affine open sets form a basis.** Let $X$ be a scheme. (1) The affine open sets are a basis
of the topology of $X$. (2) Every open subspace is a scheme. (3) Let $U$ and $V$ be affine open
sets and $x \in U \cap V$. There is an open set $W$ with $x \in W \subseteq U \cap V$ that is a
basic open set of $U$ and also a basic open set of $V$.

In Lean: `X.affineOpens` and Mathlib's `exists_basicOpen_le_affine_inter`. Part (2) is the
scheme `U.toScheme` of Mathlib with the open immersion `U.ι : U.toScheme ⟶ X`, whose image is
`U`. -/
@[book "prop:schm-basis"]
theorem schm_basis (X : Scheme.{u}) :
    Opens.IsBasis X.affineOpens ∧
      (∀ U : X.Opens, IsOpenImmersion U.ι ∧ Set.range U.ι = (U : Set X)) ∧
      ∀ U V : X.affineOpens, ∀ x ∈ (U : X.Opens) ⊓ V, ∃ (f : Γ(X, U)) (g : Γ(X, V)),
        X.basicOpen f = X.basicOpen g ∧ x ∈ X.basicOpen f :=
  ⟨X.isBasis_affineOpens, fun U => ⟨inferInstance, U.range_ι⟩,
    fun U V x hx => exists_basicOpen_le_affine_inter U.2 V.2 x hx⟩

/-- **Every irreducible closed set has one generic point.** Let $X$ be a scheme and
$Z \subseteq X$ an irreducible closed subset. There is exactly one point $\eta \in Z$ with
$\overline{\{\eta\}} = Z$. If $U$ is an affine open set that meets $Z$, then $\eta \in U$, and
$\eta$ is the generic point of $Z \cap U$.

In Lean: the space of a scheme is sober (`QuasiSober`) and $T_0$.

Partial: The statement on affine open sets is left out. -/
@[book "prop:schm-generic"]
theorem schm_generic (X : Scheme.{u}) (Z : Set X) (hc : IsClosed Z) (hi : IsIrreducible Z) :
    ∃! η : X, IsGenericPoint η Z := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hi hc
  exact ⟨η, hη, fun y hy => hy.eq hη⟩

/-- **Points with values in a ring.** Let $X$ be a scheme and $A$ a ring. An **A-valued point**
of $X$ is a morphism $\operatorname{Spec} A \to X$. We write $X(A)$ for the set of all of them.

In Lean: the type of morphisms `Spec A ⟶ X`. -/
@[book "def:schm-valued-point"]
abbrev ValuedPointBook (X : Scheme.{u}) (A : CommRingCat.{u}) : Type u :=
  Spec A ⟶ X

/-- **Gluing of schemes.** Let gluing data $(X_i, U_{ij}, \varphi_{ij})$ for schemes be given.
(1) There are a scheme $X$ and morphisms $\psi_i : X_i \to X$ such that each $\psi_i$ is an
isomorphism from $X_i$ to an open subscheme of $X$, and the sets $\psi_i(X_i)$ cover $X$. (2)
Morphisms from $X$ are the compatible families of morphisms from the $X_i$.

In Lean: Mathlib's `Scheme.GlueData` with the glued scheme `D.glued` and the maps `D.ι i`.

Partial: The overlaps, the uniqueness and part (2) are left out. -/
@[book "thm:schm-glue"]
theorem schm_glue (D : Scheme.GlueData.{u}) :
    (∀ i, IsOpenImmersion (D.ι i)) ∧ ∀ x : D.glued, ∃ (i : D.J) (y : D.U i), D.ι i y = x :=
  ⟨fun _ => inferInstance, D.ι_jointly_surjective⟩

/-- **Affine communication.** Let $P$ be a property with two conditions: (down) if $A$ has $P$,
then $A_f$ has $P$; (up) if $f_1, \dots, f_n$ generate the unit ideal of $A$ and all $A_{f_i}$
have $P$, then $A$ has $P$. Let $X$ have an affine open cover $X = \bigcup_i U_i$ such that all
$\mathcal{O}_X(U_i)$ have $P$. Then $\mathcal{O}_X(V)$ has $P$ for every affine open set $V$.

In Lean: Mathlib's `of_affine_open_cover`.

Here $P$ is a property of the affine open sets of `X`, and the ring $A_f$ is the ring of the
basic open set `X.affineBasicOpen f`. -/
@[book "lem:schm-communication"]
theorem schm_communication {X : Scheme.{u}} (P : X.affineOpens → Prop)
    (down : ∀ (U : X.affineOpens) (f : Γ(X, U)), P U → P (X.affineBasicOpen f))
    (up : ∀ (U : X.affineOpens) (s : Finset Γ(X, U)), Ideal.span (s : Set Γ(X, U)) = ⊤ →
      (∀ f : s, P (X.affineBasicOpen f.1)) → P U)
    {ι : Type*} (U : ι → X.affineOpens) (hU : (⨆ i, U i : X.Opens) = ⊤) (hP : ∀ i, P (U i))
    (V : X.affineOpens) : P V :=
  of_affine_open_cover U hU V down up hP

/-- **Reduced and Noetherian schemes.** A scheme $X$ is a **reduced scheme** if
$\mathcal{O}_X(U)$ is a reduced ring for every affine open set $U$. It is locally Noetherian if
these rings are Noetherian, and a **Noetherian scheme** if it is also quasi-compact.

In Lean: Mathlib's class `IsReduced`, which asks for reduced rings over all open sets; this is
equivalent. Mathlib has `IsLocallyNoetherian` and `IsNoetherian` too. -/
@[book "def:schm-reduced"]
abbrev IsReducedBook (X : Scheme.{u}) : Prop :=
  IsReduced X

/-- **Integral scheme.** A scheme $X$ is an **integral scheme** if it is nonempty and
$\mathcal{O}_X(U)$ is an integral domain for every nonempty open set $U \subseteq X$.

In Lean: Mathlib's class `AlgebraicGeometry.IsIntegral`. -/
@[book "def:schm-integral"]
abbrev IsIntegralBook (X : Scheme.{u}) : Prop :=
  IsIntegral X

/-- **Integral means reduced and irreducible.** A scheme $X$ is integral exactly when it is
reduced and its space is irreducible. In particular $\operatorname{Spec} A$ is integral exactly
when $A$ is a domain.

In Lean: Mathlib's `isIntegral_iff_irreducibleSpace_and_isReduced` and
`affine_isIntegral_iff`. -/
@[book "prop:schm-integral"]
theorem schm_integral (X : Scheme.{u}) :
    (IsIntegral X ↔ IrreducibleSpace X ∧ IsReduced X) ∧
      ∀ R : CommRingCat.{u}, IsIntegral (Spec R) ↔ IsDomain R :=
  ⟨isIntegral_iff_irreducibleSpace_and_isReduced X, affine_isIntegral_iff⟩

/-- **The function field.** Let $X$ be an integral scheme with the generic point $\eta$. The
stalk $K(X) = \mathcal{O}_{X,\eta}$ is a field. For each nonempty affine open set $U$ it is the
field of fractions of $\mathcal{O}_X(U)$. For each nonempty open set $U$ the homomorphism
$\mathcal{O}_X(U) \to K(X)$ is injective.

In Lean: `X.functionField` carries a `Field` instance, and the map is
`X.germToFunctionField U`. Partial: the field of fractions and the injectivity of the
restriction maps are left out. -/
theorem schm_function_field (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] :
    Function.Injective (X.germToFunctionField U) :=
  X.germToFunctionField_injective U

/-- **Quasi-compact and quasi-separated.** A scheme $X$ is quasi-compact if every open cover of
$X$ has a finite subcover. It is a **quasi-separated scheme** if the intersection of any two
quasi-compact open subsets of $X$ is quasi-compact.

In Lean: the two classes `CompactSpace` and `QuasiSeparatedSpace` of the space of `X`. -/
@[book "def:schm-qcqs"]
def IsQcqsBook (X : Scheme.{u}) : Prop :=
  CompactSpace X ∧ QuasiSeparatedSpace X

/-- **Functions on the open set where f is invertible.** Let $X$ be a scheme and
$f \in \Gamma(X, \mathcal{O}_X)$. (1) If $X$ is quasi-compact and $a|_{X_f} = 0$, then
$f^n a = 0$ for some $n$. (2) If $X$ is quasi-compact and quasi-separated and
$b \in \mathcal{O}_X(X_f)$, then $c|_{X_f} = f^n b$ for some $n$ and $c$. So for such $X$ the map
$\Gamma(X, \mathcal{O}_X)_f \to \mathcal{O}_X(X_f)$ is an isomorphism.

In Lean: Mathlib's `isLocalization_basicOpen_of_qcqs`, for an open set `U` that is quasi-compact and
quasi-separated; the book's case is `U = ⊤`.

Partial: Part (1) alone, without quasi-separation, is left out. -/
@[book "lem:schm-qcqs"]
theorem schm_qcqs {X : Scheme.{u}} {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) (f : Γ(X, U)) :
    IsLocalization.Away f Γ(X, X.basicOpen f) :=
  isLocalization_basicOpen_of_qcqs hU hU' f

/-- **A criterion for affine schemes.** Let $X$ be a scheme and $A = \Gamma(X, \mathcal{O}_X)$.
Then $X$ is affine exactly when there are finitely many $f_1, \dots, f_n \in A$ that generate the
ideal $A$ and for which all open sets $X_{f_i}$ are affine.

In Lean: Mathlib's `isAffine_of_isAffineOpen_basicOpen`. -/
@[book "thm:schm-affine-criterion"]
theorem schm_affine_criterion (X : Scheme.{u}) :
    IsAffine X ↔ ∃ s : Finset Γ(X, ⊤), Ideal.span (s : Set Γ(X, ⊤)) = ⊤ ∧
      ∀ f ∈ s, IsAffineOpen (X.basicOpen f) := by
  constructor
  · intro _
    refine ⟨{1}, by simp, fun f hf => ?_⟩
    rw [Finset.mem_singleton] at hf
    subst hf
    exact (isAffineOpen_top X).basicOpen 1
  · rintro ⟨s, hs, h⟩
    exact isAffine_of_isAffineOpen_basicOpen (s : Set Γ(X, ⊤)) hs h

end Math3.G13
