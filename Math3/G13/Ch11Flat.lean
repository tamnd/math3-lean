/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Math3.Core

/-!
# G13 Schemes, Chapter 11: flat morphisms

This file states the chapter on flat morphisms. It covers:

* flat morphisms and the affine test;
* open immersions, composition and base change of flat morphisms;
* faithfully flat morphisms;
* flat morphisms locally of finite type over a locally Noetherian base are open;
* smooth means flat with smooth fibres, and smooth morphisms are flat and open.

Not stated here: flatness over a regular curve, the dimension formula of a flat family and the
fibres of equal dimension, generic freeness and generic flatness, the slicing of a flat family,
the open locus of smooth fibres, flat limits and their ideals and Hilbert polynomials, the
Hilbert polynomials of a flat family, the Amitsur complex, descent data, faithfully flat
descent for modules, Galois descent for vector spaces and the descent of morphisms. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.G13

/-- **Flat morphism.** A sheaf $\mathcal{F}$ of $\mathcal{O}_X$-modules is *flat over $S$ at
$x$* if $\mathcal{F}_x$ is a flat module over $\mathcal{O}_{S,f(x)}$. It is *flat over $S$* if
this holds at each $x \in X$. The morphism $f$ is a **flat morphism** if $\mathcal{O}_X$ is
flat over $S$. In this case we also call the fibres $X_s$, with $s \in S$, a **flat family**
over $S$.

In Lean: Mathlib's class `Flat f`; `Flat.iff_flat_stalkMap` says that it holds exactly when each map
of stalks is flat.

Partial: The flatness of a sheaf of modules ${F}$ is left out. The statement is for the sheaf
${O}_X$. -/
@[book "def:flm-flat"]
abbrev FlatBook {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  Flat f

/-- **The affine test.** Let $f : X \to S$ be a morphism and $\mathcal{F}$ a quasi-coherent
sheaf on $X$. The following are equivalent. (1) $\mathcal{F}$ is flat over $S$. (2) For all
affine open sets $U \subseteq X$ and $V \subseteq S$ with $f(U) \subseteq V$, the module
$\mathcal{F}(U)$ is flat over $\mathcal{O}_S(V)$. (3) There are affine open sets $U_i$ that
cover $X$, and affine open sets $V_i \supseteq f(U_i)$ of $S$, such that each
$\mathcal{F}(U_i)$ is flat over $\mathcal{O}_S(V_i)$.

In Lean: Mathlib's `HasRingHomProperty.iff_appLE` for `Flat`. Partial: only the sheaf
$\mathcal{O}_X$, and only (1) and (2). -/
theorem flm_affine {X S : Scheme.{u}} (f : X ⟶ S) :
    Flat f ↔ ∀ (V : S.affineOpens) (U : X.affineOpens) (e), (f.appLE V U e).hom.Flat :=
  HasRingHomProperty.iff_appLE (P := @Flat)

/-- **Composition and base change.** (1) Open immersions are flat. If $f : X \to Y$ is flat at
$x$ and $g : Y \to S$ is flat at $f(x)$, then $g \circ f$ is flat at $x$. (2) Let $X \to S$ be
a morphism and $\mathcal{F}$ a quasi-coherent sheaf on $X$ that is flat over $S$. For each
morphism $T \to S$ the pullback of $\mathcal{F}$ to $X_T = X \times_S T$ is flat over $T$. In
particular, if $X \to S$ is flat, then $X_T \to T$ is flat.

In Lean: Mathlib's instances for `Flat`.

Partial: The version at one point and the version for a quasi-coherent sheaf ${F}$ are left out.
The statement is for the sheaf ${O}_X$ on the whole of $X$. -/
@[book "prop:flm-permanence"]
theorem flm_permanence :
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f], Flat f) ∧
    MorphismProperty.IsStableUnderComposition @Flat.{u} ∧
    MorphismProperty.IsStableUnderBaseChange @Flat.{u} :=
  ⟨fun _ _ => inferInstance, inferInstance, inferInstance⟩

/-- **Faithfully flat morphism.** A morphism of schemes is a **faithfully flat morphism** if it
is flat and surjective.

In Lean: the conjunction of Mathlib's `Flat f` and `Surjective f`. Over affine schemes
`flat_and_surjective_iff_faithfullyFlat_of_isAffine` makes it the faithful flatness of the map
of rings. -/
@[book "def:flm-faithfully-flat"]
abbrev FaithfullyFlatBook {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  Flat f ∧ Surjective f

/-- **Flat morphisms are open.** Let $S$ be a locally Noetherian scheme and $f : X \to S$ a
flat morphism that is locally of finite type. Then $f(U)$ is open in $S$ for each open set
$U \subseteq X$.

In Lean: Mathlib's instance `UniversallyOpen.of_flat` with
`LocallyOfFinitePresentation.iff_locallyOfFiniteType`. -/
@[book "thm:flm-open"]
theorem flm_open {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [Flat f]
    [LocallyOfFiniteType f] : IsOpenMap f := by
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact f.isOpenMap

/-- **Smooth means flat with smooth fibres.** Let $S$ be a locally Noetherian scheme and
$f : X \to S$ a morphism locally of finite type. Let $x \in X$ and $s = f(x)$. Then $f$ is
smooth at $x$ if and only if $f$ is flat at $x$ and the fibre $X_s$ is smooth over the field
$\kappa(s)$ at $x$. In this case the relative dimensions of $f$ and of $X_s$ at $x$ agree.

In Lean: Mathlib's `Smooth.of_smooth_fiberToSpecResidueField`, the instance that smooth morphisms
are flat, and the base change of smooth morphisms.

Partial: The version at one point and the relative dimensions are left out. The statement is for
the whole of $X$. -/
@[book "thm:flm-smooth"]
theorem flm_smooth {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S]
    [LocallyOfFiniteType f] :
    Smooth f ↔ Flat f ∧ ∀ s : S, Smooth (f.fiberToSpecResidueField s) := by
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor
  · intro _
    refine ⟨inferInstance, fun s => ?_⟩
    exact inferInstanceAs (Smooth (Limits.pullback.snd f (S.fromSpecResidueField s)))
  · intro h
    obtain ⟨_, hs⟩ := h
    exact Smooth.of_smooth_fiberToSpecResidueField f hs

/-- **Where the fibres are smooth.** Let $S$ be locally Noetherian and $f : X \to S$ locally of
finite type. (1) If $f$ is smooth, then $f$ is flat, and it is open. (2) If $f$ is flat, then
the set of all $x \in X$ such that $X_{f(x)}$ is smooth at $x$ is open in $X$. (3) Let $S$ be
integral and Noetherian with the generic point $\eta$, let $f$ be of finite type and $X_\eta$
smooth over $\kappa(\eta)$. Then there is a nonempty open set $V \subseteq S$ such that
$X_V \to V$ is smooth.

In Lean: Mathlib's instances that smooth morphisms are flat and locally of finite
presentation, with `Scheme.Hom.isOpenMap`. Partial: only (1), which holds over any base. -/
theorem flm_smooth_locus {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    Flat f ∧ IsOpenMap f :=
  ⟨inferInstance, f.isOpenMap⟩

end Math3.G13
