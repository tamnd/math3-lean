/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 4: Covering spaces

This file states the chapter on covering spaces. It covers:

* covering maps and lifts, and the uniqueness of lifts;
* homotopy lifting, path lifting and the lifts of homotopic paths;
* the injective map of fundamental groups and the lifting criterion;
* maps from a simply connected space;
* deck transformations and normal covering spaces;
* covering space actions and their orbit spaces;
* semilocally simply connected spaces;
* the theorem of Nielsen and Schreier.

Mathlib's `FundamentalGroup X x` is the opposite of the group of the book, see Chapter 2. For a
quotient by a group `G`, Mathlib's isomorphism goes to `Gᵐᵒᵖ`, and the inverse turns it into an
isomorphism to `G`.

Not stated here: the number of sheets, the change of the point of the fiber, the maps of the
projective plane to the circle, the isomorphism of covering spaces, the deck group, the full
theorem on orbit spaces (the theorem here has its covering map and its isomorphism), free actions
of finite groups, the projective spaces and the lens spaces, the converse for a simply connected
cover, the Hawaiian earring, the universal cover and the classification, Schreier graphs, the
finite coverings of a bouquet, the folded graph, the count of Hall, braids, and the rotation
group. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch04CoveringSpaces`.
-/

namespace Math3.G5

open Set Topology unitInterval

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Covering maps and lifts -/

/-- **Covering map.** Let $p \colon \tilde{X} \to X$ be a map. An open set $U \subseteq X$ is
evenly covered by $p$ when $p^{-1}(U)$ is a union of disjoint open sets $V_\alpha$ and $p$ maps
each $V_\alpha$ homeomorphically onto $U$. The map $p$ is a covering map when each point of $X$
has an evenly covered open neighbourhood.

In Lean: Mathlib's `IsCoveringMap p`. Mathlib asks that each point `x` is evenly covered: the
fiber over `x` is discrete and `p` is trivial over an open neighbourhood `U` of `x`, with a
homeomorphism from `p⁻¹(U)` to `U` times the fiber. -/
@[book "def:covr-covering"]
abbrev IsCovering (p : E → X) : Prop :=
  IsCoveringMap p

/-- **Lift of a map.** Let $p \colon \tilde{X} \to X$ be a covering map and let
$f \colon Y \to X$ be a map. A lift of $f$ is a map $\tilde{f} \colon Y \to \tilde{X}$ with
$p \circ \tilde{f} = f$. -/
@[book "def:covr-lift"]
def IsLift (p : E → X) (f : Y → X) (F : C(Y, E)) : Prop :=
  p ∘ F = f

/-- **Uniqueness of lifts.** Let $p \colon \tilde{X} \to X$ be a covering map, let $Y$ be a
connected space, and let $\tilde{f}_1, \tilde{f}_2 \colon Y \to \tilde{X}$ be two lifts of the
same map $f \colon Y \to X$. If $\tilde{f}_1$ and $\tilde{f}_2$ agree at one point, then
$\tilde{f}_1 = \tilde{f}_2$. -/
@[book "prop:covr-unique-lift"]
theorem IsLift.eq [PreconnectedSpace Y] {p : E → X} (hp : IsCoveringMap p) {f : Y → X}
    {F₁ F₂ : C(Y, E)} (h₁ : IsLift p f F₁) (h₂ : IsLift p f F₂) (y : Y) (hy : F₁ y = F₂ y) :
    F₁ = F₂ :=
  ContinuousMap.ext (congrFun (hp.eq_of_comp_eq F₁.continuous F₂.continuous (h₁.trans h₂.symm)
    y hy))

/-- **Homotopy lifting.** Let $p \colon \tilde{X} \to X$ be a covering map, let
$F \colon Y \times I \to X$ be a map, and let $\tilde{f} \colon Y \to \tilde{X}$ be a lift of
$y \mapsto F(y, 0)$. There is exactly one lift $\tilde{F} \colon Y \times I \to \tilde{X}$ of $F$
with $\tilde{F}(y, 0) = \tilde{f}(y)$ for all $y \in Y$.

In Lean: the homotopy is a map on `I × Y`, with the time first. The lift is Mathlib's
`IsCoveringMap.liftHomotopy`. -/
@[book "thm:covr-homotopy-lifting"]
theorem existsUnique_homotopy_lift {p : E → X} (hp : IsCoveringMap p) (F : C(I × Y, X))
    (f : C(Y, E)) (hf : ∀ y, F (0, y) = p (f y)) :
    ∃! G : C(I × Y, E), p ∘ G = F ∧ ∀ y, G (0, y) = f y :=
  ⟨hp.liftHomotopy F f hf, ⟨hp.liftHomotopy_lifts F f hf, hp.liftHomotopy_zero F f hf⟩,
    fun G hG => (hp.eq_liftHomotopy_iff' hf G).mpr hG⟩

/-- **Path lifting.** Let $p \colon \tilde{X} \to X$ be a covering map, let $f$ be a path in
$X$, and let $\tilde{x} \in p^{-1}(f(0))$. There is exactly one lift $\tilde{f}$ of $f$ with
$\tilde{f}(0) = \tilde{x}$. -/
@[book "cor:covr-path-lifting"]
theorem existsUnique_path_lift {p : E → X} (hp : IsCoveringMap p) (f : C(I, X)) (e : E)
    (he : f 0 = p e) : ∃! F : C(I, E), p ∘ F = f ∧ F 0 = e :=
  ⟨hp.liftPath f e he, ⟨hp.liftPath_lifts f e he, hp.liftPath_zero f e he⟩,
    fun _ hF => (hp.eq_liftPath_iff' he).mpr hF⟩

/-- **Lifts of homotopic paths.** Let $p \colon \tilde{X} \to X$ be a covering map, and let $f$
and $g$ be paths in $X$ with $f \simeq g$ rel $\partial I$. Let $\tilde{f}$ and $\tilde{g}$ be
their lifts from the same point $\tilde{x}$. Then $\tilde{f}(1) = \tilde{g}(1)$, and
$\tilde{f} \simeq \tilde{g}$ rel $\partial I$.

In Lean: the lifts are Mathlib's `IsCoveringMap.liftPath`. -/
@[book "cor:covr-path-homotopy"]
theorem liftPath_of_homotopicRel {p : E → X} (hp : IsCoveringMap p) {f g : C(I, X)}
    (h : f.HomotopicRel g {0, 1}) (e : E) (hf : f 0 = p e) (hg : g 0 = p e) :
    hp.liftPath f e hf 1 = hp.liftPath g e hg 1 ∧
      (hp.liftPath f e hf).HomotopicRel (hp.liftPath g e hg) {0, 1} :=
  ⟨hp.liftPath_apply_one_eq_of_homotopicRel h e hf hg, hp.homotopicRel_liftPath h e hf hg⟩

/-- **The induced map is injective.** Let $p \colon (\tilde{X}, \tilde{x}_0) \to (X, x_0)$ be a
covering map. Then $p_* \colon \pi_1(\tilde{X}, \tilde{x}_0) \to \pi_1(X, x_0)$ is injective.

In Lean: Mathlib's `IsCoveringMap.injective_path_homotopic_map`.

Partial: The description of the image as the stabilizer of the point is not stated. -/
@[book "prop:covr-injective"]
theorem injective_fundamentalGroup_map {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro a b hab
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have h := hp.injective_path_homotopic_map e e (congrArg (fun γ => γ.asHom) hab)
  cases h
  rfl

/-- **Lifting criterion.** Let $p \colon (\tilde{X}, \tilde{x}_0) \to (X, x_0)$ be a covering
map, and let $f \colon (Y, y_0) \to (X, x_0)$ be a map with $Y$ path-connected and locally
path-connected. A lift $\tilde{f} \colon (Y, y_0) \to (\tilde{X}, \tilde{x}_0)$ of $f$ exists if
and only if $f_* \pi_1(Y, y_0) \subseteq p_* \pi_1(\tilde{X}, \tilde{x}_0)$. If it exists, it is
unique.

In Lean: the image $p_* \pi_1(\tilde{X}, \tilde{x}_0)$ is the range of
`FundamentalGroup.mapOfEq`, the map of `p` read at the point `f y₀ = p x̃₀`. The statement says
that the condition holds exactly when there is exactly one lift. One direction is Mathlib's
`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le`. For the other direction, a lift
$\tilde{f}$ gives $f_* = p_* \circ \tilde{f}_*$. -/
@[book "thm:covr-lifting-criterion"]
theorem range_le_iff_existsUnique_lift [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : E → X} (hp : IsCoveringMap p) {f : C(Y, X)} {y₀ : Y} {e₀ : E} (he : p e₀ = f y₀) :
    (FundamentalGroup.map f y₀).range ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range ↔
      ∃! F : C(Y, E), F y₀ = e₀ ∧ p ∘ F = f := by
  refine ⟨hp.existsUnique_continuousMap_lifts_of_range_le he, ?_⟩
  rintro ⟨F, ⟨hF0, hpF⟩, -⟩
  subst hF0
  obtain rfl : f = (⟨p, hp.continuous⟩ : C(E, X)).comp F :=
    ContinuousMap.ext fun y => (congrFun hpF y).symm
  rintro _ ⟨g, rfl⟩
  refine ⟨FundamentalGroup.map F y₀ g, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  obtain ⟨⟨γ⟩⟩ := g
  rfl

/-- **Maps from a simply connected space.** Let
$p \colon (\tilde{X}, \tilde{x}_0) \to (X, x_0)$ be a covering map, and let $Y$ be simply
connected and locally path-connected. Each map $f \colon (Y, y_0) \to (X, x_0)$ has exactly one
lift $\tilde{f}$ with $\tilde{f}(y_0) = \tilde{x}_0$. -/
@[book "cor:covr-simply-connected-lift"]
theorem existsUnique_lift_of_simplyConnected [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {p : E → X} (hp : IsCoveringMap p) (f : C(Y, X)) (y₀ : Y)
    (e₀ : E) (he : p e₀ = f y₀) : ∃! F : C(Y, E), F y₀ = e₀ ∧ p ∘ F = f :=
  hp.existsUnique_continuousMap_lifts f y₀ e₀ he

/-! ### Deck transformations -/

/-- **Deck transformation.** A deck transformation of $p$ is a homeomorphism
$\varphi \colon \tilde{X} \to \tilde{X}$ with $p \circ \varphi = p$. The deck transformations
form a group under composition, the deck group $\operatorname{Deck}(\tilde{X})$.

In Lean: Mathlib's subgroup `deck p` of the group of homeomorphisms `E ≃ₜ E`. -/
@[book "def:covr-deck"]
abbrev deckGroup (p : E → X) : Subgroup (E ≃ₜ E) :=
  deck p

/-- **Normal covering space.** The covering space $\tilde{X}$ is a normal covering space of $X$
when $\operatorname{Deck}(\tilde{X})$ acts transitively on each fiber of $p$. -/
@[book "def:covr-normal"]
def IsNormalCovering (p : E → X) : Prop :=
  ∀ e₁ e₂ : E, p e₁ = p e₂ → ∃ φ ∈ deck p, φ e₁ = e₂

/-! ### Covering space actions -/

/-- **Covering space action.** Let a group $G$ act on a space $Y$ by homeomorphisms. The action
is a covering space action when each point $y \in Y$ has an open neighbourhood $V$ such that the
sets $g V$, $g \in G$, are pairwise disjoint.

In Lean: the action by homeomorphisms is the class `ContinuousConstSMul G Y` of Mathlib. -/
@[book "def:covr-action"]
def IsCoveringSpaceAction (G : Type*) [Group G] [MulAction G Y] : Prop :=
  ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
    ∀ g₁ g₂ : G, g₁ ≠ g₂ → Disjoint ((g₁ • ·) '' V) ((g₂ • ·) '' V)

/-- A covering space action gives a quotient covering map in the sense of Mathlib. -/
theorem IsCoveringSpaceAction.isQuotientCoveringMap {G : Type*} [Group G] [MulAction G Y]
    [ContinuousConstSMul G Y] (h : IsCoveringSpaceAction (Y := Y) G) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G Y)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint y := by
    obtain ⟨V, hV, hy, hd⟩ := h y
    refine ⟨V, hV.mem_nhds hy, fun g hg => ?_⟩
    by_contra hne
    obtain ⟨z, hz1, hz2⟩ := hg
    have := hd g 1 hne
    rw [Set.disjoint_left] at this
    exact this hz1 ⟨z, hz2, one_smul G z⟩

/-- **The orbit space of a covering space action.** Let a group $G$ act on a space $Y$ by a
covering space action. The quotient map $q \colon Y \to Y / G$ is a covering map, and if $Y$ is
simply connected, then $\pi_1(Y / G) \cong G$.

The orbit space is Mathlib's quotient by `MulAction.orbitRel G Y`, and the isomorphism comes from
Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv`. This theorem has no tie: the theorem
of the book on orbit spaces also says that $q$ is normal with deck group $G$, and it computes
$G$ as a quotient of $\pi_1(Y / G)$. -/
theorem orbit_covering {G : Type*} [Group G] [MulAction G Y] [ContinuousConstSMul G Y]
    (h : IsCoveringSpaceAction (Y := Y) G) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G Y)) ∧
      ∀ [SimplyConnectedSpace Y] (y : Y),
        Nonempty (FundamentalGroup (Quotient (MulAction.orbitRel G Y)) (Quotient.mk _ y) ≃* G) :=
  ⟨h.isQuotientCoveringMap.isCoveringMap, fun y =>
    ⟨(h.isQuotientCoveringMap.fundamentalGroupEquiv ⟨y, rfl⟩).trans (MulEquiv.inv' G).symm⟩⟩

/-! ### Semilocally simply connected spaces -/

/-- **Semilocally simply connected space.** A space $X$ is semilocally simply connected when
each point $x \in X$ has a neighbourhood $U$ such that each loop in $U$ at $x$ is nullhomotopic
in $X$. -/
@[book "def:covr-slsc"]
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)

/-! ### Subgroups of free groups -/

/-- **Subgroups of free groups.** Each subgroup $H$ of a free group $F(S)$ is free. If $S$ has
$k$ elements and $H$ has index $n$, then $H$ is free of rank $n (k - 1) + 1$.

In Lean: Mathlib's instance `Subgroup.isFreeGroupOfIsFreeGroup`, the theorem of Nielsen and
Schreier. Its proof uses groupoids, not covering spaces.

Partial: The rank of a subgroup of finite index is not stated. -/
@[book "cor:covr-nielsen-schreier"]
theorem isFreeGroup_subgroup {S : Type*} (H : Subgroup (FreeGroup S)) : IsFreeGroup H :=
  inferInstance

end Math3.G5
