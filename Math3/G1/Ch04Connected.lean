/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Math3.Core

/-!
# G1 Chapter 4: Connectedness and Path-Connectedness

The statements of Chapter 4 of G1 Topology. The book calls a space connected when it has no
separation, so the empty space is connected. Mathlib calls this `PreconnectedSpace X`, and a
connected set of the book is a set with `IsPreconnected s`; `ConnectedSpace` and `IsConnected` of
Mathlib also ask for a point. A path is `Path x y` of Mathlib, a continuous map from the unit
interval.

These statements are not stated here: the box topology `prop:tcon-box`, the partition into
quasi-components and the example of `prop:tcon-quasi`, the comb space `prop:tcon-comb`, and `ℝ`
against `ℝ^n` `prop:tcon-r-r2`.
-/

namespace Math3.G1

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Connected spaces -/

/-- Let `X` be a topological space. A separation of `X` is a pair `(U, V)` of disjoint nonempty
open sets with `U ∪ V = X`. The space `X` is connected when it has no separation. -/
@[book "def:tcon-connected"]
def IsConnectedSpaceBook (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ

/-- The connected spaces of the book are the spaces with `PreconnectedSpace X` in Mathlib. -/
theorem isConnectedSpaceBook_iff : IsConnectedSpaceBook X ↔ PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h s hs
    by_contra hne
    push Not at hne
    exact h ⟨s, sᶜ, hs.isOpen, hs.compl.isOpen, disjoint_compl_right,
      hne.1, nonempty_compl.mpr hne.2, union_compl_self s⟩
  · rintro h ⟨U, V, hU, hV, hd, ⟨u, hu⟩, ⟨v, hv⟩, hun⟩
    have hUc : U = Vᶜ := by
      ext x
      constructor
      · exact fun hx hxV => disjoint_left.mp hd hx hxV
      · intro hx
        have hxUV : x ∈ U ∪ V := hun ▸ mem_univ x
        exact hxUV.resolve_right hx
    have hcl : IsClopen U := ⟨by rw [hUc]; exact hV.isClosed_compl, hU⟩
    rcases h U hcl with h0 | h1
    · rw [h0] at hu
      exact hu
    · have hvU : v ∈ U := h1 ▸ mem_univ v
      exact disjoint_left.mp hd hvU hv

/-- For a topological space `X`, the following are equivalent:

1. the space `X` is connected;
2. the only subsets of `X` that are both open and closed are `∅` and `X`;
3. each continuous map from `X` to the discrete space `{0, 1}` is constant.

In Lean: the first form is equivalent to the second and to the third. The discrete space `{0, 1}`
is `Bool`. -/
@[book "prop:tcon-clopen"]
theorem connected_iff_clopen :
    (PreconnectedSpace X ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ) ∧
      (PreconnectedSpace X ↔ ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y) := by
  refine ⟨preconnectedSpace_iff_clopen, fun _ f hf => hf.isConst_of_preconnectedSpace,
    fun h => preconnectedSpace_iff_clopen.mpr fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  · refine Or.inr (eq_univ_of_forall fun y => ?_)
    have hxy := h s.boolIndicator ((continuous_boolIndicator_iff_isClopen s).mpr hs) x y
    rw [(s.mem_iff_boolIndicator x).mp hx] at hxy
    exact (s.mem_iff_boolIndicator y).mpr hxy.symm

/-- Let `f : X → Y` be continuous and let `A ⊆ X` be connected. Then `f(A)` is connected. -/
@[book "thm:tcon-image"]
theorem connected_image (f : X → Y) (hf : Continuous f) (A : Set X) (hA : IsPreconnected A) :
    IsPreconnected (f '' A) :=
  hA.image f hf.continuousOn

/-- 1. Let `(A_i)` be connected subsets of `X` with a common point `p`. Then `⋃ A_i` is connected.
2. Let `A₁, A₂, …` be connected subsets of `X` with `A_n ∩ A_{n+1} ≠ ∅` for each `n`. Then
`⋃ A_n` is connected. -/
@[book "thm:tcon-union"]
theorem connected_union {ι : Type*} (A : ι → Set X) (p : X) (hA : ∀ i, IsPreconnected (A i))
    (hp : ∀ i, p ∈ A i) (B : ℕ → Set X) (hB : ∀ n, IsPreconnected (B n))
    (hBn : ∀ n, (B n ∩ B (n + 1)).Nonempty) :
    IsPreconnected (⋃ i, A i) ∧ IsPreconnected (⋃ n, B n) :=
  ⟨isPreconnected_iUnion ⟨p, mem_iInter.mpr hp⟩ hA, IsPreconnected.iUnion_of_chain hB hBn⟩

/-- Let `A` be a connected subset of `X` and let `A ⊆ B ⊆ cl A`. Then `B` is connected. -/
@[book "thm:tcon-closure"]
theorem connected_between_closure (A B : Set X) (hA : IsPreconnected A) (hAB : A ⊆ B)
    (hB : B ⊆ closure A) : IsPreconnected B :=
  hA.subset_closure hAB hB

/-- Let `(X_i)` be connected spaces. Then `∏ X_i` is connected. -/
@[book "thm:tcon-products"]
theorem connected_product {ι : Type*} (Z : ι → Type*) [∀ i, TopologicalSpace (Z i)]
    (h : ∀ i, PreconnectedSpace (Z i)) : IsPreconnected (univ : Set (∀ i, Z i)) := by
  rw [← pi_univ]
  exact isPreconnected_univ_pi fun i => (h i).isPreconnected_univ

/-! ### Components -/

/-- Let `X` be a topological space and let `x ∈ X`. The component of `x` is the union `C(x)` of
all connected subsets of `X` that contain `x`. -/
@[book "def:tcon-component"]
def componentBook (x : X) : Set X :=
  ⋃₀ {A | IsPreconnected A ∧ x ∈ A}

/-- The component of the book is `connectedComponent x` of Mathlib. -/
theorem componentBook_eq (x : X) : componentBook x = connectedComponent x :=
  rfl

/-- Let `X` be a topological space.

1. Each component `C(x)` is connected and closed, and it is the largest connected subset of `X`
that contains `x`.
2. Two components are equal or disjoint, so the components partition `X`.
3. If `X` has finitely many components, then each of them is open. -/
@[book "prop:tcon-components-partition"]
theorem components_partition (x : X) :
    IsConnected (connectedComponent x) ∧ IsClosed (connectedComponent x) ∧
      (∀ A, IsPreconnected A → x ∈ A → A ⊆ connectedComponent x) ∧
        (∀ y, connectedComponent x = connectedComponent y ∨
          Disjoint (connectedComponent x) (connectedComponent y)) ∧
          ((range (connectedComponent : X → Set X)).Finite → IsOpen (connectedComponent x)) := by
  refine ⟨isConnected_connectedComponent, isClosed_connectedComponent,
    fun A hA hx => hA.subset_connectedComponent hx, fun y => ?_, fun hfin => ?_⟩
  · by_cases h : connectedComponent x = connectedComponent y
    · exact Or.inl h
    · exact Or.inr (connectedComponent_disjoint h)
  · have hcompl : (connectedComponent x)ᶜ =
        ⋃ s ∈ range (connectedComponent : X → Set X) \ {connectedComponent x}, s := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, mem_sdiff, mem_range, mem_singleton_iff, exists_prop]
      constructor
      · intro hy
        refine ⟨connectedComponent y, ⟨⟨y, rfl⟩, fun h => hy ?_⟩, mem_connectedComponent⟩
        rw [← h]
        exact mem_connectedComponent
      · rintro ⟨_, ⟨⟨z, rfl⟩, hz⟩, hy⟩ hyx
        exact hz ((connectedComponent_eq hy).trans (connectedComponent_eq hyx).symm)
    rw [← isClosed_compl_iff, hcompl]
    refine hfin.sdiff.isClosed_biUnion ?_
    rintro _ ⟨⟨z, rfl⟩, -⟩
    exact isClosed_connectedComponent

/-- Let `X` be a topological space and let `x ∈ X`. The quasi-component of `x` is the
intersection `Q(x)` of all clopen subsets of `X` that contain `x`. -/
@[book "def:tcon-quasi-component"]
def quasiComponentBook (x : X) : Set X :=
  ⋂₀ {s | IsClopen s ∧ x ∈ s}

/-- Let `X` be a topological space. Each quasi-component is closed, and the component `C(x)` lies
in the quasi-component `Q(x)`.

In Lean: the statement is on the component and the quasi-component of a point `x`.

Partial: The partition into quasi-components and the example where the two differ are left out. -/
@[book "prop:tcon-quasi"]
theorem quasi_component (x : X) :
    IsClosed (quasiComponentBook x) ∧ connectedComponent x ⊆ quasiComponentBook x :=
  ⟨isClosed_sInter fun _ hs => hs.1.isClosed,
    subset_sInter fun _ hs => hs.1.connectedComponent_subset hs.2⟩

/-! ### Paths -/

/-- A topological space `X` is path-connected when any two points of `X` are joined by a path in
`X`.

In Lean: `PathConnectedSpace X` of Mathlib also asks for a point, so the two agree on a nonempty
space by `isPathConnectedBook_iff`. -/
@[book "def:tcon-path-connected"]
def IsPathConnectedBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, Nonempty (Path x y)

/-- On a nonempty space, path-connected in the book is `PathConnectedSpace X` of Mathlib. -/
theorem isPathConnectedBook_iff [Nonempty X] : IsPathConnectedBook X ↔ PathConnectedSpace X :=
  ⟨fun h => ⟨‹_›, h⟩, fun h => h.joined⟩

/-- Let `X` be a topological space. For `x, y ∈ X`, write `x ≃ y` when a path in `X` joins `x` to
`y`. The classes of this relation are the path components of `X`.

In Lean: the class of `x` is `pathComponentBook x`. -/
@[book "def:tcon-path-component"]
def pathComponentBook (x : X) : Set X :=
  {y | Nonempty (Path x y)}

/-- The path component of the book is `pathComponent x` of Mathlib. -/
theorem pathComponentBook_eq (x : X) : pathComponentBook x = pathComponent x :=
  rfl

/-- 1. A path-connected space is connected.
2. Each path component of `X` lies in a component of `X`.
3. A continuous image of a path-connected space is path-connected.

In Lean: the third part is stated for a path-connected set and its image. -/
@[book "thm:tcon-paths"]
theorem path_connected_facts :
    (PathConnectedSpace X → ConnectedSpace X) ∧
      (∀ x : X, pathComponent x ⊆ connectedComponent x) ∧
        ∀ (f : X → Y), Continuous f → ∀ s : Set X, IsPathConnected s → IsPathConnected (f '' s) :=
  ⟨fun _ => inferInstance, pathComponent_subset_component, fun _ hf _ hs => hs.image hf⟩

/-! ### Local connectedness -/

/-- A topological space `X` is locally connected when for each `x ∈ X` and each neighbourhood `N`
of `x` there is a connected open set `V` with `x ∈ V ⊆ N`. -/
@[book "def:tcon-locally-connected"]
def IsLocallyConnectedBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ V ⊆ N

/-- Locally connected in the book is `LocallyConnectedSpace X` of Mathlib. -/
theorem isLocallyConnectedBook_iff : IsLocallyConnectedBook X ↔ LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  constructor
  · intro h x N hN
    obtain ⟨V, hV, hc, hx, hVN⟩ := h x N hN
    exact ⟨V, hVN, hV, hx, hc⟩
  · intro h x N hN
    obtain ⟨V, hVN, hV, hx, hc⟩ := h x N hN
    exact ⟨V, hV, hc, hx, hVN⟩

/-- A topological space `X` is locally path-connected when for each `x ∈ X` and each
neighbourhood `N` of `x` there is a path-connected open set `V` with `x ∈ V ⊆ N`. -/
@[book "def:tcon-locally-path-connected"]
def IsLocallyPathConnectedBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ IsPathConnected V ∧ x ∈ V ∧ V ⊆ N

/-- Locally path-connected in the book is `LocallyPathConnectedSpace X` of Mathlib. -/
theorem isLocallyPathConnectedBook_iff :
    IsLocallyPathConnectedBook X ↔ LocallyPathConnectedSpace X := by
  constructor
  · intro h
    refine ⟨fun x => Filter.hasBasis_self.mpr fun N hN => ?_⟩
    obtain ⟨V, hV, hc, hx, hVN⟩ := h x N hN
    exact ⟨V, hV.mem_nhds hx, hc, hVN⟩
  · intro h x N hN
    obtain ⟨W, hWN, hW, hx⟩ := mem_nhds_iff.mp hN
    exact ⟨pathComponentIn W x, hW.pathComponentIn x, isPathConnected_pathComponentIn hx,
      mem_pathComponentIn_self hx, pathComponentIn_subset.trans hWN⟩

/-- 1. The space `X` is locally connected exactly when, for each open set `U` of `X`, each
component of `U` is open.
2. Let `X` be locally path-connected and let `U` be open in `X`. Then the path components of `U`
are open, and they are the components of `U`. In particular, each open connected subset of `X` is
path-connected.

In Lean: the component of `x` in `U` is `connectedComponentIn U x`, and the path component is
`pathComponentIn U x`. -/
@[book "thm:tcon-open-path-connected"]
theorem locallyConnected_iff_components_open :
    (LocallyConnectedSpace X ↔
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x)) ∧
    (LocallyPathConnectedSpace X → ∀ U : Set X, IsOpen U →
      (∀ x ∈ U, IsOpen (pathComponentIn U x) ∧ pathComponentIn U x = connectedComponentIn U x) ∧
        (IsConnected U → IsPathConnected U)) := by
  refine ⟨locallyConnectedSpace_iff_connectedComponentIn_open, fun _ U hU =>
    ⟨fun x hx => ⟨hU.pathComponentIn x, Subset.antisymm ?_ ?_⟩,
      hU.isConnected_iff_isPathConnected.mp⟩⟩
  · have hP := (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
    exact hP.subset_connectedComponentIn (mem_pathComponentIn_self hx) pathComponentIn_subset
  · have hC : IsConnected (connectedComponentIn U x) := isConnected_connectedComponentIn_iff.mpr hx
    exact (hU.connectedComponentIn.isConnected_iff_isPathConnected.mp hC).subset_pathComponentIn
      (mem_connectedComponentIn hx) (connectedComponentIn_subset U x)

end Math3.G1
