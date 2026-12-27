/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.Ultrafilter
import Math3.Core

/-!
# G1 Chapter 8: Filters and Nets

The statements of Chapter 8 of G1 Topology. A directed set of the book is a preorder `D` with
`IsDirectedBook D`, and a net is a function `x : D → X`. The filter of tails of a net `x` is
`Filter.map x atTop`. A filter of the book is a filter `F` of Mathlib with `F.NeBot`. The order
of Mathlib on filters is opposite to the inclusion of the families of sets: a filter `G` that
contains `F` is `G ≤ F`, and `F → x` is `F ≤ 𝓝 x`.

These statements are not stated here: the space `[0, ω₁]` in `prop:fil-omega-one`.
-/

universe u

namespace Math3.G1

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Sequential spaces -/

/-- A set `A` is sequentially closed when it contains each limit of each convergent sequence of
points of `A`. -/
@[book "def:fil-sequential-space"]
def IsSeqClosedBook (A : Set X) : Prop :=
  ∀ (u : ℕ → X) (p : X), (∀ n, u n ∈ A) → Tendsto u atTop (𝓝 p) → p ∈ A

/-- A space `X` is a sequential space when each sequentially closed set of `X` is closed. -/
@[book "def:fil-sequential-space"]
def IsSequentialBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSeqClosedBook A → IsClosed A

/-- A sequentially closed set of the book is `IsSeqClosed` of Mathlib. -/
theorem isSeqClosedBook_iff {A : Set X} : IsSeqClosedBook A ↔ IsSeqClosed A :=
  Iff.rfl

/-- A sequential space of the book is `SequentialSpace` of Mathlib. -/
theorem isSequentialBook_iff : IsSequentialBook X ↔ SequentialSpace X :=
  ⟨fun h => ⟨fun A hA => h A (isSeqClosedBook_iff.mpr hA)⟩,
    fun _ _ hA => (isSeqClosedBook_iff.mp hA).isClosed⟩

/-- Each first countable space is a sequential space. -/
@[book "prop:fil-first-countable-sequential"]
theorem first_countable_sequential [FirstCountableTopology X] : IsSequentialBook X :=
  isSequentialBook_iff.mpr inferInstance

/-! ### Nets -/

/-- A preorder `D` is a directed set when it is nonempty and any two elements of `D` have an upper
bound. -/
@[book "def:fil-directed-set"]
def IsDirectedBook (D : Type*) [Preorder D] : Prop :=
  Nonempty D ∧ ∀ d e : D, ∃ f, d ≤ f ∧ e ≤ f

/-- A directed set of the book is a nonempty `IsDirectedOrder` of Mathlib. -/
theorem isDirectedBook_iff (D : Type*) [Preorder D] :
    IsDirectedBook D ↔ Nonempty D ∧ IsDirectedOrder D :=
  and_congr_right fun _ => ⟨fun h => ⟨h⟩, fun h => h.directed⟩

/-- A net `x : D → X` is eventually in `A` when some `d₀` has `x d ∈ A` for all `d ≥ d₀`. -/
@[book "def:fil-net"]
def EventuallyInBook {D : Type*} [Preorder D] (x : D → X) (A : Set X) : Prop :=
  ∃ d₀, ∀ d, d₀ ≤ d → x d ∈ A

/-- A net `x : D → X` is frequently in `A` when for each `d₀` some `d ≥ d₀` has `x d ∈ A`. -/
@[book "def:fil-net"]
def FrequentlyInBook {D : Type*} [Preorder D] (x : D → X) (A : Set X) : Prop :=
  ∀ d₀, ∃ d, d₀ ≤ d ∧ x d ∈ A

/-- A net `x` converges to `p` when it is eventually in each neighbourhood of `p`. -/
@[book "def:fil-net-limit"]
def NetTendstoBook {D : Type*} [Preorder D] (x : D → X) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, EventuallyInBook x U

/-- On a directed set, the limit of a net of the book is `Tendsto x atTop (𝓝 p)`. -/
theorem netTendstoBook_iff {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {x : D → X} {p : X} : NetTendstoBook x p ↔ Tendsto x atTop (𝓝 p) :=
  tendsto_atTop'.symm

/-- The net of a filter. Let `F` be a filter on `X`, and let each set of `F` contain a point with
the property `P`. Then there is a net of points with the property `P` that is eventually in each
set of `F`. -/
theorem exists_net_of_filter {X : Type u} (F : Filter X) (P : X → Prop)
    (h : ∀ s ∈ F, ∃ y ∈ s, P y) :
    ∃ (D : Type u) (_ : Preorder D), IsDirectedBook D ∧ ∃ y : D → X, (∀ d, P (y d)) ∧
      ∀ s ∈ F, EventuallyInBook y s := by
  let inst : Preorder {s : Set X // s ∈ F} :=
    { le := fun a b => b.1 ⊆ a.1
      lt := fun a b => b.1 ⊆ a.1 ∧ ¬a.1 ⊆ b.1
      le_refl := fun _ => subset_rfl
      le_trans := fun _ _ _ hab hbc => hbc.trans hab
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  refine ⟨{s : Set X // s ∈ F}, inst, ⟨⟨⟨univ, univ_mem⟩⟩, fun d e =>
    ⟨⟨d.1 ∩ e.1, inter_mem d.2 e.2⟩, inter_subset_left, inter_subset_right⟩⟩,
    fun d => (h d.1 d.2).choose, fun d => (h d.1 d.2).choose_spec.2, fun s hs =>
    ⟨⟨s, hs⟩, fun d hd => ?_⟩⟩
  have hds : d.1 ⊆ s := hd
  exact hds (h d.1 d.2).choose_spec.1

/-- A point `x` lies in the closure of `A` exactly when some net of points of `A` converges to
`x`. -/
@[book "thm:fil-closure-nets"]
theorem mem_closure_iff_net {X : Type u} [TopologicalSpace X] {A : Set X} {x : X} :
    x ∈ closure A ↔ ∃ (D : Type u) (_ : Preorder D), IsDirectedBook D ∧
      ∃ y : D → X, (∀ d, y d ∈ A) ∧ NetTendstoBook y x := by
  constructor
  · intro h
    exact exists_net_of_filter (𝓝 x) (· ∈ A) fun s hs =>
      let ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp h s hs
      ⟨y, hy1, hy2⟩
  · rintro ⟨D, _, -, y, hy, hlim⟩
    refine mem_closure_iff_nhds.mpr fun t ht => ?_
    obtain ⟨d, hd⟩ := hlim t ht
    exact ⟨y d, hd d le_rfl, hy d⟩

/-- A map `f` is continuous at `x` exactly when `f (x d) → f x` for each net `x d → x`. -/
@[book "thm:fil-continuity-nets"]
theorem continuousAt_iff_net {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ (D : Type u) [Preorder D], IsDirectedBook D → ∀ y : D → X,
      NetTendstoBook y x → NetTendstoBook (f ∘ y) (f x) := by
  constructor
  · intro hf D _ _ y hy V hV
    exact hy _ (hf hV)
  · intro h
    refine tendsto_def.mpr fun V hV => ?_
    by_contra hV'
    have key : ∀ s ∈ 𝓝 x, ∃ z ∈ s, f z ∉ V := by
      intro s hs
      by_contra hne
      simp only [not_exists, not_and, not_not] at hne
      exact hV' (mem_of_superset hs fun z hz => hne z hz)
    obtain ⟨D, _, hD, y, hy, hlim⟩ := exists_net_of_filter (𝓝 x) (fun z => f z ∉ V) key
    obtain ⟨d, hd⟩ := h D hD y hlim V hV
    exact hy d (hd d le_rfl)

/-- A space `X` is a Hausdorff space exactly when each net in `X` has at most one limit. -/
@[book "thm:fil-hausdorff-nets"]
theorem t2Space_iff_net {X : Type u} [TopologicalSpace X] :
    T2Space X ↔ ∀ (D : Type u) [Preorder D], IsDirectedBook D → ∀ (y : D → X) (p q : X),
      NetTendstoBook y p → NetTendstoBook y q → p = q := by
  constructor
  · intro _ D _ hD y p q hp hq
    obtain ⟨_, _⟩ := (isDirectedBook_iff D).mp hD
    exact tendsto_nhds_unique (netTendstoBook_iff.mp hp) (netTendstoBook_iff.mp hq)
  · intro h
    refine t2_iff_nhds.mpr fun {p q} hpq => ?_
    obtain ⟨D, _, hD, y, -, hy⟩ := exists_net_of_filter (𝓝 p ⊓ 𝓝 q) (fun _ => True)
      fun s hs => let ⟨z, hz⟩ := hpq.nonempty_of_mem hs; ⟨z, hz, trivial⟩
    exact h D hD y p q (fun U hU => hy U (mem_inf_of_left hU))
      (fun U hU => hy U (mem_inf_of_right hU))

/-- A net `y : E → X` is a subnet of `x : D → X` when `y e = x (φ e)` for a map `φ : E → D`
such that for each `d₀` there is an `e₀` with `φ e ≥ d₀` for all `e ≥ e₀`. -/
@[book "def:fil-subnet"]
def IsSubnetBook {D E : Type*} [Preorder D] [Preorder E] (x : D → X) (y : E → X) : Prop :=
  ∃ φ : E → D, (∀ e, y e = x (φ e)) ∧ ∀ d₀, ∃ e₀, ∀ e, e₀ ≤ e → d₀ ≤ φ e

/-- A point `p` is a cluster point of a net when the net is frequently in each neighbourhood of
`p`. -/
@[book "def:fil-cluster-point"]
def IsNetClusterPtBook {D : Type*} [Preorder D] (x : D → X) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, FrequentlyInBook x U

/-- A point `p` is a cluster point of a net exactly when some subnet of the net converges to
`p`. -/
@[book "thm:fil-cluster-subnet"]
theorem clusterPt_iff_subnet {X : Type u} [TopologicalSpace X] {D : Type u} [Preorder D]
    (hD : IsDirectedBook D) (x : D → X) (p : X) :
    IsNetClusterPtBook x p ↔ ∃ (E : Type u) (_ : Preorder E), IsDirectedBook E ∧
      ∃ y : E → X, IsSubnetBook x y ∧ NetTendstoBook y p := by
  obtain ⟨_, _⟩ := (isDirectedBook_iff D).mp hD
  constructor
  · intro h
    have hne : NeBot (comap x (𝓝 p) ⊓ atTop) := by
      refine Filter.inf_neBot_iff.mpr fun s hs t ht => ?_
      obtain ⟨U, hU, hUs⟩ := mem_comap.mp hs
      obtain ⟨d₀, hd₀⟩ := mem_atTop_sets.mp ht
      obtain ⟨d, hd, hdU⟩ := h U hU d₀
      exact ⟨d, hUs hdU, hd₀ d hd⟩
    obtain ⟨E, _, hE, φ, -, hφ⟩ := exists_net_of_filter (comap x (𝓝 p) ⊓ atTop)
      (fun _ => True) fun s hs => let ⟨d, hd⟩ := hne.nonempty_of_mem hs; ⟨d, hd, trivial⟩
    refine ⟨E, inferInstance, hE, x ∘ φ, ⟨φ, fun _ => rfl, fun d₀ => ?_⟩, fun U hU => ?_⟩
    · exact hφ _ (mem_inf_of_right (mem_atTop d₀))
    · exact hφ _ (mem_inf_of_left (preimage_mem_comap hU))
  · rintro ⟨E, _, hE, y, ⟨φ, hyφ, hφ⟩, hy⟩ U hU d₀
    obtain ⟨e₀, he₀⟩ := hφ d₀
    obtain ⟨e₁, he₁⟩ := hy U hU
    obtain ⟨e, h0, h1⟩ := hE.2 e₀ e₁
    refine ⟨φ e, he₀ e h0, ?_⟩
    rw [← hyφ e]
    exact he₁ e h1

/-! ### Filters -/

/-- A filter base on `X` is a nonempty family `B` of nonempty sets such that the intersection of
two members of `B` contains a member of `B`. -/
@[book "def:fil-filter-base"]
def IsFilterBaseBook (B : Set (Set X)) : Prop :=
  B.Nonempty ∧ (∀ b ∈ B, b.Nonempty) ∧ ∀ b ∈ B, ∀ c ∈ B, ∃ a ∈ B, a ⊆ b ∩ c

/-- The family generated by `B` is the family of the sets that contain a member of `B`. -/
@[book "def:fil-filter-base"]
def generatedBook (B : Set (Set X)) : Set (Set X) :=
  {A | ∃ b ∈ B, b ⊆ A}

omit [TopologicalSpace X] in
/-- The family generated by a filter base is a filter `F` with `F.NeBot`. -/
theorem exists_filter_generatedBook {B : Set (Set X)} (hB : IsFilterBaseBook B) :
    ∃ F : Filter X, F.NeBot ∧ ∀ A, A ∈ F ↔ A ∈ generatedBook B := by
  let G : FilterBasis X := ⟨B, hB.1, fun hb hc => hB.2.2 _ hb _ hc⟩
  refine ⟨G.filter, forall_mem_nonempty_iff_neBot.mp fun s hs => ?_, fun A => G.mem_filter_iff⟩
  obtain ⟨b, hb, hbs⟩ := G.mem_filter_iff.mp hs
  exact (hB.2.1 b hb).mono hbs

/-- The neighbourhood filter of `x` is the family of the neighbourhoods of `x`. -/
@[book "def:fil-neighbourhood-filter"]
def nhdsBook (x : X) : Set (Set X) :=
  {U | ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U}

/-- The neighbourhood filter of the book is `𝓝 x` of Mathlib. -/
theorem mem_nhdsBook_iff {x : X} {U : Set X} : U ∈ nhdsBook x ↔ U ∈ 𝓝 x := by
  change (∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U) ↔ _
  rw [mem_nhds_iff]
  exact ⟨fun ⟨V, hV, hx, hVU⟩ => ⟨V, hVU, hV, hx⟩, fun ⟨V, hVU, hV, hx⟩ => ⟨V, hV, hx, hVU⟩⟩

/-- A filter `F` converges to `x` when each neighbourhood of `x` is a member of `F`. -/
@[book "def:fil-filter-limit"]
def FilterTendstoBook (F : Filter X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, U ∈ F

/-- A point `x` is a cluster point of a filter `F` when `x` lies in the closure of each member of
`F`. -/
@[book "def:fil-filter-limit"]
def IsFilterClusterPtBook (F : Filter X) (x : X) : Prop :=
  ∀ A ∈ F, x ∈ closure A

/-- The limit of a filter of the book is `F ≤ 𝓝 x`. -/
theorem filterTendstoBook_iff {F : Filter X} {x : X} : FilterTendstoBook F x ↔ F ≤ 𝓝 x :=
  Filter.le_def.symm

/-- A cluster point of a filter of the book is `ClusterPt` of Mathlib. -/
theorem isFilterClusterPtBook_iff {F : Filter X} {x : X} :
    IsFilterClusterPtBook F x ↔ ClusterPt x F :=
  clusterPt_iff_forall_mem_closure.symm

/-- A point `x` is a cluster point of a filter `F` exactly when some filter `G` that contains `F`
converges to `x`. -/
@[book "lem:fil-cluster-finer"]
theorem cluster_finer {F : Filter X} {x : X} :
    IsFilterClusterPtBook F x ↔ ∃ G : Filter X, G.NeBot ∧ G ≤ F ∧ FilterTendstoBook G x := by
  rw [isFilterClusterPtBook_iff]
  constructor
  · intro h
    exact ⟨𝓝 x ⊓ F, h, inf_le_right, filterTendstoBook_iff.mpr inf_le_left⟩
  · rintro ⟨G, hG, hGF, hGx⟩
    exact hG.mono (le_inf (filterTendstoBook_iff.mp hGx) hGF)

/-- 1. A point `x` lies in the closure of `A` exactly when some filter that contains `A` converges
to `x`. 2. A map `f` is continuous at `x` exactly when `f (𝓝 x) → f x`, and then `f F → f x` for
each filter `F → x`. 3. A space is a Hausdorff space exactly when each filter has at most one
limit. -/
@[book "thm:fil-closure-filters"]
theorem closure_filters :
    (∀ (A : Set X) (x : X), x ∈ closure A ↔ ∃ F : Filter X, F.NeBot ∧ A ∈ F ∧ F ≤ 𝓝 x) ∧
    (∀ (f : X → Y) (x : X), (ContinuousAt f x ↔ map f (𝓝 x) ≤ 𝓝 (f x)) ∧
      (ContinuousAt f x → ∀ F : Filter X, F ≤ 𝓝 x → map f F ≤ 𝓝 (f x))) ∧
    (T2Space X ↔ ∀ F : Filter X, F.NeBot → ∀ x y : X, F ≤ 𝓝 x → F ≤ 𝓝 y → x = y) := by
  refine ⟨fun A x => ?_, fun f x => ⟨Iff.rfl, fun hf F hF => le_trans (map_mono hF) hf⟩, ?_⟩
  · rw [mem_closure_iff_clusterPt]
    constructor
    · intro h
      exact ⟨𝓝 x ⊓ 𝓟 A, h, mem_inf_of_right (mem_principal_self A), inf_le_left⟩
    · rintro ⟨F, hF, hA, hx⟩
      exact hF.mono (le_inf hx (le_principal_iff.mpr hA))
  · constructor
    · intro _ F _ x y hx hy
      exact tendsto_nhds_unique (tendsto_id'.mpr hx) (tendsto_id'.mpr hy)
    · intro h
      exact t2_iff_nhds.mpr fun {x y} hxy => h _ hxy x y inf_le_left inf_le_right

/-- 1. A net converges to `p` exactly when its filter of tails converges to `p`, and `p` is a
cluster point of the net exactly when it is a cluster point of its filter of tails. 4. The
filter of tails of a subnet contains the filter of tails of the net. -/
theorem nets_filters {D : Type u} [Preorder D] (hD : IsDirectedBook D) (x : D → X) (p : X) :
    (NetTendstoBook x p ↔ map x atTop ≤ 𝓝 p) ∧
    (IsNetClusterPtBook x p ↔ ClusterPt p (map x atTop)) ∧
    ∀ {E : Type u} [Preorder E], IsDirectedBook E → ∀ y : E → X, IsSubnetBook x y →
      map y atTop ≤ map x atTop := by
  obtain ⟨_, _⟩ := (isDirectedBook_iff D).mp hD
  refine ⟨netTendstoBook_iff, ?_, fun {E} _ hE y ⟨φ, hyφ, hφ⟩ => ?_⟩
  · change (∀ U ∈ 𝓝 p, FrequentlyInBook x U) ↔ MapClusterPt p atTop x
    rw [mapClusterPt_iff_frequently]
    exact forall₂_congr fun U _ => frequently_atTop.symm
  · obtain ⟨_, _⟩ := (isDirectedBook_iff E).mp hE
    have hy : y = x ∘ φ := funext hyφ
    subst hy
    rw [← map_map]
    exact map_mono (tendsto_atTop_atTop.mpr hφ)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The index set `D_F` of the net of a filter `F`: the pairs `(x, A)` with `A ∈ F` and `x ∈ A`.
-/
def FilterNetIndex (F : Filter X) : Type _ :=
  {q : X × Set X // q.2 ∈ F ∧ q.1 ∈ q.2}

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The order on `D_F`: `(x, A) ≤ (y, B)` when `B ⊆ A`. -/
instance (F : Filter X) : Preorder (FilterNetIndex F) where
  le a b := b.1.2 ⊆ a.1.2
  le_refl _ := subset_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The net of a filter `F`: the net `x_(x, A) = x` on the index set `D_F`. -/
def filterNet (F : Filter X) : FilterNetIndex F → X :=
  fun d => d.1.1

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- For a filter `F` of the book, `D_F` is a directed set, and the filter of tails of the net of
`F` is `F`. -/
theorem filterNet_tails (F : Filter X) [hF : F.NeBot] :
    IsDirectedBook (FilterNetIndex F) ∧ map (filterNet F) atTop = F := by
  have hD : IsDirectedBook (FilterNetIndex F) := by
    obtain ⟨x, -⟩ := hF.nonempty_of_mem univ_mem
    refine ⟨⟨⟨(x, univ), univ_mem, mem_univ x⟩⟩, fun d e => ?_⟩
    obtain ⟨z, hz⟩ := hF.nonempty_of_mem (inter_mem d.2.1 e.2.1)
    exact ⟨⟨(z, d.1.2 ∩ e.1.2), inter_mem d.2.1 e.2.1, hz⟩, inter_subset_left,
      inter_subset_right⟩
  refine ⟨hD, ?_⟩
  obtain ⟨_, _⟩ := (isDirectedBook_iff _).mp hD
  ext s
  rw [mem_map, mem_atTop_sets]
  constructor
  · rintro ⟨a, ha⟩
    refine mem_of_superset a.2.1 fun y hy => ?_
    exact ha ⟨(y, a.1.2), a.2.1, hy⟩ (subset_rfl : a.1.2 ⊆ a.1.2)
  · intro hs
    obtain ⟨x, hx⟩ := hF.nonempty_of_mem hs
    refine ⟨⟨(x, s), hs, hx⟩, fun b hb => ?_⟩
    have hbs : b.1.2 ⊆ s := hb
    exact hbs b.2.2

/-- 1. A net converges to `x` exactly when its filter of tails converges to `x`, and `x` is a
cluster point of the net exactly when it is a cluster point of its filter of tails.
2. The filter of tails of the net of a filter `F` is `F`.
3. A filter converges to `x` exactly when its net converges to `x`, and the two have the same
   cluster points.
4. The filter of tails of a subnet contains the filter of tails of the net.

In Lean: the net of `F` is `filterNet F` on the directed set `FilterNetIndex F`. -/
@[book "thm:fil-nets-filters"]
theorem nets_and_filters :
    (∀ {D : Type u} [Preorder D], IsDirectedBook D → ∀ (x : D → X) (p : X),
      (NetTendstoBook x p ↔ map x atTop ≤ 𝓝 p) ∧
      (IsNetClusterPtBook x p ↔ ClusterPt p (map x atTop))) ∧
    (∀ (F : Filter X) [F.NeBot],
      IsDirectedBook (FilterNetIndex F) ∧ map (filterNet F) atTop = F) ∧
    (∀ (F : Filter X) [F.NeBot] (p : X), (F ≤ 𝓝 p ↔ NetTendstoBook (filterNet F) p) ∧
      (ClusterPt p F ↔ IsNetClusterPtBook (filterNet F) p)) ∧
    ∀ {D E : Type u} [Preorder D] [Preorder E], IsDirectedBook D → IsDirectedBook E →
      ∀ (x : D → X) (y : E → X), IsSubnetBook x y → map y atTop ≤ map x atTop := by
  refine ⟨fun hD x p => ⟨(nets_filters hD x p).1, (nets_filters hD x p).2.1⟩,
    fun F _ => filterNet_tails F, fun F _ p => ?_,
    fun hD hE x y hxy => (nets_filters hD x (x hD.1.some)).2.2 hE y hxy⟩
  · obtain ⟨hD, hmap⟩ := filterNet_tails F
    have h := nets_filters hD (filterNet F) p
    rw [hmap] at h
    exact ⟨h.1.symm, h.2.1.symm⟩

/-- An ultrafilter converges to each of its cluster points. -/
@[book "lem:fil-ultra-cluster"]
theorem ultra_cluster (U : Ultrafilter X) (x : X) (h : IsFilterClusterPtBook (U : Filter X) x) :
    FilterTendstoBook (U : Filter X) x :=
  filterTendstoBook_iff.mpr (Ultrafilter.clusterPt_iff.mp (isFilterClusterPtBook_iff.mp h))

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The image of an ultrafilter under a map is an ultrafilter. -/
@[book "prop:fil-image-ultrafilter"]
theorem image_ultrafilter (f : X → Y) (U : Ultrafilter X) :
    ∃ V : Ultrafilter Y, (V : Filter Y) = map f U :=
  ⟨U.map f, Ultrafilter.coe_map f U⟩

/-- A net is a universal net when for each `A` it is eventually in `A` or eventually in `Aᶜ`. -/
@[book "def:fil-universal-net"]
def IsUniversalNetBook {D : Type*} [Preorder D] (x : D → X) : Prop :=
  ∀ A : Set X, EventuallyInBook x A ∨ EventuallyInBook x Aᶜ

/-! ### Compactness -/

/-- These statements are equivalent. 1. `X` is compact. 2. Each filter on `X` has a cluster point.
3. Each ultrafilter on `X` converges. -/
@[book "thm:fil-compact-ultrafilters"]
theorem compact_ultrafilters :
    List.TFAE [CompactSpace X, ∀ F : Filter X, F.NeBot → ∃ x, ClusterPt x F,
      ∀ U : Ultrafilter X, ∃ x, (U : Filter X) ≤ 𝓝 x] := by
  tfae_have 1 → 2 := fun _ F _ =>
    let ⟨x, _, hx⟩ := isCompact_univ.exists_clusterPt (f := F) (le_principal_iff.mpr univ_mem)
    ⟨x, hx⟩
  tfae_have 2 → 3 := fun h U =>
    let ⟨x, hx⟩ := h U U.neBot
    ⟨x, Ultrafilter.clusterPt_iff.mp hx⟩
  tfae_have 3 → 1 := fun h => isCompact_univ_iff.mp
    (isCompact_iff_ultrafilter_le_nhds.mpr fun U _ => let ⟨x, hx⟩ := h U; ⟨x, mem_univ x, hx⟩)
  tfae_finish

/-- A space `X` is compact exactly when each net in `X` has a convergent subnet. -/
@[book "thm:fil-compact-nets"]
theorem compact_nets {X : Type u} [TopologicalSpace X] :
    CompactSpace X ↔ ∀ (D : Type u) [Preorder D], IsDirectedBook D → ∀ x : D → X,
      ∃ (E : Type u) (_ : Preorder E), IsDirectedBook E ∧
        ∃ y : E → X, IsSubnetBook x y ∧ ∃ p, NetTendstoBook y p := by
  constructor
  · intro _ D _ hD x
    obtain ⟨_, _⟩ := (isDirectedBook_iff D).mp hD
    obtain ⟨p, -, hp⟩ :=
      isCompact_univ.exists_clusterPt (f := map x atTop) (le_principal_iff.mpr univ_mem)
    obtain ⟨E, _, hE, y, hy, hyp⟩ :=
      (clusterPt_iff_subnet hD x p).mp ((nets_filters hD x p).2.1.mpr hp)
    exact ⟨E, inferInstance, hE, y, hy, p, hyp⟩
  · intro h
    refine isCompact_univ_iff.mp (isCompact_iff_ultrafilter_le_nhds.mpr fun U _ => ?_)
    obtain ⟨D, _, hD, x, -, hx⟩ := exists_net_of_filter (U : Filter X) (fun _ => True)
      fun s hs => let ⟨z, hz⟩ := U.neBot.nonempty_of_mem hs; ⟨z, hz, trivial⟩
    obtain ⟨E, _, hE, y, ⟨φ, hyφ, hφ⟩, p, hp⟩ := h D hD x
    refine ⟨p, mem_univ p, Ultrafilter.clusterPt_iff.mp
      (clusterPt_iff_nonempty.mpr fun V hV s hs => ?_)⟩
    obtain ⟨d₀, hd₀⟩ := hx s hs
    obtain ⟨e₀, he₀⟩ := hφ d₀
    obtain ⟨e₁, he₁⟩ := hp V hV
    obtain ⟨e, h0, h1⟩ := hE.2 e₀ e₁
    refine ⟨y e, he₁ e h1, ?_⟩
    rw [hyφ e]
    exact hd₀ _ (he₀ e h0)

end Math3.G1
