/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Math3.Core

/-!
# N3 Chapter 6: Connectedness

The statements of Chapter 6 of N3 Real Analysis. A connected set of the book is a set with no
separation, and the empty set is one of them. Mathlib calls such a set preconnected
(`IsPreconnected`), and keeps `IsConnected` for the preconnected sets that are not empty. The
component of a point is `connectedComponent`, and a path is a `Path` on `unitInterval`.

These statements are not stated here: `def:mcon-epsilon-chain` and `prop:mcon-epsilon-chain` on
chains of points, and `prop:mcon-sine-curve` on the topologist's sine curve.
-/

namespace Math3.N3

open Set Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### Connected spaces -/

/-- A separation of a metric space `X` is a pair `(U, V)` of open sets of `X` that are disjoint
and nonempty, with `U ∪ V = X`. -/
@[book "def:mcon-separation"]
def IsSeparation (U V : Set X) : Prop :=
  IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ

/-- A metric space `X` is connected when it has no separation. -/
@[book "def:mcon-connected"]
def IsConnectedMetric (X : Type*) [MetricSpace X] : Prop :=
  ¬ ∃ U V : Set X, IsSeparation U V

/-- A subset `A` of a metric space is a connected set when `A` with the subspace metric is a
connected space. -/
@[book "def:mcon-connected"]
def IsConnectedSet (A : Set X) : Prop :=
  IsConnectedMetric A

/-- The connected spaces of the book are the preconnected spaces of Mathlib. -/
theorem isConnectedMetric_iff : IsConnectedMetric X ↔ PreconnectedSpace X := by
  simp only [IsConnectedMetric, IsSeparation, not_exists]
  constructor
  · intro h
    refine ⟨fun u v hu hv huv hu' hv' => ?_⟩
    simp only [univ_inter] at hu' hv' ⊢
    by_contra hne
    exact h u v ⟨hu, hv, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne),
      hu', hv', univ_subset_iff.mp huv⟩
  · rintro h u v ⟨hu, hv, hd, hun, hvn, huv⟩
    obtain ⟨x, hx⟩ := h.isPreconnected_univ u v hu hv huv.ge (by simpa using hun)
      (by simpa using hvn)
    exact hd.ne_of_mem hx.2.1 hx.2.2 rfl

/-- The connected sets of the book are the preconnected sets of Mathlib. -/
theorem isConnectedSet_iff (A : Set X) : IsConnectedSet A ↔ IsPreconnected A :=
  isConnectedMetric_iff.trans isPreconnected_iff_preconnectedSpace.symm

/-- For a metric space `X`, the following are equivalent.
1. The space `X` is connected.
2. The only subsets of `X` that are both open and closed are `∅` and `X`.
3. Each continuous map `f : X → {0, 1}` is constant. Here `{0, 1}` has the metric of `ℝ`.

In Lean: the map of part 3 is a continuous `f : X → ℝ` with each value `0` or `1`. -/
@[book "prop:mcon-two-values"]
theorem two_values :
    List.TFAE [PreconnectedSpace X, ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ,
      ∀ f : X → ℝ, Continuous f → (∀ x, f x = 0 ∨ f x = 1) → ∀ x y, f x = f y] := by
  tfae_have 1 ↔ 2 := preconnectedSpace_iff_clopen
  tfae_have 1 → 3 := by
    intro _ f hf h01 x y
    have key : ∀ a b, f a = 0 → f b = 1 → False := fun a b ha hb => by
      obtain ⟨z, hz⟩ := intermediate_value_univ a b hf
        (show (1 / 2 : ℝ) ∈ Icc (f a) (f b) by rw [ha, hb]; norm_num)
      rcases h01 z with h | h <;> rw [h] at hz <;> norm_num at hz
    rcases h01 x with hx | hx <;> rcases h01 y with hy | hy
    · rw [hx, hy]
    · exact (key x y hx hy).elim
    · exact (key y x hy hx).elim
    · rw [hx, hy]
  tfae_have 3 → 1 := by
    intro h
    refine preconnectedSpace_of_forall_constant fun f hf x y => ?_
    have hg : Continuous fun x => if f x then (1 : ℝ) else 0 :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp hf
    have := h _ hg (fun x => by cases f x <;> simp) x y
    cases hfx : f x <;> cases hfy : f y <;> simp_all
  tfae_finish

/-! ### Connected sets of the real line -/

/-- A nonempty subset of `ℝ` is connected exactly when it is an interval.

In Lean: an interval is an order-connected set (`Set.OrdConnected`). The statement holds for the
empty set too, so it is stated with no hypothesis. -/
@[book "thm:mcon-intervals"]
theorem intervals (s : Set ℝ) : IsPreconnected s ↔ s.OrdConnected :=
  isPreconnected_iff_ordConnected

/-- Let `X` be a connected metric space and let `f : X → ℝ` be continuous. If `x, y ∈ X` and `c`
lies between `f(x)` and `f(y)`, then `f(z) = c` for some `z ∈ X`. -/
@[book "cor:mcon-ivt"]
theorem ivt [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f) (x y : X) {c : ℝ}
    (hc : c ∈ uIcc (f x) (f y)) : ∃ z, f z = c := by
  rcases le_total (f x) (f y) with h | h
  · rw [uIcc_of_le h] at hc
    exact intermediate_value_univ x y hf hc
  · rw [uIcc_of_ge h] at hc
    exact intermediate_value_univ y x hf hc

/-! ### Images, unions and closures -/

/-- Let `f : X → Y` be continuous and let `A ⊆ X` be connected. Then `f(A)` is a connected set. -/
@[book "thm:mcon-image"]
theorem image_connected {f : X → Y} (hf : Continuous f) {A : Set X} (hA : IsPreconnected A) :
    IsPreconnected (f '' A) :=
  hA.image f hf.continuousOn

/-- 1. Let `(A_i)_{i ∈ I}` be connected sets with a common point `p`. Then `⋃ A_i` is a connected
set.
2. Let `A_0` be connected and let each of the connected sets `A_i` meet `A_0`. Then
`A_0 ∪ ⋃ A_i` is a connected set. -/
@[book "prop:mcon-unions"]
theorem unions {ι : Type*} (A : ι → Set X) :
    ((⋂ i, A i).Nonempty → (∀ i, IsPreconnected (A i)) → IsPreconnected (⋃ i, A i)) ∧
    ∀ A₀ : Set X, IsPreconnected A₀ → (∀ i, IsPreconnected (A i)) → (∀ i, (A₀ ∩ A i).Nonempty) →
      IsPreconnected (A₀ ∪ ⋃ i, A i) := by
  refine ⟨isPreconnected_iUnion, fun A₀ h₀ hA hmeet => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using h₀
  · have hU : A₀ ∪ ⋃ i, A i = ⋃ i, (A₀ ∪ A i) := by
      ext x
      simp only [mem_union, mem_iUnion]
      exact ⟨fun h => h.elim (fun h => ⟨i₀, Or.inl h⟩) fun ⟨i, hi⟩ => ⟨i, Or.inr hi⟩,
        fun ⟨i, hi⟩ => hi.imp id fun h => ⟨i, h⟩⟩
    rw [hU]
    obtain ⟨p, hp⟩ := hmeet i₀
    refine isPreconnected_iUnion ⟨p, mem_iInter.mpr fun i => Or.inl hp.1⟩ fun i => ?_
    exact h₀.union' (hmeet i) (hA i)

/-- Let `A` be a connected set and let `A ⊆ B ⊆ closure A`. Then `B` is a connected set. In
particular, `closure A` is a connected set. -/
@[book "prop:mcon-closure"]
theorem closure_connected {A B : Set X} (hA : IsPreconnected A) (hAB : A ⊆ B)
    (hB : B ⊆ closure A) : IsPreconnected B ∧ IsPreconnected (closure A) :=
  ⟨hA.subset_closure hAB hB, hA.closure⟩

/-! ### Components -/

/-- Let `X` be a metric space and let `x ∈ X`. The component of `x` is the union `C(x)` of all
connected subsets of `X` that contain `x`. -/
@[book "def:mcon-component"]
def component (x : X) : Set X :=
  ⋃₀ {A | IsPreconnected A ∧ x ∈ A}

/-- The component of the book is `connectedComponent` of Mathlib. -/
theorem component_eq (x : X) : component x = connectedComponent x :=
  rfl

/-- Let `X` be a metric space.
1. Each component `C(x)` is connected, and each connected set that contains `x` lies in `C(x)`.
2. Two components are equal or disjoint, so the components form a partition of `X`.
3. Each connected subset of `X` lies in one component.
4. Each component is closed. If there are finitely many components, each of them is also open.

In Lean: part 3 is for nonempty connected sets.

Partial: That each component is open when there are finitely many components is left out. -/
@[book "thm:mcon-components"]
theorem components (x y : X) :
    (IsPreconnected (connectedComponent x) ∧
      ∀ s : Set X, IsPreconnected s → x ∈ s → s ⊆ connectedComponent x) ∧
    (connectedComponent x = connectedComponent y ∨
      Disjoint (connectedComponent x) (connectedComponent y)) ∧
    (∀ s : Set X, IsPreconnected s → s.Nonempty → ∃ z, s ⊆ connectedComponent z) ∧
    IsClosed (connectedComponent x) :=
  ⟨⟨isPreconnected_connectedComponent, fun _ hs hx => hs.subset_connectedComponent hx⟩,
    (em _).imp_right connectedComponent_disjoint,
    fun _ hs ⟨z, hz⟩ => ⟨z, hs.subset_connectedComponent hz⟩, isClosed_connectedComponent⟩

/-- A metric space is totally disconnected when each of its components is a single point. -/
@[book "def:mcon-totally-disconnected"]
def IsTotallyDisconnectedMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, connectedComponent x = {x}

/-- The totally disconnected spaces of the book are those of Mathlib. -/
theorem isTotallyDisconnectedMetric_iff :
    IsTotallyDisconnectedMetric X ↔ TotallyDisconnectedSpace X :=
  totallyDisconnectedSpace_iff_connectedComponent_singleton.symm

/-! ### Paths -/

/-- A path in a metric space `X` is a continuous map `γ : [0, 1] → X`. It joins its start `γ(0)`
to its end `γ(1)`.

In Lean: `[0, 1]` is `unitInterval`. A path with a given start and end is a `Path`. -/
@[book "def:mcon-path"]
abbrev PathIn (X : Type*) [MetricSpace X] : Type _ :=
  C(unitInterval, X)

/-- A metric space `X` is path-connected when any two of its points are joined by a path in `X`.
-/
@[book "def:mcon-path-connected"]
def IsPathConnectedMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : PathIn X, γ 0 = x ∧ γ 1 = y

/-- A nonempty space is path-connected in the sense of the book exactly when it is a
`PathConnectedSpace`. Mathlib asks a path-connected space to be nonempty. -/
theorem isPathConnectedMetric_iff [Nonempty X] :
    IsPathConnectedMetric X ↔ PathConnectedSpace X := by
  constructor
  · intro h
    refine ⟨inferInstance, fun x y => ?_⟩
    obtain ⟨γ, h0, h1⟩ := h x y
    exact ⟨{ toContinuousMap := γ, source' := h0, target' := h1 }⟩
  · intro h x y
    let γ := (PathConnectedSpace.joined x y).somePath
    exact ⟨γ.toContinuousMap, γ.source, γ.target⟩

/-- Each path-connected metric space is connected.

In Lean: this is stated for a path-connected set. -/
@[book "thm:mcon-path-connected"]
theorem path_connected {s : Set X} (hs : IsPathConnected s) : IsConnected s :=
  hs.isConnected

/-- Points `x` and `y` are joined by a polygonal path in `U` when there are points
`x = v 0, v 1, ..., v m = y` such that each segment `[v i, v (i + 1)]` lies in `U`. The path runs
along these segments, one after the other. For `m = 0` the path stays at the point `x ∈ U`. -/
def JoinedByPolygonIn {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) (x y : E) : Prop :=
  x ∈ U ∧ ∃ (m : ℕ) (v : ℕ → E), v 0 = x ∧ v m = y ∧ ∀ i < m, segment ℝ (v i) (v (i + 1)) ⊆ U

section Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polygonal path from `x` to `y` followed by one from `y` to `z` is one from `x` to `z`. -/
theorem JoinedByPolygonIn.trans {U : Set E} {x y z : E} (h₁ : JoinedByPolygonIn U x y)
    (h₂ : JoinedByPolygonIn U y z) : JoinedByPolygonIn U x z := by
  obtain ⟨hx, m, v, hv0, hvm, hv⟩ := h₁
  obtain ⟨-, m', v', hv0', hvm', hv'⟩ := h₂
  have hw : ∀ i, m ≤ i → (if i ≤ m then v i else v' (i - m)) = v' (i - m) := by
    intro i hi
    split_ifs with h
    · rw [show i = m by omega, Nat.sub_self, hvm, hv0']
    · rfl
  refine ⟨hx, m + m', fun i => if i ≤ m then v i else v' (i - m), ?_, ?_, fun i hi => ?_⟩
  · simp only [Nat.zero_le, ite_true, hv0]
  · change (if m + m' ≤ m then v (m + m') else v' (m + m' - m)) = z
    rw [hw (m + m') (by omega), Nat.add_sub_cancel_left, hvm']
  · by_cases him : i < m
    · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ite_true]
      exact hv i him
    · simp only
      rw [hw i (by omega), hw (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]
      exact hv' (i - m) (by omega)

/-- If the segment `[x, y]` lies in `U`, then `x` and `y` are joined by a polygonal path in `U`. -/
theorem joinedByPolygonIn_of_segment {U : Set E} {x y : E} (h : segment ℝ x y ⊆ U) :
    JoinedByPolygonIn U x y :=
  ⟨h (left_mem_segment ℝ x y), 1, fun i => if i = 0 then x else y, by simp, by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

/-- Two points joined by a polygonal path in `U` are joined by a path in `U`. -/
theorem JoinedByPolygonIn.joinedIn {U : Set E} {x y : E} (h : JoinedByPolygonIn U x y) :
    JoinedIn U x y := by
  obtain ⟨hx, m, v, rfl, rfl, hv⟩ := h
  have key : ∀ k ≤ m, JoinedIn U (v 0) (v k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact JoinedIn.refl hx
    | succ k ih =>
      intro hk
      have hs : JoinedIn (segment ℝ (v k) (v (k + 1))) (v k) (v (k + 1)) :=
        ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).joinedIn _
          (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
      exact (ih (by omega)).trans (hs.mono (hv k (by omega)))
  exact key m le_rfl

end Polygon

/-- Let `U ⊆ ℝ^n` be open and connected. Then any two points of `U` are joined by a polygonal
path in `U`. In particular, `U` is path-connected.

In Lean: a connected set of the book is `IsPreconnected`, and the polygonal path is
`JoinedByPolygonIn`. -/
@[book "thm:mcon-open-path-connected"]
theorem open_path_connected {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hc : IsPreconnected U) :
    (∀ x ∈ U, ∀ y ∈ U, JoinedByPolygonIn U x y) ∧ ∀ x ∈ U, ∀ y ∈ U, JoinedIn U x y := by
  have hP : ∀ x ∈ U, ∀ y ∈ U, JoinedByPolygonIn U x y := by
    intro x hx y hy
    refine hc.induction₂' (JoinedByPolygonIn U) (fun z hz => ?_)
      (fun a b c _ _ _ hab hbc => hab.trans hbc) hx hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr)] with w hw
    exact ⟨joinedByPolygonIn_of_segment
        (((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hball),
      joinedByPolygonIn_of_segment
        (((convex_ball z r).segment_subset hw (Metric.mem_ball_self hr)).trans hball)⟩
  exact ⟨hP, fun x hx y hy => (hP x hx y hy).joinedIn⟩

/-! ### Uses of connectedness -/

/-- Let `X` be a connected metric space. A point `p ∈ X` is a cut point of `X` when `X \ {p}` is
not connected. -/
@[book "def:mcon-cut-point"]
def IsCutPoint (p : X) : Prop :=
  ¬ IsPreconnected ({p}ᶜ : Set X)

/-- Let `h : X → Y` be a homeomorphism and let `p ∈ X`. Then `X \ {p}` and `Y \ {h(p)}` are
homeomorphic, and they have the same number of components. In particular, if `X` is connected,
then `p` is a cut point of `X` exactly when `h(p)` is a cut point of `Y`.

In Lean: the two complements are homeomorphic, and `p` is a cut point if and only if `h(p)` is one.

Partial: That the two complements have the same number of components is left out. -/
@[book "prop:mcon-cut-points"]
theorem cut_points (h : X ≃ₜ Y) (p : X) :
    Nonempty (({p}ᶜ : Set X) ≃ₜ ({h p}ᶜ : Set Y)) ∧ (IsCutPoint p ↔ IsCutPoint (h p)) := by
  have himg : h '' ({p}ᶜ : Set X) = {h p}ᶜ := by
    rw [image_compl_eq h.bijective, image_singleton]
  refine ⟨⟨(h.image _).trans (Homeomorph.setCongr himg)⟩, ?_⟩
  simp only [IsCutPoint, ← himg, h.isPreconnected_image]

/-- Let `X` be connected and let `Y` be totally disconnected. Each continuous map `f : X → Y` is
constant. -/
@[book "prop:mcon-constant"]
theorem constant_of_totally_disconnected [PreconnectedSpace X] [TotallyDisconnectedSpace Y]
    {f : X → Y} (hf : Continuous f) (x y : X) : f x = f y :=
  (isPreconnected_range hf).subsingleton (mem_range_self x) (mem_range_self y)

end Math3.N3
