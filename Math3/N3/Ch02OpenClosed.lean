/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences
import Math3.Core

/-!
# N3 Chapter 2: Open and Closed Sets

The statements of Chapter 2 of N3 Real Analysis. The book form of each notion is a definition
here, with a proof that it agrees with Mathlib: `IsOpen`, `Filter.Tendsto` to `𝓝 a`, `IsClosed`,
`closure`, `interior`, `frontier`, `Dense` and `TopologicalSpace.SeparableSpace`. A subspace of a
metric space is a subtype with the subspace topology.

The space `ℓ^∞` is not separable: this is `thm:mtop-linf-not-separable`, and it is not stated
here.
-/

universe u

namespace Math3.N3

open Filter Topology Metric Set

variable {X : Type*} [MetricSpace X]

/-! ### Open sets and limits -/

/-- A set `U ⊆ X` is an open set of `X` when for each `x ∈ U` there is a radius `r > 0` with
`B(x, r) ⊆ U`.

In Lean: by `isOpenSet_iff`, this is `IsOpen U`. -/
@[book "def:mtop-open-set"]
def IsOpenSet (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U

/-- The open sets of the book are the open sets of Mathlib. -/
theorem isOpenSet_iff (U : Set X) : IsOpenSet U ↔ IsOpen U :=
  Metric.isOpen_iff.symm

/-- For each `x ∈ X` and `r > 0`, the ball `B(x, r)` is an open set. -/
@[book "prop:mtop-ball-open"]
theorem ball_open (x : X) (r : ℝ) : IsOpenSet (ball x r) :=
  (isOpenSet_iff _).mpr isOpen_ball

/-- 1. The empty set and `X` are open.
2. The union of any family of open sets is open.
3. The intersection of finitely many open sets is open. -/
@[book "thm:mtop-open-set-algebra"]
theorem open_set_algebra :
    (IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X)) ∧
    (∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → IsOpen (⋃ i, U i)) ∧
    ∀ (ι : Type u) [Finite ι] (U : ι → Set X), (∀ i, IsOpen (U i)) → IsOpen (⋂ i, U i) :=
  ⟨⟨isOpen_empty, isOpen_univ⟩, fun _ _ h => isOpen_iUnion h,
    fun _ _ _ h => isOpen_iInter_of_finite h⟩

/-- A sequence `(x_n)` in `X` converges to `x ∈ X` when `d(x_n, x) → 0`: for each `ε > 0` there is
an `N` with `d(x_n, x) < ε` for all `n ≥ N`. The point `x` is then the limit of the sequence.

In Lean: by `convergesTo_iff`, this is `Tendsto x atTop (𝓝 a)`. -/
@[book "def:mtop-limit"]
def ConvergesTo (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (x n) a < ε

/-- Convergence of the book is convergence in Mathlib. -/
theorem convergesTo_iff (x : ℕ → X) (a : X) : ConvergesTo x a ↔ Tendsto x atTop (𝓝 a) :=
  Metric.tendsto_atTop.symm

/-- A sequence in a metric space has at most one limit. A convergent sequence is bounded. -/
@[book "prop:mtop-limit-unique"]
theorem limit_unique (x : ℕ → X) {a b : X} (ha : Tendsto x atTop (𝓝 a)) :
    (Tendsto x atTop (𝓝 b) → a = b) ∧ Bornology.IsBounded (range x) :=
  ⟨fun hb => tendsto_nhds_unique ha hb, isBounded_range_of_tendsto x ha⟩

/-! ### Closed sets -/

/-- A set `F ⊆ X` is a closed set of `X` when its complement `X \ F` is open.

In Lean: by `isClosedSet_iff`, this is `IsClosed F`. -/
@[book "def:mtop-closed-set"]
def IsClosedSet (F : Set X) : Prop :=
  IsOpenSet Fᶜ

/-- The closed sets of the book are the closed sets of Mathlib. -/
theorem isClosedSet_iff (F : Set X) : IsClosedSet F ↔ IsClosed F := by
  rw [IsClosedSet, isOpenSet_iff, isOpen_compl_iff]

/-- The sets `∅` and `X` are closed. The intersection of any family of closed sets is closed, and
the union of finitely many closed sets is closed. -/
@[book "cor:mtop-closed-set-algebra"]
theorem closed_set_algebra :
    (IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X)) ∧
    (∀ (ι : Type u) (F : ι → Set X), (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) ∧
    ∀ (ι : Type u) [Finite ι] (F : ι → Set X), (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i) :=
  ⟨⟨isClosed_empty, isClosed_univ⟩, fun _ _ h => isClosed_iInter h,
    fun _ _ _ h => isClosed_iUnion_of_finite h⟩

/-- A set `F ⊆ X` is closed exactly when it has this property: if `x_n ∈ F` for each `n` and
`x_n → x` in `X`, then `x ∈ F`. -/
@[book "thm:mtop-closed-sequential"]
theorem closed_sequential (F : Set X) :
    IsClosed F ↔ ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ F) → Tendsto x atTop (𝓝 a) → a ∈ F :=
  ⟨fun h _ _ hx ha => h.isSeqClosed hx ha,
    fun h => isSeqClosed_iff_isClosed.mp fun _ _ hx ha => h _ _ hx ha⟩

/-! ### Limit points, interior, closure and boundary -/

/-- Let `A ⊆ X`. A point `x ∈ X` is a limit point of `A` when each ball `B(x, r)` contains a point
of `A` other than `x`.

In Lean: by `isLimitPoint_iff`, this says `x ∈ closure (A \ {x})`. -/
@[book "def:mtop-limit-point"]
def IsLimitPoint (A : Set X) (x : X) : Prop :=
  ∀ r > 0, ∃ y ∈ A, y ≠ x ∧ y ∈ ball x r

/-- A point is a limit point of `A` exactly when it lies in the closure of `A \ {x}`. -/
theorem isLimitPoint_iff (A : Set X) (x : X) : IsLimitPoint A x ↔ x ∈ closure (A \ {x}) := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun r _ => ⟨?_, ?_⟩
  · rintro ⟨y, hyA, hyx, hy⟩
    exact ⟨y, ⟨hyA, hyx⟩, by rwa [dist_comm]⟩
  · rintro ⟨y, ⟨hyA, hyx⟩, hy⟩
    exact ⟨y, hyA, hyx, by rwa [mem_ball, dist_comm]⟩

/-- A point `a ∈ A` is an isolated point of `A` when some ball `B(a, r)` contains no point of `A`
other than `a`. -/
@[book "def:mtop-isolated-point"]
def IsIsolatedPoint (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∃ r > 0, ∀ y ∈ A, y ∈ ball a r → y = a

/-- For `A ⊆ X` and `x ∈ X` these are equivalent:

1. `x` is a limit point of `A`;
2. there is a sequence of points of `A \ {x}` that converges to `x`;
3. each ball about `x` contains infinitely many points of `A`. -/
@[book "prop:mtop-limit-point-sequence"]
theorem limit_point_sequence (A : Set X) (x : X) :
    List.TFAE [IsLimitPoint A x,
      ∃ a : ℕ → X, (∀ n, a n ∈ A \ {x}) ∧ Tendsto a atTop (𝓝 x),
      ∀ r > 0, (A ∩ ball x r).Infinite] := by
  tfae_have 1 ↔ 2 := by
    rw [isLimitPoint_iff, mem_closure_iff_seq_limit]
  tfae_have 3 → 1 := by
    intro h r hr
    obtain ⟨y, ⟨hyA, hy⟩, hyx⟩ := ((h r hr).sdiff (finite_singleton x)).nonempty
    exact ⟨y, hyA, hyx, hy⟩
  tfae_have 1 → 3 := by
    intro h r hr
    by_contra hfin
    rw [not_infinite] at hfin
    have hS : IsClosed ((A ∩ ball x r) \ {x}) := (hfin.subset sdiff_subset).isClosed
    have hx : x ∈ ((A ∩ ball x r) \ {x})ᶜ := fun hx => hx.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hx
    obtain ⟨y, hyA, hyx, hy⟩ := h (min ε r) (lt_min hε hr)
    exact hball (ball_subset_ball (min_le_left _ _) hy)
      ⟨⟨hyA, ball_subset_ball (min_le_right _ _) hy⟩, hyx⟩
  tfae_finish

/-- Let `A ⊆ X`. A point `x` is an interior point of `A` when some ball `B(x, r)` lies inside `A`.
The set of the interior points of `A` is the interior of `A`.

In Lean: by `interiorSet_eq`, this is `interior A`. -/
@[book "def:mtop-interior"]
def interiorSet (A : Set X) : Set X :=
  {x | ∃ r > 0, ball x r ⊆ A}

/-- The interior of the book is the interior of Mathlib. -/
theorem interiorSet_eq (A : Set X) : interiorSet A = interior A := by
  ext x
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rfl

/-- Let `A ⊆ X`. The closure of `A` is the set of the points `x ∈ X` with `d(x, A) = 0`. In other
words, `x` lies in the closure when each ball `B(x, r)` contains a point of `A`.

In Lean: the definition is the second form, which also holds for `A = ∅`. By `closureSet_eq`,
this is `closure A`. -/
@[book "def:mtop-closure"]
def closureSet (A : Set X) : Set X :=
  {x | ∀ r > 0, ∃ a ∈ A, dist x a < r}

/-- The closure of the book is the closure of Mathlib. -/
theorem closureSet_eq (A : Set X) : closureSet A = closure A := by
  ext x
  rw [Metric.mem_closure_iff]
  rfl

/-- The boundary of `A ⊆ X` is the set `∂A = closure A \ int A`.

In Lean: by `boundarySet_eq`, this is `frontier A`. -/
@[book "def:mtop-boundary"]
def boundarySet (A : Set X) : Set X :=
  closure A \ interior A

/-- The boundary of the book is the frontier of Mathlib. -/
theorem boundarySet_eq (A : Set X) : boundarySet A = frontier A :=
  rfl

/-- Let `A ⊆ X`.

1. The closure of `A` is the set of the limits of the convergent sequences of points of `A`. It
   is also the union of `A` and its limit points.
2. The closure of `A` is closed, and it lies inside each closed set that contains `A`. So `A` is
   closed exactly when `A = closure A`.
3. The interior `int A` is open, and it contains each open set that lies inside `A`. So `A` is
   open exactly when `A = int A`.
4. The complement of the closure is the interior of the complement. -/
@[book "thm:mtop-closure-limits"]
theorem closure_limits (A : Set X) :
    (∀ x, x ∈ closure A ↔ ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ Tendsto a atTop (𝓝 x)) ∧
    (∀ x, x ∈ closure A ↔ x ∈ A ∨ IsLimitPoint A x) ∧
    (IsClosed (closure A) ∧ (∀ F, IsClosed F → A ⊆ F → closure A ⊆ F) ∧
      (IsClosed A ↔ closure A = A)) ∧
    (IsOpen (interior A) ∧ (∀ U, IsOpen U → U ⊆ A → U ⊆ interior A) ∧
      (IsOpen A ↔ interior A = A)) ∧
    (closure A)ᶜ = interior Aᶜ := by
  refine ⟨fun x => mem_closure_iff_seq_limit, fun x => ?_,
    ⟨isClosed_closure, fun F hF hAF => closure_minimal hAF hF, closure_eq_iff_isClosed.symm⟩,
    ⟨isOpen_interior, fun U hU hUA => interior_maximal hUA hU, interior_eq_iff_isOpen.symm⟩,
    (interior_compl).symm⟩
  rw [isLimitPoint_iff]
  constructor
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      rwa [sdiff_singleton_eq_self hxA]
  · rintro (hx | hx)
    · exact subset_closure hx
    · exact closure_mono sdiff_subset hx

/-! ### Dense sets and separable spaces -/

/-- A set `D ⊆ X` is a dense subset of `X` when the closure of `D` is `X`. In other words, each
ball `B(x, r)` of `X` contains a point of `D`.

In Lean: the definition is the second form. By `isDenseSet_iff`, this is `Dense D`. -/
@[book "def:mtop-dense"]
def IsDenseSet (D : Set X) : Prop :=
  ∀ x : X, ∀ r > 0, ∃ d ∈ D, dist x d < r

/-- The dense sets of the book are the dense sets of Mathlib. -/
theorem isDenseSet_iff (D : Set X) : IsDenseSet D ↔ Dense D := by
  rw [Metric.dense_iff]
  refine forall₃_congr fun x r _ => ⟨?_, ?_⟩
  · rintro ⟨d, hd, hdx⟩
    exact ⟨d, by rwa [mem_ball, dist_comm], hd⟩
  · rintro ⟨d, hdx, hd⟩
    exact ⟨d, hd, by rwa [mem_ball, dist_comm] at hdx⟩

/-- A metric space is separable when it has a countable dense subset.

In Lean: by `isSeparable_iff`, this is `TopologicalSpace.SeparableSpace X`. -/
@[book "def:mtop-separable"]
def IsSeparable (X : Type*) [MetricSpace X] : Prop :=
  ∃ D : Set X, D.Countable ∧ IsDenseSet D

/-- The separable spaces of the book are the separable spaces of Mathlib. -/
theorem isSeparable_iff : IsSeparable X ↔ TopologicalSpace.SeparableSpace X := by
  constructor
  · rintro ⟨D, hD, hdense⟩
    exact ⟨⟨D, hD, (isDenseSet_iff D).mp hdense⟩⟩
  · intro h
    obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense X
    exact ⟨D, hD, (isDenseSet_iff D).mpr hdense⟩

/-! ### Equivalent metrics -/

section Equivalent

variable {Y : Type*}

/-- The open sets of a function `d : Y → Y → ℝ`: a set `U` is open for `d` when each `x ∈ U` has
an `r > 0` with `{y : d(x, y) < r} ⊆ U`. -/
def IsOpenFor (d : Y → Y → ℝ) (U : Set Y) : Prop :=
  ∀ x ∈ U, ∃ r > 0, {y | d x y < r} ⊆ U

/-- Two metrics `d` and `d'` on one set `X` are equivalent metrics when they give the same open
sets.

In Lean: the metrics are functions `d d' : Y → Y → ℝ`, and the open sets are those of
`IsOpenFor`. -/
@[book "def:mtop-equivalent-metrics"]
def AreEquivalentMetrics (d d' : Y → Y → ℝ) : Prop :=
  ∀ U : Set Y, IsOpenFor d U ↔ IsOpenFor d' U

/-- The balls of a metric are open for it. -/
theorem isOpenFor_ball {d : Y → Y → ℝ} (hd : ∀ x y z, d x z ≤ d x y + d y z) (x : Y) (r : ℝ) :
    IsOpenFor d {y | d x y < r} := by
  intro y hy
  refine ⟨r - d x y, sub_pos.mpr hy, fun z hz => ?_⟩
  have := hd x y z
  simp only [mem_ofPred_eq] at hz ⊢
  linarith

/-- For two metrics `d` and `d'` on `X`, these are equivalent:

1. `d` and `d'` are equivalent;
2. for each `x ∈ X` and `r > 0` there is an `s > 0` with `B_{d'}(x, s) ⊆ B_d(x, r)`, and the same
   with `d` and `d'` exchanged.

In particular, if there are constants `a, b > 0` with `a d ≤ d' ≤ b d`, then `d` and `d'` are
equivalent.

In Lean: the conditions 1 and 2 of the book are equivalent. A metric is used here only through its
triangle inequality and `d(x, x) = 0`.

Partial: Condition 3, that `d` and `d'` give the same convergent sequences with the same limits, is
left out. -/
@[book "prop:mtop-equivalent-same-open"]
theorem equivalent_same_open {d d' : Y → Y → ℝ}
    (hd0 : ∀ x, d x x = 0) (hd'0 : ∀ x, d' x x = 0)
    (hd : ∀ x y z, d x z ≤ d x y + d y z) (hd' : ∀ x y z, d' x z ≤ d' x y + d' y z) :
    (AreEquivalentMetrics d d' ↔
      (∀ x, ∀ r > 0, ∃ s > 0, {y | d' x y < s} ⊆ {y | d x y < r}) ∧
      (∀ x, ∀ r > 0, ∃ s > 0, {y | d x y < s} ⊆ {y | d' x y < r})) ∧
    ∀ a b : ℝ, 0 < a → 0 < b → (∀ x y, a * d x y ≤ d' x y ∧ d' x y ≤ b * d x y) →
      AreEquivalentMetrics d d' := by
  have key : (∀ x, ∀ r > 0, ∃ s > 0, {y | d' x y < s} ⊆ {y | d x y < r}) →
      (∀ x, ∀ r > 0, ∃ s > 0, {y | d x y < s} ⊆ {y | d' x y < r}) →
      AreEquivalentMetrics d d' := by
    intro h1 h2 U
    constructor
    · intro hU x hx
      obtain ⟨r, hr, hrU⟩ := hU x hx
      obtain ⟨s, hs, hsr⟩ := h1 x r hr
      exact ⟨s, hs, hsr.trans hrU⟩
    · intro hU x hx
      obtain ⟨r, hr, hrU⟩ := hU x hx
      obtain ⟨s, hs, hsr⟩ := h2 x r hr
      exact ⟨s, hs, hsr.trans hrU⟩
  refine ⟨⟨fun h => ⟨fun x r hr => ?_, fun x r hr => ?_⟩, fun h => key h.1 h.2⟩, ?_⟩
  · exact (h _).mp (isOpenFor_ball hd x r) x (by simp [hd0, hr])
  · exact (h _).mpr (isOpenFor_ball hd' x r) x (by simp [hd'0, hr])
  · intro a b ha hb hab
    refine key (fun x r hr => ⟨a * r, mul_pos ha hr, fun y hy => ?_⟩)
      (fun x r hr => ⟨r / b, div_pos hr hb, fun y hy => ?_⟩)
    · have := (hab x y).1
      simp only [mem_ofPred_eq] at hy ⊢
      nlinarith
    · have := (hab x y).2
      simp only [mem_ofPred_eq] at hy ⊢
      rw [lt_div_iff₀ hb] at hy
      nlinarith

end Equivalent

/-! ### Subspaces -/

/-- Let `Y ⊆ X` have the subspace metric. A set `U ⊆ Y` is open in `Y`, or relatively open in `Y`,
when it is an open set of the metric space `Y`. A set is closed in `Y` when its complement in `Y`
is open in `Y`.

In Lean: `Y` is the subtype of the set, with the subspace metric of Mathlib. -/
@[book "def:mtop-relatively-open"]
def IsRelativelyOpen (Y : Set X) (U : Set Y) : Prop :=
  IsOpen U

/-- Let `Y ⊆ X`. A set `U ⊆ Y` is open in `Y` exactly when `U = Y ∩ V` for some set `V` open in
`X`. A set `C ⊆ Y` is closed in `Y` exactly when `C = Y ∩ F` for some set `F` closed in `X`.

In Lean: a set of the subtype `Y` is the preimage of `V` under the inclusion `Y → X`. -/
@[book "prop:mtop-relatively-open"]
theorem relatively_open (Y : Set X) :
    (∀ U : Set Y, IsRelativelyOpen Y U ↔ ∃ V : Set X, IsOpen V ∧ U = Subtype.val ⁻¹' V) ∧
    ∀ C : Set Y, IsClosed C ↔ ∃ F : Set X, IsClosed F ∧ C = Subtype.val ⁻¹' F := by
  refine ⟨fun U => ?_, fun C => ?_⟩
  · rw [IsRelativelyOpen, isOpen_induced_iff]
    exact exists_congr fun V => and_congr_right fun _ => eq_comm
  · rw [isClosed_induced_iff]
    exact exists_congr fun F => and_congr_right fun _ => eq_comm

end Math3.N3
