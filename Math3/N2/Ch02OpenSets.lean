/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core

/-!
# N2 Chapter 2: open sets and continuity

This module states and proves the results of Chapter 2 of the volume N2.

* Open and closed balls, open sets, closed sets, interior, closure and boundary, with their
  rules. Each notion of the book agrees with the notion of Mathlib.
* Limits of sequences, convergence coordinate by coordinate, sequences in closed sets, and the
  completeness of `ℝ^n`.
* The theorem of Bolzano and Weierstrass, compact sets and the theorem of Heine and Borel.
* Limits of functions, continuity, the sequential criterion, the rules for continuous functions
  and preimages of open and closed sets.
* The extreme value theorem and the theorem of Heine and Cantor on compact sets.
* Paths, path-connected sets and intermediate values.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and the `i`-th coordinate of a point `x` is `x i`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Metric

variable {n m : ℕ}

/-! ### Open sets and closed sets -/

/-- Open ball and closed ball: let `a ∈ ℝ^n` and `r > 0`. The open ball with centre `a` and
radius `r` is the set `B(a, r) = {x ∈ ℝ^n : ‖x - a‖ < r}`.

In Lean: the radius is any real number. By `topBall_eq`, the set is `Metric.ball a r`. The closed
ball is `topClosedBall`. -/
@[book "def:open-ball"]
def topBall (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x - a‖ < r}

/-- The open ball of the book is the ball of Mathlib. -/
theorem topBall_eq (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : topBall a r = ball a r := by
  ext x
  simp [topBall, dist_eq_norm]

/-- Open ball and closed ball: the closed ball with centre `a` and radius `r` is the set
`{x ∈ ℝ^n : ‖x - a‖ ≤ r}`.

In Lean: the radius is any real number. By `topClosedBall_eq`, the set is
`Metric.closedBall a r`. -/
@[book "def:open-ball"]
def topClosedBall (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x - a‖ ≤ r}

/-- The closed ball of the book is the closed ball of Mathlib. -/
theorem topClosedBall_eq (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    topClosedBall a r = closedBall a r := by
  ext x
  simp [topClosedBall, dist_eq_norm]

/-- Open set: a set `U ⊆ ℝ^n` is open if for each `a ∈ U` there is an `r > 0` with
`B(a, r) ⊆ U`.

In Lean: by `topIsOpen_iff`, this is `IsOpen U` of Mathlib. -/
@[book "def:open-set"]
def TopIsOpen (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ a ∈ U, ∃ r > 0, topBall a r ⊆ U

/-- A set is open in the sense of the book if and only if it is open in Mathlib. -/
theorem topIsOpen_iff (U : Set (EuclideanSpace ℝ (Fin n))) : TopIsOpen U ↔ IsOpen U := by
  rw [Metric.isOpen_iff]
  simp only [TopIsOpen, topBall_eq]

/-- Closed set: a set `F ⊆ ℝ^n` is closed if its complement `ℝ^n \ F` is open.

In Lean: by `topIsClosed_iff`, this is `IsClosed F` of Mathlib. -/
@[book "def:closed-set"]
def TopIsClosed (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  TopIsOpen Fᶜ

/-- A set is closed in the sense of the book if and only if it is closed in Mathlib. -/
theorem topIsClosed_iff (F : Set (EuclideanSpace ℝ (Fin n))) : TopIsClosed F ↔ IsClosed F := by
  rw [TopIsClosed, topIsOpen_iff, isOpen_compl_iff]

/-- Open balls are open, and closed balls are closed: for each `a ∈ ℝ^n` and `r > 0`, the ball
`B(a, r)` is open and the closed ball is closed.

In Lean: the statement holds for each real `r`. -/
@[book "prop:top-balls-open"]
theorem top_balls_open (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TopIsOpen (topBall a r) ∧ TopIsClosed (topClosedBall a r) := by
  rw [topIsOpen_iff, topIsClosed_iff, topBall_eq, topClosedBall_eq]
  exact ⟨isOpen_ball, isClosed_closedBall⟩

/-- Unions and intersections: the union of any family of open sets is open, and the intersection
of finitely many open sets is open. The intersection of any family of closed sets is closed, and
the union of finitely many closed sets is closed.

In Lean: a finite family is indexed by a `Finset`. -/
@[book "prop:top-unions-intersections"]
theorem top_unions_intersections {ι : Type*} :
    (∀ U : ι → Set (EuclideanSpace ℝ (Fin n)), (∀ i, IsOpen (U i)) → IsOpen (⋃ i, U i)) ∧
    (∀ (s : Finset ι) (U : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i ∈ s, IsOpen (U i)) → IsOpen (⋂ i ∈ s, U i)) ∧
    (∀ F : ι → Set (EuclideanSpace ℝ (Fin n)), (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) ∧
    (∀ (s : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i ∈ s, IsClosed (F i)) → IsClosed (⋃ i ∈ s, F i)) :=
  ⟨fun _ h => isOpen_iUnion h, fun _ _ h => isOpen_biInter_finset h,
    fun _ h => isClosed_iInter h, fun _ _ h => isClosed_biUnion_finset h⟩

/-- Interior: a point `a` is an interior point of a set `A ⊆ ℝ^n` if some ball `B(a, r)` lies in
`A`. The interior `int A` is the set of the interior points of `A`.

In Lean: by `topInterior_eq`, the set is `interior A` of Mathlib. -/
@[book "def:interior"]
def topInterior (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {a | ∃ r > 0, topBall a r ⊆ A}

/-- The interior of the book is the interior of Mathlib. -/
theorem topInterior_eq (A : Set (EuclideanSpace ℝ (Fin n))) : topInterior A = interior A := by
  ext a
  simp only [topInterior, Set.mem_ofPred_eq, topBall_eq, mem_interior_iff_mem_nhds,
    Metric.mem_nhds_iff]

/-- Closure: the closure of a set `A ⊆ ℝ^n` is the set of the points `a` such that each ball
`B(a, r)` contains a point of `A`.

In Lean: by `topClosure_eq`, the set is `closure A` of Mathlib. -/
@[book "def:closure"]
def topClosure (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {a | ∀ r > 0, ∃ x ∈ A, x ∈ topBall a r}

/-- The closure of the book is the closure of Mathlib. -/
theorem topClosure_eq (A : Set (EuclideanSpace ℝ (Fin n))) : topClosure A = closure A := by
  ext a
  rw [Metric.mem_closure_iff]
  simp only [topClosure, Set.mem_ofPred_eq, topBall_eq, Metric.mem_ball, dist_comm]

/-- Boundary: the boundary of a set `A ⊆ ℝ^n` is the set `∂A = closure A \ int A`.

In Lean: by `topBoundary_eq`, the set is `frontier A` of Mathlib. -/
@[book "def:boundary"]
def topBoundary (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  topClosure A \ topInterior A

/-- The boundary of the book is the frontier of Mathlib. -/
theorem topBoundary_eq (A : Set (EuclideanSpace ℝ (Fin n))) : topBoundary A = frontier A := by
  rw [topBoundary, topClosure_eq, topInterior_eq, frontier]

/-- Interior and closure: let `A ⊆ ℝ^n`. Then `int A` is open, and each open set inside `A` lies
in `int A`; the closure of `A` is closed, and each closed set that contains `A` contains the
closure; `A` is open exactly when `A = int A`, and closed exactly when `A` is its closure.

In Lean: by `topInterior_eq` and `topClosure_eq`, the interior and the closure are
`interior A` and `closure A`. -/
@[book "prop:top-interior-closure"]
theorem top_interior_closure (A : Set (EuclideanSpace ℝ (Fin n))) :
    (IsOpen (interior A) ∧ ∀ U, IsOpen U → U ⊆ A → U ⊆ interior A) ∧
    (IsClosed (closure A) ∧ ∀ F, IsClosed F → A ⊆ F → closure A ⊆ F) ∧
    (IsOpen A ↔ A = interior A) ∧ (IsClosed A ↔ A = closure A) :=
  ⟨⟨isOpen_interior, fun _ hU h => interior_maximal h hU⟩,
    ⟨isClosed_closure, fun _ hF h => closure_minimal h hF⟩,
    (eq_comm.trans interior_eq_iff_isOpen).symm, (eq_comm.trans closure_eq_iff_isClosed).symm⟩

/-! ### Sequences -/

/-- Limit of a sequence in `ℝ^n`: a sequence `(x_k)` of points of `ℝ^n` converges to `a ∈ ℝ^n` if
for each `ε > 0` there is an `N` such that `‖x_k - a‖ < ε` for all `k ≥ N`.

In Lean: by `topTendsto_iff`, this is `Tendsto x atTop (𝓝 a)` of Mathlib. -/
@[book "def:top-sequence-limit"]
def TopTendsto (x : ℕ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ N, ∀ k ≥ N, ‖x k - a‖ < ε

/-- The limit of the book is the limit of Mathlib. -/
theorem topTendsto_iff (x : ℕ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    TopTendsto x a ↔ Tendsto x atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  simp only [TopTendsto, dist_eq_norm]

/-- Convergence coordinate by coordinate: a sequence `(x_k)` in `ℝ^n` converges to `a` if and
only if `x_{k,i} → a_i` for each coordinate `i`. -/
@[book "prop:coordinatewise-convergence"]
theorem coordinatewise_convergence (x : ℕ → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto x atTop (𝓝 a) ↔ ∀ i, Tendsto (fun k => x k i) atTop (𝓝 (a i)) := by
  constructor
  · intro h i
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => y i := by fun_prop
    exact (hc.tendsto a).comp h
  · intro h
    have h1 : Tendsto (fun k => WithLp.ofLp (x k)) atTop (𝓝 (WithLp.ofLp a)) :=
      tendsto_pi_nhds.2 h
    have hc : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
      fun_prop
    simpa [Function.comp_def] using (hc.tendsto _).comp h1

/-- Closed sets contain their limits: let `A ⊆ ℝ^n`. A point `a` lies in the closure of `A` if
and only if `a` is the limit of a sequence of points of `A`. The set `A` is closed if and only if
the limit of each convergent sequence of points of `A` lies in `A`. -/
@[book "prop:top-closed-sequences"]
theorem top_closed_sequences (A : Set (EuclideanSpace ℝ (Fin n))) :
    (∀ a, a ∈ closure A ↔
      ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ A) ∧ Tendsto x atTop (𝓝 a)) ∧
    (IsClosed A ↔ ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)),
      (∀ k, x k ∈ A) → Tendsto x atTop (𝓝 a) → a ∈ A) :=
  ⟨fun _ => mem_closure_iff_seq_limit,
    ⟨fun h _ _ hx hxa => h.isSeqClosed hx hxa,
      fun h => isSeqClosed_iff_isClosed.1 fun x a hx hxa => h x a hx hxa⟩⟩

/-- Cauchy sequences converge: each Cauchy sequence in `ℝ^n` converges. -/
@[book "prop:top-cauchy-complete"]
theorem top_cauchy_complete (x : ℕ → EuclideanSpace ℝ (Fin n)) (hx : CauchySeq x) :
    ∃ a, Tendsto x atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete hx

/-! ### Compact sets -/

/-- Bolzano-Weierstrass theorem in `ℝ^n`: each bounded sequence in `ℝ^n` has a convergent
subsequence.

In Lean: the subsequence is `x ∘ φ` with `φ` strictly increasing. -/
@[book "thm:bolzano-weierstrass-rn"]
theorem bolzano_weierstrass_rn (x : ℕ → EuclideanSpace ℝ (Fin n)) (hx : ∃ C, ∀ k, ‖x k‖ ≤ C) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨a, -, φ, hφ, h⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := 0) (r := C))
    fun k => mem_closedBall_zero_iff.2 (hC k)
  exact ⟨a, φ, hφ, h⟩

/-- Compact set: a set `K ⊆ ℝ^n` is compact if each sequence of points of `K` has a subsequence
that converges to a point of `K`.

In Lean: by `topIsCompact_iff`, this is `IsCompact K` of Mathlib. -/
@[book "def:compact-rn"]
def TopIsCompact (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ K) →
    ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

/-- A set is compact in the sense of the book if and only if it is compact in Mathlib. -/
theorem topIsCompact_iff (K : Set (EuclideanSpace ℝ (Fin n))) : TopIsCompact K ↔ IsCompact K := by
  rw [isCompact_iff_isSeqCompact]
  exact ⟨fun h x hx => h x hx, fun h x hx => h hx⟩

/-- Heine-Borel theorem: a set `K ⊆ ℝ^n` is compact if and only if it is closed and bounded. -/
@[book "thm:heine-borel"]
theorem heine_borel (K : Set (EuclideanSpace ℝ (Fin n))) :
    TopIsCompact K ↔ IsClosed K ∧ ∃ C, ∀ x ∈ K, ‖x‖ ≤ C := by
  rw [topIsCompact_iff, Metric.isCompact_iff_isClosed_bounded, isBounded_iff_forall_norm_le]

/-! ### Limits and continuity -/

/-- Limit of a function of several variables: let `a` be an accumulation point of `D`. The
function `f` has the limit `L ∈ ℝ^m` at `a` if for each `ε > 0` there is a `δ > 0` such that
`‖f(x) - L‖ < ε` for all `x ∈ D` with `0 < ‖x - a‖ < δ`.

In Lean: the point `a` need not be an accumulation point of `D`. The function is defined on all
of `ℝ^n`, and only its values on `D` count. By `topHasLimit_iff`, this is
`Tendsto f (𝓝[D \ {a}] a) (𝓝 L)` of Mathlib. -/
@[book "def:top-function-limit"]
def TopHasLimit (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, 0 < ‖x - a‖ → ‖x - a‖ < δ → ‖f x - L‖ < ε

/-- The limit of the book is a limit of Mathlib along the punctured neighbourhoods in `D`. -/
theorem topHasLimit_iff (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin m)) :
    TopHasLimit D f a L ↔ Tendsto f (𝓝[D \ {a}] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    rw [dist_eq_norm] at hxd ⊢
    exact h x hx.1 (norm_pos_iff.2 (sub_ne_zero.2 hx.2)) hxd
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxa hxd => ?_⟩
    have h1 := h ⟨hx, fun hx' => (norm_pos_iff.1 hxa) (sub_eq_zero.2 hx')⟩
      (by rwa [dist_eq_norm])
    rwa [dist_eq_norm] at h1

/-- Continuity in `ℝ^n`: the function `f` is continuous at `a ∈ D` if for each `ε > 0` there is
a `δ > 0` such that `‖f(x) - f(a)‖ < ε` for all `x ∈ D` with `‖x - a‖ < δ`.

In Lean: the function is defined on all of `ℝ^n`, and only its values on `D` count. By
`topContinuousAt_iff`, this is `ContinuousWithinAt f D a` of Mathlib. Continuity on `D` is
`TopContinuousOn`. -/
@[book "def:continuous-rn"]
def TopContinuousAt (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, ‖x - a‖ < δ → ‖f x - f a‖ < ε

/-- Continuity in the sense of the book is continuity within `D` in Mathlib. -/
theorem topContinuousAt_iff (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin n)) :
    TopContinuousAt D f a ↔ ContinuousWithinAt f D a := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    rw [dist_eq_norm] at hxd ⊢
    exact h x hx hxd
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    have h1 := h hx (by rwa [dist_eq_norm])
    rwa [dist_eq_norm] at h1

/-- Continuity in `ℝ^n`: the function `f` is continuous on `D` if it is continuous at each point
of `D`.

In Lean: by `topContinuousOn_iff`, this is `ContinuousOn f D` of Mathlib. -/
@[book "def:continuous-rn"]
def TopContinuousOn (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ a ∈ D, TopContinuousAt D f a

/-- Continuity on `D` in the sense of the book is `ContinuousOn` of Mathlib. -/
theorem topContinuousOn_iff (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    TopContinuousOn D f ↔ ContinuousOn f D :=
  ⟨fun h a ha => (topContinuousAt_iff D f a).1 (h a ha),
    fun h a ha => (topContinuousAt_iff D f a).2 (h a ha)⟩

/-- The sequential criterion for a limit of Mathlib along `𝓝[S] a`. -/
theorem top_tendsto_nhdsWithin_iff_seq {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {a : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin m)} :
    Tendsto f (𝓝[S] a) (𝓝 L) ↔ ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ S) →
      Tendsto x atTop (𝓝 a) → Tendsto (fun k => f (x k)) atTop (𝓝 L) := by
  constructor
  · intro h x hxS hx
    exact h.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hxS⟩)
  · intro h
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    rw [tendsto_nhdsWithin_iff] at hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx.2
    exact (tendsto_add_atTop_iff_nat N).1
      (h (fun k => x (k + N)) (fun k => hN _ (Nat.le_add_left N k))
        ((tendsto_add_atTop_iff_nat N).2 hx.1))

/-- Sequential criterion in `ℝ^n`: the function `f : D → ℝ^m` is continuous at `a ∈ D` if and
only if `f(x_k) → f(a)` for each sequence `(x_k)` in `D` with `x_k → a`. In the same way,
`lim_{x → a} f(x) = L` if and only if `f(x_k) → L` for each sequence in `D \ {a}` that converges
to `a`.

In Lean: continuity at `a` on `D` is `ContinuousWithinAt f D a`, and the limit is
`Tendsto f (𝓝[D \ {a}] a) (𝓝 L)`, as in `topContinuousAt_iff` and `topHasLimit_iff`. The point
`a` need not lie in `D`. -/
@[book "prop:top-sequential-criterion"]
theorem top_sequential_criterion (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin n)) :
    (ContinuousWithinAt f D a ↔ ∀ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, x k ∈ D) →
      Tendsto x atTop (𝓝 a) → Tendsto (fun k => f (x k)) atTop (𝓝 (f a))) ∧
    ∀ L, (Tendsto f (𝓝[D \ {a}] a) (𝓝 L) ↔ ∀ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ D \ {a}) → Tendsto x atTop (𝓝 a) → Tendsto (fun k => f (x k)) atTop (𝓝 L)) :=
  ⟨top_tendsto_nhdsWithin_iff_seq, fun _ => top_tendsto_nhdsWithin_iff_seq⟩

/-- Building continuous functions: a map `f = (f_1, ..., f_m) : D → ℝ^m` is continuous at `a` if
and only if each component `f_i` is. Sums, products and quotients (where the denominator is not
`0`) of continuous functions `D → ℝ` are continuous. If `f` is continuous at `a` and `g` is
continuous at `f(a)`, then `g ∘ f` is continuous at `a`. Linear maps, the coordinate functions
`x ↦ x_i` and the norm `x ↦ ‖x‖` are continuous on `ℝ^n`.

In Lean: continuity at `a` on `D` is `ContinuousWithinAt`. In the rule for `g ∘ f` the map `g` is
defined on a set `E` that contains `f(D)`, and it is continuous at `f(a)` on `E`. -/
@[book "prop:top-continuity-rules"]
theorem top_continuity_rules (D : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    (∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      ContinuousWithinAt f D a ↔ ∀ i, ContinuousWithinAt (fun x => f x i) D a) ∧
    (∀ g h : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousWithinAt g D a →
      ContinuousWithinAt h D a →
      ContinuousWithinAt (fun x => g x + h x) D a ∧
      ContinuousWithinAt (fun x => g x * h x) D a ∧
      (h a ≠ 0 → ContinuousWithinAt (fun x => g x / h x) D a)) ∧
    (∀ {p : ℕ} (E : Set (EuclideanSpace ℝ (Fin m)))
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)), Set.MapsTo f D E →
      ContinuousWithinAt f D a → ContinuousWithinAt g E (f a) → ContinuousWithinAt (g ∘ f) D a) ∧
    (∀ T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m), Continuous T) ∧
    (∀ i, Continuous fun x : EuclideanSpace ℝ (Fin n) => x i) ∧
    Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ := by
  refine ⟨fun f => ⟨fun h i => ?_, fun h => ?_⟩, fun g h hg hh => ⟨hg.add hh, hg.mul hh,
    fun h0 => hg.div hh h0⟩, fun E f g hDE hf hg => hg.comp hf hDE,
    fun T => LinearMap.continuous_of_finiteDimensional T, fun i => by fun_prop,
    continuous_norm⟩
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin m) => y i := by fun_prop
    exact hc.continuousAt.comp_continuousWithinAt h
  · have h1 : ContinuousWithinAt (fun x => WithLp.ofLp (f x)) D a := continuousWithinAt_pi.2 h
    have hc : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by
      fun_prop
    simpa [Function.comp_def] using hc.continuousAt.comp_continuousWithinAt h1

/-- Preimages of open and closed sets: let `f : ℝ^n → ℝ^m` be continuous. If `U ⊆ ℝ^m` is open,
then `f⁻¹(U)` is open. If `F ⊆ ℝ^m` is closed, then `f⁻¹(F)` is closed. -/
@[book "prop:top-preimages"]
theorem top_preimages {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) :
    (∀ U, IsOpen U → IsOpen (f ⁻¹' U)) ∧ ∀ F, IsClosed F → IsClosed (f ⁻¹' F) :=
  ⟨fun _ hU => hU.preimage hf, fun _ hF => hF.preimage hf⟩

/-! ### Extreme values and uniform continuity -/

/-- Extreme value theorem in `ℝ^n`: let `K ⊆ ℝ^n` be compact and not empty, and let
`f : K → ℝ` be continuous. Then there are points `p, q ∈ K` with `f(p) ≤ f(x) ≤ f(q)` for all
`x ∈ K`.

In Lean: `f` is defined on all of `ℝ^n` and continuous on `K`. -/
@[book "thm:extreme-value-rn"]
theorem extreme_value_rn {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hne : K.Nonempty) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f K) :
    ∃ p ∈ K, ∃ q ∈ K, ∀ x ∈ K, f p ≤ f x ∧ f x ≤ f q := by
  obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne hf
  obtain ⟨q, hq, hqmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨p, hp, q, hq, fun x hx => ⟨isMinOn_iff.1 hpmin x hx, isMaxOn_iff.1 hqmax x hx⟩⟩

/-- Heine-Cantor theorem in `ℝ^n`: a continuous function `f : K → ℝ^m` on a compact set
`K ⊆ ℝ^n` is uniformly continuous on `K`.

In Lean: `f` is defined on all of `ℝ^n` and continuous on `K`, and uniform continuity is
written with `ε` and `δ`. -/
@[book "thm:uniform-continuity-rn"]
theorem uniform_continuity_rn {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ < δ → ‖f x - f y‖ < ε := by
  simpa only [dist_eq_norm] using
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf)

/-! ### Path-connected sets -/

/-- Path and path-connected set: a path in a set `A ⊆ ℝ^n` is a continuous map
`γ : [0, 1] → A`. It joins its start `γ(0)` to its end `γ(1)`. The set `A` is path-connected if
each two points of `A` are joined by a path in `A`.

In Lean: a path is a map `γ : ℝ → ℝ^n` that is continuous on `[0, 1]` and maps `[0, 1]` into
`A`. By `topPathConnected_iff`, for a set that is not empty this is `IsPathConnected A` of
Mathlib. -/
@[book "def:path-connected"]
def TopPathConnected (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Set.Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A

/-- A set that is not empty is path-connected in the sense of the book if and only if it is
path-connected in Mathlib. -/
theorem topPathConnected_iff {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) :
    TopPathConnected A ↔ IsPathConnected A := by
  constructor
  · intro h
    rw [isPathConnected_iff]
    refine ⟨hA, fun a ha b hb => ?_⟩
    obtain ⟨γ, hγ, h0, h1, hγA⟩ := h a ha b hb
    refine ⟨{ toFun := fun t => γ t
              continuous_toFun := hγ.comp_continuous continuous_subtype_val fun t => t.2
              source' := by simpa using h0
              target' := by simpa using h1 }, fun t => hγA t t.2⟩
  · intro h a ha b hb
    obtain ⟨γ, hγ⟩ := h.joinedIn a ha b hb
    exact ⟨γ.extend, γ.continuous_extend.continuousOn, γ.extend_zero, γ.extend_one,
      fun t ht => by rw [γ.extend_apply ht]; exact hγ _⟩

/-- Intermediate values on path-connected sets: let `A ⊆ ℝ^n` be path-connected and let
`f : A → ℝ` be continuous. If `a, b ∈ A` and `c` is a number between `f(a)` and `f(b)`, then
`f(x) = c` for some `x ∈ A`.

In Lean: `f` is defined on all of `ℝ^n` and continuous on `A`, and `c` lies in
`Set.uIcc (f a) (f b)`. -/
@[book "prop:path-connected-ivt"]
theorem path_connected_ivt {A : Set (EuclideanSpace ℝ (Fin n))} (hA : TopPathConnected A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f A) {a b : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ A) (hb : b ∈ A) {c : ℝ} (hc : c ∈ Set.uIcc (f a) (f b)) :
    ∃ x ∈ A, f x = c := by
  have hpc : IsPreconnected A :=
    ((topPathConnected_iff ⟨a, ha⟩).1 hA).isConnected.isPreconnected
  rcases le_total (f a) (f b) with hab | hab
  · rw [Set.uIcc_of_le hab] at hc
    exact hpc.intermediate_value ha hb hf hc
  · rw [Set.uIcc_of_ge hab] at hc
    exact hpc.intermediate_value hb ha hf hc

end Math3.N2
