/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 12: the theorem of Poincaré and Bendixson

The Lean form of the definitions and results of Chapter 12 of N4 Ordinary Differential Equations.
The system is `x' = f(x)` with `f : E → E`, and as in Chapter 3 its flow is a pair `(J, φ)`. The
book works in the plane; the definitions that do not need the plane are made for a normed space `E`,
and the transversals and the Poincaré map are on `ℝ × ℝ`. Mathlib has the `ω`-limit set
`omegaLimit` of a filter; the book uses sequences of times, so the definitions are made here.

These statements are not stated here: the parts of `thm:pbt-limit-set` on compactness,
connectedness, invariance and the distance, the flow box `lem:pbt-flow-box`, the monotone crossings
`thm:pbt-monotone`, the single crossing `prop:pbt-one-crossing`, the theorem of Poincaré and
Bendixson `thm:pbt-poincare-bendixson` and its general form `cor:pbt-general`, the boundary
condition `lem:pbt-boundary`, the periodic orbit in a trapping region `thm:pbt-trapping`, the system
of van der Pol `prop:pbt-van-der-pol`, the stability of a cycle `thm:pbt-cycle-stability`, and the
system of Liénard `prop:pbt-lienard`.
-/

namespace Math3.N4

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Periodic orbits and limit cycles -/

/-- A solution `x` of `x' = f(x)` is periodic if it is defined on `ℝ`, it is not constant, and
there is a `T > 0` with `x(t + T) = x(t)` for all `t`.

In Lean: the period `T` is any number with this property.

Partial: The period as the smallest such `T` is left out. -/
@[book "def:pbt-periodic-orbit"]
def IsPeriodicSolBook (f : E → E) (x : ℝ → E) : Prop :=
  (∀ t, HasDerivAt x (f (x t)) t) ∧ (∃ s t, x s ≠ x t) ∧ ∃ T > 0, ∀ t, x (t + T) = x t

/-- The orbit of a periodic solution is a periodic orbit, or closed orbit. -/
@[book "def:pbt-periodic-orbit"]
def IsPeriodicOrbitBook (f : E → E) (Γ : Set E) : Prop :=
  ∃ x : ℝ → E, IsPeriodicSolBook f x ∧ range x = Γ

/-- A periodic orbit `Γ` is a limit cycle if some neighbourhood of `Γ` contains no other periodic
orbit. -/
@[book "def:pbt-limit-cycle"]
def IsLimitCycleBook (f : E → E) (Γ : Set E) : Prop :=
  IsPeriodicOrbitBook f Γ ∧ ∃ U ∈ 𝓝ˢ Γ, ∀ Γ' : Set E, IsPeriodicOrbitBook f Γ' → Γ' ⊆ U → Γ' = Γ

/-- A limit cycle `Γ` is attracting if it has a neighbourhood `U` such that
`dist(φ_t(ξ), Γ) → 0` as `t → ∞` for each `ξ ∈ U`.

In Lean: the solution from `ξ` exists for all `t ≥ 0`.

Partial: The repelling limit cycle is left out. -/
@[book "def:pbt-limit-cycle"]
def IsAttractingCycleBook (f : E → E) (J : E → Set ℝ) (φ : ℝ → E → E) (Γ : Set E) : Prop :=
  IsLimitCycleBook f Γ ∧ ∃ U ∈ 𝓝ˢ Γ, ∀ ξ ∈ U,
    Ici 0 ⊆ J ξ ∧ Tendsto (fun t => infDist (φ t ξ) Γ) atTop (𝓝 0)

/-! ### Limit sets -/

/-- Let `ξ ∈ W` be a point whose solution exists for all `t ≥ 0`. The `ω`-limit set `ω(ξ)` is the
set of points `q` for which there are times `t_k → ∞` with `φ_{t_k}(ξ) → q`.

In Lean: the condition that the solution exists for all `t ≥ 0` is not part of the definition. -/
@[book "def:pbt-omega-limit"]
def omegaLimitBook (φ : ℝ → E → E) (ξ : E) : Set E :=
  {q | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun k => φ (t k) ξ) atTop (𝓝 q)}

/-- When the solution exists for all `t ≤ 0`, the `α`-limit set `α(ξ)` is the set of points `q` for
which there are times `t_k → -∞` with `φ_{t_k}(ξ) → q`. -/
@[book "def:pbt-omega-limit"]
def alphaLimitBook (φ : ℝ → E → E) (ξ : E) : Set E :=
  {q | ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (fun k => φ (t k) ξ) atTop (𝓝 q)}

omit [NormedSpace ℝ E] in
/-- Let the solution of `ξ` lie in a compact set `K` for all `t ≥ 0`. Then `ω(ξ)` is a nonempty,
compact, connected and invariant subset of `K`, and `dist(φ_t(ξ), ω(ξ)) → 0` as `t → ∞`.

In Lean: the first part, `ω(ξ)` is nonempty and lies in `K`.

Partial: That `ω(ξ)` is compact, connected and invariant, and that the distance from the solution to
`ω(ξ)` tends to `0`, is left out. -/
theorem omegaLimit_nonempty_subset_book (φ : ℝ → E → E) (ξ : E) (K : Set E) (hK : IsCompact K)
    (hφ : ∀ t ≥ 0, φ t ξ ∈ K) :
    (omegaLimitBook φ ξ).Nonempty ∧ omegaLimitBook φ ξ ⊆ K := by
  constructor
  · obtain ⟨q, -, ψ, hψ, hlim⟩ :=
      hK.tendsto_subseq (x := fun k : ℕ => φ k ξ) fun k => hφ k (Nat.cast_nonneg k)
    exact ⟨q, fun k => (ψ k : ℝ), tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop, hlim⟩
  · rintro q ⟨t, ht, hq⟩
    exact hK.isClosed.mem_of_tendsto hq ((ht.eventually_ge_atTop 0).mono fun k hk => hφ _ hk)

/-! ### Transversals, trapping regions and the Poincaré map -/

/-- Let `p ∈ W` and let `v ∈ ℝ²` be a unit vector. The open segment `L = {p + s v : a < s < b}`
with `a < b` is a transversal if its closure `L̄` lies in `W` and `F(x)` is not parallel to `v` at
any `x ∈ L̄`.

In Lean: the field `F` is on `ℝ × ℝ`. The vector `v` is a unit vector when `v₁² + v₂² = 1`, the
closure of `L` is the set of the points `p + s v` with `a ≤ s ≤ b`, and `F(x)` is not parallel to
`v` when `F₁(x) v₂ - F₂(x) v₁ ≠ 0`. -/
@[book "def:pbt-transversal"]
def IsTransversalBook (F : ℝ × ℝ → ℝ × ℝ) (W : Set (ℝ × ℝ)) (p v : ℝ × ℝ) (a b : ℝ) : Prop :=
  v.1 ^ 2 + v.2 ^ 2 = 1 ∧ a < b ∧ (∀ s ∈ Icc a b, p + s • v ∈ W) ∧
    ∀ s ∈ Icc a b, (F (p + s • v)).1 * v.2 - (F (p + s • v)).2 * v.1 ≠ 0

/-- A trapping region is a compact set `K ⊆ W` that is positively invariant: `φ_t(ξ)` exists and
lies in `K` for all `ξ ∈ K` and `t ≥ 0`. -/
@[book "def:pbt-trapping"]
def IsTrappingBook (W : Set E) (J : E → Set ℝ) (φ : ℝ → E → E) (K : Set E) : Prop :=
  IsCompact K ∧ K ⊆ W ∧ ∀ ξ ∈ K, ∀ t ≥ 0, t ∈ J ξ ∧ φ t ξ ∈ K

/-- Let `Γ` be a periodic orbit through `p` and `L` a transversal through `p` with the unit vector
`v`. The Poincaré map, or return map, of `Γ` on `L` is the function `P` defined for small `|s|` by
`φ_{τ(p + s v)}(p + s v) = p + P(s) v`. The number `τ(p + s v)` is the return time.

In Lean: the property of the pair `(τ, P)`, on `ℝ × ℝ`. The small `|s|` are the `s` with
`|s| < δ` for some `δ > 0`. The conditions that `τ` is the first return time and that `Γ` and `L`
are as above are not part of the definition. -/
@[book "def:pbt-poincare-map"]
def IsPoincareMapBook (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (p v : ℝ × ℝ) (τ : ℝ × ℝ → ℝ) (P : ℝ → ℝ) :
    Prop :=
  ∃ δ > 0, ∀ s : ℝ, |s| < δ → φ (τ (p + s • v)) (p + s • v) = p + P s • v

end Math3.N4
