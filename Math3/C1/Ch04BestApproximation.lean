/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Math3.C1.Ch03Interpolation
import Math3.Core

/-!
# C1 Chapter 4: Best Approximation

The statements of Chapter 4 of C1 Numerical Analysis. A best approximation `BapBest W f w` from
a subspace `W` of a normed space is a point of `W` that no point of `W` beats. It exists when
`W` has finite dimension, and in an inner product space it is unique and equal to the
orthogonal projection `W.starProjection f`. The chapter also defines the Hilbert matrix, the
orthogonal polynomials of a weight, the Chebyshev polynomials (Mathlib's
`Polynomial.Chebyshev.T`), the minimax approximation, the Chebyshev coefficients and the
Bernstein ellipse.

These statements are not stated here: the three-term recurrence `thm:bap-three-term`, the real
zeros of orthogonal polynomials `prop:bap-zeros-real`, the minimal property of the Chebyshev
polynomials `thm:bap-chebyshev-minimal`, the equioscillation theorem `thm:bap-equioscillation`,
the bound of de la Vallee Poussin `prop:bap-de-la-vallee-poussin`, the decay of the Chebyshev
coefficients `prop:bap-bv-decay` and `thm:bap-analytic-decay`. The near-best property of
Chebyshev interpolation `prop:bap-near-best` is given with the Lebesgue constant in place of its
logarithmic bound.
-/

namespace Math3.C1

open Polynomial

/-! ### Best approximation in a normed space -/

/-- `w` is a best approximation from the subspace `W` to `f`: it lies in `W`, and no point of `W`
is nearer to `f`.

In Lean: the book asks for `‖f - w‖ = dist(f, W)`; `bapBest_iff_infDist` shows that the two
conditions agree. -/
@[book "def:bap-best"]
def BapBest {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (W : Submodule ℝ V)
    (f w : V) : Prop :=
  w ∈ W ∧ ∀ u ∈ W, ‖f - w‖ ≤ ‖f - u‖

/-- For `w ∈ W`, `w` is a best approximation exactly when `‖f - w‖` is the distance from `f`
to `W`. -/
theorem bapBest_iff_infDist {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ V) {f w : V} (hw : w ∈ W) :
    BapBest W f w ↔ ‖f - w‖ = Metric.infDist f W := by
  constructor
  · rintro ⟨-, h⟩
    apply le_antisymm
    · refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun u hu => ?_
      rw [dist_eq_norm]
      exact h u hu
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hw
  · intro h
    refine ⟨hw, fun u hu => ?_⟩
    rw [h, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hu

/-- **Existence of a best approximation.** A finite dimensional subspace `W` of a normed space
holds a best approximation to each `f`. -/
@[book "thm:bap-existence"]
theorem bap_existence {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Submodule ℝ V)
    [FiniteDimensional ℝ W] (f : V) : ∃ w, BapBest W f w := by
  have hK : IsCompact (((↑) : W → V) '' Metric.closedBall (0 : W) (2 * ‖f‖)) :=
    (isCompact_closedBall (0 : W) _).image continuous_subtype_val
  have h0K : (0 : V) ∈ ((↑) : W → V) '' Metric.closedBall (0 : W) (2 * ‖f‖) :=
    ⟨0, Metric.mem_closedBall_self (by positivity), rfl⟩
  obtain ⟨w, ⟨w', -, rfl⟩, hmin⟩ :=
    hK.exists_isMinOn ⟨0, h0K⟩ (f := fun v : V => ‖f - v‖) (by fun_prop)
  refine ⟨w', w'.2, fun u hu => ?_⟩
  by_cases hu' : ‖u‖ ≤ 2 * ‖f‖
  · refine isMinOn_iff.mp hmin u ⟨⟨u, hu⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu'
  · have h1 : ‖f - (w' : V)‖ ≤ ‖f - 0‖ := isMinOn_iff.mp hmin 0 h0K
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le u f
    rw [norm_sub_rev] at h2
    linarith [not_le.mp hu']

/-- In an inner product space, with `P f` the orthogonal projection of `f` on `W`,
`‖f - u‖² = ‖f - P f‖² + ‖P f - u‖²` for `u ∈ W`. -/
theorem bap_pythagoras {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (f : V) {u : V} (hu : u ∈ W) :
    ‖f - u‖ ^ 2 = ‖f - W.starProjection f‖ ^ 2 + ‖W.starProjection f - u‖ ^ 2 := by
  have h : f - u = (f - W.starProjection f) + (W.starProjection f - u) := by abel
  rw [h, norm_add_sq_real, Submodule.starProjection_inner_eq_zero f _
    (W.sub_mem (W.starProjection_apply_mem f) hu)]
  ring

/-- **Uniqueness in the 2-norm.** In an inner product space a finite dimensional subspace `W`
holds exactly one best approximation to `f`. It is the orthogonal projection `P f` of `f` on
`W`, and `f - P f` is orthogonal to `W`. -/
@[book "prop:bap-unique-2-norm"]
theorem bap_unique_two_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] (f : V) :
    (∃! w, BapBest W f w) ∧ BapBest W f (W.starProjection f) ∧
      ∀ u ∈ W, inner ℝ (f - W.starProjection f) u = 0 := by
  have hP : BapBest W f (W.starProjection f) := by
    refine ⟨W.starProjection_apply_mem f, fun u hu => ?_⟩
    have h := bap_pythagoras W f hu
    nlinarith [norm_nonneg (f - W.starProjection f), norm_nonneg (f - u),
      sq_nonneg ‖W.starProjection f - u‖]
  refine ⟨⟨_, hP, fun w hw => ?_⟩, hP, fun u hu => Submodule.starProjection_inner_eq_zero f u hu⟩
  have h := bap_pythagoras W f hw.1
  have h1 := hw.2 _ (W.starProjection_apply_mem f)
  have h2 := hP.2 w hw.1
  have h3 : ‖f - w‖ = ‖f - W.starProjection f‖ := le_antisymm h1 h2
  rw [h3] at h
  have h4 : ‖W.starProjection f - w‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h4)).symm

/-! ### Least squares -/

/-- The Hilbert matrix of order `n`, with the entries `1 / (i + j + 1)`. -/
@[book "def:bap-hilbert"]
noncomputable def bapHilbert (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / ((i : ℝ) + j + 1)

/-- The Hilbert matrix is the Gram matrix of the monomials on `[0, 1]`. -/
theorem bapHilbert_eq_integral (n : ℕ) (i j : Fin n) :
    bapHilbert n i j = ∫ x in (0 : ℝ)..1, x ^ (i : ℕ) * x ^ (j : ℕ) := by
  simp_rw [← pow_add]
  rw [integral_pow, one_pow, zero_pow (Nat.add_one_ne_zero _), sub_zero, bapHilbert,
    Matrix.of_apply]
  push_cast
  ring

/-- A sequence of orthogonal polynomials for the weight `w` on `(a, b)`: `p k` has degree `k`,
and `∫ p j p k w = 0` for `j ≠ k`. -/
@[book "def:bap-orthogonal-polynomials"]
def BapOrthogonalPolys (a b : ℝ) (w : ℝ → ℝ) (p : ℕ → ℝ[X]) : Prop :=
  (∀ k, (p k).degree = k) ∧
    ∀ j k, j ≠ k → ∫ x in a..b, (p j).eval x * (p k).eval x * w x = 0

/-! ### Chebyshev polynomials -/

/-- The Chebyshev polynomial `T n`, Mathlib's `Polynomial.Chebyshev.T`. -/
@[book "def:bap-chebyshev-t"]
noncomputable def bapChebyshevT (n : ℕ) : ℝ[X] :=
  Polynomial.Chebyshev.T ℝ n

/-- `T n (cos θ) = cos (n θ)`. -/
theorem bapChebyshevT_cos (n : ℕ) (θ : ℝ) :
    (bapChebyshevT n).eval (Real.cos θ) = Real.cos (n * θ) := by
  rw [bapChebyshevT, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

/-- The recurrence `T (n + 2) = 2 X T (n + 1) - T n`. -/
theorem bapChebyshevT_add_two (n : ℕ) :
    bapChebyshevT (n + 2) = 2 * X * bapChebyshevT (n + 1) - bapChebyshevT n := by
  simp only [bapChebyshevT]
  push_cast
  rw [Polynomial.Chebyshev.T_add_two]

/-! ### Minimax approximation -/

/-- The largest error `max |f x - p x|` of `p` on `[a, b]`. -/
noncomputable def bapSupErr (a b : ℝ) (f : ℝ → ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x => |f x - p.eval x|) '' Set.Icc a b)

/-- A minimax approximation of degree `n` to `f` on `[a, b]`: a polynomial of degree at most `n`
whose largest error on `[a, b]` is the least among such polynomials. -/
@[book "def:bap-minimax"]
def BapMinimax (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ n ∧ ∀ q : ℝ[X], q.natDegree ≤ n → bapSupErr a b f p ≤ bapSupErr a b f q

/-- Chebyshev interpolation is near-best: if `p` is a minimax approximation of degree `n ≥ 1` to a
continuous `f` on `[-1, 1]`, then the interpolant `p_n` of `f` at the Chebyshev points
`cos (j π / n)` has `|f t - p_n t| ≤ (1 + Λ_n) E_n(f)` on `[-1, 1]`, with the Lebesgue constant
`Λ_n` of the Chebyshev points.

In Lean: the bound is given with the Lebesgue constant `Λ_n` of the Chebyshev points.

Partial: The bound `Λ_n ≤ 1 + (2 / π) log (n + 1)`, which gives the factor
`2 + (2 / π) log (n + 1)`, is left out. -/
theorem bap_near_best {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {p : ℝ[X]} (hp : BapMinimax (-1) 1 n f p) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |f t - (Lagrange.interpolate Finset.univ (itpChebyshevPoint n)
          fun i => f (itpChebyshevPoint n i)).eval t| ≤
        (1 + itpLebesgueConst (itpChebyshevPoint n) (-1) 1) * bapSupErr (-1) 1 f p := by
  have hdeg : p.degree < ↑(n + 1) :=
    (degree_le_of_natDegree_le hp.1).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hbdd : BddAbove ((fun x => |f x - p.eval x|) '' Set.Icc (-1) 1) :=
    isCompact_Icc.bddAbove_image (hf.sub p.continuous.continuousOn).abs
  exact itp_lebesgue (itpChebyshevPoint_injective hn) (itpChebyshevPoint_mem n) f hdeg
    fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩

/-! ### Chebyshev series -/

/-- The Chebyshev coefficients `a k = (2 / π) ∫₀^π f(cos θ) cos(k θ) dθ`, and `a 0` is half of
this expression with `k = 0`. -/
@[book "def:bap-chebyshev-series"]
noncomputable def bapChebCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 / Real.pi else 2 / Real.pi) *
    ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos (k * θ)

/-- The truncation `f_n = ∑ a k T k` of degree `n` of the Chebyshev series. -/
noncomputable def bapChebTrunc (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (bapChebCoeff f k) * bapChebyshevT k

/-- The Bernstein ellipse `E ρ`: the image of the circle `|z| = ρ` under `z ↦ (z + 1 / z) / 2`. -/
@[book "def:bap-bernstein-ellipse"]
noncomputable def bapBernsteinEllipse (ρ : ℝ) : Set ℂ :=
  (fun z : ℂ => (z + z⁻¹) / 2) '' Metric.sphere 0 ρ

end Math3.C1
