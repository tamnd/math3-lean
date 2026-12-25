/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Math3.Core

/-!
# N3 Chapter 8: Contraction Mappings

The statements of Chapter 8 of N3 Real Analysis. A contraction with the constant `K` is
`ContractingWith K f` of Mathlib, where `K : NNReal`, and its fixed point is
`ContractingWith.fixedPoint f hf`. The space `𝒦(X)` of the nonempty compact sets is
`NonemptyCompacts X`, and its metric is the Hausdorff distance.

These statements are not stated here: the integral equations of Fredholm and Volterra
(`def:cmap-integral-equation`, `thm:cmap-volterra`), the weighted norm and the theorems of Picard
and Lindelöf (`def:cmap-weighted-norm`, `thm:cmap-picard-lindelof`, `thm:cmap-picard-local`),
`thm:cmap-dependence`, the theorem of Hutchinson and the attractor (`thm:cmap-hutchinson`,
`def:cmap-attractor`), and the fixed point theorem of Brouwer (`thm:cmap-brouwer`). They need the
Riemann integral or tools that are not in this volume.
-/

namespace Math3.N3

open Filter Topology Metric Set Function TopologicalSpace

variable {X : Type*} [MetricSpace X]

/-! ### The contraction principle -/

/-- Let `(X, d)` be a metric space. A map `f : X → X` is a contraction mapping, or a contraction,
if there is a number `L` with `0 ≤ L < 1` and `d(f(x), f(y)) ≤ L d(x, y)` for all `x, y ∈ X`.
Such a number `L` is a contraction constant of `f`. -/
@[book "def:cmap-contraction"]
def IsContraction (f : X → X) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y

/-- A contraction in the sense of the book is a map with `ContractingWith K f` for some `K`. -/
theorem isContraction_iff {f : X → X} : IsContraction f ↔ ∃ K : NNReal, ContractingWith K f := by
  constructor
  · rintro ⟨L, hL0, hL1, h⟩
    refine ⟨L.toNNReal, NNReal.coe_lt_coe.1 ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [Real.coe_toNNReal L hL0, NNReal.coe_one]
      exact hL1
    · rw [Real.coe_toNNReal L hL0]
      exact h x y
  · rintro ⟨K, hK⟩
    exact ⟨K, K.2, by exact_mod_cast hK.1, hK.2.dist_le_mul⟩

/-- **The contraction principle of Banach.** Let `(X, d)` be a nonempty complete metric space, and
let `f : X → X` be a contraction with the constant `L`. Then:
1. `f` has exactly one fixed point `p`;
2. for each `x₀ ∈ X` the iterates `x_n = f^n(x₀)` converge to `p`;
3. the a priori bound `d(x_n, p) ≤ L^n / (1 - L) d(x₀, x₁)` holds for each `n`. -/
@[book "thm:cmap-banach"]
theorem banach [Nonempty X] [CompleteSpace X] {K : NNReal} {f : X → X}
    (hf : ContractingWith K f) :
    (∃! p, f p = p) ∧
      (∀ x₀, Tendsto (fun n => f^[n] x₀) atTop (𝓝 (ContractingWith.fixedPoint f hf))) ∧
      ∀ x₀ n, dist (f^[n] x₀) (ContractingWith.fixedPoint f hf) ≤
        (K : ℝ) ^ n / (1 - K) * dist x₀ (f x₀) :=
  ⟨⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩,
    hf.tendsto_iterate_fixedPoint,
    fun x₀ n => (hf.apriori_dist_iterate_fixedPoint_le x₀ n).trans_eq (by ring)⟩

/-- Let `f`, `L` and `p` be as in `banach`. Then `d(x, p) ≤ d(x, f(x)) / (1 - L)` for each
`x ∈ X`, and the iterates satisfy `d(x_n, p) ≤ L / (1 - L) d(x_{n-1}, x_n)` for `n ≥ 1`. -/
@[book "prop:cmap-a-posteriori"]
theorem a_posteriori [Nonempty X] [CompleteSpace X] {K : NNReal} {f : X → X}
    (hf : ContractingWith K f) (x : X) :
    dist x (ContractingWith.fixedPoint f hf) ≤ dist x (f x) / (1 - K) ∧
      ∀ n : ℕ, dist (f^[n + 1] x) (ContractingWith.fixedPoint f hf) ≤
        K / (1 - K) * dist (f^[n] x) (f^[n + 1] x) := by
  refine ⟨hf.dist_fixedPoint_le x, fun n => ?_⟩
  have hK : 0 < 1 - (K : ℝ) := sub_pos.2 (by exact_mod_cast hf.1)
  have h2 : dist (f^[n + 1] x) (f (f^[n + 1] x)) ≤ K * dist (f^[n] x) (f^[n + 1] x) := by
    rw [Function.iterate_succ_apply']
    exact hf.2.dist_le_mul _ _
  calc dist (f^[n + 1] x) (ContractingWith.fixedPoint f hf)
      ≤ dist (f^[n + 1] x) (f (f^[n + 1] x)) / (1 - K) := hf.dist_fixedPoint_le _
    _ ≤ K * dist (f^[n] x) (f^[n + 1] x) / (1 - K) := (div_le_div_iff_of_pos_right hK).mpr h2
    _ = K / (1 - K) * dist (f^[n] x) (f^[n + 1] x) := by ring

/-! ### Linear maps -/

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Neumann series.** Let `V` be a Banach space and let `T ∈ L(V)` with `‖T‖ < 1`. Then
`I - T` is a bijection of `V`, its inverse is bounded, and `(I - T)⁻¹ = ∑ T^k` in `L(V)`. Also
`‖(I - T)⁻¹‖ ≤ 1 / (1 - ‖T‖)`.

In Lean: the case `‖T‖ < 1`.

Partial: The case of an operator with `∑ ‖T^k‖ < ∞` and `‖T‖ ≥ 1` is left out. -/
@[book "prop:cmap-neumann"]
theorem neumann [CompleteSpace V] (T : V →L[ℝ] V) (hT : ‖T‖ < 1) :
    (1 - T) * ∑' k : ℕ, T ^ k = 1 ∧ (∑' k : ℕ, T ^ k) * (1 - T) = 1 ∧
      Function.Bijective ⇑(1 - T) ∧ ‖∑' k : ℕ, T ^ k‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h1 := mul_neg_geom_series T hT
  have h2 := geom_series_mul_neg T hT
  refine ⟨h1, h2, ?_, ?_⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨⇑(∑' k : ℕ, T ^ k), fun x => ?_, fun x => ?_⟩
    · exact DFunLike.congr_fun h2 x
    · exact DFunLike.congr_fun h1 x
  · have hid : ‖(1 : V →L[ℝ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := tsum_geometric_le_of_norm_lt_one T hT
    linarith

/-- Let `V` be a Banach space, and let `A ∈ L(V)` have a bounded inverse. If `B ∈ L(V)` satisfies
`‖B - A‖ < 1 / ‖A⁻¹‖`, then `B` has a bounded inverse too. -/
@[book "cor:cmap-invertible-open"]
theorem invertible_open [CompleteSpace V] (A : (V →L[ℝ] V)ˣ) (B : V →L[ℝ] V)
    (h : ‖B - A‖ < ‖(↑A⁻¹ : V →L[ℝ] V)‖⁻¹) : IsUnit B :=
  (A.ofNearby B h).isUnit

end Linear

/-! ### Fixed points that depend on a parameter -/

/-- Let `X` be a nonempty complete metric space, let `P` be a metric space, and let
`f : X × P → X`. Let `0 ≤ L < 1`, and assume that `f(·, μ)` is a contraction with the constant `L`
for each `μ ∈ P`, and that `μ ↦ f(x, μ)` is continuous for each `x ∈ X`. For each `μ ∈ P` let
`p(μ)` be the fixed point of `f(·, μ)`. Then
`d(p(μ), p(ν)) ≤ d(f(p(ν), μ), f(p(ν), ν)) / (1 - L)`, and the map `μ ↦ p(μ)` is continuous. If
`d(f(x, μ), f(x, ν)) ≤ M d(μ, ν)` for all `x`, then `p` is a Lipschitz map with the constant
`M / (1 - L)`. -/
@[book "prop:cmap-parameter"]
theorem parameter {P : Type*} [MetricSpace P] {K : NNReal} (f : X → P → X)
    (hf : ∀ μ, ContractingWith K (f · μ)) (hc : ∀ x, Continuous (f x)) (p : P → X)
    (hp : ∀ μ, f (p μ) μ = p μ) :
    (∀ μ ν, dist (p μ) (p ν) ≤ dist (f (p ν) μ) (f (p ν) ν) / (1 - K)) ∧ Continuous p ∧
      ∀ M : NNReal, (∀ x, LipschitzWith M (f x)) → ∀ μ ν,
        dist (p μ) (p ν) ≤ M / (1 - K) * dist μ ν := by
  have bound : ∀ μ ν, dist (p μ) (p ν) ≤ dist (f (p ν) μ) (f (p ν) ν) / (1 - K) := by
    intro μ ν
    have h := (hf μ).dist_le_of_fixedPoint (p ν) (hp μ)
    rw [dist_comm]
    refine h.trans_eq ?_
    rw [hp ν, dist_comm]
  refine ⟨bound, continuous_iff_continuousAt.2 fun ν => ?_, fun M hM μ ν => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ => dist_nonneg) (fun μ => bound μ ν) ?_
    simpa using (tendsto_iff_dist_tendsto_zero.1 ((hc (p ν)).tendsto ν)).div_const (1 - (K : ℝ))
  · have hK : 0 < 1 - (K : ℝ) := sub_pos.2 (by exact_mod_cast (hf μ).1)
    calc dist (p μ) (p ν) ≤ dist (f (p ν) μ) (f (p ν) ν) / (1 - K) := bound μ ν
      _ ≤ M * dist μ ν / (1 - K) := (div_le_div_iff_of_pos_right hK).mpr ((hM _).dist_le_mul μ ν)
      _ = M / (1 - K) * dist μ ν := by ring

/-! ### The Hausdorff distance and fractals -/

/-- The Hausdorff distance of `A, B ∈ 𝒦(X)` is
`d_H(A, B) = max (sup_{a ∈ A} d(a, B), sup_{b ∈ B} d(b, A))`. -/
@[book "def:cmap-hausdorff-distance"]
noncomputable def hausdorffDistBook (A B : Set X) : ℝ :=
  max (sSup ((infDist · B) '' A)) (sSup ((infDist · A) '' B))

/-- On nonempty compact sets, the Hausdorff distance of the book is `hausdorffDist` of Mathlib,
which is the distance of `NonemptyCompacts X`. -/
theorem hausdorffDistBook_eq (A B : NonemptyCompacts X) :
    hausdorffDistBook (A : Set X) B = dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have fin : hausdorffEDist (A : Set X) B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
    A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  have bA : BddAbove ((infDist · (B : Set X)) '' A) :=
    (A.isCompact.image (continuous_infDist_pt (B : Set X))).bddAbove
  have bB : BddAbove ((infDist · (A : Set X)) '' B) :=
    (B.isCompact.image (continuous_infDist_pt (A : Set X))).bddAbove
  obtain ⟨a, ha⟩ := A.nonempty
  refine le_antisymm (max_le ?_ ?_) (hausdorffDist_le_of_infDist ?_ ?_ ?_)
  · refine csSup_le (A.nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact infDist_le_hausdorffDist_of_mem hx fin
  · refine csSup_le (B.nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hx (by rwa [hausdorffEDist_comm])
  · exact le_max_of_le_left (le_csSup_of_le bA ⟨a, ha, rfl⟩ infDist_nonneg)
  · exact fun x hx => le_max_of_le_left (le_csSup bA ⟨x, hx, rfl⟩)
  · exact fun x hx => le_max_of_le_right (le_csSup bB ⟨x, hx, rfl⟩)

/-- The Hausdorff distance is a metric on `𝒦(X)`. -/
@[book "prop:cmap-hausdorff-metric"]
theorem hausdorff_metric (A B C : NonemptyCompacts X) :
    dist A B = hausdorffDistBook (A : Set X) B ∧ (dist A B = 0 ↔ A = B) ∧ dist A B = dist B A ∧
      dist A C ≤ dist A B + dist B C :=
  ⟨(hausdorffDistBook_eq A B).symm, dist_eq_zero, dist_comm _ _, dist_triangle _ _ _⟩

/-- If `X` is complete, then `𝒦(X)` with the Hausdorff distance is complete. -/
@[book "thm:cmap-hausdorff-complete"]
theorem hausdorff_complete [CompleteSpace X] : CompleteSpace (NonemptyCompacts X) :=
  inferInstance

/-- Let `X` be a complete metric space. An iterated function system on `X` is a finite list
`f₁, …, f_m` of contractions of `X`. -/
@[book "def:cmap-ifs"]
def IsIFS {m : ℕ} (f : Fin m → X → X) : Prop :=
  ∀ i, ∃ K : NNReal, ContractingWith K (f i)

/-- The Hutchinson operator of `f₁, …, f_m` sends a set `A ⊆ X` to
`H(A) = f₁(A) ∪ f₂(A) ∪ ⋯ ∪ f_m(A)`. -/
@[book "def:cmap-ifs"]
def hutchinson {m : ℕ} (f : Fin m → X → X) (A : Set X) : Set X :=
  ⋃ i, f i '' A

/-! ### Beyond contractions -/

/-- **The theorem of Edelstein.** Let `X` be a nonempty compact metric space, and let `f : X → X`
satisfy `d(f(x), f(y)) < d(x, y)` for all `x, y ∈ X` with `x ≠ y`. Then `f` has exactly one fixed
point `p`, and for each `x₀ ∈ X` the iterates `f^n(x₀)` converge to `p`.

In Lean: the fixed point exists and is unique.

Partial: That the iterates `f^n(x₀)` converge to `p` for each `x₀` is left out. -/
@[book "prop:cmap-edelstein"]
theorem edelstein [CompactSpace X] [Nonempty X] {f : X → X}
    (hf : ∀ x y, x ≠ y → dist (f x) (f y) < dist x y) : ∃! p, f p = p := by
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rcases eq_or_ne x y with rfl | h
    · simp
    · simpa using (hf x y h).le
  have hg : Continuous fun x => dist x (f x) := continuous_id.dist hlip.continuous
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  have hfix : f p = p := by
    by_contra h
    have h1 := hf p (f p) (fun e => h e.symm)
    have h2 : dist p (f p) ≤ dist (f p) (f (f p)) := isMinOn_iff.mp hp (f p) (mem_univ _)
    linarith
  refine ⟨p, hfix, fun q hq => ?_⟩
  by_contra hne
  have := hf q p hne
  rw [hq, hfix] at this
  exact lt_irrefl _ this

end Math3.N3
