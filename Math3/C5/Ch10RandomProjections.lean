/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Math3.Core

/-!
# C5 Chapter 10: Random Projections

The statements of Chapter 10 of C5 Data Analysis.

Random variables are real functions on a measurable space `Ω` with a probability measure `P`.
A sub-Gaussian variable with the variance proxy `σ²` is a variable `X` with `E X = 0` and
`ProbabilityTheory.HasSubgaussianMGF X σ² P`, the bound `E e^(tX) ≤ e^(σ² t² / 2)` of the book;
this is the predicate `IsSubGJll`. A normal variable is a variable whose law is
`ProbabilityTheory.gaussianReal`. Vectors are functions `Fin n → ℝ`, matrices act on them by
`*ᵥ`, and the squared length `‖v‖²` is `v ⬝ᵥ v`.

The nets of the sphere live in `EuclideanSpace ℝ (Fin d)`, whose norm is the length `‖v‖₂`,
and the net lemma for the norm is stated for a symmetric operator on a real inner product space.

These statements are not stated here: `thm:jll-chi-squared`, `prop:jll-signs`, `thm:jll-lemma`,
`prop:jll-lower-bound` and `thm:jll-subspace`.
-/

namespace Math3.C5

open MeasureTheory ProbabilityTheory Finset Matrix

open scoped NNReal

/-! ### Random maps -/

/-- **Definition (random projection).** Let `G` be a `k × d` matrix. The linear map
`f : ℝ^d → ℝ^k`, `f(x) = G x / √k`. When the entries of `G` are independent standard normal
random variables, `f` is a Gaussian random projection; when they are independent signs, `f` is a
sign projection.

In Lean: the map is defined for a given matrix `G`; the random matrices are
`IsGaussianMatrixJll` and `IsSignMatrixJll`. -/
@[book "def:jll-random-projection"]
noncomputable def randProjJll {k d : ℕ} (G : Matrix (Fin k) (Fin d) ℝ) (x : Fin d → ℝ) :
    Fin k → ℝ :=
  (√(k : ℝ))⁻¹ • (G *ᵥ x)

/-- **Definition (random projection).** A random `k × d` matrix `G` whose `kd` entries are
independent standard normal random variables. -/
@[book "def:jll-random-projection"]
def IsGaussianMatrixJll {Ω : Type*} [MeasurableSpace Ω] {k d : ℕ}
    (G : Ω → Matrix (Fin k) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  iIndepFun (fun (ij : Fin k × Fin d) ω => G ω ij.1 ij.2) P ∧
    ∀ i j, HasLaw (fun ω => G ω i j) (gaussianReal 0 1) P

/-- **Definition (random projection).** A random `k × d` matrix `G` whose `kd` entries are
independent signs, `+1` or `-1` with probability `1/2` each. -/
@[book "def:jll-random-projection"]
def IsSignMatrixJll {Ω : Type*} [MeasurableSpace Ω] {k d : ℕ}
    (G : Ω → Matrix (Fin k) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  iIndepFun (fun (ij : Fin k × Fin d) ω => G ω ij.1 ij.2) P ∧
    ∀ i j, (∀ ω, G ω i j = 1 ∨ G ω i j = -1) ∧ P.real {ω | G ω i j = 1} = 1 / 2

/-- The map `f` is linear, so `f(x) - f(y) = f(x - y)`. -/
theorem randProj_sub_jll {k d : ℕ} (G : Matrix (Fin k) (Fin d) ℝ) (x y : Fin d → ℝ) :
    randProjJll G x - randProjJll G y = randProjJll G (x - y) := by
  rw [randProjJll, randProjJll, randProjJll, mulVec_sub, smul_sub]

/-! ### Sub-Gaussian variables -/

section SubGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (sub-Gaussian random variable).** Let `σ ≥ 0`. A random variable `X` is
sub-Gaussian with the variance proxy `σ²` when `E X = 0` and `E e^(tX) ≤ e^(σ² t² / 2)` for every
real `t`. We write `X ∈ subG(σ²)`.

In Lean: the variance proxy `σ²` is a nonnegative real `σ2`. The bound on the moment generating
function is `HasSubgaussianMGF X σ2 P`, which also asks that each `e^(tX)` is integrable, as the
book's `E e^(tX)` presumes. -/
@[book "def:jll-subgaussian"]
def IsSubGJll (X : Ω → ℝ) (σ2 : ℝ≥0) (P : Measure Ω) : Prop :=
  P[X] = 0 ∧ HasSubgaussianMGF X σ2 P

/-- **Proposition (normal and bounded variables), part 1.** If `X` is normal with the mean `0`
and the variance `σ²`, then `X ∈ subG(σ²)`. -/
@[book "prop:jll-gaussian-bounded"]
theorem gaussian_subG_jll {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {σ2 : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 σ2) P) : IsSubGJll X σ2 P := by
  refine ⟨hX.integral_eq.trans integral_id_gaussianReal, ⟨fun t => ?_, fun t => ?_⟩⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hX, zero_mul, zero_add]

/-- **Proposition (normal and bounded variables), part 2.** If `a ≤ X ≤ b` and `E X = 0`, then
`X ∈ subG((b - a)² / 4)`.

In Lean: `X` is almost everywhere measurable and lies in `[a, b]` almost surely. -/
@[book "prop:jll-gaussian-bounded"]
theorem bounded_subG_jll {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ}
    (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hc : P[X] = 0) :
    IsSubGJll X ⟨(b - a) ^ 2 / 4, by positivity⟩ P := by
  have e : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
    rfl
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc
  rw [e] at h
  exact ⟨hc, h⟩

/-- **Proposition (normal and bounded variables), the special case.** A variable with the mean
`0` and values in `[-1, 1]`, such as a random sign or a variable uniform on `[-1, 1]`, lies in
`subG(1)`. -/
@[book "prop:jll-gaussian-bounded"]
theorem sign_subG_jll {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1) 1) (hc : P[X] = 0) :
    IsSubGJll X 1 P := by
  have h := bounded_subG_jll hm hb hc
  have e : (⟨(1 - -1) ^ 2 / 4, by positivity⟩ : ℝ≥0) = 1 := NNReal.eq (by
    change ((1 - -1) ^ 2 / 4 : ℝ) = 1
    norm_num)
  rw [e] at h
  exact h

/-- **Proposition (sub-Gaussian tails).** Let `X ∈ subG(σ²)` with `σ > 0`. For every `s ≥ 0`,
`P(X ≥ s) ≤ e^(-s² / (2σ²))` and `P(|X| ≥ s) ≤ 2 e^(-s² / (2σ²))`.

In Lean: the bounds hold for `σ = 0` too, where the right sides are `1` and `2` since division by
`0` gives `0`. -/
@[book "prop:jll-subgaussian-tail"]
theorem subG_tail_jll {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {σ2 : ℝ≥0}
    (hX : IsSubGJll X σ2 P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ X ω} ≤ Real.exp (-s ^ 2 / (2 * σ2)) ∧
      P.real {ω | s ≤ |X ω|} ≤ 2 * Real.exp (-s ^ 2 / (2 * σ2)) := by
  have h1 := hX.2.measure_ge_le hs
  have h2 := hX.2.neg.measure_ge_le hs
  refine ⟨h1, ?_⟩
  have hsub : {ω | s ≤ |X ω|} ⊆ {ω | s ≤ X ω} ∪ {ω | s ≤ (-X) ω} := by
    intro ω hω
    rcases le_total 0 (X ω) with h0 | h0
    · left
      have hω' : s ≤ |X ω| := hω
      rw [abs_of_nonneg h0] at hω'
      exact hω'
    · right
      have hω' : s ≤ |X ω| := hω
      rw [abs_of_nonpos h0] at hω'
      exact hω'
  calc P.real {ω | s ≤ |X ω|}
      ≤ P.real ({ω | s ≤ X ω} ∪ {ω | s ≤ (-X) ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | s ≤ X ω} + P.real {ω | s ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-s ^ 2 / (2 * σ2)) := by linarith

/-- **Theorem (sums of sub-Gaussian variables).** Let `X_1, ..., X_n` be independent random
variables with `X_i ∈ subG(σ_i²)`, and let `a_1, ..., a_n` be real numbers. Then
`∑_i a_i X_i ∈ subG(∑_i a_i² σ_i²)`.

In Lean: the proxies are nonnegative reals `σ2 i`, and `a_i²` is written as the nonnegative real
`⟨a i ^ 2, _⟩`. -/
@[book "thm:jll-subgaussian-sum"]
theorem subG_sum_jll {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    {σ2 : Fin n → ℝ≥0} (hind : iIndepFun X P) (hX : ∀ i, IsSubGJll (X i) (σ2 i) P)
    (a : Fin n → ℝ) :
    IsSubGJll (fun ω => ∑ i, a i * X i ω)
      (∑ i, ⟨a i ^ 2, sq_nonneg (a i)⟩ * σ2 i) P := by
  refine ⟨?_, ?_⟩
  · change ∫ ω, ∑ i, a i * X i ω ∂P = 0
    rw [integral_finsetSum univ fun i _ => (hX i).2.integrable.const_mul (a i)]
    exact sum_eq_zero fun i _ => by rw [integral_const_mul, (hX i).1, mul_zero]
  · have hind' : iIndepFun (fun i ω => a i * X i ω) P :=
      hind.comp (fun i x => a i * x) fun i => measurable_const.mul measurable_id
    exact HasSubgaussianMGF.sum_of_iIndepFun hind' fun i _ => (hX i).2.const_mul (a i)

end SubGaussian

/-! ### Subspace embeddings and sketched least squares -/

section Sketch

variable {m n p : ℕ}

/-- **Definition (subspace embedding).** Let `V` be a subspace of `ℝ^n` and `0 < ε < 1`. An
`m × n` matrix `S` is an `ε`-subspace embedding for `V` when
`(1 - ε) ‖v‖² ≤ ‖S v‖² ≤ (1 + ε) ‖v‖²` for every `v ∈ V`.

In Lean: the definition is made for every real `ε`; the theorems ask for `ε < 1`. -/
@[book "def:jll-subspace-embedding"]
def IsSubspaceEmbJll (S : Matrix (Fin m) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) (ε : ℝ) :
    Prop :=
  ∀ v ∈ V, (1 - ε) * (v ⬝ᵥ v) ≤ S *ᵥ v ⬝ᵥ S *ᵥ v ∧ S *ᵥ v ⬝ᵥ S *ᵥ v ≤ (1 + ε) * (v ⬝ᵥ v)

/-- The column space of the matrix `[X y]`, the span of the columns of `X` and of `y`. -/
def colSpanJll (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (insert y (Set.range fun j i => X i j))

/-- **Definition (sketch and solve).** The vector `b̂` minimizes `‖X b - y‖`. -/
@[book "def:jll-sketch"]
def IsLeastSqJll (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ b', (X *ᵥ b - y) ⬝ᵥ (X *ᵥ b - y) ≤ (X *ᵥ b' - y) ⬝ᵥ (X *ᵥ b' - y)

/-- **Definition (sketch and solve).** Let `X` be an `n × p` matrix of rank `p`, let
`y ∈ ℝ^n`, and let `S` be a random `m × n` matrix with `p ≤ m ≤ n`. The method sketch-and-solve
returns a minimizer `b̃` of `‖S(X b - y)‖ = ‖(S X) b - S y‖`, a least squares problem with `m`
rows. The matrix `S X` and the vector `S y` are the sketch of the problem.

In Lean: the predicate says that `b` minimizes `‖S(X b - y)‖` for a given matrix `S`; the
conditions on the sizes are not part of it. -/
@[book "def:jll-sketch"]
def IsSketchSolJll (S : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ b', S *ᵥ (X *ᵥ b - y) ⬝ᵥ S *ᵥ (X *ᵥ b - y) ≤ S *ᵥ (X *ᵥ b' - y) ⬝ᵥ S *ᵥ (X *ᵥ b' - y)

/-- The sketch of `def:jll-sketch`: `S(X b - y) = (S X) b - S y`. -/
theorem sketch_eq_jll (S : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (b : Fin p → ℝ) : S *ᵥ (X *ᵥ b - y) = (S * X) *ᵥ b - S *ᵥ y := by
  rw [mulVec_sub, mulVec_mulVec]

theorem mulVec_mem_jll (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) :
    X *ᵥ b ∈ colSpanJll X y := by
  have e : X *ᵥ b = ∑ j, b j • fun i => X i j := by
    ext i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem resid_mem_jll (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) :
    X *ᵥ b - y ∈ colSpanJll X y :=
  Submodule.sub_mem _ (mulVec_mem_jll X y b) (Submodule.subset_span (Set.mem_insert _ _))

theorem dot_self_nonneg_jll (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **Theorem (Sarlós).** Let `S` be an `ε`-subspace embedding for the column space of `[X y]`.
Then `S X` has rank `p`, so `b̃` is unique, and `‖X b̃ - y‖² ≤ (1 + ε)/(1 - ε) ‖X b̂ - y‖²`.

In Lean: the rank `p` of `X` and of `S X` is the injectivity of `b ↦ X b` and of `b ↦ S X b`. The
bound is proved against every `b`, so in particular against the minimizer `b̂`, and only `ε < 1` is
used.

Partial: That the minimizer `b̃` is unique is left out. -/
@[book "thm:jll-sketch"]
theorem sarlos_jll {S : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {ε : ℝ} (hε : ε < 1) (hS : IsSubspaceEmbJll S (colSpanJll X y) ε)
    (hX : Function.Injective X.mulVec) {bt : Fin p → ℝ} (hbt : IsSketchSolJll S X y bt) :
    Function.Injective (S * X).mulVec ∧
      ∀ b, (X *ᵥ bt - y) ⬝ᵥ (X *ᵥ bt - y) ≤
        (1 + ε) / (1 - ε) * ((X *ᵥ b - y) ⬝ᵥ (X *ᵥ b - y)) := by
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨fun u w huw => ?_, fun b => ?_⟩
  · have hz : S *ᵥ (X *ᵥ (u - w)) = 0 := by
      rw [mulVec_mulVec, mulVec_sub, huw, sub_self]
    have hv := (hS _ (mulVec_mem_jll X y (u - w))).1
    rw [hz, dotProduct_zero] at hv
    have h0 : X *ᵥ (u - w) ⬝ᵥ X *ᵥ (u - w) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hv h1) (dot_self_nonneg_jll _)
    rw [dotProduct_self_eq_zero, mulVec_sub, sub_eq_zero] at h0
    exact hX h0
  · have e1 := (hS _ (resid_mem_jll X y bt)).1
    have e2 := (hS _ (resid_mem_jll X y b)).2
    have e3 := hbt b
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith

end Sketch

/-! ### Nets of the sphere -/

section Nets

open Metric Module

variable {d : ℕ}

/-- Points of the unit sphere of `ℝ^d`, `d ≥ 1`, more than `ρ` apart are at most
`(1 + 2/ρ)^d`: the balls of radius `ρ/2` about them are disjoint and lie in the ball of radius
`1 + ρ/2`. -/
theorem jll_sep_card_le (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : ∀ t ∈ T, ‖t‖ = 1)
    (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ρ < ‖t - s‖) :
    (T.card : ℝ) ≤ (1 + 2 / ρ) ^ d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hr : (0 : ℝ) ≤ ρ / 2 := by positivity
  have hR : (0 : ℝ) ≤ 1 + ρ / 2 := by positivity
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun t => ball t (ρ / 2) := by
    intro t ht s hs hts
    refine Set.disjoint_left.mpr fun y hyt hys => ?_
    have h1 := hsep t ht s hs hts
    rw [mem_ball, dist_eq_norm] at hyt hys
    have h2 : ‖t - s‖ ≤ ‖y - s‖ + ‖y - t‖ := by
      calc ‖t - s‖ = ‖(y - s) - (y - t)‖ := by congr 1; abel
        _ ≤ ‖y - s‖ + ‖y - t‖ := norm_sub_le _ _
    linarith
  have hsub : (⋃ t ∈ T, ball t (ρ / 2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 + ρ / 2) := by
    intro y hy
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    rw [mem_ball, dist_zero_right]
    have h1 : ‖y‖ ≤ ‖y - t‖ + ‖t‖ := by
      calc ‖y‖ = ‖(y - t) + t‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - t‖ + ‖t‖ := norm_add_le _ _
    rw [hT t ht] at h1
    linarith
  have hmeas := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hsub
  rw [measure_biUnion_finset hdisj (fun t _ => measurableSet_ball),
    Finset.sum_congr rfl (fun t _ => Measure.addHaar_ball (μ := volume) t hr),
    Finset.sum_const, nsmul_eq_mul, Measure.addHaar_ball (μ := volume) 0 hR, hfin] at hmeas
  have hV0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (ball 0 1) ≠ 0 :=
    (measure_ball_pos _ 0 one_pos).ne'
  have hVt : (volume : Measure (EuclideanSpace ℝ (Fin d))) (ball 0 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) hmeas
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  have hv := ENNReal.toReal_pos hV0 hVt
  have hp : 0 < (ρ / 2) ^ d := by positivity
  have h2 : (T.card : ℝ) * (ρ / 2) ^ d ≤ (1 + ρ / 2) ^ d := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hv]
  rw [← le_div_iff₀ hp, ← div_pow] at h2
  calc (T.card : ℝ) ≤ ((1 + ρ / 2) / (ρ / 2)) ^ d := h2
    _ = (1 + 2 / ρ) ^ d := by congr 1; field_simp; ring

/-- **Theorem (nets of the sphere).** Let `d ≥ 1` and `ρ > 0`. The sphere `S^{d-1}` has a
`ρ`-net `T ⊆ S^{d-1}` with at most `(1 + 2/ρ)^d` points.

In Lean: a `ρ`-net is a finite set `T` of unit vectors such that every unit vector `x` has a
`t ∈ T` with `‖x - t‖ ≤ ρ`. -/
@[book "thm:jll-net"]
theorem jll_net_book (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (∀ t ∈ T, ‖t‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ t ∈ T, ‖x - t‖ ≤ ρ) ∧
      (T.card : ℝ) ≤ (1 + 2 / ρ) ^ d := by
  classical
  let P : ℕ → Prop := fun n => ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (∀ t ∈ T, ‖t‖ = 1) ∧
    (∀ t ∈ T, ∀ s ∈ T, t ≠ s → ρ < ‖t - s‖) ∧ T.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, Finset.card_empty⟩
  obtain ⟨T, hT, hsep, hcard⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le ⌊(1 + 2 / ρ) ^ d⌋₊) hP0
  refine ⟨T, hT, fun x hx => ?_, jll_sep_card_le hd hρ T hT hsep⟩
  by_contra hno
  push Not at hno
  have hxT : x ∉ T := fun h => by
    have := hno x h
    rw [sub_self, norm_zero] at this
    linarith
  have hP : P (Nat.findGreatest P ⌊(1 + 2 / ρ) ^ d⌋₊ + 1) := by
    refine ⟨insert x T, fun t ht => ?_, fun t ht s hs hts => ?_, ?_⟩
    · rcases Finset.mem_insert.mp ht with h | h
      · rw [h]; exact hx
      · exact hT t h
    · rcases Finset.mem_insert.mp ht with h | h <;> rcases Finset.mem_insert.mp hs with h' | h'
      · exact absurd (h.trans h'.symm) hts
      · rw [h]; exact hno s h'
      · rw [h', norm_sub_rev]; exact hno t h
      · exact hsep t h s h' hts
    · rw [Finset.card_insert_of_notMem hxT, hcard]
  have hle : Nat.findGreatest P ⌊(1 + 2 / ρ) ^ d⌋₊ + 1 ≤ ⌊(1 + 2 / ρ) ^ d⌋₊ := by
    obtain ⟨T', hT', hsep', hcard'⟩ := hP
    have := jll_sep_card_le hd hρ T' hT' hsep'
    rw [hcard'] at this
    exact Nat.le_floor this
  have := Nat.le_findGreatest hle hP
  omega

/-- **Lemma (the norm on a net).** Let `A` be a symmetric `d × d` matrix, and let `T` be a
`1/4`-net of `S^{d-1}`. Then `‖A‖ ≤ 2 max_{t ∈ T} |tᵀ A t|`.

In Lean: `A` is a symmetric operator on a nontrivial real inner product space `E`, such as
`ℝ^d`, and `‖A‖` is its operator norm. The net is a finite set `T` of unit vectors such that
every unit vector is within `1/4` of `T`, and the maximum is any bound `M` of `|⟪A t, t⟫|` on
`T`. -/
@[book "lem:jll-net-norm"]
theorem jll_net_norm_book {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (A : E →L[ℝ] E) (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (T : Finset E)
    (hT : ∀ t ∈ T, ‖t‖ = 1) (hnet : ∀ x : E, ‖x‖ = 1 → ∃ t ∈ T, ‖x - t‖ ≤ 1 / 4) {M : ℝ}
    (hM : ∀ t ∈ T, |inner ℝ (A t) t| ≤ M) : ‖A‖ ≤ 2 * M := by
  have hunit : ∀ x : E, ‖x‖ = 1 → |inner ℝ (A x) x| ≤ M + ‖A‖ / 2 := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hnet x hx
    have h1 : inner ℝ (A x) x =
        inner ℝ (A t) t + inner ℝ (A (x - t)) x + inner ℝ (A t) (x - t) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]; ring
    have h4 := mul_le_mul_of_nonneg_left hxt (norm_nonneg A)
    have h2 : |inner ℝ (A (x - t)) x| ≤ ‖A‖ * ‖x - t‖ * ‖x‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
    have h3 : |inner ℝ (A t) (x - t)| ≤ ‖A‖ * ‖t‖ * ‖x - t‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
    rw [hx, mul_one] at h2
    rw [hT t ht, mul_one] at h3
    have h5 := hM t ht
    have h6 := abs_add_le (inner ℝ (A t) t + inner ℝ (A (x - t)) x) (inner ℝ (A t) (x - t))
    have h7 := abs_add_le (inner ℝ (A t) t) (inner ℝ (A (x - t)) x)
    rw [h1]
    linarith
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨t, ht, -⟩ := hnet (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
    exact (abs_nonneg _).trans (hM t ht)
  have hle : (⨆ x, |A.rayleighQuotient x|) ≤ M + ‖A‖ / 2 := by
    refine ciSup_le fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [A.rayleighQuotient_apply_zero, abs_zero]
      linarith [norm_nonneg A]
    · have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
      rw [← A.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))]
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, hu, one_pow, div_one]
      exact hunit _ hu
  have hsup := A.norm_eq_iSup_rayleighQuotient hA
  linarith

end Nets

end Math3.C5
