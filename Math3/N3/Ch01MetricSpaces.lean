/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.InformationTheory.Hamming
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Math3.Core

/-!
# N3 Chapter 1: Metric Spaces

The statements of Chapter 1 of N3 Real Analysis. A metric space of the book is a type with
`MetricSpace X` in Mathlib, and the distance `d(x, y)` is `dist x y`. The book form of each notion
is a definition here, with a proof that it agrees with Mathlib: `Metric.ball`,
`Bornology.IsBounded`, `Metric.ediam`, `Metric.infDist`, `Isometry`, `hammingDist`, `padicNorm`
and `IsUltrametricDist`.

The sequence spaces `ℓ^1`, `ℓ^2`, `ℓ^∞` with the Cauchy-Schwarz inequality for sequences, the
uniform distance on bounded functions, the `L^1` distance on `C[a, b]`, the great circle distance,
the edit distance with its recursion, and the packing bound are not stated here. These are
`def:ms-sequence-spaces`, `thm:ms-cauchy-schwarz-sequences`, `thm:ms-uniform-distance`,
`prop:ms-l1-distance`, `prop:ms-great-circle`, `def:ms-edit-distance`, `thm:ms-edit-distance`,
`prop:ms-edit-recursion` and `thm:ms-packing-bound`.
-/

namespace Math3.N3

open Metric

/-! ### Distances in `ℝ^n` -/

/-- **Cauchy-Schwarz inequality for sums.** For real numbers `a_1, …, a_n` and `b_1, …, b_n`,
`|∑ a_k b_k| ≤ (∑ a_k^2)^{1/2} (∑ b_k^2)^{1/2}`.

In Lean: the power `1/2` is the square root `Real.sqrt`. -/
@[book "lem:ms-cauchy-schwarz-sums"]
theorem cauchy_schwarz_sums (n : ℕ) (a b : Fin n → ℝ) :
    |∑ k, a k * b k| ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, b k ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun k _ => sq_nonneg (a k))]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- For all points `x`, `y` and `z` of `ℝ^n`, with `d_2(x, y) = (∑ (x_k - y_k)^2)^{1/2}`,
`d_2(x, z) ≤ d_2(x, y) + d_2(y, z)`. -/
@[book "prop:ms-euclidean-triangle"]
theorem euclidean_triangle (n : ℕ) (x y z : Fin n → ℝ) :
    Real.sqrt (∑ k, (x k - z k) ^ 2) ≤
      Real.sqrt (∑ k, (x k - y k) ^ 2) + Real.sqrt (∑ k, (y k - z k) ^ 2) := by
  have h := dist_triangle (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y)
    (WithLp.toLp 2 z)
  simpa [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using h

/-! ### Metric spaces -/

section Metric

variable {X : Type*}

/-- Let `X` be a set. A metric on `X` is a function `d : X × X → ℝ` with these three properties,
for all `x`, `y` and `z` in `X`:

1. (positivity) `d(x, y) ≥ 0`, and `d(x, y) = 0` exactly when `x = y`;
2. (symmetry) `d(x, y) = d(y, x)`;
3. (triangle inequality) `d(x, z) ≤ d(x, y) + d(y, z)`.

A metric space is a set with a metric.

In Lean: `d` is a function of two arguments. A metric space is a type with `MetricSpace X`, and
by `isMetric_dist` its distance is a metric. -/
@[book "def:ms-metric-space"]
def IsMetric (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x z ≤ d x y + d y z

/-- The distance of a metric space of Mathlib is a metric. -/
theorem isMetric_dist [MetricSpace X] : IsMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ => ⟨dist_nonneg, dist_eq_zero⟩, dist_comm, dist_triangle⟩

/-- Let `(X, d)` be a metric space and `Y ⊆ X`. The restriction of `d` to `Y × Y` is a metric on
`Y`, the subspace metric.

In Lean: by `subspaceDist_eq`, this is the distance of the subtype `Y`, and by
`isMetric_subspaceDist` it is a metric. -/
@[book "def:ms-subspace-metric"]
def subspaceDist [MetricSpace X] (Y : Set X) : Y → Y → ℝ :=
  fun a b => dist (a : X) b

/-- The subspace metric is the distance of the subtype. -/
theorem subspaceDist_eq [MetricSpace X] (Y : Set X) (a b : Y) :
    subspaceDist Y a b = dist a b :=
  rfl

/-- The subspace metric is a metric. -/
theorem isMetric_subspaceDist [MetricSpace X] (Y : Set X) : IsMetric (subspaceDist Y) :=
  isMetric_dist

/-- In a metric space `(X, d)`, for all `x`, `y` and `z`, `|d(x, z) - d(y, z)| ≤ d(x, y)`. -/
@[book "prop:ms-reverse-triangle"]
theorem reverse_triangle [MetricSpace X] (x y z : X) : |dist x z - dist y z| ≤ dist x y :=
  abs_dist_sub_le x y z

end Metric

/-! ### Hamming distance and codes -/

section Hamming

/-- Let `Σ^n` be the set of the words of length `n` over the alphabet `Σ`. The Hamming distance of
two words `u` and `v` of `Σ^n` is the number of places where they differ:
`d_H(u, v) = #{i : 1 ≤ i ≤ n, u_i ≠ v_i}`.

In Lean: a word is a function `Fin n → Σ`. By `hamming_eq`, this is `hammingDist u v`. -/
@[book "def:ms-hamming-distance"]
def hamming {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- The Hamming distance of the book is `hammingDist` of Mathlib. -/
theorem hamming_eq {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) :
    hamming u v = hammingDist u v :=
  rfl

/-- Let `C` be a binary code with minimum distance at least `2e + 1`. If a code word `c` is sent
and at most `e` bits are flipped, then `c` is the only code word nearest to the received word.

In Lean: a binary word of length `n` is a function `Fin n → Bool`, and `w` is the received word.
Each other code word is strictly farther from `w` than `c`. -/
@[book "prop:ms-code-corrects"]
theorem code_corrects {n e : ℕ} (C : Set (Fin n → Bool))
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * e + 1 ≤ hammingDist c c')
    {c : Fin n → Bool} (hc : c ∈ C) (w : Fin n → Bool) (hw : hammingDist c w ≤ e) :
    ∀ c' ∈ C, c' ≠ c → hammingDist c w < hammingDist c' w := by
  intro c' hc' hne
  have h1 := hC c hc c' hc' hne.symm
  have h2 := hammingDist_triangle c w c'
  rw [hammingDist_comm w c'] at h2
  omega

end Hamming

/-! ### The p-adic distance and ultrametrics -/

section Padic

/-- The p-adic absolute value of a rational number `x` is `|x|_p = p^{-v_p(x)}` for `x ≠ 0`, and
`|0|_p = 0`. The p-adic distance of two rational numbers `x` and `y` is `|x - y|_p`.

In Lean: `v_p(x)` is `padicValRat p x`. By `padicAbs_eq`, this is `padicNorm p x`. -/
@[book "def:ms-p-adic"]
noncomputable def padicAbs (p : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 0 else (p : ℚ) ^ (-padicValRat p x)

/-- The p-adic distance of two rational numbers `x` and `y` is `|x - y|_p`. -/
@[book "def:ms-p-adic"]
noncomputable def padicDist (p : ℕ) (x y : ℚ) : ℚ :=
  padicAbs p (x - y)

/-- The p-adic absolute value of the book is `padicNorm` of Mathlib. -/
theorem padicAbs_eq (p : ℕ) (x : ℚ) : padicAbs p x = padicNorm p x :=
  rfl

/-- For all rational numbers `x` and `y`:

1. `|x|_p ≥ 0`, and `|x|_p = 0` only for `x = 0`;
2. `|xy|_p = |x|_p |y|_p`;
3. `|x + y|_p ≤ max(|x|_p, |y|_p)`, with equality when `|x|_p ≠ |y|_p`.

In Lean: `p` is a prime. -/
@[book "prop:ms-p-adic-rules"]
theorem p_adic_rules (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    (0 ≤ padicAbs p x ∧ (padicAbs p x = 0 ↔ x = 0)) ∧
    padicAbs p (x * y) = padicAbs p x * padicAbs p y ∧
    padicAbs p (x + y) ≤ max (padicAbs p x) (padicAbs p y) ∧
    (padicAbs p x ≠ padicAbs p y → padicAbs p (x + y) = max (padicAbs p x) (padicAbs p y)) := by
  simp only [padicAbs_eq]
  refine ⟨⟨padicNorm.nonneg x, ⟨padicNorm.zero_of_padicNorm_eq_zero, ?_⟩⟩, padicNorm.mul x y,
    padicNorm.nonarchimedean, padicNorm.add_eq_max_of_ne⟩
  rintro rfl
  exact padicNorm.zero

end Padic

section Ultra

variable {X : Type*}

/-- A metric `d` on a set `X` is an ultrametric when it satisfies the ultrametric inequality
`d(x, z) ≤ max(d(x, y), d(y, z))` for all `x, y, z ∈ X`. A metric space with an ultrametric is an
ultrametric space.

In Lean: an ultrametric space is a metric space with `IsUltrametricDist X`, and by
`isUltrametric_dist` its distance is an ultrametric. -/
@[book "def:ms-ultrametric"]
def IsUltrametric (d : X → X → ℝ) : Prop :=
  IsMetric d ∧ ∀ x y z, d x z ≤ max (d x y) (d y z)

/-- The distance of an ultrametric space of Mathlib is an ultrametric. -/
theorem isUltrametric_dist [MetricSpace X] [IsUltrametricDist X] :
    IsUltrametric (dist : X → X → ℝ) :=
  ⟨isMetric_dist, fun x y z => IsUltrametricDist.dist_triangle_max x y z⟩

/-- Let `(X, d)` be an ultrametric space.

1. Each point of a ball is a centre of it: if `b ∈ B(a, r)`, then `B(b, r) = B(a, r)`. The same
   holds for closed balls.
2. Two open balls are disjoint or one of them contains the other. The same holds for two closed
   balls. -/
@[book "thm:ms-ultrametric-balls"]
theorem ultrametric_balls [MetricSpace X] [IsUltrametricDist X] :
    (∀ (a b : X) (r : ℝ), b ∈ ball a r → ball b r = ball a r) ∧
    (∀ (a b : X) (r : ℝ), b ∈ closedBall a r → closedBall b r = closedBall a r) ∧
    (∀ (a b : X) (r s : ℝ),
      ball a r ⊆ ball b s ∨ ball b s ⊆ ball a r ∨ Disjoint (ball a r) (ball b s)) ∧
    ∀ (a b : X) (r s : ℝ), closedBall a r ⊆ closedBall b s ∨ closedBall b s ⊆ closedBall a r ∨
      Disjoint (closedBall a r) (closedBall b s) :=
  ⟨fun _ _ _ h => (IsUltrametricDist.ball_eq_of_mem h).symm,
    fun _ _ _ h => (IsUltrametricDist.closedBall_eq_of_mem h).symm,
    IsUltrametricDist.ball_subset_trichotomy, IsUltrametricDist.closedBall_subset_trichotomy⟩

end Ultra

/-! ### Balls, bounded sets, diameter and distance to a set -/

section Balls

variable {X : Type*} [MetricSpace X]

/-- Let `(X, d)` be a metric space, `x ∈ X` and `r > 0`. The open ball of radius `r` about `x` is
`B(x, r) = {y ∈ X : d(x, y) < r}`.

In Lean: the radius is any real number. By `msBall_eq`, this is `Metric.ball x r`. -/
@[book "def:ms-ball"]
def msBall (x : X) (r : ℝ) : Set X :=
  {y | dist x y < r}

/-- The closed ball of radius `r` about `x` is `B̄(x, r) = {y ∈ X : d(x, y) ≤ r}`.

In Lean: by `msClosedBall_eq`, this is `Metric.closedBall x r`. -/
@[book "def:ms-ball"]
def msClosedBall (x : X) (r : ℝ) : Set X :=
  {y | dist x y ≤ r}

/-- The open ball of the book is the ball of Mathlib. -/
theorem msBall_eq (x : X) (r : ℝ) : msBall x r = ball x r := by
  ext y
  simp [msBall, dist_comm]

/-- The closed ball of the book is the closed ball of Mathlib. -/
theorem msClosedBall_eq (x : X) (r : ℝ) : msClosedBall x r = closedBall x r := by
  ext y
  simp [msClosedBall, dist_comm]

/-- A set `A` of a metric space `X` is a bounded set when it lies in some ball: there are a point
`x ∈ X` and a radius `r > 0` with `A ⊆ B(x, r)`.

In Lean: by `isBoundedSet_iff`, in a nonempty space this is `Bornology.IsBounded A`. -/
@[book "def:ms-bounded"]
def IsBoundedSet (A : Set X) : Prop :=
  ∃ x : X, ∃ r : ℝ, 0 < r ∧ A ⊆ ball x r

/-- In a nonempty metric space, the bounded sets of the book are the bounded sets of Mathlib. -/
theorem isBoundedSet_iff [Nonempty X] (A : Set X) : IsBoundedSet A ↔ Bornology.IsBounded A := by
  constructor
  · rintro ⟨x, r, -, h⟩
    exact isBounded_ball.subset h
  · intro h
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (Classical.arbitrary X)).mp h
    exact ⟨Classical.arbitrary X, max r 1, by positivity,
      hr.trans (ball_subset_ball (le_max_left r 1))⟩

/-- The diameter of a nonempty set `A` of a metric space is `diam A = sup {d(x, y) : x, y ∈ A}`, a
nonnegative number or `∞`. The diameter of the empty set is `0`.

In Lean: the value lies in `ℝ≥0∞`, with the extended distance `edist`. By `msDiam_eq`, this is
`Metric.ediam A`. -/
@[book "def:ms-diameter"]
noncomputable def msDiam (A : Set X) : ENNReal :=
  ⨆ x ∈ A, ⨆ y ∈ A, edist x y

/-- The diameter of the book is `Metric.ediam` of Mathlib. -/
theorem msDiam_eq (A : Set X) : msDiam A = Metric.ediam A :=
  rfl

/-- Let `A` be a nonempty set of a metric space `X`, and `x ∈ X`. The distance to `A` from `x` is
`d(x, A) = inf {d(x, a) : a ∈ A}`.

In Lean: by `distToSet_eq`, this is `Metric.infDist x A`. -/
@[book "def:ms-distance-to-set"]
noncomputable def distToSet (x : X) (A : Set X) : ℝ :=
  ⨅ a : A, dist x a

/-- The distance to a set of the book is `Metric.infDist` of Mathlib. -/
theorem distToSet_eq (x : X) (A : Set X) : distToSet x A = infDist x A :=
  infDist_eq_iInf.symm

/-- Let `A` be a nonempty set of a metric space `X`. For all `x` and `y` in `X`,
`|d(x, A) - d(y, A)| ≤ d(x, y)`. -/
@[book "prop:ms-distance-to-set-lipschitz"]
theorem distance_to_set_lipschitz (A : Set X) (x y : X) :
    |infDist x A - infDist y A| ≤ dist x y := by
  have h1 : infDist x A ≤ infDist y A + dist x y := infDist_le_infDist_add_dist
  have h2 : infDist y A ≤ infDist x A + dist y x := infDist_le_infDist_add_dist
  rw [dist_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Balls

/-! ### Isometries and products -/

section Isometries

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Let `(X, d_X)` and `(Y, d_Y)` be metric spaces. A function `f : X → Y` is an isometric
embedding when `d_Y(f(x), f(x')) = d_X(x, x')` for all `x, x' ∈ X`.

In Lean: by `isIsometricEmbedding_iff`, this is `Isometry f`. -/
@[book "def:ms-isometry"]
def IsIsometricEmbedding (f : X → Y) : Prop :=
  ∀ x x', dist (f x) (f x') = dist x x'

/-- An isometry is an isometric embedding that is onto `Y`. -/
@[book "def:ms-isometry"]
def IsIsometryOnto (f : X → Y) : Prop :=
  IsIsometricEmbedding f ∧ Function.Surjective f

/-- When there is an isometry from `X` onto `Y`, the two spaces are isometric.

In Lean: by `areIsometric_iff`, this is `Nonempty (X ≃ᵢ Y)`. -/
@[book "def:ms-isometry"]
def AreIsometric (X Y : Type*) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ f : X → Y, IsIsometryOnto f

/-- The isometric embeddings of the book are the isometries of Mathlib. -/
theorem isIsometricEmbedding_iff (f : X → Y) : IsIsometricEmbedding f ↔ Isometry f :=
  isometry_iff_dist_eq.symm

/-- Two spaces are isometric exactly when there is an isometric equivalence of Mathlib. -/
theorem areIsometric_iff : AreIsometric X Y ↔ Nonempty (X ≃ᵢ Y) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    have hi : Isometry f := (isIsometricEmbedding_iff f).mp hf
    exact ⟨IsometryEquiv.mk (Equiv.ofBijective f ⟨hi.injective, hs⟩) hi.edist_eq⟩
  · rintro ⟨e⟩
    exact ⟨e, (isIsometricEmbedding_iff e).mpr e.isometry, e.surjective⟩

/-- Let `(X, d_X)` and `(Y, d_Y)` be metric spaces. For points `p = (x, y)` and `q = (x', y')` of
`X × Y`, put `a = d_X(x, x')` and `b = d_Y(y, y')`, and define `d_1(p, q) = a + b`. -/
@[book "def:ms-product-metric"]
def prodDist1 (p q : X × Y) : ℝ :=
  dist p.1 q.1 + dist p.2 q.2

/-- The product metric `d_2(p, q) = √(a^2 + b^2)`. -/
@[book "def:ms-product-metric"]
noncomputable def prodDist2 (p q : X × Y) : ℝ :=
  Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)

/-- The product metric `d_∞(p, q) = max(a, b)`. -/
@[book "def:ms-product-metric"]
def prodDistInf (p q : X × Y) : ℝ :=
  max (dist p.1 q.1) (dist p.2 q.2)

/-- The functions `d_1`, `d_2` and `d_∞` are metrics on `X × Y`, and
`d_∞ ≤ d_2 ≤ d_1 ≤ 2 d_∞`.

In Lean: `d_∞` is the distance of the product `X × Y` in Mathlib. The proof that `d_1` and `d_2`
are metrics uses the triangle inequalities of `X` and `Y`, and for `d_2` also the Cauchy-Schwarz
inequality in the plane. -/
@[book "prop:ms-product-metric"]
theorem product_metric :
    IsMetric (prodDist1 : X × Y → X × Y → ℝ) ∧ IsMetric (prodDist2 : X × Y → X × Y → ℝ) ∧
      IsMetric (prodDistInf : X × Y → X × Y → ℝ) ∧
      ∀ p q : X × Y, prodDistInf p q = dist p q ∧ prodDistInf p q ≤ prodDist2 p q ∧
        prodDist2 p q ≤ prodDist1 p q ∧ prodDist1 p q ≤ 2 * prodDistInf p q := by
  have hd1 : IsMetric (prodDist1 : X × Y → X × Y → ℝ) := by
    refine ⟨fun p q => ⟨add_nonneg dist_nonneg dist_nonneg, ?_⟩, fun p q => by
      rw [prodDist1, prodDist1, dist_comm p.1, dist_comm p.2], fun p q r => ?_⟩
    · rw [prodDist1, Prod.ext_iff]
      have ha := dist_nonneg (x := p.1) (y := q.1)
      have hb := dist_nonneg (x := p.2) (y := q.2)
      constructor
      · intro h
        exact ⟨dist_eq_zero.1 (by linarith), dist_eq_zero.1 (by linarith)⟩
      · rintro ⟨h1, h2⟩
        simp [h1, h2]
    · rw [prodDist1, prodDist1, prodDist1]
      linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]
  have hd2 : IsMetric (prodDist2 : X × Y → X × Y → ℝ) := by
    refine ⟨fun p q => ⟨Real.sqrt_nonneg _, ?_⟩, fun p q => by
      rw [prodDist2, prodDist2, dist_comm p.1, dist_comm p.2], fun p q r => ?_⟩
    · rw [prodDist2, Real.sqrt_eq_zero (by positivity), Prod.ext_iff]
      have ha := dist_nonneg (x := p.1) (y := q.1)
      have hb := dist_nonneg (x := p.2) (y := q.2)
      constructor
      · intro h
        exact ⟨dist_eq_zero.1 (by nlinarith), dist_eq_zero.1 (by nlinarith)⟩
      · rintro ⟨h1, h2⟩
        simp [h1, h2]
    · rw [prodDist2, prodDist2, prodDist2]
      have ha := dist_nonneg (x := p.1) (y := q.1)
      have hb := dist_nonneg (x := p.2) (y := q.2)
      have ha' := dist_nonneg (x := q.1) (y := r.1)
      have hb' := dist_nonneg (x := q.2) (y := r.2)
      have hc := dist_nonneg (x := p.1) (y := r.1)
      have hd := dist_nonneg (x := p.2) (y := r.2)
      have h1 := dist_triangle p.1 q.1 r.1
      have h2 := dist_triangle p.2 q.2 r.2
      have hS := Real.sq_sqrt (add_nonneg (sq_nonneg (dist p.1 q.1)) (sq_nonneg (dist p.2 q.2)))
      have hT := Real.sq_sqrt (add_nonneg (sq_nonneg (dist q.1 r.1)) (sq_nonneg (dist q.2 r.2)))
      have hST : dist p.1 q.1 * dist q.1 r.1 + dist p.2 q.2 * dist q.2 r.2 ≤
          Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2) *
            Real.sqrt (dist q.1 r.1 ^ 2 + dist q.2 r.2 ^ 2) := by
        rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg (dist p.1 q.1 * dist q.2 r.2 - dist p.2 q.2 * dist q.1 r.1)]
      apply Real.sqrt_le_iff.mpr
      refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      nlinarith [mul_le_mul h1 h1 hc (add_nonneg ha ha'), mul_le_mul h2 h2 hd (add_nonneg hb hb')]
  have hinf : (prodDistInf : X × Y → X × Y → ℝ) = dist :=
    funext₂ fun p q => (Prod.dist_eq).symm
  refine ⟨hd1, hd2, by rw [hinf]; exact isMetric_dist, fun p q => ?_⟩
  have ha := dist_nonneg (x := p.1) (y := q.1)
  have hb := dist_nonneg (x := p.2) (y := q.2)
  refine ⟨(Prod.dist_eq).symm, ?_, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rcases le_total (dist p.1 q.1) (dist p.2 q.2) with h | h
    · rw [prodDistInf, max_eq_right h]
      nlinarith
    · rw [prodDistInf, max_eq_left h]
      nlinarith
  · apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg ha hb, ?_⟩
    rw [prodDist1]
    nlinarith
  · rw [prodDist1, prodDistInf]
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
      le_max_right (dist p.1 q.1) (dist p.2 q.2)]

end Isometries

end Math3.N3
