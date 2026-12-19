/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Math3.Core

/-!
# N2 Chapter 1: the space `ℝ^n`

This module states and proves the results of Chapter 1 of the volume N2.

* The Euclidean norm `rnEuclidNorm`, the inequality of Cauchy and Schwarz, the distance `rnDist`
  and its rules. They agree with the norm and the distance of `EuclideanSpace ℝ (Fin n)`.
* Norms on `ℝ^n` as the structure `RnNorm`, the max norm `rnMaxNorm` and the 1-norm `rnOneNorm`,
  the inequalities between the three norms, equivalent norms, and the theorem that all norms on
  `ℝ^n` are equivalent.
* The bound of `‖Ax‖` by the entries of `A`, the operator norm `rnOpNorm` and its rules, and the
  continuity of linear maps.
* Hyperplanes `rnHyperplane` and the distance from a point to a hyperplane.

A vector of `ℝ^n` is a function `x : Fin n → ℝ`. Where a norm or an inner product is involved,
it is a point of `EuclideanSpace ℝ (Fin n)`, and `WithLp.toLp 2` and `WithLp.ofLp` pass between
the two forms.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open scoped InnerProductSpace NNReal Matrix
open Filter Topology Metric

/-! ### The Euclidean norm and the distance -/

/-- Euclidean norm: the Euclidean norm of a vector `x` in `ℝ^n` is the number
`‖x‖ = √(x · x) = √(x_1^2 + x_2^2 + ... + x_n^2)`.

In Lean: the vector is a function `x : Fin n → ℝ`. By `rnEuclidNorm_eq_norm`, the number is the
norm `‖x‖` of Mathlib in the space `EuclideanSpace ℝ (Fin n)`. -/
@[book "def:euclidean-norm"]
noncomputable def rnEuclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  √(∑ i, x i ^ 2)

/-- The Euclidean norm is the norm of `EuclideanSpace ℝ (Fin n)`. -/
theorem rnEuclidNorm_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    rnEuclidNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, rnEuclidNorm]
  simp [Real.norm_eq_abs, sq_abs]

/-- The norm of a point of `EuclideanSpace ℝ (Fin n)` is the Euclidean norm of its coordinates. -/
theorem norm_eq_rnEuclidNorm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ = rnEuclidNorm (WithLp.ofLp y) := by
  rw [rnEuclidNorm_eq_norm, WithLp.toLp_ofLp]

theorem rnEuclidNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ rnEuclidNorm x :=
  Real.sqrt_nonneg _

/-- Each coordinate is at most the Euclidean norm: `|x_i| ≤ ‖x‖`. -/
theorem abs_le_rnEuclidNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ rnEuclidNorm x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))

/-- Cauchy-Schwarz inequality for sums: let `x_1, ..., x_n` and `y_1, ..., y_n` be real numbers.
Then `|∑ x_i y_i| ≤ ∑ |x_i y_i| ≤ (∑ x_i^2)^(1/2) (∑ y_i^2)^(1/2)`. In vector form,
`|x · y| ≤ ‖x‖ ‖y‖` for all `x` and `y` in `ℝ^n`.

In Lean: the vector form is stated in `EuclideanSpace ℝ (Fin n)`, where `x · y` is the inner
product `⟪x, y⟫_ℝ`. -/
@[book "prop:rn-cauchy-schwarz-sums"]
theorem rn_cauchy_schwarz_sums {n : ℕ} (x y : Fin n → ℝ) :
    |∑ i, x i * y i| ≤ ∑ i, |x i * y i| ∧
      ∑ i, |x i * y i| ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) ∧
      ∀ u v : EuclideanSpace ℝ (Fin n), |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
  refine ⟨Finset.abs_sum_le_sum_abs _ _, ?_, abs_real_inner_le_norm⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)
  simpa only [abs_mul, sq_abs] using h

/-- Distance in `ℝ^n`: the distance between two points `x` and `y` of `ℝ^n` is the number
`d(x, y) = ‖x - y‖ = √((x_1 - y_1)^2 + ... + (x_n - y_n)^2)`.

In Lean: by `rnDist_eq_dist`, the number is the distance `dist` of Mathlib in the space
`EuclideanSpace ℝ (Fin n)`. -/
@[book "def:distance-rn"]
noncomputable def rnDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  rnEuclidNorm (x - y)

/-- The distance of the book is the distance of `EuclideanSpace ℝ (Fin n)`. -/
theorem rnDist_eq_dist {n : ℕ} (x y : Fin n → ℝ) :
    rnDist x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← rnEuclidNorm_eq_norm, rnDist]

/-- Rules of distance: for all points `x`, `y` and `z` of `ℝ^n`:

1. `d(x, y) ≥ 0`, and `d(x, y) = 0` only when `x = y`;
2. `d(x, y) = d(y, x)`;
3. `d(x, z) ≤ d(x, y) + d(y, z)`. -/
@[book "prop:rn-distance-rules"]
theorem rn_distance_rules {n : ℕ} (x y z : Fin n → ℝ) :
    0 ≤ rnDist x y ∧ (rnDist x y = 0 ↔ x = y) ∧ rnDist x y = rnDist y x ∧
      rnDist x z ≤ rnDist x y + rnDist y z := by
  simp only [rnDist_eq_dist]
  refine ⟨dist_nonneg, ?_, dist_comm _ _, dist_triangle _ _ _⟩
  rw [dist_eq_zero]
  exact (WithLp.toLp_injective 2).eq_iff

/-! ### Other norms -/

/-- Norm: a norm on `ℝ^n` is a function `ν : ℝ^n → ℝ` such that for all `x` and `y` in `ℝ^n`
and each real number `c`:

1. `ν(x) ≥ 0`, and `ν(x) = 0` only when `x = 0`;
2. `ν(cx) = |c| ν(x)`;
3. `ν(x + y) ≤ ν(x) + ν(y)`.

In Lean: a norm is a structure with the function and the three rules. By
`exists_rnNorm_of_normed`, the norm of a normed space of Mathlib, read through a linear bijection
with `ℝ^n`, is a norm. -/
@[book "def:rn-norm"]
structure RnNorm (n : ℕ) where
  /-- The value `ν(x)`. -/
  norm : (Fin n → ℝ) → ℝ
  /-- The norm takes values in `[0, ∞)`. -/
  nonneg : ∀ x, 0 ≤ norm x
  /-- Only `0` has the norm `0`. -/
  eq_zero : ∀ x, norm x = 0 → x = 0
  /-- `ν(cx) = |c| ν(x)`. -/
  smul : ∀ (c : ℝ) (x : Fin n → ℝ), norm (c • x) = |c| * norm x
  /-- The triangle inequality. -/
  add_le : ∀ x y, norm (x + y) ≤ norm x + norm y

/-- The norm of a normed space `E` of Mathlib, read through a linear bijection `e` from `ℝ^n`
to `E`, is a norm on `ℝ^n`. -/
theorem exists_rnNorm_of_normed {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → ℝ) ≃ₗ[ℝ] E) : ∃ ν : RnNorm n, ∀ x, ν.norm x = ‖e x‖ :=
  ⟨{ norm := fun x => ‖e x‖
     nonneg := fun _ => norm_nonneg _
     eq_zero := fun x h => e.injective (by rw [norm_eq_zero.1 h, map_zero])
     smul := fun c x => by rw [map_smul, norm_smul, Real.norm_eq_abs]
     add_le := fun x y => by rw [map_add]; exact norm_add_le _ _ }, fun _ => rfl⟩

namespace RnNorm

variable {n : ℕ} (ν : RnNorm n)

theorem apply_zero : ν.norm 0 = 0 := by
  have h := ν.smul 0 0
  rwa [zero_smul, abs_zero, zero_mul] at h

theorem apply_neg (x : Fin n → ℝ) : ν.norm (-x) = ν.norm x := by
  rw [← neg_one_smul ℝ x, ν.smul, abs_neg, abs_one, one_mul]

/-- The reverse triangle inequality `|ν(x) - ν(y)| ≤ ν(x - y)`. -/
theorem abs_sub_le (x y : Fin n → ℝ) : |ν.norm x - ν.norm y| ≤ ν.norm (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := ν.add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := ν.add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub, ν.apply_neg] at h
    linarith

theorem apply_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    ν.norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν.norm (f i) :=
  Finset.le_sum_of_subadditive ν.norm ν.apply_zero.le ν.add_le s f

end RnNorm

/-- Max norm and 1-norm: the max norm of a vector `x` in `ℝ^n` is
`‖x‖_∞ = max(|x_1|, |x_2|, ..., |x_n|)`.

In Lean: the maximum is the supremum `⨆ i, |x i|`, which is `0` for `n = 0`. By
`rnMaxNorm_eq_norm`, it is the norm of Mathlib on the type `Fin n → ℝ`. -/
@[book "def:max-norm"]
noncomputable def rnMaxNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i, |x i|

theorem rnMaxNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ rnMaxNorm x :=
  Real.iSup_nonneg fun i => abs_nonneg (x i)

theorem abs_le_rnMaxNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ rnMaxNorm x :=
  le_ciSup (f := fun i => |x i|) (Set.finite_range _).bddAbove i

/-- The max norm is the norm of Mathlib on `Fin n → ℝ`. -/
theorem rnMaxNorm_eq_norm {n : ℕ} (x : Fin n → ℝ) : rnMaxNorm x = ‖x‖ := by
  apply le_antisymm
  · refine Real.iSup_le (fun i => ?_) (norm_nonneg x)
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x i
  · refine (pi_norm_le_iff_of_nonneg (rnMaxNorm_nonneg x)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_rnMaxNorm x i

/-- Max norm and 1-norm: the 1-norm of a vector `x` in `ℝ^n` is
`‖x‖_1 = |x_1| + |x_2| + ... + |x_n|`.

In Lean: by `rnOneNorm_eq_norm`, it is the norm of Mathlib on the space `PiLp 1`. -/
@[book "def:max-norm"]
noncomputable def rnOneNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, |x i|

/-- The 1-norm is the norm of `PiLp 1`. -/
theorem rnOneNorm_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    rnOneNorm x = ‖(WithLp.toLp 1 x : PiLp 1 (fun _ : Fin n => ℝ))‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp [rnOneNorm, Real.norm_eq_abs]

/-- The max norm and the 1-norm are norms: the functions `‖·‖_∞` and `‖·‖_1` are norms on
`ℝ^n`. -/
@[book "prop:rn-max-one-norms"]
theorem rn_max_one_norms (n : ℕ) :
    (∃ ν : RnNorm n, ∀ x, ν.norm x = rnMaxNorm x) ∧
      ∃ ν : RnNorm n, ∀ x, ν.norm x = rnOneNorm x := by
  constructor
  · obtain ⟨ν, hν⟩ := exists_rnNorm_of_normed (LinearEquiv.refl ℝ (Fin n → ℝ))
    exact ⟨ν, fun x => by rw [hν, rnMaxNorm_eq_norm]; rfl⟩
  · obtain ⟨ν, hν⟩ := exists_rnNorm_of_normed (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm
    exact ⟨ν, fun x => by rw [hν, rnOneNorm_eq_norm]; rfl⟩

/-- Inequalities between the norms: for each `x` in `ℝ^n`,
`‖x‖_∞ ≤ ‖x‖ ≤ ‖x‖_1 ≤ √n ‖x‖ ≤ n ‖x‖_∞`. -/
@[book "prop:rn-norm-inequalities"]
theorem rn_norm_inequalities {n : ℕ} (x : Fin n → ℝ) :
    rnMaxNorm x ≤ rnEuclidNorm x ∧ rnEuclidNorm x ≤ rnOneNorm x ∧
      rnOneNorm x ≤ √n * rnEuclidNorm x ∧ √n * rnEuclidNorm x ≤ n * rnMaxNorm x := by
  have hM0 := rnMaxNorm_nonneg x
  refine ⟨Real.iSup_le (abs_le_rnEuclidNorm x) (rnEuclidNorm_nonneg x), ?_, ?_, ?_⟩
  · have h : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))
    calc rnEuclidNorm x ≤ √((∑ i, |x i|) ^ 2) := Real.sqrt_le_sqrt h
      _ = rnOneNorm x := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
    simpa [rnOneNorm, rnEuclidNorm, sq_abs] using h
  · have h1 : ∑ i, x i ^ 2 ≤ n * rnMaxNorm x ^ 2 := by
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, rnMaxNorm x ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_rnMaxNorm x i) 2
        _ = n * rnMaxNorm x ^ 2 := by simp
    have h2 : rnEuclidNorm x ≤ √n * rnMaxNorm x := by
      rw [rnEuclidNorm, ← Real.sqrt_sq hM0, ← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt h1
    calc √n * rnEuclidNorm x ≤ √n * (√n * rnMaxNorm x) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = n * rnMaxNorm x := by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Equivalent norms: two norms `ν` and `μ` on `ℝ^n` are equivalent if there are numbers `c > 0`
and `C > 0` such that `c μ(x) ≤ ν(x) ≤ C μ(x)` for all `x` in `ℝ^n`.

In Lean: by `RnNorm.equivalent_iff_isBigO`, the norms are equivalent exactly when each is a big O
of the other, in Mathlib's `Asymptotics.IsBigO` on the filter `⊤`. -/
@[book "def:equivalent-norms"]
def RnNorm.Equivalent {n : ℕ} (ν μ : RnNorm n) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ x, c * μ.norm x ≤ ν.norm x ∧ ν.norm x ≤ C * μ.norm x

/-- Two norms are equivalent when each is a big O of the other on all of `ℝ^n`. -/
theorem RnNorm.equivalent_iff_isBigO {n : ℕ} (ν μ : RnNorm n) :
    ν.Equivalent μ ↔ ν.norm =O[⊤] μ.norm ∧ μ.norm =O[⊤] ν.norm := by
  have hν : ∀ x, ‖ν.norm x‖ = ν.norm x := fun x => Real.norm_of_nonneg (ν.nonneg x)
  have hμ : ∀ x, ‖μ.norm x‖ = μ.norm x := fun x => Real.norm_of_nonneg (μ.nonneg x)
  simp only [Asymptotics.isBigO_top, hν, hμ]
  constructor
  · rintro ⟨c, hc, C, _, h⟩
    refine ⟨⟨C, fun x => (h x).2⟩, ⟨c⁻¹, fun x => ?_⟩⟩
    rw [le_inv_mul_iff₀ hc]
    exact (h x).1
  · rintro ⟨⟨C, hC⟩, ⟨D, hD⟩⟩
    have hD1 : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨(max D 1)⁻¹, inv_pos.2 hD1, max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun x => ⟨?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ hD1]
      exact (hD x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ν.nonneg x))
    · exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (μ.nonneg x))

/-- Each norm is at most a constant times the Euclidean norm. -/
theorem RnNorm.exists_le_euclid {n : ℕ} (ν : RnNorm n) :
    ∃ C > 0, ∀ x, ν.norm x ≤ C * rnEuclidNorm x := by
  let e : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
  have hB : 0 ≤ ∑ i, ν.norm (e i) := Finset.sum_nonneg fun i _ => ν.nonneg _
  refine ⟨∑ i, ν.norm (e i) + 1, by linarith, fun x => ?_⟩
  have hE := rnEuclidNorm_nonneg x
  calc ν.norm x = ν.norm (∑ i, x i • e i) := congrArg ν.norm (pi_eq_sum_univ x)
    _ ≤ ∑ i, ν.norm (x i • e i) := ν.apply_sum_le _ _
    _ = ∑ i, |x i| * ν.norm (e i) := Finset.sum_congr rfl fun i _ => ν.smul _ _
    _ ≤ ∑ i, rnEuclidNorm x * ν.norm (e i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_le_rnEuclidNorm x i) (ν.nonneg _)
    _ = rnEuclidNorm x * ∑ i, ν.norm (e i) := by rw [Finset.mul_sum]
    _ ≤ (∑ i, ν.norm (e i) + 1) * rnEuclidNorm x := by nlinarith

/-- Each norm is at least a positive constant times the Euclidean norm. The proof takes the
minimum of the norm on the unit sphere, which is compact. -/
theorem RnNorm.exists_euclid_le {n : ℕ} (ν : RnNorm n) :
    ∃ c > 0, ∀ x, c * rnEuclidNorm x ≤ ν.norm x := by
  obtain ⟨C, hC, hνC⟩ := ν.exists_le_euclid
  have hzero : ∀ c : ℝ, c * rnEuclidNorm (0 : Fin n → ℝ) ≤ ν.norm 0 := fun c => by
    rw [show rnEuclidNorm (0 : Fin n → ℝ) = 0 by simp [rnEuclidNorm], mul_zero]
    exact ν.nonneg 0
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ν.norm (WithLp.ofLp y)
  have hg : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    change |g y - g z| ≤ C * ‖y - z‖
    calc |g y - g z| ≤ ν.norm (WithLp.ofLp y - WithLp.ofLp z) := ν.abs_sub_le _ _
      _ ≤ C * rnEuclidNorm (WithLp.ofLp y - WithLp.ofLp z) := hνC _
      _ = C * ‖y - z‖ := by rw [norm_eq_rnEuclidNorm, WithLp.ofLp_sub]
  have hunit : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y hy => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  rcases (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hmem := hunit (WithLp.toLp 2 x) (by simpa using hx)
      rw [hS] at hmem
      exact hmem
    rw [hx]
    exact hzero 1
  · obtain ⟨y0, hy0, hmin⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS hg.continuousOn
    have hy0n : ‖y0‖ = 1 := mem_sphere_zero_iff_norm.1 hy0
    have hm : 0 < g y0 := by
      refine lt_of_le_of_ne (ν.nonneg _) fun h => ?_
      have h0 : y0 = 0 := (WithLp.ofLp_eq_zero 2).1 (ν.eq_zero _ h.symm)
      rw [h0, norm_zero] at hy0n
      exact zero_ne_one hy0n
    refine ⟨g y0, hm, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx]
      exact hzero _
    have hy : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simpa using hx
    have hny : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.2 hy
    have h1 := isMinOn_iff.1 hmin _ (hunit _ hy)
    have h2 : g (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖⁻¹ • WithLp.toLp 2 x) =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖⁻¹ * ν.norm x := by
      simp only [g, WithLp.ofLp_smul, ν.smul, abs_inv, abs_norm]
    rw [h2, le_inv_mul_iff₀ hny] at h1
    rw [rnEuclidNorm_eq_norm, mul_comm]
    exact h1

/-- All norms on `ℝ^n` are equivalent: each two norms on `ℝ^n` are equivalent. -/
@[book "thm:norms-equivalent"]
theorem norms_equivalent {n : ℕ} (ν μ : RnNorm n) : ν.Equivalent μ := by
  obtain ⟨a, ha, hνa⟩ := ν.exists_euclid_le
  obtain ⟨A, hA, hνA⟩ := ν.exists_le_euclid
  obtain ⟨b, hb, hμb⟩ := μ.exists_euclid_le
  obtain ⟨B, hB, hμB⟩ := μ.exists_le_euclid
  refine ⟨a / B, div_pos ha hB, A / b, div_pos hA hb, fun x => ⟨?_, ?_⟩⟩
  · calc a / B * μ.norm x ≤ a / B * (B * rnEuclidNorm x) :=
          mul_le_mul_of_nonneg_left (hμB x) (div_pos ha hB).le
      _ = a * rnEuclidNorm x := by rw [← mul_assoc, div_mul_cancel₀ a hB.ne']
      _ ≤ ν.norm x := hνa x
  · calc ν.norm x ≤ A * rnEuclidNorm x := hνA x
      _ = A / b * (b * rnEuclidNorm x) := by rw [← mul_assoc, div_mul_cancel₀ A hb.ne']
      _ ≤ A / b * μ.norm x := mul_le_mul_of_nonneg_left (hμb x) (div_pos hA hb).le

/-! ### Linear maps and the operator norm -/

/-- Bounds from the entries: let `A = (a_ij)` be an `m × n` matrix. For each `x` in `ℝ^n`,
`‖Ax‖ ≤ (∑_i ∑_j a_ij^2)^(1/2) ‖x‖`, and for each `i` and `j` there is a unit vector `x` with
`‖Ax‖ ≥ |a_ij|`.

In Lean: the norm is `rnEuclidNorm`, and `Ax` is `A *ᵥ x`. -/
@[book "prop:operator-norm-bound"]
theorem operator_norm_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x, rnEuclidNorm (A *ᵥ x) ≤ √(∑ i, ∑ j, A i j ^ 2) * rnEuclidNorm x) ∧
      ∀ i j, ∃ x, rnEuclidNorm x = 1 ∧ |A i j| ≤ rnEuclidNorm (A *ᵥ x) := by
  classical
  refine ⟨fun x => ?_, fun i j => ⟨Pi.single j 1, ?_, ?_⟩⟩
  · have h0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
    rw [rnEuclidNorm, rnEuclidNorm, ← Real.sqrt_mul h0]
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
  · rw [rnEuclidNorm_eq_norm, PiLp.toLp_single, PiLp.norm_single, norm_one]
  · rw [Matrix.mulVec_single_one]
    exact abs_le_rnEuclidNorm (A.col j) i

/-- Operator norm: the operator norm of a linear map `T : ℝ^n → ℝ^m` is the number
`‖T‖ = sup {‖Tx‖ : x ∈ ℝ^n, ‖x‖ ≤ 1}`. The operator norm of a matrix is the operator norm of its
map.

In Lean: the map is a linear map between Euclidean spaces; for a matrix `A` it is
`Matrix.toEuclideanLin A`. By `rnOpNorm_eq_norm`, the number is the operator norm of Mathlib. -/
@[book "def:operator-norm"]
noncomputable def rnOpNorm {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun x => ‖T x‖) '' closedBall 0 1)

/-- The operator norm of the book is the operator norm of Mathlib. -/
theorem rnOpNorm_eq_norm {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    rnOpNorm T = ‖LinearMap.toContinuousLinearMap T‖ := by
  rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  simp only [LinearMap.coe_toContinuousLinearMap', rnOpNorm]

/-- Rules of the operator norm: let `S` and `T` be linear maps from `ℝ^n` to `ℝ^m`, let `R` be a
linear map from `ℝ^m` to `ℝ^p`, and let `c` be a number. Then:

1. `‖T‖ ≥ 0`, and `‖T‖ = 0` only when `T = 0`;
2. `‖cT‖ = |c| ‖T‖`;
3. `‖S + T‖ ≤ ‖S‖ + ‖T‖`;
4. `‖R ∘ T‖ ≤ ‖R‖ ‖T‖`.

In Lean: the maps are continuous linear maps between Euclidean spaces, with the operator norm of
Mathlib, which is `rnOpNorm` by `rnOpNorm_eq_norm`. Each linear map between them is continuous,
by `LinearMap.toContinuousLinearMap`. -/
@[book "prop:rn-operator-norm-rules"]
theorem rn_operator_norm_rules {m n p : ℕ} :
    (∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        0 ≤ ‖T‖ ∧ (‖T‖ = 0 ↔ T = 0)) ∧
      (∀ (c : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        ‖c • T‖ = |c| * ‖T‖) ∧
      (∀ S T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        ‖S + T‖ ≤ ‖S‖ + ‖T‖) ∧
      ∀ (R : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p))
        (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        ‖R.comp T‖ ≤ ‖R‖ * ‖T‖ :=
  ⟨fun _ => ⟨norm_nonneg _, norm_eq_zero⟩, fun c T => by rw [norm_smul, Real.norm_eq_abs],
    norm_add_le, fun R T => R.opNorm_comp_le T⟩

/-- Linear maps are continuous: let `T : ℝ^n → ℝ^m` be linear. Then
`‖Tx - Ty‖ ≤ ‖T‖ ‖x - y‖` for all `x`, `y` in `ℝ^n`. In particular, if `‖x_k - a‖ → 0`, then
`‖Tx_k - Ta‖ → 0`.

In Lean: `T` is a continuous linear map; each linear map between Euclidean spaces is one, by
`LinearMap.toContinuousLinearMap`. -/
@[book "prop:linear-maps-continuous"]
theorem linear_maps_continuous {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (∀ x y, ‖T x - T y‖ ≤ ‖T‖ * ‖x - y‖) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)),
        Tendsto (fun k => ‖x k - a‖) atTop (𝓝 0) →
          Tendsto (fun k => ‖T (x k) - T a‖) atTop (𝓝 0) := by
  have h : ∀ x y, ‖T x - T y‖ ≤ ‖T‖ * ‖x - y‖ := fun x y => by
    rw [← map_sub]
    exact T.le_opNorm _
  refine ⟨h, fun x a hx => ?_⟩
  have h2 := hx.const_mul ‖T‖
  rw [mul_zero] at h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => h (x k) a) h2

/-! ### Hyperplanes -/

/-- Hyperplane: let `a` be a nonzero vector of `ℝ^n` and let `b` be a number. The set
`H = {x ∈ ℝ^n : a · x = b}` is a hyperplane of `ℝ^n`, with the normal vector `a`.

In Lean: the set is defined for each `a`; the condition `a ≠ 0` is a hypothesis of the results.
By `rnHyperplane_zero`, for `b = 0` it is the orthogonal complement `(ℝ ∙ a)ᗮ` of Mathlib. -/
@[book "def:hyperplane"]
def rnHyperplane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪a, x⟫_ℝ = b}

/-- The hyperplane `a · x = 0` is the orthogonal complement of the line `ℝ ∙ a`. -/
theorem rnHyperplane_zero {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    rnHyperplane a 0 = ((ℝ ∙ a)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
  ext x
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.symm

/-- Distance from a point to a hyperplane: let `H` be the hyperplane `a · x = b` of `ℝ^n` and let
`q` be a point of `ℝ^n`. Put `f = q - ((a · q - b) / ‖a‖^2) a`. Then `f` lies in `H`, and for each
point `x` of `H`, `‖q - x‖ ≥ |a · q - b| / ‖a‖ = ‖q - f‖`. Equality holds only for `x = f`. -/
@[book "prop:rn-distance-hyperplane"]
theorem rn_distance_hyperplane {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    let f := q - ((⟪a, q⟫_ℝ - b) / ‖a‖ ^ 2) • a
    f ∈ rnHyperplane a b ∧ ‖q - f‖ = |⟪a, q⟫_ℝ - b| / ‖a‖ ∧
      ∀ x ∈ rnHyperplane a b, |⟪a, q⟫_ℝ - b| / ‖a‖ ≤ ‖q - x‖ ∧
        (‖q - x‖ = |⟪a, q⟫_ℝ - b| / ‖a‖ → x = f) := by
  intro f
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have haa : ⟪a, a⟫_ℝ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have hqf : q - f = ((⟪a, q⟫_ℝ - b) / ‖a‖ ^ 2) • a := sub_sub_cancel _ _
  have hf : ⟪a, f⟫_ℝ = b := by
    change ⟪a, q - ((⟪a, q⟫_ℝ - b) / ‖a‖ ^ 2) • a⟫_ℝ = b
    rw [inner_sub_right, real_inner_smul_right, haa, div_mul_cancel₀ _ (pow_ne_zero 2 hna.ne')]
    ring
  have hdist : ‖q - f‖ = |⟪a, q⟫_ℝ - b| / ‖a‖ := by
    rw [hqf, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hna 2),
      div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hna.ne']
  refine ⟨hf, hdist, fun x hx => ?_⟩
  have hx' : ⟪a, x⟫_ℝ = b := hx
  have horth : ⟪q - f, f - x⟫_ℝ = 0 := by
    rw [hqf, real_inner_smul_left, inner_sub_right, hf, hx', sub_self, mul_zero]
  have hpy : ‖q - x‖ ^ 2 = ‖q - f‖ ^ 2 + ‖f - x‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [sub_add_sub_cancel] at h
    rw [pow_two, pow_two, pow_two, h]
  rw [← hdist]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hpy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro heq
    rw [heq] at hpy
    have h0 : ‖f - x‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))).symm

end Math3.N2
