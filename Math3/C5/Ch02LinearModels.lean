/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Math3.Core

/-!
# C5 Chapter 2: Linear Models in Practice

The statements of Chapter 2 of C5 Data Analysis. A predictor or a response with `n` values is a
vector `Fin n → ℝ`, a design is a real matrix `X : Matrix (Fin n) (Fin p) ℝ` with the row `X i`,
and the fitted values are `X *ᵥ β`. The condition number `condLinm X` is the square root of the
ratio of the largest to the smallest eigenvalue of `XᵀX`. A loss is a function `ℝ → ℝ`, an
estimator is a minimizer in the sense of `IsMinOn` on `Set.univ`, and the breakdown point measures
distances with the sup norm on `Fin p → ℝ`.

These statements are not stated here: the Vandermonde design `prop:linm-vandermonde`, the
dimension of a spline space `prop:linm-spline-dimension`, and the interaction model
`prop:linm-interaction`.
-/

namespace Math3.C5

open Finset Matrix Filter Topology

/-! ### Centring and the condition number -/

/-- The design matrix `[1 x]` of a straight line fit. -/
noncomputable def designLinm {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  of fun i => ![1, x i]

/-- The mean `m` of `x_1, ..., x_n`. -/
noncomputable def meanLinm {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The variance `v = (1/n) ∑ (x_i - m)^2` of `x_1, ..., x_n`. -/
noncomputable def varLinm {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, (x i - meanLinm x) ^ 2) / n

theorem gram_isHermitian_linm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * X).IsHermitian := by
  simpa using isHermitian_conjTranspose_mul_self X

/-- The eigenvalues of `XᵀX`. -/
noncomputable def gramEigLinm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ :=
  (gram_isHermitian_linm X).eigenvalues

/-- The condition number `κ₂(X)`, the square root of the ratio of the largest to the smallest
eigenvalue of `XᵀX`. -/
noncomputable def condLinm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  √((⨆ i, gramEigLinm X i) / ⨅ i, gramEigLinm X i)

theorem iSup_fin_two_linm (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (Set.finite_range f).bddAbove 0)
      (le_ciSup (Set.finite_range f).bddAbove 1)

theorem iInf_fin_two_linm (f : Fin 2 → ℝ) : ⨅ i, f i = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (ciInf_le (Set.finite_range f).bddBelow 0)
      (ciInf_le (Set.finite_range f).bddBelow 1)
  · exact le_ciInf fun i => by fin_cases i <;> simp

theorem gramEig_two_linm {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) :
    0 ≤ gramEigLinm X 0 ∧ 0 ≤ gramEigLinm X 1 ∧
      gramEigLinm X 0 + gramEigLinm X 1 = (Xᵀ * X).trace ∧
      gramEigLinm X 0 * gramEigLinm X 1 = (Xᵀ * X).det := by
  have hP : (Xᵀ * X).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self X
  have ht := (gram_isHermitian_linm X).trace_eq_sum_eigenvalues
  have hd := (gram_isHermitian_linm X).det_eq_prod_eigenvalues
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id] at ht hd
  exact ⟨hP.eigenvalues_nonneg 0, hP.eigenvalues_nonneg 1, ht.symm, hd.symm⟩

theorem gram_design_linm {n : ℕ} (x : Fin n → ℝ) :
    (designLinm x)ᵀ * designLinm x = !![(n : ℝ), ∑ i, x i; ∑ i, x i, ∑ i, x i ^ 2] := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, designLinm, of_apply]
  fin_cases a <;> fin_cases b <;> simp [pow_two]

theorem pos_of_var_linm {n : ℕ} (x : Fin n → ℝ) (hv : 0 < varLinm x) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [varLinm] at hv
  · exact h

theorem sum_linm {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : ∑ i, x i = n * meanLinm x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [meanLinm, mul_div_cancel₀ _ hn']

theorem sum_sq_linm {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) :
    ∑ i, x i ^ 2 = n * (varLinm x + meanLinm x ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hv : n * varLinm x = ∑ i, (x i - meanLinm x) ^ 2 := by
    rw [varLinm, mul_div_cancel₀ _ hn']
  have he : ∑ i, (x i - meanLinm x) ^ 2 =
      ∑ i, x i ^ 2 - 2 * meanLinm x * ∑ i, x i + n * meanLinm x ^ 2 := by
    have h : ∀ i, (x i - meanLinm x) ^ 2 = x i ^ 2 - 2 * meanLinm x * x i + meanLinm x ^ 2 :=
      fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_linm x hn] at he
  linear_combination -hv - he

theorem sqrt_add_inv_linm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a / b) + (√(a / b))⁻¹ = (a + b) / √(a * b) := by
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hb
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le, inv_div, div_add_div _ _ h2.ne' h1.ne',
    Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hb.le, mul_comm √b √a]

theorem sqrt_max_min_linm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ √(max a b / min a b) ∧
      √(max a b / min a b) + (√(max a b / min a b))⁻¹ = (a + b) / √(a * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm a b, mul_comm a b]
    exact ⟨Real.one_le_sqrt.2 ((one_le_div ha).2 h), sqrt_add_inv_linm hb ha⟩
  · rw [max_eq_left h, min_eq_right h]
    exact ⟨Real.one_le_sqrt.2 ((one_le_div hb).2 h), sqrt_add_inv_linm ha hb⟩

theorem cond_design_linm {n : ℕ} (x : Fin n → ℝ) (hv : 0 < varLinm x) :
    1 ≤ condLinm (designLinm x) ∧ condLinm (designLinm x) + (condLinm (designLinm x))⁻¹ =
      (1 + varLinm x + meanLinm x ^ 2) / √(varLinm x) := by
  have hn := pos_of_var_linm x hv
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨ha, hb, hsum, hprod⟩ := gramEig_two_linm (designLinm x)
  rw [gram_design_linm, trace_fin_two_of, sum_sq_linm x hn] at hsum
  rw [gram_design_linm, det_fin_two_of, sum_sq_linm x hn, sum_linm x hn] at hprod
  have hab : gramEigLinm (designLinm x) 0 * gramEigLinm (designLinm x) 1 =
      n ^ 2 * varLinm x := by
    rw [hprod]; ring
  have hab' : gramEigLinm (designLinm x) 0 + gramEigLinm (designLinm x) 1 =
      n * (1 + varLinm x + meanLinm x ^ 2) := by
    rw [hsum]; ring
  have hpos : 0 < gramEigLinm (designLinm x) 0 * gramEigLinm (designLinm x) 1 := by
    rw [hab]; positivity
  have ha' : 0 < gramEigLinm (designLinm x) 0 := lt_of_le_of_ne ha (by
    rintro h
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos)
  have hb' : 0 < gramEigLinm (designLinm x) 1 := lt_of_le_of_ne hb (by
    rintro h
    rw [← h, mul_zero] at hpos
    exact lt_irrefl _ hpos)
  obtain ⟨h1, h2⟩ := sqrt_max_min_linm ha' hb'
  have hκ : condLinm (designLinm x) = √(max (gramEigLinm (designLinm x) 0)
      (gramEigLinm (designLinm x) 1) / min (gramEigLinm (designLinm x) 0)
      (gramEigLinm (designLinm x) 1)) := by
    unfold condLinm
    rw [iSup_fin_two_linm, iInf_fin_two_linm]
  rw [hκ]
  refine ⟨h1, ?_⟩
  rw [h2, hab', hab, Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le,
    mul_div_mul_left _ _ hn'.ne']

theorem meanLinm_affine {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (c s : ℝ) :
    meanLinm (fun i => (x i - c) / s) = (meanLinm x - c) / s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [meanLinm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_right_comm, sub_div (∑ i, x i),
    mul_div_cancel_left₀ _ hn']

theorem varLinm_affine {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (c s : ℝ) :
    varLinm (fun i => (x i - c) / s) = varLinm x / s ^ 2 := by
  simp only [varLinm]
  rw [meanLinm_affine x hn]
  have h : ∀ i, ((x i - c) / s - (meanLinm x - c) / s) ^ 2 = (x i - meanLinm x) ^ 2 / s ^ 2 :=
    fun i => by rw [← sub_div, div_pow, sub_sub_sub_cancel_right]
  simp only [h]
  rw [← Finset.sum_div, div_right_comm]

theorem add_inv_lt_linm {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) : s + s⁻¹ < t + t⁻¹ := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : t⁻¹ - s⁻¹ = -((t - s) / (t * s)) := by
    rw [inv_sub_inv ht0.ne' hs0.ne']
    ring
  have h2 : (t - s) / (t * s) < t - s := div_lt_self (by linarith) (by nlinarith)
  linarith

theorem add_inv_le_iff_linm {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    s + s⁻¹ ≤ t + t⁻¹ ↔ s ≤ t := by
  constructor
  · intro h
    rcases le_or_gt s t with h' | h'
    · exact h'
    · exact absurd h (not_le.2 (add_inv_lt_linm ht h'))
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (add_inv_lt_linm hs h).le
    · rw [h]

/-- **Centring the predictor.** Let `x_1, ..., x_n` have the mean `m` and the variance `v > 0`,
and let `X = [1 x]`. Then `κ₂(X) + 1/κ₂(X) = (1 + v + m²)/√v`. Among the shifted designs
`[1 (x - c)]` the condition number is least at `c = m`, where `κ₂ = max(√v, 1/√v)`, and if the
predictor is also scaled to the variance `1` then `κ₂ = 1`.

In Lean: the shift `c = m` gives the strictly smallest condition number, and the scaled design
`[1 ((x - m)/√v)]` has the condition number `1`. -/
@[book "thm:linm-centring"]
theorem centring_linm {n : ℕ} (x : Fin n → ℝ) (hv : 0 < varLinm x) :
    condLinm (designLinm x) + (condLinm (designLinm x))⁻¹ =
        (1 + varLinm x + meanLinm x ^ 2) / √(varLinm x) ∧
      (∀ c : ℝ, condLinm (designLinm fun i => x i - meanLinm x) ≤
        condLinm (designLinm fun i => x i - c)) ∧
      (∀ c : ℝ, c ≠ meanLinm x → condLinm (designLinm fun i => x i - meanLinm x) <
        condLinm (designLinm fun i => x i - c)) ∧
      condLinm (designLinm fun i => x i - meanLinm x) =
        max √(varLinm x) (√(varLinm x))⁻¹ ∧
      condLinm (designLinm fun i => (x i - meanLinm x) / √(varLinm x)) = 1 := by
  have hn := pos_of_var_linm x hv
  have hsm : ∀ c, meanLinm (fun i => x i - c) = meanLinm x - c := fun c => by
    simpa using meanLinm_affine x hn c 1
  have hsv : ∀ c, varLinm (fun i => x i - c) = varLinm x := fun c => by
    simpa using varLinm_affine x hn c 1
  have hκ : ∀ c, 1 ≤ condLinm (designLinm fun i => x i - c) ∧
      condLinm (designLinm fun i => x i - c) + (condLinm (designLinm fun i => x i - c))⁻¹ =
        (1 + varLinm x + (meanLinm x - c) ^ 2) / √(varLinm x) := fun c => by
    have h := cond_design_linm (fun i => x i - c) (by rw [hsv]; exact hv)
    rwa [hsm, hsv] at h
  have hq : 0 < √(varLinm x) := Real.sqrt_pos.2 hv
  have hsq : √(varLinm x) + (√(varLinm x))⁻¹ =
      (1 + varLinm x + (meanLinm x - meanLinm x) ^ 2) / √(varLinm x) := by
    rw [sub_self, eq_div_iff hq.ne', add_mul, inv_mul_cancel₀ hq.ne',
      Real.mul_self_sqrt hv.le]
    ring
  have hw : 1 ≤ max √(varLinm x) (√(varLinm x))⁻¹ ∧
      max √(varLinm x) (√(varLinm x))⁻¹ + (max √(varLinm x) (√(varLinm x))⁻¹)⁻¹ =
        √(varLinm x) + (√(varLinm x))⁻¹ := by
    rcases le_total 1 √(varLinm x) with h | h
    · rw [max_eq_left (((inv_le_one₀ hq).2 h).trans h)]
      exact ⟨h, rfl⟩
    · rw [max_eq_right (h.trans ((one_le_inv₀ hq).2 h)), inv_inv, add_comm]
      exact ⟨(one_le_inv₀ hq).2 h, rfl⟩
  refine ⟨?_, fun c => ?_, fun c hc => ?_, ?_, ?_⟩
  · have h := hκ 0
    simp only [sub_zero] at h
    exact h.2
  · rw [← add_inv_le_iff_linm (hκ (meanLinm x)).1 (hκ c).1, (hκ (meanLinm x)).2, (hκ c).2,
      div_le_div_iff_of_pos_right hq, sub_self]
    nlinarith [sq_nonneg (meanLinm x - c)]
  · refine not_le.1 fun h => ?_
    have h' := (add_inv_le_iff_linm (hκ c).1 (hκ (meanLinm x)).1).2 h
    rw [(hκ c).2, (hκ (meanLinm x)).2, div_le_div_iff_of_pos_right hq, sub_self] at h'
    have h0 : 0 < (meanLinm x - c) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hc))))
    nlinarith
  · have e : condLinm (designLinm fun i => x i - meanLinm x) +
        (condLinm (designLinm fun i => x i - meanLinm x))⁻¹ =
        max √(varLinm x) (√(varLinm x))⁻¹ + (max √(varLinm x) (√(varLinm x))⁻¹)⁻¹ := by
      rw [(hκ (meanLinm x)).2, hw.2, hsq]
    exact le_antisymm ((add_inv_le_iff_linm (hκ _).1 hw.1).1 e.le)
      ((add_inv_le_iff_linm hw.1 (hκ _).1).1 e.ge)
  · have hv1 : varLinm (fun i => (x i - meanLinm x) / √(varLinm x)) = 1 := by
      rw [varLinm_affine x hn, Real.sq_sqrt hv.le, div_self hv.ne']
    have hm0 : meanLinm (fun i => (x i - meanLinm x) / √(varLinm x)) = 0 := by
      rw [meanLinm_affine x hn, sub_self, zero_div]
    obtain ⟨h1, h2⟩ := cond_design_linm (fun i => (x i - meanLinm x) / √(varLinm x))
      (by rw [hv1]; exact one_pos)
    rw [hv1, hm0, Real.sqrt_one] at h2
    have e : condLinm (designLinm fun i => (x i - meanLinm x) / √(varLinm x)) +
        (condLinm (designLinm fun i => (x i - meanLinm x) / √(varLinm x)))⁻¹ = 1 + 1⁻¹ := by
      rw [h2]
      norm_num
    exact le_antisymm ((add_inv_le_iff_linm h1 le_rfl).1 e.le) h1

/-! ### Basis expansions and regression splines -/

/-- **Basis expansion.** Let `h_1, ..., h_M` be fixed functions of the predictor. A basis
expansion models the response as `f(x) = ∑_j β_j h_j(x)`. Its design matrix has the entry
`h_j(x_i)` in row `i` and column `j`, and the model is a linear regression model in `β`.

In Lean: `basisExpansionLinm h β` is `f`, `basisDesignLinm h x` is the design matrix, and
`basisDesign_mulVec_linm` shows that the design matrix times `β` gives the values `f(x_i)`. -/
@[book "def:linm-basis-expansion"]
noncomputable def basisExpansionLinm {M : ℕ} (h : Fin M → ℝ → ℝ) (β : Fin M → ℝ) (t : ℝ) :
    ℝ :=
  ∑ j, β j * h j t

/-- The design matrix of a basis expansion, with the entry `h_j(x_i)`. -/
def basisDesignLinm {n M : ℕ} (h : Fin M → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin M) ℝ :=
  of fun i j => h j (x i)

theorem basisDesign_mulVec_linm {n M : ℕ} (h : Fin M → ℝ → ℝ) (x : Fin n → ℝ)
    (β : Fin M → ℝ) : basisDesignLinm h x *ᵥ β = fun i => basisExpansionLinm h β (x i) := by
  funext i
  simp only [mulVec, dotProduct, basisDesignLinm, of_apply, basisExpansionLinm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A spline of degree `k` with the knots `ξ_0 < ξ_1 < ... < ξ_{K+1}`: on each interval
`[ξ_j, ξ_{j+1}]` it agrees with a polynomial of degree at most `k`, and it has `k - 1`
continuous derivatives on `[ξ_0, ξ_{K+1}]`. -/
def IsSplineLinm (k K : ℕ) (ξ : Fin (K + 2) → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ j : Fin (K + 1), ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
    ∀ t ∈ Set.Icc (ξ j.castSucc) (ξ j.succ), f t = P.eval t) ∧
  ContDiffOn ℝ (k - 1 : ℕ) f (Set.Icc (ξ 0) (ξ (Fin.last _)))

/-- **Regression spline.** Let `a < ξ_1 < ... < ξ_K < b` be knots, with `ξ_0 = a` and
`ξ_{K+1} = b`, and let `k ≥ 1`. A spline of degree `k` with these knots is a function on `[a, b]`
that is a polynomial of degree at most `k` on each `[ξ_j, ξ_{j+1}]` and has `k - 1` continuous
derivatives at each knot. A regression spline is a spline fitted to data by least squares, with
the knots fixed in advance.

In Lean: `IsSplineLinm k K ξ f` says that `f` is a spline, with the smoothness stated as
`ContDiffOn` of order `k - 1` on `[a, b]`; `IsRegressionSplineLinm k K ξ x y f` says that `f` is
a spline whose residual sum of squares on the data `(x_i, y_i)` is least among all splines. -/
@[book "def:linm-regression-spline"]
def IsRegressionSplineLinm {n : ℕ} (k K : ℕ) (ξ : Fin (K + 2) → ℝ) (x y : Fin n → ℝ)
    (f : ℝ → ℝ) : Prop :=
  1 ≤ k ∧ StrictMono ξ ∧ IsSplineLinm k K ξ f ∧
    ∀ g, IsSplineLinm k K ξ g → ∑ i, (y i - f (x i)) ^ 2 ≤ ∑ i, (y i - g (x i)) ^ 2

/-! ### The breakdown point -/

/-- The estimator `T` breaks down at `Z` with `m` replaced points: `‖T(Z_m) - T(Z)‖` is unbounded
over the data sets `Z_m` that differ from `Z` in at most `m` points. -/
def BreaksDownLinm {n p : ℕ} {α : Type*} (T : (Fin n → α) → Fin p → ℝ) (Z : Fin n → α)
    (m : ℕ) : Prop :=
  ¬BddAbove {r : ℝ | ∃ Z' : Fin n → α, {i | Z' i ≠ Z i}.ncard ≤ m ∧ r = ‖T Z' - T Z‖}

/-- **Breakdown point.** Let `T` map a data set `Z` of `n` points to a vector `T(Z) ∈ ℝ^p`.
For `1 ≤ m ≤ n` let `Z_m` be a data set got from `Z` by replacing `m` of its points with
arbitrary points. The breakdown point of `T` at `Z` is the least `m/n` for which
`sup ‖T(Z_m) - T(Z)‖ = ∞`.

In Lean: `T` is a total function, the norm is the sup norm on `Fin p → ℝ`, and the value is `0`
when no `m` gives a breakdown (the convention of `sInf ∅ = 0`). -/
@[book "def:linm-breakdown-point"]
noncomputable def breakdownPointLinm {n p : ℕ} {α : Type*} (T : (Fin n → α) → Fin p → ℝ)
    (Z : Fin n → α) : ℝ :=
  (sInf {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ BreaksDownLinm T Z m} : ℕ) / n

/-- The least squares estimator `(XᵀX)⁻¹ Xᵀ y`. -/
noncomputable def lsLinm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Fin p → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The least squares estimator as a function of the data points `(x_i, y_i)`. -/
noncomputable def lsBreakLinm {n p : ℕ} (Z : Fin n → (Fin p → ℝ) × ℝ) : Fin p → ℝ :=
  lsLinm (of fun i => (Z i).1) fun i => (Z i).2

theorem lsBreak_pairs_linm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ) :
    lsBreakLinm (fun i => (X i, w i)) = lsLinm X w :=
  rfl

theorem mulVec_injective_linm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : X.rank = p) :
    Function.Injective X.mulVec := by
  have h := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at h
  change X.rank + _ = p at h
  rw [hX] at h
  have hk : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 hk

theorem ls_change_linm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : lsLinm X (y + Pi.single i t) - lsLinm X y = t • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  have h : Xᵀ *ᵥ Pi.single i t = t • X i := by
    funext j
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [lsLinm, lsLinm, mulVec_add, mulVec_add, add_sub_cancel_left, h, mulVec_smul]

/-- **The breakdown of least squares.** Let `X` have rank `p` and a column of ones. The least
squares estimator has the breakdown point `1/n` at every data set. If `y_i` is replaced by
`y_i + t`, then `β̂` changes by `t (XᵀX)⁻¹ x_i`. The sample median of `n` numbers has the
breakdown point `⌈n/2⌉/n` at every data set.

In Lean: part 1, with the change formula for every `X`, and the breakdown point is computed for the
data set of the pairs `(x_i, y_i)`.

Partial: Part 2, that the sample median has the breakdown point `⌈n/2⌉ / n`, is left out. -/
theorem breakdown_linm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : X.rank = p) (j₀ : Fin p)
    (h1 : ∀ i, X i j₀ = 1) (y : Fin n → ℝ) :
    (∀ (i : Fin n) (t : ℝ),
        lsLinm X (y + Pi.single i t) - lsLinm X y = t • ((Xᵀ * X)⁻¹ *ᵥ X i)) ∧
      breakdownPointLinm lsBreakLinm (fun i => (X i, y i)) = 1 / n := by
  refine ⟨ls_change_linm X y, ?_⟩
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  have hn : 1 ≤ n := by
    have := Matrix.rank_le_height X
    omega
  let i₀ : Fin n := ⟨0, by omega⟩
  have hinj := mulVec_injective_linm X hX
  have hP : (Xᵀ * X).PosDef := by simpa using Matrix.PosDef.conjTranspose_mul_self X hinj
  have hdet : IsUnit (Xᵀ * X).det := hP.det_pos.ne'.isUnit
  have hv : (Xᵀ * X)⁻¹ *ᵥ X i₀ ≠ 0 := by
    intro h
    have h' := congrArg (fun w => (Xᵀ * X) *ᵥ w) h
    simp only [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, mulVec_zero] at h'
    have h'' := congrFun h' j₀
    rw [h1] at h''
    simp at h''
  have hvpos : 0 < ‖(Xᵀ * X)⁻¹ *ᵥ X i₀‖ := norm_pos_iff.2 hv
  have hbreak : BreaksDownLinm lsBreakLinm (fun i => (X i, y i)) 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (|B| + 1) / ‖(Xᵀ * X)⁻¹ *ᵥ X i₀‖ := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; exact div_pos (by positivity) hvpos
    have hmem : ‖t • ((Xᵀ * X)⁻¹ *ᵥ X i₀)‖ ∈ {r : ℝ | ∃ Z' : Fin n → (Fin p → ℝ) × ℝ,
        {i | Z' i ≠ (X i, y i)}.ncard ≤ 1 ∧
          r = ‖lsBreakLinm Z' - lsBreakLinm (fun i => (X i, y i))‖} := by
      refine ⟨fun i => (X i, y i + (Pi.single i₀ t : Fin n → ℝ) i), ?_, ?_⟩
      · have hsub : {i | (X i, y i + (Pi.single i₀ t : Fin n → ℝ) i) ≠ (X i, y i)} ⊆ {i₀} := by
          intro i hi
          by_contra h
          apply hi
          rw [Set.mem_singleton_iff] at h
          rw [Pi.single_eq_of_ne h, add_zero]
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton i₀)).trans
          (Set.ncard_singleton i₀).le
      · have e : (fun i => y i + (Pi.single i₀ t : Fin n → ℝ) i) = y + Pi.single i₀ t := rfl
        rw [lsBreak_pairs_linm, lsBreak_pairs_linm, e, ls_change_linm]
    have hle := hB hmem
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht, div_mul_cancel₀ _ hvpos.ne'] at hle
    linarith [le_abs_self B]
  have hs : sInf {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ BreaksDownLinm lsBreakLinm (fun i => (X i, y i)) m}
      = 1 :=
    le_antisymm (Nat.sInf_le ⟨le_rfl, hn, hbreak⟩)
      (le_csInf ⟨1, le_rfl, hn, hbreak⟩ fun m hm => hm.1)
  rw [breakdownPointLinm, hs, Nat.cast_one]

/-! ### The Huber loss -/

/-- **Huber loss.** Let `c > 0`. The Huber loss with the cut-off `c` is `ρ_c(r) = r²/2` for
`|r| ≤ c` and `ρ_c(r) = c|r| - c²/2` for `|r| > c`. Its derivative is
`ψ_c(r) = max(-c, min(c, r))`.

In Lean: `huberLinm c` is `ρ_c` and `huberPsiLinm c` is `ψ_c`; that `ψ_c` is the derivative is
part of `huber_convex_linm`. -/
@[book "def:linm-huber"]
noncomputable def huberLinm (c r : ℝ) : ℝ := if |r| ≤ c then r ^ 2 / 2 else c * |r| - c ^ 2 / 2

/-- The derivative `ψ_c(r) = max(-c, min(c, r))` of the Huber loss. -/
noncomputable def huberPsiLinm (c r : ℝ) : ℝ := max (-c) (min c r)

/-- The Huber objective `F(β) = ∑_i ρ_c(y_i - x_iᵀ β)`. -/
noncomputable def huberObjLinm {n p : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i, huberLinm c (y i - (X *ᵥ β) i)

/-- The vector of the values `ψ_c(y_i - x_iᵀ β)`. -/
noncomputable def huberScoreLinm {n p : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : Fin n → ℝ :=
  fun i => huberPsiLinm c (y i - (X *ᵥ β) i)

theorem huber_mid_linm {c r : ℝ} (h : |r| ≤ c) : huberLinm c r = r ^ 2 / 2 := ite_eq_left h

theorem huber_le_neg_linm {c r : ℝ} (hc : 0 < c) (h : r ≤ -c) :
    huberLinm c r = -c * r - c ^ 2 / 2 := by
  unfold huberLinm
  split_ifs with h'
  · have hr : r = -c := le_antisymm h (abs_le.1 h').1
    rw [hr]
    ring
  · rw [abs_of_neg (by linarith)]
    ring

theorem huber_ge_linm {c r : ℝ} (hc : 0 < c) (h : c ≤ r) :
    huberLinm c r = c * r - c ^ 2 / 2 := by
  unfold huberLinm
  split_ifs with h'
  · have hr : r = c := le_antisymm (abs_le.1 h').2 h
    rw [hr]
    ring
  · rw [abs_of_pos (by linarith)]

theorem huber_le_sq_linm (c r : ℝ) : huberLinm c r ≤ r ^ 2 / 2 := by
  unfold huberLinm
  split_ifs with h
  · exact le_rfl
  · nlinarith [sq_abs r, sq_nonneg (|r| - c)]

theorem psi_le_neg_linm {c r : ℝ} (hc : 0 < c) (h : r ≤ -c) : huberPsiLinm c r = -c := by
  rw [huberPsiLinm, min_eq_right (by linarith), max_eq_left h]

theorem psi_mid_linm {c r : ℝ} (h : |r| ≤ c) : huberPsiLinm c r = r := by
  rw [huberPsiLinm, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem psi_ge_linm {c r : ℝ} (hc : 0 < c) (h : c ≤ r) : huberPsiLinm c r = c := by
  rw [huberPsiLinm, min_eq_left h, max_eq_right (by linarith)]

theorem abs_psi_le_linm {c : ℝ} (hc : 0 < c) (r : ℝ) : |huberPsiLinm c r| ≤ c :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem huber_eq_psi_linm {c : ℝ} (hc : 0 < c) (r : ℝ) :
    huberLinm c r = huberPsiLinm c r * r - huberPsiLinm c r ^ 2 / 2 := by
  rcases le_total r (-c) with h | h
  · rw [huber_le_neg_linm hc h, psi_le_neg_linm hc h]
    ring
  · rcases le_total r c with h' | h'
    · rw [huber_mid_linm (abs_le.2 ⟨h, h'⟩), psi_mid_linm (abs_le.2 ⟨h, h'⟩)]
      ring
    · rw [huber_ge_linm hc h', psi_ge_linm hc h']

theorem tangent_le_huber_linm {c a : ℝ} (ha : |a| ≤ c) (s : ℝ) :
    a * s - a ^ 2 / 2 ≤ huberLinm c s := by
  unfold huberLinm
  split_ifs with h
  · nlinarith [sq_nonneg (s - a)]
  · replace h := not_le.1 h
    have h1 : a * s ≤ |a| * |s| := by
      rw [← abs_mul]
      exact le_abs_self _
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h.le), sq_abs a,
      sq_nonneg (c - |a|)]

theorem huber_subgrad_linm {c : ℝ} (hc : 0 < c) (r s : ℝ) :
    huberLinm c r + huberPsiLinm c r * (s - r) ≤ huberLinm c s := by
  have e : huberLinm c r + huberPsiLinm c r * (s - r) =
      huberPsiLinm c r * s - huberPsiLinm c r ^ 2 / 2 := by
    rw [huber_eq_psi_linm hc r]
    ring
  rw [e]
  exact tangent_le_huber_linm (abs_psi_le_linm hc r) s

theorem hasDerivAt_sq_half_linm (r : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r :=
  ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by norm_num)

theorem hasDerivAt_affine_linm (a b r : ℝ) : HasDerivAt (fun t : ℝ => a * t - b) a r := by
  simpa using ((hasDerivAt_id r).const_mul a).sub_const b

theorem huber_hasDerivAt_linm {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasDerivAt (huberLinm c) (huberPsiLinm c r) r := by
  rcases lt_trichotomy r (-c) with h | h | h
  · rw [psi_le_neg_linm hc h.le]
    exact (hasDerivAt_affine_linm (-c) (c ^ 2 / 2) r).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun t ht => huber_le_neg_linm hc ht.le)
  · rw [h, psi_mid_linm (abs_le.2 ⟨le_rfl, by linarith⟩)]
    have h1 : HasDerivWithinAt (huberLinm c) (-c) (Set.Icc (-c - 1) (-c)) (-c) :=
      (hasDerivAt_affine_linm (-c) (c ^ 2 / 2) (-c)).hasDerivWithinAt.congr
        (fun t ht => huber_le_neg_linm hc ht.2) (huber_le_neg_linm hc le_rfl)
    have h2 : HasDerivWithinAt (huberLinm c) (-c) (Set.Icc (-c) c) (-c) :=
      (hasDerivAt_sq_half_linm (-c)).hasDerivWithinAt.congr
        (fun t ht => huber_mid_linm (abs_le.2 ht))
        (huber_mid_linm (abs_le.2 ⟨le_rfl, by linarith⟩))
    have h3 := h1.union h2
    rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
    exact h3.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  · rcases lt_trichotomy r c with h' | h' | h'
    · rw [psi_mid_linm (abs_le.2 ⟨h.le, h'.le⟩)]
      exact (hasDerivAt_sq_half_linm r).congr_of_eventuallyEq
        (((eventually_gt_nhds h).and (eventually_lt_nhds h')).mono fun t ht =>
          huber_mid_linm (abs_le.2 ⟨ht.1.le, ht.2.le⟩))
    · rw [h', psi_ge_linm hc le_rfl]
      have h1 : HasDerivWithinAt (huberLinm c) c (Set.Icc (-c) c) c :=
        (hasDerivAt_sq_half_linm c).hasDerivWithinAt.congr
          (fun t ht => huber_mid_linm (abs_le.2 ht))
          (huber_mid_linm (abs_le.2 ⟨by linarith, le_rfl⟩))
      have h2 : HasDerivWithinAt (huberLinm c) c (Set.Icc c (c + 1)) c :=
        (hasDerivAt_affine_linm c (c ^ 2 / 2) c).hasDerivWithinAt.congr
          (fun t ht => huber_ge_linm hc ht.1) (huber_ge_linm hc le_rfl)
      have h3 := h1.union h2
      rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
      exact h3.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    · rw [psi_ge_linm hc h'.le]
      exact (hasDerivAt_affine_linm c (c ^ 2 / 2) r).congr_of_eventuallyEq
        ((eventually_gt_nhds h').mono fun t ht => huber_ge_linm hc ht.le)

theorem convexOn_of_subgrad_linm {f g : ℝ → ℝ} (h : ∀ r s, f r + g r * (s - r) ≤ f s) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h1 := h (a • x + (1 - a) • y) x
  have h2 := h (a • x + (1 - a) • y) y
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem convexOn_of_subgrad_vec_linm {p : ℕ} {F : (Fin p → ℝ) → ℝ}
    {g : (Fin p → ℝ) → Fin p → ℝ} (h : ∀ β b, F β - g β ⬝ᵥ (b - β) ≤ F b) :
    ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h1 := h (a • x + (1 - a) • y) x
  have h2 := h (a • x + (1 - a) • y) y
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem huberObj_dot_linm {n p : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β w : Fin p → ℝ) : (Xᵀ *ᵥ huberScoreLinm c X y β) ⬝ᵥ w =
      ∑ i, huberPsiLinm c (y i - (X *ᵥ β) i) * (X *ᵥ w) i := by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  rfl

theorem huberObj_subgrad_linm {n p : ℕ} {c : ℝ} (hc : 0 < c) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β b : Fin p → ℝ) :
    huberObjLinm c X y β - (Xᵀ *ᵥ huberScoreLinm c X y β) ⬝ᵥ (b - β) ≤
      huberObjLinm c X y b := by
  rw [huberObj_dot_linm]
  simp only [huberObjLinm, mulVec_sub, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := huber_subgrad_linm hc (y i - (X *ᵥ β) i) (y i - (X *ᵥ b) i)
  linarith

/-- **The Huber loss is convex.** The function `ρ_c` is convex and continuously differentiable,
with the derivative `ψ_c`, which is nondecreasing and bounded by `c`. For every `X` and `y` the
function `F(β) = ∑_i ρ_c(y_i - x_iᵀ β)` is convex, and `β` minimizes `F` if and only if
`∑_i ψ_c(y_i - x_iᵀ β) x_i = 0`.

In Lean: the last sum is written `Xᵀ *ᵥ huberScoreLinm c X y β`. -/
@[book "prop:linm-huber-convex"]
theorem huber_convex_linm {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ Set.univ (huberLinm c) ∧ ContDiff ℝ 1 (huberLinm c) ∧
      (∀ r, HasDerivAt (huberLinm c) (huberPsiLinm c r) r) ∧ Monotone (huberPsiLinm c) ∧
      (∀ r, |huberPsiLinm c r| ≤ c) ∧
      ∀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
        ConvexOn ℝ Set.univ (huberObjLinm c X y) ∧
        ∀ β, IsMinOn (huberObjLinm c X y) Set.univ β ↔ Xᵀ *ᵥ huberScoreLinm c X y β = 0 := by
  have hd : deriv (huberLinm c) = huberPsiLinm c :=
    funext fun r => (huber_hasDerivAt_linm hc r).deriv
  refine ⟨convexOn_of_subgrad_linm (huber_subgrad_linm hc), ?_, huber_hasDerivAt_linm hc,
    fun a b hab => max_le_max le_rfl (min_le_min le_rfl hab), abs_psi_le_linm hc,
    fun X y => ⟨convexOn_of_subgrad_vec_linm (huberObj_subgrad_linm hc X y), fun β => ?_⟩⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun r => (huber_hasDerivAt_linm hc r).differentiableAt, ?_⟩
    rw [hd]
    exact continuous_const.max (continuous_const.min continuous_id)
  · constructor
    · intro hmin
      have e := huberObj_dot_linm c X y β (Xᵀ *ᵥ huberScoreLinm c X y β)
      have hφ : (fun t : ℝ => huberObjLinm c X y (β + t • (Xᵀ *ᵥ huberScoreLinm c X y β))) =
          ∑ i, (huberLinm c ∘ fun t => (y i - (X *ᵥ β) i) -
            t * (X *ᵥ (Xᵀ *ᵥ huberScoreLinm c X y β)) i) := by
        funext t
        simp only [huberObjLinm, Finset.sum_apply, Function.comp_apply, mulVec_add, mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by congr 1; ring
      have hder : HasDerivAt
          (fun t : ℝ => huberObjLinm c X y (β + t • (Xᵀ *ᵥ huberScoreLinm c X y β)))
          (∑ i, huberPsiLinm c (y i - (X *ᵥ β) i) *
            -(X *ᵥ (Xᵀ *ᵥ huberScoreLinm c X y β)) i) 0 := by
        rw [hφ]
        refine HasDerivAt.sum fun i _ =>
          (huber_hasDerivAt_linm hc _).comp_of_eq (0 : ℝ) ?_ (by simp)
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((X *ᵥ (Xᵀ *ᵥ huberScoreLinm c X y β)) i)).const_sub (y i - (X *ᵥ β) i)
      have hloc : IsLocalMin
          (fun t : ℝ => huberObjLinm c X y (β + t • (Xᵀ *ᵥ huberScoreLinm c X y β))) 0 :=
        Filter.Eventually.of_forall fun t => by
          simp only [zero_smul, add_zero]
          exact isMinOn_iff.1 hmin _ (Set.mem_univ _)
      have h0 := hloc.hasDerivAt_eq_zero hder
      simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
      rw [← e] at h0
      exact dotProduct_self_eq_zero.1 h0
    · intro h
      refine isMinOn_iff.2 fun b _ => ?_
      have hs := huberObj_subgrad_linm hc X y β b
      rw [h, zero_dotProduct, sub_zero] at hs
      exact hs

/-! ### M-estimators and iteratively reweighted least squares -/

/-- **M-estimator.** Let `ρ : ℝ → [0, ∞)` be even, with `ρ(0) = 0`, and nondecreasing on
`[0, ∞)`, and let `s > 0` be a scale. An M-estimator of `β` is a minimizer of
`∑_i ρ((y_i - x_iᵀ β)/s)`. -/
@[book "def:linm-m-estimator"]
def IsMEstimatorLinm {n p : ℕ} (ρ : ℝ → ℝ) (s : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : Prop :=
  (∀ r, 0 ≤ ρ r) ∧ (∀ r, ρ (-r) = ρ r) ∧ ρ 0 = 0 ∧ MonotoneOn ρ (Set.Ici 0) ∧ 0 < s ∧
    IsMinOn (fun b => ∑ i, ρ ((y i - (X *ᵥ b) i) / s)) Set.univ β

/-- The weighted sum of squares `∑_i w(r_i) (y_i - x_iᵀ b)^2`, with the weights from the
residuals `r_i = y_i - x_iᵀ β`. -/
noncomputable def irlsQLinm {n p : ℕ} (w : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β b : Fin p → ℝ) : ℝ :=
  ∑ i, w (y i - (X *ᵥ β) i) * (y i - (X *ᵥ b) i) ^ 2

/-- One step of IRLS from `β` to `β'`: `β'` minimizes the weighted sum of squares with the
weights from the residuals at `β`. -/
def IsIrlsStepLinm {n p : ℕ} (w : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β β' : Fin p → ℝ) : Prop :=
  IsMinOn (irlsQLinm w X y β) Set.univ β'

/-- **Iteratively reweighted least squares.** Let `ρ` be a loss with the derivative `ψ`, and let
`w(r) = ψ(r)/r`, extended to `r = 0` by continuity, be positive. Start from `β^0`. IRLS repeats
for `t = 0, 1, ...`: compute the residuals `r_i^t = y_i - x_iᵀ β^t` and the weights
`w_i = w(r_i^t)`, and let `β^{t+1}` minimize `∑_i w_i (y_i - x_iᵀ β)^2`.

In Lean: `IsIrlsLinm ρ ψ w X y β` says that the sequence `β` is produced by IRLS. -/
@[book "def:linm-irls"]
def IsIrlsLinm {n p : ℕ} (ρ ψ w : ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : ℕ → Fin p → ℝ) : Prop :=
  (∀ r, HasDerivAt ρ (ψ r) r) ∧ (∀ r, r ≠ 0 → w r = ψ r / r) ∧ ContinuousAt w 0 ∧
    (∀ r, 0 < w r) ∧ ∀ t, IsIrlsStepLinm w X y (β t) (β (t + 1))

/-- The Huber weight `w(r) = min(1, c/|r|)`, with `w(0) = 1`. -/
noncomputable def huberWeightLinm (c r : ℝ) : ℝ := if r = 0 then 1 else min 1 (c / |r|)

theorem huberWeight_pos_linm {c : ℝ} (hc : 0 < c) (r : ℝ) : 0 < huberWeightLinm c r := by
  unfold huberWeightLinm
  split_ifs with h
  · exact one_pos
  · exact lt_min one_pos (div_pos hc (abs_pos.2 h))

theorem huberWeight_le_linm {c r : ℝ} (h : |r| ≤ c) : huberWeightLinm c r = 1 := by
  unfold huberWeightLinm
  split_ifs with h0
  · rfl
  · exact min_eq_left ((one_le_div (abs_pos.2 h0)).2 h)

theorem huberWeight_gt_linm {c r : ℝ} (hc : 0 < c) (h : c < |r|) :
    huberWeightLinm c r = c / |r| := by
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [abs_zero] at h
    linarith
  unfold huberWeightLinm
  rw [ite_eq_right h0, min_eq_right ((div_le_one (hc.trans h)).2 h.le)]

theorem huber_majorize_linm {c : ℝ} (hc : 0 < c) (r r₀ : ℝ) :
    huberLinm c r ≤ huberLinm c r₀ + huberWeightLinm c r₀ / 2 * (r ^ 2 - r₀ ^ 2) := by
  rcases le_or_gt |r₀| c with h₀ | h₀
  · rw [huberWeight_le_linm h₀, huber_mid_linm h₀]
    linarith [huber_le_sq_linm c r]
  · have ha : 0 < |r₀| := hc.trans h₀
    have hρ₀ : huberLinm c r₀ = c * |r₀| - c ^ 2 / 2 := ite_eq_right (not_le.2 h₀)
    have hW0 : 0 < c / |r₀| := div_pos hc ha
    have hW1 : c / |r₀| < 1 := (div_lt_one ha).2 h₀
    have hWa : c = c / |r₀| * |r₀| := (div_mul_cancel₀ _ ha.ne').symm
    rw [huberWeight_gt_linm hc h₀, hρ₀, ← sq_abs r₀]
    generalize c / |r₀| = W at hW0 hW1 hWa ⊢
    rcases le_or_gt |r| c with h | h
    · rw [huber_mid_linm h, ← sq_abs r]
      have hu : |r| ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg r]
      subst hWa
      nlinarith [mul_nonneg (mul_nonneg hW0.le (sq_nonneg |r₀|)) (sq_nonneg (1 - W)),
        mul_nonneg (sub_nonneg.2 hW1.le) (sub_nonneg.2 hu)]
    · rw [show huberLinm c r = c * |r| - c ^ 2 / 2 from ite_eq_right (not_le.2 h), ← sq_abs r]
      subst hWa
      nlinarith [mul_nonneg hW0.le (sq_nonneg (|r₀| - |r|))]

/-- **IRLS lowers the Huber objective.** Let `X` have rank `p`, let
`F(β) = ∑_i ρ_c(y_i - x_iᵀ β)`, and let `β^{t+1}` be one step of IRLS from `β^t` with
`w(r) = min(1, c/|r|)`. Then `F(β^{t+1}) ≤ F(β^t)`, with equality only if `β^{t+1} = β^t`. -/
@[book "thm:linm-irls-descent"]
theorem irls_descent_linm {n p : ℕ} {c : ℝ} (hc : 0 < c) (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : X.rank = p) (y : Fin n → ℝ) (β β' : Fin p → ℝ)
    (hstep : IsIrlsStepLinm (huberWeightLinm c) X y β β') :
    huberObjLinm c X y β' ≤ huberObjLinm c X y β ∧
      (huberObjLinm c X y β' = huberObjLinm c X y β → β' = β) := by
  have hmaj : huberObjLinm c X y β' ≤ huberObjLinm c X y β +
      (irlsQLinm (huberWeightLinm c) X y β β' - irlsQLinm (huberWeightLinm c) X y β β) / 2 := by
    simp only [huberObjLinm, irlsQLinm]
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := huber_majorize_linm hc (y i - (X *ᵥ β') i) (y i - (X *ᵥ β) i)
    linarith
  have hQ := isMinOn_iff.1 hstep β (Set.mem_univ _)
  refine ⟨by linarith, fun heq => ?_⟩
  have hmid := isMinOn_iff.1 hstep ((1 / 2 : ℝ) • (β + β')) (Set.mem_univ _)
  have hsum : irlsQLinm (huberWeightLinm c) X y β ((1 / 2 : ℝ) • (β + β')) +
      (∑ i, huberWeightLinm c (y i - (X *ᵥ β) i) * ((X *ᵥ β') i - (X *ᵥ β) i) ^ 2) / 4 =
      (irlsQLinm (huberWeightLinm c) X y β β + irlsQLinm (huberWeightLinm c) X y β β') / 2 := by
    simp only [irlsQLinm, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec_smul, mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h0 : 0 ≤ ∑ i, huberWeightLinm c (y i - (X *ᵥ β) i) * ((X *ᵥ β') i - (X *ᵥ β) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (huberWeight_pos_linm hc _).le (sq_nonneg _)
  have hD : ∑ i, huberWeightLinm c (y i - (X *ᵥ β) i) * ((X *ᵥ β') i - (X *ᵥ β) i) ^ 2 = 0 := by
    linarith
  have hd : ∀ i, (X *ᵥ β') i = (X *ᵥ β) i := fun i => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (huberWeight_pos_linm hc (y j - (X *ᵥ β) j)).le
        (sq_nonneg ((X *ᵥ β') j - (X *ᵥ β) j))).1 hD i (Finset.mem_univ _)
    have h2 := (mul_eq_zero.1 h1).resolve_left (huberWeight_pos_linm hc _).ne'
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  exact mulVec_injective_linm X hX (funext hd)

/-! ### Quantile regression -/

/-- **Check loss.** Let `0 < τ < 1`. The check loss at the level `τ` is
`ρ_τ(u) = u (τ - 1[u < 0])`, that is `τ u` for `u ≥ 0` and `(τ - 1) u` for `u < 0`. It is also
called the pinball loss.

In Lean: the level `τ` is any real number. -/
@[book "def:linm-check-loss"]
noncomputable def checkLossLinm (τ u : ℝ) : ℝ := u * (τ - if u < 0 then 1 else 0)

theorem check_nonneg_linm (τ : ℝ) {u : ℝ} (h : 0 ≤ u) : checkLossLinm τ u = τ * u := by
  rw [checkLossLinm, ite_eq_right (not_lt.2 h)]
  ring

theorem check_nonpos_linm (τ : ℝ) {u : ℝ} (h : u ≤ 0) : checkLossLinm τ u = (τ - 1) * u := by
  rcases h.lt_or_eq with h | h
  · rw [checkLossLinm, ite_eq_left h]
    ring
  · rw [h, checkLossLinm]
    ring

theorem check_ge_linm (τ u : ℝ) : τ * u ≤ checkLossLinm τ u ∧ (τ - 1) * u ≤ checkLossLinm τ u := by
  rcases le_or_gt 0 u with h | h
  · rw [check_nonneg_linm τ h]
    constructor <;> nlinarith
  · rw [check_nonpos_linm τ h.le]
    constructor <;> nlinarith

theorem sum_slope_linm {n : ℕ} (τ : ℝ) (P : Fin n → Prop) [DecidablePred P] :
    ∑ i, (if P i then τ - 1 else τ) = n * τ - (univ.filter P).card := by
  have h : ∀ i, (if P i then τ - 1 else τ) = τ - (if P i then 1 else 0) := fun i => by
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole]

/-- **Quantiles minimize the check loss.** Let `y_1, ..., y_n` be real, let `0 < τ < 1`, and let
`f(q) = ∑_i ρ_τ(y_i - q)`. A number `q` minimizes `f` if and only if
`#{i : y_i < q} ≤ nτ ≤ #{i : y_i ≤ q}`. The sample quantile `y_(⌈nτ⌉)` minimizes `f`; if `nτ` is
not an integer it is the only minimizer, and if `nτ = k` is an integer the minimizers are the
interval `[y_(k), y_(k+1)]`.

In Lean: part 1, for every real `τ`.

Partial: Part 2, that the sample quantile minimizes `f`, and the full set of the minimizers in terms
of the order statistics, is left out. -/
@[book "thm:linm-quantile-minimizer"]
theorem quantile_minimizer_linm {n : ℕ} (τ : ℝ) (y : Fin n → ℝ) (q : ℝ) :
    IsMinOn (fun q' => ∑ i, checkLossLinm τ (y i - q')) Set.univ q ↔
      ((univ.filter fun i => y i < q).card : ℝ) ≤ n * τ ∧
        n * τ ≤ (univ.filter fun i => y i ≤ q).card := by
  constructor
  · intro hmin
    have hmin' := isMinOn_iff.1 hmin
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (1 + ∑ j, |y j - q|⁻¹)⁻¹ := ⟨_, rfl⟩
    have hS : 0 < 1 + ∑ j, |y j - q|⁻¹ := by positivity
    have hpos : 0 < h := by rw [hh]; exact inv_pos.2 hS
    have hgap : ∀ j, y j ≠ q → h < |y j - q| := fun j hj => by
      have hj' : 0 < |y j - q| := abs_pos.2 (sub_ne_zero.2 hj)
      have h1 : |y j - q|⁻¹ ≤ ∑ j, |y j - q|⁻¹ :=
        Finset.single_le_sum (f := fun j => |y j - q|⁻¹) (fun j _ => by positivity)
          (Finset.mem_univ j)
      rw [hh, ← inv_inv |y j - q|]
      exact (inv_lt_inv₀ hS (inv_pos.2 hj')).2 (by linarith)
    have hup : ∀ i, checkLossLinm τ (y i - (q + h)) =
        checkLossLinm τ (y i - q) - h * (if y i ≤ q then τ - 1 else τ) := fun i => by
      split_ifs with hi
      · rw [check_nonpos_linm τ (by linarith), check_nonpos_linm τ (by linarith)]
        ring
      · have hg := hgap i (by intro e; apply hi; rw [e])
        rw [abs_of_pos (by linarith [not_le.1 hi])] at hg
        rw [check_nonneg_linm τ (by linarith), check_nonneg_linm τ (by linarith)]
        ring
    have hdown : ∀ i, checkLossLinm τ (y i - (q - h)) =
        checkLossLinm τ (y i - q) + h * (if y i < q then τ - 1 else τ) := fun i => by
      split_ifs with hi
      · have hg := hgap i hi.ne
        rw [abs_of_neg (by linarith)] at hg
        rw [check_nonpos_linm τ (by linarith), check_nonpos_linm τ (by linarith)]
        ring
      · replace hi := not_lt.1 hi
        rw [check_nonneg_linm τ (by linarith), check_nonneg_linm τ (by linarith)]
        ring
    have e1 := hmin' (q + h) (Set.mem_univ _)
    have e2 := hmin' (q - h) (Set.mem_univ _)
    simp only [hup, hdown, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_slope_linm] at e1 e2
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hL, hR⟩
    refine isMinOn_iff.2 fun q' _ => ?_
    rcases le_total q' q with hq | hq
    · have hi : ∀ i, checkLossLinm τ (y i - q) + (q - q') * (if y i < q then τ - 1 else τ) ≤
          checkLossLinm τ (y i - q') := fun i => by
        have hg := check_ge_linm τ (y i - q')
        split_ifs with hi
        · rw [check_nonpos_linm τ (by linarith)]
          linarith
        · replace hi := not_lt.1 hi
          rw [check_nonneg_linm τ (by linarith)]
          linarith
      have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hi i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slope_linm] at hs
      nlinarith
    · have hi : ∀ i, checkLossLinm τ (y i - q) + (q - q') * (if y i ≤ q then τ - 1 else τ) ≤
          checkLossLinm τ (y i - q') := fun i => by
        have hg := check_ge_linm τ (y i - q')
        split_ifs with hi
        · rw [check_nonpos_linm τ (by linarith)]
          linarith
        · replace hi := not_le.1 hi
          rw [check_nonneg_linm τ (by linarith)]
          linarith
      have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hi i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slope_linm] at hs
      nlinarith

/-- The quantile regression objective `F_τ(β) = ∑_i ρ_τ(y_i - x_iᵀ β)`. -/
noncomputable def quantileObjLinm {n p : ℕ} (τ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i, checkLossLinm τ (y i - (X *ᵥ β) i)

/-- The objective `τ 1ᵀ u + (1 - τ) 1ᵀ v` of the linear program. -/
noncomputable def lpObjLinm {n : ℕ} (τ : ℝ) (u v : Fin n → ℝ) : ℝ :=
  τ * ∑ i, u i + (1 - τ) * ∑ i, v i

/-- The constraints `Xβ + u - v = y`, `u ≥ 0`, `v ≥ 0` of the linear program. -/
def IsLpFeasibleLinm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (u v : Fin n → ℝ) : Prop :=
  X *ᵥ β + u - v = y ∧ (∀ i, 0 ≤ u i) ∧ ∀ i, 0 ≤ v i

theorem check_le_lp_linm (τ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    checkLossLinm τ (u - v) ≤ τ * u + (1 - τ) * v := by
  rcases le_total 0 (u - v) with h | h
  · rw [check_nonneg_linm τ h]
    nlinarith
  · rw [check_nonpos_linm τ h]
    nlinarith

theorem check_eq_parts_linm (τ r : ℝ) :
    checkLossLinm τ r = τ * max r 0 + (1 - τ) * max (-r) 0 := by
  rcases le_total 0 r with h | h
  · rw [check_nonneg_linm τ h, max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [check_nonpos_linm τ h, max_eq_right h, max_eq_left (by linarith)]
    ring

theorem lp_le_linm {n p : ℕ} (τ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (u v : Fin n → ℝ) (h : IsLpFeasibleLinm X y β u v) :
    quantileObjLinm τ X y β ≤ lpObjLinm τ u v := by
  obtain ⟨he, hu, hv⟩ := h
  have hr : ∀ i, y i - (X *ᵥ β) i = u i - v i := fun i => by
    rw [← he]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp only [quantileObjLinm, lpObjLinm, hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => check_le_lp_linm τ (hu i) (hv i)

theorem lp_parts_linm {n p : ℕ} (τ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    IsLpFeasibleLinm X y β (fun i => max (y i - (X *ᵥ β) i) 0)
        (fun i => max (-(y i - (X *ᵥ β) i)) 0) ∧
      lpObjLinm τ (fun i => max (y i - (X *ᵥ β) i) 0) (fun i => max (-(y i - (X *ᵥ β) i)) 0) =
        quantileObjLinm τ X y β := by
  refine ⟨⟨?_, fun i => le_max_right _ _, fun i => le_max_right _ _⟩, ?_⟩
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_sub_assoc, max_zero_sub_max_neg_zero_eq_self]
    ring
  · simp only [quantileObjLinm, lpObjLinm, check_eq_parts_linm, Finset.mul_sum,
      ← Finset.sum_add_distrib]

/-- **Quantile regression is a linear program.** Let `X` be `n × p` of rank `p`, let
`y ∈ ℝ^n`, and let `0 < τ < 1`. The minimum of `F_τ` equals the minimum of the linear program
`min τ 1ᵀ u + (1 - τ) 1ᵀ v` subject to `Xβ + u - v = y`, `u ≥ 0`, `v ≥ 0`, with `β` free. A vector
`β` minimizes `F_τ` if and only if `(β, r⁺, r⁻)` solves the linear program, where `r = y - Xβ`
and the parts are taken entrywise. `F_τ` has a minimizer `β` for which `y_i = x_iᵀ β` holds for
`p` indices `i` whose rows `x_i` are linearly independent.

In Lean: part 1, for every `X` and every real `τ`, as three facts: `F_τ(β)` is at most the objective
at every feasible point with this `β`; `(β, r⁺, r⁻)` is feasible with the objective `F_τ(β)`; and
the equivalence of the two minimizations.

Partial: Part 2, that some minimizer `β` fits `p` of the points exactly, is left out. -/
@[book "thm:linm-quantile-lp"]
theorem quantile_lp_linm {n p : ℕ} (τ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (∀ β u v, IsLpFeasibleLinm X y β u v → quantileObjLinm τ X y β ≤ lpObjLinm τ u v) ∧
      (∀ β, IsLpFeasibleLinm X y β (fun i => max (y i - (X *ᵥ β) i) 0)
          (fun i => max (-(y i - (X *ᵥ β) i)) 0) ∧
        lpObjLinm τ (fun i => max (y i - (X *ᵥ β) i) 0)
          (fun i => max (-(y i - (X *ᵥ β) i)) 0) = quantileObjLinm τ X y β) ∧
      ∀ β, IsMinOn (quantileObjLinm τ X y) Set.univ β ↔
        ∀ b u v, IsLpFeasibleLinm X y b u v →
          lpObjLinm τ (fun i => max (y i - (X *ᵥ β) i) 0)
            (fun i => max (-(y i - (X *ᵥ β) i)) 0) ≤ lpObjLinm τ u v := by
  refine ⟨lp_le_linm τ X y, lp_parts_linm τ X y, fun β => ⟨fun h b u v hf => ?_, fun h => ?_⟩⟩
  · rw [(lp_parts_linm τ X y β).2]
    exact (isMinOn_iff.1 h b (Set.mem_univ _)).trans (lp_le_linm τ X y b u v hf)
  · refine isMinOn_iff.2 fun b _ => ?_
    have h1 := h b _ _ (lp_parts_linm τ X y b).1
    rwa [(lp_parts_linm τ X y β).2, (lp_parts_linm τ X y b).2] at h1

end Math3.C5
