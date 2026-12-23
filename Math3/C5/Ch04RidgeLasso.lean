/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Math3.Core

/-!
# C5 Chapter 4: Ridge Regression and the Lasso

The statements of Chapter 4 of C5 Data Analysis. The design is a real matrix
`X : Matrix (Fin n) (Fin p) ℝ` with `n` rows and `p` columns, the response is `y : Fin n → ℝ`,
and a coefficient vector is `b : Fin p → ℝ`. The column `x_j` is `fun i => X i j`, so `x_jᵀ r` is
the entry `j` of `Xᵀ *ᵥ r`. The squared Euclidean norm `‖v‖²` is the dot product `v ⬝ᵥ v`, and
`‖b‖₁` is `∑ j, |b j|`. The norm `‖v‖` of Lean on `Fin p → ℝ` is the sup norm, so it is the
`‖v‖_∞` of the book. The weight `λ` is written `lam`. The lasso objective of the chapter is
`rglLassoObjBook`, and soft thresholding is `rglSoftBook`.

These statements are not stated here: the support recovery `thm:rgl-support`, the Gaussian
posterior of part 2 of `prop:rgl-ridge-prior`, and the knots, the affine pieces and the continuity
of the path in `thm:rgl-path-linear` (only its last claim, that the path is 0 above `λ_max`, is
stated).
-/

namespace Math3.C5

open Matrix Finset Filter Topology

/-! ### Ridge regression -/

/-- The Gram matrix `XᵀX` is symmetric. -/
theorem rgl_gram_isHermitian {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : (Xᵀ * X).IsHermitian := by
  simpa using (posSemidef_conjTranspose_mul_self X).isHermitian

/-- The matrix `XᵀX + λI` is positive definite for `λ > 0`, so the ridge estimate exists. -/
theorem rgl_ridge_posDef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have h : (Xᵀ * X).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self X
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul hlam)

/-- If `X` has rank `p`, then `XᵀX` is positive definite. -/
theorem rgl_gram_posDef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : X.rank = p) :
    (Xᵀ * X).PosDef := by
  have hps : (Xᵀ * X).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self X
  rw [hps.posDef_iff_isUnit, ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
    rank_transpose_mul_self, hX, Fintype.card_fin]

/-- The effective degrees of freedom of ridge regression with the weight `λ ≥ 0` are
`df(λ) = tr H_λ`, where `H_λ = X (XᵀX + λI)⁻¹ Xᵀ` is the ridge hat matrix.

In Lean: the inverse is Mathlib's `Matrix.inv`, which is the inverse whenever `XᵀX + λI` is
invertible, so for `λ > 0`, and for `λ = 0` when `X` has rank `p`. -/
@[book "def:rgl-effective-df"]
noncomputable def rglEffectiveDfBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : ℝ :=
  (X * (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Xᵀ).trace

/-- The trace formula `df(λ) = ∑ d_j² / (d_j² + λ)`, where `d_j²` are the eigenvalues of `XᵀX`,
for each `λ` with `d_j² + λ ≠ 0` for all `j`. -/
theorem rgl_df_formula {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (h : ∀ j, (rgl_gram_isHermitian X).eigenvalues j + lam ≠ 0) :
    rglEffectiveDfBook X lam = ∑ j, (rgl_gram_isHermitian X).eigenvalues j /
      ((rgl_gram_isHermitian X).eigenvalues j + lam) := by
  set hG := rgl_gram_isHermitian X
  set e := hG.eigenvalues
  set U : Matrix (Fin p) (Fin p) ℝ := (hG.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : Xᵀ * X = U * diagonal e * star U := by
    conv_lhs => rw [hG.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, e]
  have hM : Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ) =
      U * diagonal (fun j => e j + lam) * star U := by
    rw [hspec]
    have hd : diagonal (fun j => e j + lam) =
        diagonal e + lam • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i k
      by_cases hik : i = k <;> simp [diagonal, hik]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
  have hc : ∀ j, (e j + lam)⁻¹ * (e j + lam) = 1 := fun j => inv_mul_cancel₀ (h j)
  have hinv : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      U * diagonal (fun j => (e j + lam)⁻¹) * star U := by
    rw [hM]
    apply Matrix.inv_eq_left_inv
    calc U * diagonal (fun j => (e j + lam)⁻¹) * star U *
          (U * diagonal (fun j => e j + lam) * star U)
        = U * (diagonal (fun j => (e j + lam)⁻¹) * (star U * U) * diagonal (fun j => e j + lam))
            * star U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hU1, Matrix.mul_one, diagonal_mul_diagonal]
        simp only [hc]
        rw [diagonal_one, Matrix.mul_one, hU2]
  have hprod : U * diagonal e * star U * (U * diagonal (fun j => (e j + lam)⁻¹) * star U) =
      U * (diagonal (fun j => e j * (e j + lam)⁻¹) * star U) := by
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
  unfold rglEffectiveDfBook
  rw [hinv, Matrix.trace_mul_comm (X * _) Xᵀ, ← Matrix.mul_assoc Xᵀ X, hspec, hprod,
    Matrix.trace_mul_comm, Matrix.mul_assoc, hU1, Matrix.mul_one, trace_diagonal]
  exact Finset.sum_congr rfl fun j _ => (div_eq_mul_inv _ _).symm

/-- Degrees of freedom of ridge regression: let `X` have rank `p`. Then
`df(λ) = ∑_{j=1}^p d_j² / (d_j² + λ)`. So `df(0) = p`, the function `df` is strictly decreasing on
`[0, ∞)`, and `df(λ) → 0` as `λ → ∞`.

In Lean: the numbers `d_j²`, the squares of the singular values of `X`, are the eigenvalues of
`XᵀX`. The claim that `df` is strictly decreasing needs `p ≥ 1`. -/
@[book "thm:rgl-effective-df"]
theorem rgl_effective_df_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : X.rank = p) :
    (∀ lam : ℝ, 0 ≤ lam → rglEffectiveDfBook X lam = ∑ j, (rgl_gram_isHermitian X).eigenvalues j /
      ((rgl_gram_isHermitian X).eigenvalues j + lam)) ∧
    rglEffectiveDfBook X 0 = p ∧ (0 < p → StrictAntiOn (rglEffectiveDfBook X) (Set.Ici 0)) ∧
    Tendsto (rglEffectiveDfBook X) atTop (𝓝 0) := by
  have hpos : ∀ j, 0 < (rgl_gram_isHermitian X).eigenvalues j :=
    (rgl_gram_posDef X hX).eigenvalues_pos
  set e := (rgl_gram_isHermitian X).eigenvalues
  have hform : ∀ lam : ℝ, 0 ≤ lam → rglEffectiveDfBook X lam = ∑ j, e j / (e j + lam) :=
    fun lam hl => rgl_df_formula X lam fun j => (by linarith [hpos j] : 0 < e j + lam).ne'
  refine ⟨hform, ?_, ?_, ?_⟩
  · have h1 : ∀ j, e j / (e j + 0) = 1 := fun j => by rw [add_zero, div_self (hpos j).ne']
    rw [hform 0 le_rfl, Finset.sum_congr rfl fun j _ => h1 j]
    simp
  · intro hp a ha b hb hab
    rw [hform a ha, hform b hb]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j _ => ?_
    have ha' : (0 : ℝ) ≤ a := ha
    exact div_lt_div_of_pos_left (hpos j) (by linarith [hpos j]) (by linarith)
  · have h1 : Tendsto (fun lam : ℝ => ∑ j, e j / (e j + lam)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _j : Fin p, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun j _ => ?_
      have h2 : Tendsto (fun lam : ℝ => e j + lam) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      have h3 := h2.inv_tendsto_atTop.const_mul (e j)
      rw [mul_zero] at h3
      exact h3.congr fun lam => (div_eq_mul_inv _ _).symm
    exact Tendsto.congr'
      (Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 0) fun lam hl => (hform lam hl).symm) h1

/-- The dot product of a real vector with itself is nonnegative. -/
theorem rgl_dot_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The expansion `‖r - X d‖² = ‖r‖² - 2 (Xᵀ r)ᵀ d + ‖X d‖²`. -/
theorem rgl_quad_expand {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin n → ℝ)
    (d : Fin p → ℝ) :
    (r - X *ᵥ d) ⬝ᵥ (r - X *ᵥ d) = r ⬝ᵥ r - 2 * ((Xᵀ *ᵥ r) ⬝ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  have h : r ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ r) ⬝ᵥ d := by rw [dotProduct_mulVec, mulVec_transpose]
  have h' : (X *ᵥ d) ⬝ᵥ r = (Xᵀ *ᵥ r) ⬝ᵥ d := by rw [dotProduct_comm, h]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, h']
  ring

/-- If `b̂` solves the normal equations `(XᵀX + λI) b̂ = Xᵀ y`, then for every `b` the ridge
objective splits as `‖y - Xb‖² + λ‖b‖² = ‖y - Xb̂‖² + λ‖b̂‖² + ‖X(b - b̂)‖² + λ‖b - b̂‖²`. -/
theorem rgl_ridge_expand {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (bh : Fin p → ℝ) (hbh : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ bh = Xᵀ *ᵥ y)
    (b : Fin p → ℝ) :
    (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) + lam * (b ⬝ᵥ b) = (y - X *ᵥ bh) ⬝ᵥ (y - X *ᵥ bh) +
      lam * (bh ⬝ᵥ bh) + (X *ᵥ (b - bh)) ⬝ᵥ (X *ᵥ (b - bh)) + lam * ((b - bh) ⬝ᵥ (b - bh)) := by
  have hb : b = bh + (b - bh) := by abel
  set d := b - bh
  have hc : (Xᵀ *ᵥ (y - X *ᵥ bh)) ⬝ᵥ d = lam * (bh ⬝ᵥ d) := by
    have h1 : Xᵀ *ᵥ (y - X *ᵥ bh) = lam • bh := by
      rw [mulVec_sub, ← hbh, mulVec_mulVec]
      simp [add_mulVec, smul_mulVec]
    rw [h1, smul_dotProduct, smul_eq_mul]
  rw [hb, mulVec_add, sub_add_eq_sub_sub, rgl_quad_expand, hc]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm d bh]
  ring

/-- Two readings of ridge regression: let `λ > 0`.

1. Let `t = ‖β̂_λ‖`. Then `β̂_λ` minimizes `‖y - Xb‖²` over the ball `‖b‖ ≤ t`.
2. Let `y = Xβ + ε` with `ε ~ N(0, σ² I)`, and give `β` the prior `N(0, τ² I)`. Then the
posterior of `β` is normal, and its mean and its mode are `β̂_λ` with `λ = σ² / τ²`.

In Lean: part 1, with `β̂_λ = (XᵀX + λI)⁻¹ Xᵀ y` and the ball written with squared norms.

Partial: Part 2, that `β̂_λ` is the mean and the mode of the posterior for a normal prior, is left
out. -/
theorem rgl_ridge_prior_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (b : Fin p → ℝ)
    (hb : b ⬝ᵥ b ≤ ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)) ⬝ᵥ
      ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y))) :
    (y - X *ᵥ ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y))) ⬝ᵥ
      (y - X *ᵥ ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y))) ≤
      (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) := by
  set M := Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
  set bh := M⁻¹ *ᵥ (Xᵀ *ᵥ y)
  have hM : M * M⁻¹ = 1 :=
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp (rgl_ridge_posDef X hlam).isUnit)
  have hnorm : M *ᵥ bh = Xᵀ *ᵥ y := by rw [mulVec_mulVec, hM, one_mulVec]
  have e := rgl_ridge_expand X y lam bh hnorm b
  have h1 := rgl_dot_self_nonneg (X *ᵥ (b - bh))
  have h2 := mul_nonneg hlam.le (rgl_dot_self_nonneg (b - bh))
  have h3 := mul_le_mul_of_nonneg_left hb hlam.le
  linarith

/-! ### The lasso -/

/-- The lasso objective `F(b) = ‖y - Xb‖² / (2n) + λ ‖b‖₁` of the chapter. -/
noncomputable def rglLassoObjBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * n) + lam * ∑ j, |b j|

/-- Soft thresholding at `λ`: `S_λ(z) = z - λ` for `z > λ`, `z + λ` for `z < -λ`, and `0`
otherwise. -/
noncomputable def rglSoftBook (lam z : ℝ) : ℝ :=
  if lam < z then z - lam else if z < -lam then z + lam else 0

/-- The change of the lasso objective along a step `d`. -/
theorem rgl_lasso_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (b d : Fin p → ℝ) :
    rglLassoObjBook X y lam (b + d) = rglLassoObjBook X y lam b -
      (Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d / n + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) / (2 * n) +
      lam * (∑ j, |b j + d j| - ∑ j, |b j|) := by
  unfold rglLassoObjBook
  rw [mulVec_add, sub_add_eq_sub_sub, rgl_quad_expand]
  simp only [Pi.add_apply]
  ring

/-- The change of the lasso objective along the coordinate `j`. -/
theorem rgl_lasso_add_single {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (b : Fin p → ℝ) (j : Fin p) (t : ℝ) :
    rglLassoObjBook X y lam (b + Pi.single j t) = rglLassoObjBook X y lam b -
      t * ((Xᵀ *ᵥ (y - X *ᵥ b)) j / n) + t ^ 2 * ((∑ i, X i j ^ 2) / (2 * n)) +
      lam * (|b j + t| - |b j|) := by
  rw [rgl_lasso_add]
  have hv : X *ᵥ Pi.single j t = fun i => X i j * t := by
    funext i
    simp [mulVec, dotProduct, Pi.single_apply]
  have h2 : (X *ᵥ Pi.single j t) ⬝ᵥ (X *ᵥ Pi.single j t) = t ^ 2 * ∑ i, X i j ^ 2 := by
    rw [hv, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ k, |b k + (Pi.single j t : Fin p → ℝ) k| - ∑ k, |b k| = |b j + t| - |b j| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [dotProduct_single, h2, h3]
  ring

/-- If `0 ≤ u + s a` for all `s` in `(0, B)`, then `0 ≤ u`. -/
theorem rgl_aux_nonneg {u a B : ℝ} (hB : 0 < B) (ha : 0 ≤ a)
    (h : ∀ s, 0 < s → s < B → 0 ≤ u + s * a) : 0 ≤ u := by
  by_contra hu0
  have hu : u < 0 := not_le.mp hu0
  have ha1 : 0 < a + 1 := by linarith
  set s := min (B / 2) (-u / (a + 1))
  have hs0 : 0 < s := lt_min (by linarith) (div_pos (by linarith) ha1)
  have hsB : s < B := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs1 : s * (a + 1) ≤ -u := (le_div_iff₀ ha1).mp (min_le_right _ _)
  have := h s hs0 hsB
  nlinarith

/-- The one-dimensional optimality conditions: if `g(t) = -t c + t² a + l (|b + t| - |b|)` is
nonnegative for all `t`, with `a ≥ 0`, then `c = l sign(b)` when `b ≠ 0` and `|c| ≤ l` when
`b = 0`. -/
theorem rgl_one_dim_kkt {c a l b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t, 0 ≤ -t * c + t ^ 2 * a + l * (|b + t| - |b|)) :
    (b ≠ 0 → c = l * SignType.sign b) ∧ (b = 0 → |c| ≤ l) := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have h1 : 0 ≤ -c - l := by
      refine rgl_aux_nonneg (B := -b) (by linarith) ha fun s hs hsB => ?_
      have e := h s
      rw [abs_of_neg (by linarith : b + s < 0), abs_of_neg hb] at e
      have e2 : 0 ≤ s * (-c - l + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    have h2 : 0 ≤ c + l := by
      refine rgl_aux_nonneg (B := 1) one_pos ha fun s hs _ => ?_
      have e := h (-s)
      rw [abs_of_neg (by linarith : b + -s < 0), abs_of_neg hb] at e
      have e2 : 0 ≤ s * (c + l + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    refine ⟨fun _ => ?_, fun h0 => absurd h0 hb.ne⟩
    rw [sign_neg hb, SignType.coe_neg_one]
    linarith
  · subst hb
    have h1 : 0 ≤ l - c := by
      refine rgl_aux_nonneg (B := 1) one_pos ha fun s hs _ => ?_
      have e := h s
      rw [zero_add, abs_zero, abs_of_pos hs] at e
      have e2 : 0 ≤ s * (l - c + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    have h2 : 0 ≤ l + c := by
      refine rgl_aux_nonneg (B := 1) one_pos ha fun s hs _ => ?_
      have e := h (-s)
      rw [zero_add, abs_zero, abs_neg, abs_of_pos hs] at e
      have e2 : 0 ≤ s * (l + c + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    exact ⟨fun h0 => absurd rfl h0, fun _ => abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h1 : 0 ≤ l - c := by
      refine rgl_aux_nonneg (B := 1) one_pos ha fun s hs _ => ?_
      have e := h s
      rw [abs_of_pos (by linarith : 0 < b + s), abs_of_pos hb] at e
      have e2 : 0 ≤ s * (l - c + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    have h2 : 0 ≤ c - l := by
      refine rgl_aux_nonneg (B := b) hb ha fun s hs hsB => ?_
      have e := h (-s)
      rw [abs_of_pos (by linarith : 0 < b + -s), abs_of_pos hb] at e
      have e2 : 0 ≤ s * (c - l + s * a) := by nlinarith [e]
      exact (mul_nonneg_iff_of_pos_left hs).mp e2
    refine ⟨fun _ => ?_, fun h0 => absurd h0 hb.ne'⟩
    rw [sign_pos hb, SignType.coe_one]
    linarith

/-- Optimality conditions of the lasso: a vector `b̂` minimizes `F(b) = ‖y - Xb‖²/(2n) + λ‖b‖₁`
if and only if, with the residual `r = y - X b̂`, for each `j`
`(1/n) x_jᵀ r = λ sign(b̂_j)` if `b̂_j ≠ 0`, and `|(1/n) x_jᵀ r| ≤ λ` if `b̂_j = 0`.

In Lean: for `λ ≥ 0`. -/
@[book "thm:rgl-lasso-kkt"]
theorem rgl_lasso_kkt_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (bh : Fin p → ℝ) :
    (∀ b, rglLassoObjBook X y lam bh ≤ rglLassoObjBook X y lam b) ↔
      ∀ j, (bh j ≠ 0 → (Xᵀ *ᵥ (y - X *ᵥ bh)) j / n = lam * SignType.sign (bh j)) ∧
        (bh j = 0 → |(Xᵀ *ᵥ (y - X *ᵥ bh)) j / n| ≤ lam) := by
  set c := Xᵀ *ᵥ (y - X *ᵥ bh)
  constructor
  · intro hmin j
    refine rgl_one_dim_kkt (a := (∑ i, X i j ^ 2) / (2 * n)) (by positivity) fun t => ?_
    have e := hmin (bh + Pi.single j t)
    rw [rgl_lasso_add_single] at e
    linarith
  · intro hk b
    have key := rgl_lasso_add X y lam bh (b - bh)
    have e1 : bh + (b - bh) = b := by abel
    have e2 : ∀ j, bh j + (b - bh) j = b j := fun j => by simp
    rw [e1] at key
    simp only [e2] at key
    have hj : ∀ j, c j / n * (b j - bh j) ≤ lam * (|b j| - |bh j|) := by
      intro j
      obtain ⟨h1, h2⟩ := hk j
      rcases lt_trichotomy (bh j) 0 with hb | hb | hb
      · rw [h1 hb.ne, sign_neg hb, SignType.coe_neg_one, abs_of_neg hb]
        nlinarith [mul_nonneg hlam (by linarith [neg_abs_le (b j)] : 0 ≤ |b j| + b j)]
      · rw [hb, abs_zero, sub_zero, sub_zero]
        calc c j / n * b j ≤ |c j / n * b j| := le_abs_self _
          _ = |c j / n| * |b j| := abs_mul _ _
          _ ≤ lam * |b j| := mul_le_mul_of_nonneg_right (h2 hb) (abs_nonneg _)
      · rw [h1 hb.ne', sign_pos hb, SignType.coe_one, abs_of_pos hb]
        nlinarith [mul_nonneg hlam (by linarith [le_abs_self (b j)] : 0 ≤ |b j| - b j)]
    have hsum : c ⬝ᵥ (b - bh) / n ≤ lam * (∑ j, |b j| - ∑ j, |bh j|) := by
      rw [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Pi.sub_apply, mul_div_right_comm]
      exact hj j
    have hQ : 0 ≤ (X *ᵥ (b - bh)) ⬝ᵥ (X *ᵥ (b - bh)) / (2 * n) :=
      div_nonneg (rgl_dot_self_nonneg _) (by positivity)
    linarith

/-- For `a > 0` and `l ≥ 0`, the function `φ(t) = (a/2) t² - z t + l |t|` has the minimizer
`t* = S_l(z) / a`, and `φ(t*) + (a/2)(t - t*)² ≤ φ(t)` for all `t`. -/
theorem rgl_soft_min {a z l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (t : ℝ) :
    a / 2 * (rglSoftBook l z / a) ^ 2 - z * (rglSoftBook l z / a) + l * |rglSoftBook l z / a| +
      a / 2 * (t - rglSoftBook l z / a) ^ 2 ≤ a / 2 * t ^ 2 - z * t + l * |t| := by
  unfold rglSoftBook
  split_ifs with h1 h2
  · set w := (z - l) / a with hw
    have haw : a * w = z - l := by rw [hw, mul_comm]; exact div_mul_cancel₀ (z - l) ha.ne'
    have hw0 : 0 < w := div_pos (by linarith) ha
    have hz : z = a * w + l := by linarith
    rw [abs_of_pos hw0, hz]
    nlinarith [mul_nonneg hl (sub_nonneg.2 (le_abs_self t))]
  · set w := (z + l) / a with hw
    have haw : a * w = z + l := by rw [hw, mul_comm]; exact div_mul_cancel₀ (z + l) ha.ne'
    have hw0 : w < 0 := div_neg_of_neg_of_pos (by linarith) ha
    have hz : z = a * w - l := by linarith
    rw [abs_of_neg hw0, hz]
    nlinarith [mul_nonneg hl (by linarith [neg_abs_le t] : 0 ≤ t + |t|)]
  · simp only [zero_div, abs_zero, sub_zero]
    have hz : |z| ≤ l := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [le_abs_self (z * t), abs_mul z t, mul_le_mul_of_nonneg_right hz (abs_nonneg t)]

/-- The coordinate update: fix all the coefficients except `b_j`, and let
`r_j = y - ∑_{k ≠ j} x_k b_k` be the residual without the term of `b_j`. As a function of `b_j`,
the lasso objective has the unique minimizer `b_j = S_λ(x_jᵀ r_j / n) / (‖x_j‖² / n)`. For
standardized columns the denominator is 1.

In Lean: for `λ ≥ 0` and a nonzero column `x_j`. The vector with `b_j` replaced by `t` is
`Function.update b j t`, and `r_j = y - X (Function.update b j 0)`. For standardized columns
`‖x_j‖² / n = 1`, so the minimizer is the numerator. -/
@[book "prop:rgl-coordinate-update"]
theorem rgl_coordinate_update_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : Fin p → ℝ) (j : Fin p) (hx : ∃ i, X i j ≠ 0) :
    (∀ t, rglLassoObjBook X y lam (Function.update b j
        (rglSoftBook lam ((Xᵀ *ᵥ (y - X *ᵥ Function.update b j 0)) j / n) /
          ((∑ i, X i j ^ 2) / n))) ≤ rglLassoObjBook X y lam (Function.update b j t)) ∧
      ∀ t, (∀ s, rglLassoObjBook X y lam (Function.update b j t) ≤
          rglLassoObjBook X y lam (Function.update b j s)) →
        t = rglSoftBook lam ((Xᵀ *ᵥ (y - X *ᵥ Function.update b j 0)) j / n) /
          ((∑ i, X i j ^ 2) / n) := by
  obtain ⟨i0, hi0⟩ := hx
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i0
  have hS : 0 < ∑ i, X i j ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi0)))
      (Finset.single_le_sum (fun i _ => sq_nonneg (X i j)) (Finset.mem_univ i0))
  set z := (Xᵀ *ᵥ (y - X *ᵥ Function.update b j 0)) j / n
  set a := (∑ i, X i j ^ 2) / n
  have ha : 0 < a := div_pos hS hn
  have hupd : ∀ t, Function.update b j t = Function.update b j 0 + Pi.single j t := by
    intro t
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  have hF : ∀ t, rglLassoObjBook X y lam (Function.update b j t) =
      rglLassoObjBook X y lam (Function.update b j 0) + (a / 2 * t ^ 2 - z * t + lam * |t|) := by
    intro t
    rw [hupd t, rgl_lasso_add_single]
    simp only [Function.update_self, zero_add, abs_zero, sub_zero, z, a]
    ring
  have hmin := fun t => rgl_soft_min (z := z) ha hlam t
  constructor
  · intro t
    have e1 := hF t
    have e2 := hF (rglSoftBook lam z / a)
    have := mul_nonneg (by positivity : 0 ≤ a / 2) (sq_nonneg (t - rglSoftBook lam z / a))
    linarith [hmin t]
  · intro t ht
    have h1 := ht (rglSoftBook lam z / a)
    have e1 := hF t
    have e2 := hF (rglSoftBook lam z / a)
    have h2 := hmin t
    have h3 : a / 2 * (t - rglSoftBook lam z / a) ^ 2 ≤ 0 := by linarith
    have h4 : (t - rglSoftBook lam z / a) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (t - rglSoftBook lam z / a)]) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

/-- The update of one coordinate in a separable sum. -/
theorem rgl_sum_update {p : ℕ} (f : Fin p → ℝ → ℝ) (b : Fin p → ℝ) (j : Fin p) (t : ℝ) :
    ∑ k, f k (Function.update b j t k) = ∑ k, f k (b k) + (f j t - f j (b j)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h : ∑ k ∈ Finset.univ.erase j, f k (Function.update b j t k) =
      ∑ k ∈ Finset.univ.erase j, f k (b k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h, Function.update_self]
  ring

/-- The objective `‖y - Xb‖²/(2n) + (λ²/2) · #{j : b_j ≠ 0}` of best subset selection. -/
noncomputable def rglHardObjBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * n) + lam ^ 2 / 2 * (Finset.univ.filter (b · ≠ 0)).card

/-- Orthonormal columns: let `XᵀX = nI`, and let `z = Xᵀy/n` be the least squares coefficients.
For each `j`:

1. the lasso has the unique solution `β̂_{λ,j} = S_λ(z_j)`, soft thresholding at `λ`;
2. ridge regression with the weight `λ` gives `n z_j / (n + λ)`;
3. the minimizer of `‖y - Xb‖²/(2n)` plus `λ²/2` times the number of nonzero entries of `b` has
the entry `z_j` if `|z_j| > λ` and `0` if `|z_j| < λ`, hard thresholding.

In Lean: for `n ≥ 1` and `λ ≥ 0`. In part 3 every minimizer has these entries. -/
@[book "thm:rgl-orthonormal"]
theorem rgl_orthonormal_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hn : 0 < n) (hX : Xᵀ * X = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ((∀ b, rglLassoObjBook X y lam (fun j => rglSoftBook lam ((Xᵀ *ᵥ y) j / n)) ≤
        rglLassoObjBook X y lam b) ∧
      ∀ b, (∀ b', rglLassoObjBook X y lam b ≤ rglLassoObjBook X y lam b') →
        b = fun j => rglSoftBook lam ((Xᵀ *ᵥ y) j / n)) ∧
    (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y) =
      (fun j => n * ((Xᵀ *ᵥ y) j / n) / (n + lam)) ∧
    ∀ b, (∀ b', rglHardObjBook X y lam b ≤ rglHardObjBook X y lam b') → ∀ j,
      (lam < |(Xᵀ *ᵥ y) j / n| → b j = (Xᵀ *ᵥ y) j / n) ∧
      (|(Xᵀ *ᵥ y) j / n| < lam → b j = 0) := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set z : Fin p → ℝ := fun j => (Xᵀ *ᵥ y) j / n with hzdef
  have hquad : ∀ b : Fin p → ℝ, (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * n) =
      y ⬝ᵥ y / (2 * n) + ∑ j, (1 / 2 * b j ^ 2 - z j * b j) := by
    intro b
    have h1 : (X *ᵥ b) ⬝ᵥ (X *ᵥ b) = (n : ℝ) * ∑ j, b j ^ 2 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hX, smul_mulVec,
        one_mulVec, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    have h2 : (Xᵀ *ᵥ y) ⬝ᵥ b = (n : ℝ) * ∑ j, z j * b j := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z]
      field_simp
    rw [rgl_quad_expand, h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have hFsep : ∀ b, rglLassoObjBook X y lam b =
      y ⬝ᵥ y / (2 * n) + ∑ j, (1 / 2 * b j ^ 2 - z j * b j + lam * |b j|) := by
    intro b
    rw [rglLassoObjBook, hquad, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  set bs : Fin p → ℝ := fun j => rglSoftBook lam (z j)
  have hlow : ∀ b, rglLassoObjBook X y lam bs + ∑ j, 1 / 2 * (b j - bs j) ^ 2 ≤
      rglLassoObjBook X y lam b := by
    intro b
    rw [hFsep, hFsep, add_assoc, ← Finset.sum_add_distrib]
    have hs : ∀ j, 1 / 2 * bs j ^ 2 - z j * bs j + lam * |bs j| + 1 / 2 * (b j - bs j) ^ 2 ≤
        1 / 2 * b j ^ 2 - z j * b j + lam * |b j| := by
      intro j
      have hm := rgl_soft_min (z := z j) one_pos hlam (b j)
      simp only [div_one] at hm
      exact hm
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hs j]
  refine ⟨⟨fun b => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (b j - bs j))
    linarith [hlow b]
  · have h1 := hlow b
    have h2 := hb bs
    have h3 : ∑ j, 1 / 2 * (b j - bs j) ^ 2 = 0 := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (b j - bs j))
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (b j - bs j))] at h3
    funext j
    have := h3 j (Finset.mem_univ j)
    have h4 : (b j - bs j) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
  · have hne : (n : ℝ) + lam ≠ 0 := by linarith
    have hM : Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ) =
        ((n : ℝ) + lam) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [hX, add_smul]
    have hinv : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
        ((n : ℝ) + lam)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [hM]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hinv, smul_mulVec, one_mulVec]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · intro b hb j
    change (lam < |z j| → b j = z j) ∧ (|z j| < lam → b j = 0)
    have hGsep : ∀ b : Fin p → ℝ, rglHardObjBook X y lam b = y ⬝ᵥ y / (2 * n) +
        ∑ k, (1 / 2 * b k ^ 2 - z k * b k + lam ^ 2 / 2 * if b k ≠ 0 then 1 else 0) := by
      intro b
      rw [rglHardObjBook, hquad, Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    have hloc : ∀ t, 1 / 2 * b j ^ 2 - z j * b j + lam ^ 2 / 2 * (if b j ≠ 0 then 1 else 0) ≤
        1 / 2 * t ^ 2 - z j * t + lam ^ 2 / 2 * (if t ≠ 0 then 1 else 0) := by
      intro t
      have h := hb (Function.update b j t)
      rw [hGsep, hGsep, rgl_sum_update (fun k s => 1 / 2 * s ^ 2 - z k * s +
        lam ^ 2 / 2 * if s ≠ 0 then 1 else 0)] at h
      linarith
    have hz2 := sq_abs (z j)
    have hza := abs_nonneg (z j)
    constructor
    · intro hlt
      have hz0 : z j ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hlt
        linarith
      have hbj : b j ≠ 0 := by
        intro h0
        have := hloc (z j)
        rw [h0] at this
        simp only [ne_eq, hz0, not_true_eq_false, not_false_eq_true, ↓reduceIte] at this
        nlinarith
      have := hloc (z j)
      simp only [ne_eq, hbj, hz0, not_false_eq_true, ↓reduceIte] at this
      have h4 : (b j - z j) ^ 2 = 0 := by nlinarith [sq_nonneg (b j - z j)]
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
    · intro hlt
      by_contra hbj
      have := hloc 0
      simp only [ne_eq, hbj, not_true_eq_false, not_false_eq_true, ↓reduceIte] at this
      nlinarith [sq_nonneg (b j - z j)]

/-! ### The lasso path -/

/-- The largest useful weight: the vector `0` minimizes the lasso objective if and only if
`λ ≥ λ_max = (1/n) ‖Xᵀ y‖_∞`.

In Lean: for `λ ≥ 0`. The norm of Lean on `Fin p → ℝ` is the sup norm. -/
@[book "prop:rgl-lambda-max"]
theorem rgl_lambda_max_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (∀ b, rglLassoObjBook X y lam 0 ≤ rglLassoObjBook X y lam b) ↔ ‖Xᵀ *ᵥ y‖ / n ≤ lam := by
  rw [rgl_lasso_kkt_book X y hlam 0]
  have e : ‖Xᵀ *ᵥ y‖ / n = ‖(n : ℝ)⁻¹ • (Xᵀ *ᵥ y)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg n), div_eq_inv_mul]
  rw [e, pi_norm_le_iff_of_nonneg hlam]
  refine forall_congr' fun j => ?_
  simp [div_eq_inv_mul]

/-- All minimizers of the lasso objective have the same fit: let `λ > 0`. All minimizers have the
same fitted values `X b̂` and the same 1-norm. So the vector `Xᵀ(y - X b̂)/n` and the set
`E = {j : |x_jᵀ (y - X b̂)| / n = λ}` are the same for all of them. -/
@[book "prop:rgl-fit-unique"]
theorem rgl_fit_unique_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (b1 b2 : Fin p → ℝ)
    (h1 : ∀ b, rglLassoObjBook X y lam b1 ≤ rglLassoObjBook X y lam b)
    (h2 : ∀ b, rglLassoObjBook X y lam b2 ≤ rglLassoObjBook X y lam b) :
    X *ᵥ b1 = X *ᵥ b2 ∧ ∑ j, |b1 j| = ∑ j, |b2 j| ∧
      (n : ℝ)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ b1)) = (n : ℝ)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ b2)) ∧
      {j | |(Xᵀ *ᵥ (y - X *ᵥ b1)) j| / n = lam} = {j | |(Xᵀ *ᵥ (y - X *ᵥ b2)) j| / n = lam} := by
  have hfit : X *ᵥ b1 = X *ᵥ b2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · funext i
      exact i.elim0
    have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set A := X *ᵥ b1
    set B := X *ᵥ b2
    set m : Fin p → ℝ := (1 / 2 : ℝ) • (b1 + b2)
    have hXm : X *ᵥ m = (1 / 2 : ℝ) • (A + B) := by simp [m, A, B, mulVec_smul, mulVec_add]
    have hQ : (y - X *ᵥ m) ⬝ᵥ (y - X *ᵥ m) = ((y - A) ⬝ᵥ (y - A) + (y - B) ⬝ᵥ (y - B)) / 2 -
        (∑ i, (A i - B i) ^ 2) / 4 := by
      rw [hXm]
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hL : ∑ j, |m j| ≤ (∑ j, |b1 j| + ∑ j, |b2 j|) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact abs_le.2 ⟨by linarith [neg_abs_le (b1 j), neg_abs_le (b2 j)],
        by linarith [le_abs_self (b1 j), le_abs_self (b2 j)]⟩
    have hm1 := h1 m
    have hm2 := h2 m
    unfold rglLassoObjBook at hm1 hm2
    rw [hQ] at hm1 hm2
    have hD : ∑ i, (A i - B i) ^ 2 ≤ 0 := by
      have h3 := mul_le_mul_of_nonneg_left hL hlam.le
      have h4 : 0 < 2 * (n : ℝ) := by positivity
      rw [div_add' _ _ _ h4.ne', div_add' _ _ _ h4.ne', div_le_div_iff_of_pos_right h4] at hm1 hm2
      nlinarith
    have hz := Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (A i - B i)) |>.mp (le_antisymm hD (Finset.sum_nonneg fun i _ => sq_nonneg _))
    funext i
    have := hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hnorm : ∑ j, |b1 j| = ∑ j, |b2 j| := by
    have e1 := h1 b2
    have e2 := h2 b1
    unfold rglLassoObjBook at e1 e2
    rw [hfit] at e1 e2
    have e3 : lam * ∑ j, |b1 j| = lam * ∑ j, |b2 j| := by linarith
    exact mul_left_cancel₀ hlam.ne' e3
  exact ⟨hfit, hnorm, by rw [hfit], by rw [hfit]⟩

/-- Regularization path: suppose that the lasso objective has a unique minimizer `β̂_λ` for every
`λ > 0`. The regularization path of the lasso, or the lasso path, is the map `λ ↦ β̂_λ` on
`(0, ∞)`.

In Lean: the hypothesis `h` gives the unique minimizers, and the map is defined on the subtype
`Set.Ioi 0`. -/
@[book "def:rgl-path"]
noncomputable def rglPathBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (h : ∀ lam : ℝ, 0 < lam →
      ∃! b : Fin p → ℝ, ∀ b', rglLassoObjBook X y lam b ≤ rglLassoObjBook X y lam b')
    (lam : Set.Ioi (0 : ℝ)) : Fin p → ℝ :=
  (h lam lam.2).exists.choose

/-- The point `β̂_λ` of the path minimizes the lasso objective with the weight `λ`. -/
theorem rglPathBook_spec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (h : ∀ lam : ℝ, 0 < lam →
      ∃! b : Fin p → ℝ, ∀ b', rglLassoObjBook X y lam b ≤ rglLassoObjBook X y lam b')
    (lam : Set.Ioi (0 : ℝ)) (b : Fin p → ℝ) :
    rglLassoObjBook X y lam (rglPathBook X y h lam) ≤ rglLassoObjBook X y lam b :=
  (h lam lam.2).exists.choose_spec b

/-- The path is piecewise linear: suppose that the lasso objective has a unique minimizer `β̂_λ`
for every `λ > 0`. Then there are finitely many knots `0 < λ_K < ⋯ < λ_1 = λ_max` such that
`λ ↦ β̂_λ` is affine on each interval between consecutive knots and on `(0, λ_K]`, and `β̂_λ = 0`
for `λ ≥ λ_max`. The path is continuous.

In Lean: the claim that `β̂_λ = 0` for `λ ≥ λ_max`.

Partial: The knots, the affine pieces between them, and the continuity of the path are left out. -/
theorem rgl_path_linear_book {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (h : ∀ lam : ℝ, 0 < lam →
      ∃! b : Fin p → ℝ, ∀ b', rglLassoObjBook X y lam b ≤ rglLassoObjBook X y lam b')
    (lam : Set.Ioi (0 : ℝ)) (hl : ‖Xᵀ *ᵥ y‖ / n ≤ lam) : rglPathBook X y h lam = 0 :=
  (h lam lam.2).unique (rglPathBook_spec X y h lam)
    ((rgl_lambda_max_book X y (le_of_lt lam.2)).mpr hl)

/-! ### When the lasso finds the truth -/

/-- The basic inequality of the lasso: if `b̂` minimizes the lasso objective for the data
`y = Xβ* + ε`, then with `Δ = b̂ - β*`,
`‖XΔ‖² ≤ 2 (Xᵀε)ᵀ Δ + 2nλ (‖β*‖₁ - ‖b̂‖₁)`. -/
theorem rgl_basic_ineq {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (bstar : Fin p → ℝ) (eps : Fin n → ℝ) {lam : ℝ} (bh : Fin p → ℝ)
    (hmin : ∀ b, rglLassoObjBook X (X *ᵥ bstar + eps) lam bh ≤
      rglLassoObjBook X (X *ᵥ bstar + eps) lam b) :
    (X *ᵥ (bh - bstar)) ⬝ᵥ (X *ᵥ (bh - bstar)) ≤ 2 * ((Xᵀ *ᵥ eps) ⬝ᵥ (bh - bstar)) +
      2 * n * lam * (∑ j, |bstar j| - ∑ j, |bh j|) := by
  have hb := hmin bstar
  have hr1 : X *ᵥ bstar + eps - X *ᵥ bh = eps - X *ᵥ (bh - bstar) := by
    rw [mulVec_sub]
    abel
  have hr2 : X *ᵥ bstar + eps - X *ᵥ bstar = eps := by abel
  unfold rglLassoObjBook at hb
  rw [hr1, hr2, rgl_quad_expand] at hb
  have h4 : 0 < 2 * (n : ℝ) := by positivity
  rw [div_add' _ _ _ h4.ne', div_add' _ _ _ h4.ne', div_le_div_iff_of_pos_right h4] at hb
  linarith

/-- The slow rate: let `β̂_λ` minimize the lasso objective for the data `y = Xβ* + ε`, and suppose
that `λ ≥ 2 ‖Xᵀε‖_∞ / n`. Then `(1/n) ‖X(β̂_λ - β*)‖² ≤ 3 λ ‖β*‖₁`.

In Lean: for `n ≥ 1`. -/
@[book "thm:rgl-slow-rate"]
theorem rgl_slow_rate_book {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (bstar : Fin p → ℝ) (eps : Fin n → ℝ) {lam : ℝ} (bh : Fin p → ℝ)
    (hmin : ∀ b, rglLassoObjBook X (X *ᵥ bstar + eps) lam bh ≤
      rglLassoObjBook X (X *ᵥ bstar + eps) lam b)
    (hlam : 2 * ‖Xᵀ *ᵥ eps‖ / n ≤ lam) :
    (X *ᵥ (bh - bstar)) ⬝ᵥ (X *ᵥ (bh - bstar)) / n ≤ 3 * lam * ∑ j, |bstar j| := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbasic := rgl_basic_ineq hn X bstar eps bh hmin
  set g := Xᵀ *ᵥ eps
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
  have hg : ‖g‖ ≤ lam * n / 2 := by
    rw [div_le_iff₀ hN] at hlam
    linarith
  have hq : g ⬝ᵥ (bh - bstar) ≤ ‖g‖ * ∑ j, |(bh - bstar) j| := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc g j * (bh - bstar) j ≤ |g j * (bh - bstar) j| := le_abs_self _
      _ = |g j| * |(bh - bstar) j| := abs_mul _ _
      _ ≤ ‖g‖ * |(bh - bstar) j| := mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g j) (abs_nonneg _)
  have hD : ∑ j, |(bh - bstar) j| ≤ ∑ j, |bh j| + ∑ j, |bstar j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [neg_abs_le (bh j), le_abs_self (bstar j)],
      by linarith [le_abs_self (bh j), neg_abs_le (bstar j)]⟩
  have hD0 : 0 ≤ ∑ j, |(bh - bstar) j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA0 : 0 ≤ ∑ j, |bh j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hg hD0
  have h2 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ lam * n / 2)
  have h3 := mul_nonneg (mul_nonneg hlam0 hN.le) hA0
  rw [div_le_iff₀ hN]
  nlinarith

/-- Restricted eigenvalue condition: let `S ⊆ {1, …, p}` and `κ > 0`. The matrix `X` satisfies
the restricted eigenvalue condition on `S` with the constant `κ` when
`(1/n) ‖XΔ‖² ≥ κ ‖Δ‖²` for all `Δ` with `∑_{j ∉ S} |Δ_j| ≤ 3 ∑_{j ∈ S} |Δ_j|`.

In Lean: `S` is a `Finset (Fin p)`, and the condition `κ > 0` is left to the statements that use
it. -/
@[book "def:rgl-restricted-eigenvalue"]
def RglRestrictedEigenvalueBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (κ : ℝ) : Prop :=
  ∀ Δ : Fin p → ℝ, ∑ j ∈ Sᶜ, |Δ j| ≤ 3 * ∑ j ∈ S, |Δ j| →
    κ * (Δ ⬝ᵥ Δ) ≤ (X *ᵥ Δ) ⬝ᵥ (X *ᵥ Δ) / n

/-- The fast rate: let `X` satisfy the restricted eigenvalue condition on the support `S` of
`β*`, of size `k`, with the constant `κ`. If `λ ≥ 2 ‖Xᵀε‖_∞ / n`, then
`(1/n) ‖X(β̂_λ - β*)‖² ≤ 9 k λ² / κ` and `‖β̂_λ - β*‖ ≤ 3 √k λ / κ`.

In Lean: for `n ≥ 1` and `λ > 0`, where `β̂_λ` is any minimizer of the lasso objective for the
data `y = Xβ* + ε`. The set `S` may be any set that contains the support of `β*`, and `k` is its
size. -/
@[book "prop:rgl-fast-rate"]
theorem rgl_fast_rate_book {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (bstar : Fin p → ℝ) (eps : Fin n → ℝ) (S : Finset (Fin p)) (hS : ∀ j ∉ S, bstar j = 0)
    {κ lam : ℝ} (hκ : 0 < κ) (hlam0 : 0 < lam) (hRE : RglRestrictedEigenvalueBook X S κ)
    (bh : Fin p → ℝ)
    (hmin : ∀ b, rglLassoObjBook X (X *ᵥ bstar + eps) lam bh ≤
      rglLassoObjBook X (X *ᵥ bstar + eps) lam b)
    (hlam : 2 * ‖Xᵀ *ᵥ eps‖ / n ≤ lam) :
    (X *ᵥ (bh - bstar)) ⬝ᵥ (X *ᵥ (bh - bstar)) / n ≤ 9 * S.card * lam ^ 2 / κ ∧
      √((bh - bstar) ⬝ᵥ (bh - bstar)) ≤ 3 * √(S.card : ℝ) * lam / κ := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbasic := rgl_basic_ineq hn X bstar eps bh hmin
  set g := Xᵀ *ᵥ eps
  set Δ := bh - bstar with hΔ
  set DS := ∑ j ∈ S, |Δ j|
  set DSc := ∑ j ∈ Sᶜ, |Δ j|
  set Q := (X *ᵥ Δ) ⬝ᵥ (X *ᵥ Δ)
  set W := Δ ⬝ᵥ Δ
  set K := (S.card : ℝ)
  have hg : ‖g‖ ≤ lam * n / 2 := by
    rw [div_le_iff₀ hN] at hlam
    linarith
  have hq : g ⬝ᵥ Δ ≤ ‖g‖ * (DS + DSc) := by
    rw [Finset.sum_add_sum_compl S (fun j => |Δ j|), dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc g j * Δ j ≤ |g j * Δ j| := le_abs_self _
      _ = |g j| * |Δ j| := abs_mul _ _
      _ ≤ ‖g‖ * |Δ j| := mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g j) (abs_nonneg _)
  have hBA : ∑ j, |bstar j| - ∑ j, |bh j| ≤ DS - DSc := by
    rw [← Finset.sum_add_sum_compl S (fun j => |bstar j|),
      ← Finset.sum_add_sum_compl S (fun j => |bh j|)]
    have e1 : ∑ j ∈ Sᶜ, |bstar j| = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hS j (Finset.mem_compl.mp hj), abs_zero]
    have e2 : ∑ j ∈ Sᶜ, |bh j| = DSc :=
      Finset.sum_congr rfl fun j hj => by simp [Δ, hS j (Finset.mem_compl.mp hj)]
    have e3 : ∑ j ∈ S, |bstar j| - ∑ j ∈ S, |bh j| ≤ DS := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := abs_sub_abs_le_abs_sub (bstar j) (bh j)
      rw [abs_sub_comm] at this
      simpa [Δ] using this
    linarith
  have hDS0 : 0 ≤ DS := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hDSc0 : 0 ≤ DSc := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hQ0 : 0 ≤ Q := rgl_dot_self_nonneg _
  have hW0 : 0 ≤ W := rgl_dot_self_nonneg _
  have hnl : 0 < (n : ℝ) * lam := mul_pos hN hlam0
  -- `Q ≤ n λ (3 DS - DSc)`
  have hmain : Q ≤ n * lam * (3 * DS - DSc) := by
    have h1 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ DS + DSc)
    have h2 := mul_le_mul_of_nonneg_left hBA (by positivity : 0 ≤ 2 * (n : ℝ) * lam)
    nlinarith
  have hcone : DSc ≤ 3 * DS := by
    have := (mul_nonneg_iff_of_pos_left hnl).mp (le_trans hQ0 hmain)
    linarith
  have hre : κ * W ≤ Q / n := hRE Δ hcone
  have hT : Q / n ≤ 3 * lam * DS := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hT0 : 0 ≤ Q / n := div_nonneg hQ0 hN.le
  have hcs : DS ^ 2 ≤ K * W := by
    have h1 : DS ^ 2 ≤ K * ∑ j ∈ S, |Δ j| ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ∑ j ∈ S, |Δ j| ^ 2 ≤ W := by
      simp only [sq_abs, W, dotProduct]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun j _ _ => sq_nonneg _) (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => sq (Δ j)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ hκ]
    rcases hT0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · have h1 : (Q / n) ^ 2 ≤ (3 * lam * DS) ^ 2 := pow_le_pow_left₀ hT0 hT 2
      have h2 : (3 * lam * DS) ^ 2 ≤ 9 * lam ^ 2 * (K * W) := by
        have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 9 * lam ^ 2)
        nlinarith
      have h3 : κ * (9 * lam ^ 2 * (K * W)) ≤ 9 * lam ^ 2 * K * (Q / n) := by
        have := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 9 * lam ^ 2 * K)
        nlinarith
      have h4 : Q / n * (κ * (Q / n)) ≤ Q / n * (9 * K * lam ^ 2) := by
        have := mul_le_mul_of_nonneg_left (le_trans h1 h2) hκ.le
        nlinarith
      have := le_of_mul_le_mul_left h4 hpos
      linarith
  · have hsW : √W ^ 2 = W := Real.sq_sqrt hW0
    have hsW0 : 0 ≤ √W := Real.sqrt_nonneg W
    have hDSle : DS ≤ √K * √W := by
      rw [← Real.sqrt_mul hK0]
      exact le_trans (le_abs_self DS) (Real.abs_le_sqrt hcs)
    have h1 : κ * (√W * √W) ≤ 3 * lam * (√K * √W) := by
      have := mul_le_mul_of_nonneg_left hDSle (by positivity : 0 ≤ 3 * lam)
      nlinarith
    rw [le_div_iff₀ hκ]
    rcases hsW0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · have h2 : √W * (√W * κ) ≤ √W * (3 * √K * lam) := by nlinarith
      exact le_of_mul_le_mul_left h2 hpos

/-- Irrepresentable condition: let `X_S` have independent columns, and let `γ ∈ (0, 1]`. The
matrix `X` satisfies the irrepresentable condition on `S` with the constant `γ` when
`max_{j ∉ S} ‖(X_Sᵀ X_S)⁻¹ X_Sᵀ x_j‖₁ ≤ 1 - γ`.

In Lean: `X_S` is the submatrix of the columns in `S`, the maximum is a bound for each `j ∉ S`,
and the conditions on `X_S` and `γ` are left to the statements that use it. -/
@[book "def:rgl-irrepresentable"]
def RglIrrepresentableBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (γ : ℝ) : Prop :=
  ∀ j ∉ S, ∑ i, |((((X.submatrix id ((↑) : S → Fin p))ᵀ * X.submatrix id ((↑) : S → Fin p))⁻¹ *
    (X.submatrix id ((↑) : S → Fin p))ᵀ) *ᵥ fun r => X r j) i| ≤ 1 - γ

/-- Elastic net: let `λ > 0` and `α ∈ [0, 1]`. The elastic net minimizes
`‖y - Xb‖²/(2n) + λ (α ‖b‖₁ + ((1 - α)/2) ‖b‖²)`.

In Lean: the objective; the elastic net estimate is a minimizer of it. -/
@[book "def:rgl-elastic-net"]
noncomputable def rglElasticNetBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam α : ℝ) (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * n) + lam * (α * ∑ j, |b j| + (1 - α) / 2 * (b ⬝ᵥ b))

end Math3.C5
