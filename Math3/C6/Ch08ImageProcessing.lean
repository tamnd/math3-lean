/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# C6 Chapter 8: Image processing

The statements of Chapter 8 of C6 Signal Processing. A digital image with `M` rows and `N`
columns is a real matrix `Matrix (Fin M) (Fin N) ℝ`. For the blur, whose indices wrap around, the
rows and columns are numbered by `ZMod M` and `ZMod N`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Real

/-- A digital image with `M` rows and `N` columns: the gray value `f i j` of the pixel `(i, j)`,
in row `i` from the top and column `j` from the left. -/
@[book "def:imgp-image"]
abbrev ImgpImage (M N : ℕ) : Type := Matrix (Fin M) (Fin N) ℝ

/-- A separable mask: `h k l = u k v l` for two vectors `u` and `v`, that is `h = u vᵀ`. -/
@[book "def:imgp-separable"]
def ImgpSeparable {K L : ℕ} (h : Matrix (Fin K) (Fin L) ℝ) : Prop :=
  ∃ (u : Fin K → ℝ) (v : Fin L → ℝ), h = Matrix.vecMulVec u v

/-- A separable mask that is not `0` has rank `1`.

In Lean: the direction from separable to rank `1`. The converse, and the filter with the row
`vᵀ` followed by the filter with the column `u`, are not stated. -/
@[book "prop:imgp-separable"]
theorem imgp_separable {K L : ℕ} (h : Matrix (Fin K) (Fin L) ℝ) (hs : ImgpSeparable h)
    (h0 : h ≠ 0) : h.rank = 1 := by
  obtain ⟨u, v, rfl⟩ := hs
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) (Nat.one_le_iff_ne_zero.2 fun hr => h0 ?_)
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  ext i j
  have := congrFun (LinearMap.congr_fun hr (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

/-- The gradient `(d_x, d_y)` of an image at the pixel `(i, j)`, with the central differences
`d_x = (f i (j+1) - f i (j-1)) / 2` and `d_y = (f (i+1) j - f (i-1) j) / 2`, and the nearest
pixel for an index outside the image. Its size is `imgpGradientSize`. -/
@[book "def:imgp-gradient"]
noncomputable def imgpGradient {M N : ℕ} (f : ImgpImage M N) (i : Fin M) (j : Fin N) : ℝ × ℝ :=
  ((f i ⟨min (j.val + 1) (N - 1), by have := j.isLt; omega⟩ -
      f i ⟨j.val - 1, by have := j.isLt; omega⟩) / 2,
    (f ⟨min (i.val + 1) (M - 1), by have := i.isLt; omega⟩ j -
      f ⟨i.val - 1, by have := i.isLt; omega⟩ j) / 2)

/-- The size `√(d_x² + d_y²)` of the gradient. -/
noncomputable def imgpGradientSize {M N : ℕ} (f : ImgpImage M N) (i : Fin M) (j : Fin N) : ℝ :=
  √((imgpGradient f i j).1 ^ 2 + (imgpGradient f i j).2 ^ 2)

/-- A blurred image with noise, `g = h * f + w`, with the circular convolution
`(h * f) i j = ∑ k, ∑ l, h k l f (i - k) (j - l)`, where the indices wrap around. -/
@[book "def:imgp-blur"]
def imgpBlur {M N : ℕ} [NeZero M] [NeZero N] (h f w : ZMod M → ZMod N → ℝ) :
    ZMod M → ZMod N → ℝ :=
  fun i j => (∑ k, ∑ l, h k l * f (i - k) (j - l)) + w i j

/-- The discrete total variation `TV u = ∑ i, ∑ j, |(D u) i j|`, with the forward differences
`(u i (j+1) - u i j, u (i+1) j - u i j)`, the first one `0` in the last column and the second
one `0` in the last row. -/
@[book "def:imgp-total-variation"]
noncomputable def imgpTotalVariation {M N : ℕ} (u : ImgpImage M N) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N,
    √((if h : j.val + 1 < N then u i ⟨j.val + 1, h⟩ - u i j else 0) ^ 2 +
      (if h : i.val + 1 < M then u ⟨i.val + 1, h⟩ j - u i j else 0) ^ 2)

/-- The Radon transform `R f (φ, s) = ∫ t, f (s θ + t θ⊥)` with `θ = (cos φ, sin φ)` and
`θ⊥ = (-sin φ, cos φ)`. For a fixed `φ` it is the projection of `f` at the angle `φ`. -/
@[book "def:imgp-radon"]
noncomputable def imgpRadon (f : ℝ × ℝ → ℝ) (φ s : ℝ) : ℝ :=
  ∫ t : ℝ, f (s * cos φ - t * sin φ, s * sin φ + t * cos φ)

/-- Cosines diagonalize the second difference: the vector `c_k n = cos (πk/N (n + 1/2))` has
`2 c n - c (n-1) - c (n+1) = (2 - 2 cos (πk/N)) c n` for all integers `n`, and the boundary values
`c (-1) = c 0` and `c N = c (N-1)` of the matrix `T`.

In Lean: the eigenvector equation, without the factor `α_k`, written for the sequence on `ℤ`
with the two boundary values. That `c₀, …, c_{N-1}` are an orthonormal basis is not stated. -/
@[book "prop:imgp-dct"]
theorem imgp_dct (N : ℕ) (hN : N ≠ 0) (k : ℤ) :
    let c : ℤ → ℝ := fun n => cos (π * k / N * (n + 1 / 2))
    (∀ n : ℤ, 2 * c n - c (n - 1) - c (n + 1) = (2 - 2 * cos (π * k / N)) * c n) ∧
      c (-1) = c 0 ∧ c N = c (N - 1) := by
  intro c
  refine ⟨fun n => ?_, ?_, ?_⟩
  · simp only [c]
    push_cast
    have h1 : π * k / N * (n - 1 + 1 / 2) = π * k / N * (n + 1 / 2) - π * k / N := by ring
    have h2 : π * k / N * (n + 1 + 1 / 2) = π * k / N * (n + 1 / 2) + π * k / N := by ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  · simp only [c]
    push_cast
    rw [show π * k / N * (-1 + 1 / 2) = -(π * k / N * (0 + 1 / 2)) by ring, cos_neg]
  · simp only [c]
    push_cast
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have h1 : π * k / N * (N + 1 / 2) = k * π + π * k / N / 2 := by field_simp
    have h2 : π * k / N * (N - 1 + 1 / 2) = k * π - π * k / N / 2 := by field_simp; ring
    rw [h1, h2, cos_add, cos_sub, sin_int_mul_pi]
    ring

end Math3.C6
