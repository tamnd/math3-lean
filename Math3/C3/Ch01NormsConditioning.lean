/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Basic.Real.Pointwise
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 1: Norms and conditioning

This file states the chapter on vector and matrix norms and on the condition of a linear system.
It covers:

* the `p`-norms, Hölder's inequality, the dual norm and the dual of the dual;
* absolute and monotone norms, and the norm of a rank-one map;
* consistent and unitarily invariant matrix norms, and the Schatten and Ky Fan norms;
* the condition of a product and of a solution, and the perturbation bound for a linear system;
* the componentwise condition numbers of Skeel.

Not stated here: the equivalence of absolute and monotone norms, the bounds for the 2-norm, the
condition of the inverse, the theorem of Gastinel and Kahan, and Bauer's theorem on row scaling.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix

namespace Math3.C3

/-- **The p-norm.** Let $1 \le p < \infty$. The $p$-norm of $x \in F^n$ is
$\lVert x \rVert_p = (\sum_{i=1}^n |x_i|^p)^{1/p}$, and $\lVert x \rVert_\infty = \max_i |x_i|$.

In Lean: `F` is any `RCLike` field, as `ℝ` or `ℂ`. The norm for `p = ∞` is `condInfNorm`, just
below. -/
@[book "def:cond-p-norm"]
noncomputable def condPNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (p : ℝ) (x : Fin n → 𝕜) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

/-- The norm `‖x‖_∞ = max_i |x_i|`. -/
noncomputable def condInfNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x : Fin n → 𝕜) : ℝ :=
  ⨆ i, ‖x i‖

/-- **Hölder's inequality.** Let $1 \le p \le \infty$ and let $q$ be the conjugate exponent. For
all $x, y \in F^n$, $|y^* x| \le \sum_{i=1}^n |x_i| \, |y_i| \le \lVert x \rVert_p \,
\lVert y \rVert_q$. For each $x$ there is a $y \ne 0$ for which both inequalities are
equalities.

In Lean: `1 < p < ∞`, with `p.HolderConjugate q`, and `y^* x` is `∑ i, star (y i) * x i`. The
second inequality is Mathlib's `Real.inner_le_Lp_mul_Lq`.

Partial: The cases `p = 1` and `p = ∞`, and the vector `y` that gives equality, are left out. -/
@[book "thm:cond-holder"]
theorem cond_holder {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : Fin n → 𝕜) :
    ‖∑ i, star (y i) * x i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ ∧
      ∑ i, ‖x i‖ * ‖y i‖ ≤ condPNorm p x * condPNorm q y := by
  constructor
  · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_star, mul_comm]
  · have h := Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fun i => ‖x i‖)
      (g := fun i => ‖y i‖) hpq
    simpa only [condPNorm, abs_norm] using h

/-- **Dual norm.** Let $\lVert \cdot \rVert$ be a norm on $F^n$. Its dual norm is
$\lVert y \rVert_D = \max_{x \ne 0} |y^* x| / \lVert x \rVert = \max_{\lVert x \rVert = 1}
|y^* x|$. A dual vector of $x \ne 0$ is a vector $y$ with $\lVert y \rVert_D = 1$ and
$y^* x = \lVert x \rVert$.

In Lean: the norm is a function `N`, and the maximum is a supremum over the unit sphere of `N`.
The dual vectors are `CondDualVector`, just below. -/
@[book "def:cond-dual-norm"]
noncomputable def condDualNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (N : (Fin n → 𝕜) → ℝ)
    (y : Fin n → 𝕜) : ℝ :=
  ⨆ x : {x : Fin n → 𝕜 // N x = 1}, ‖∑ i, star (y i) * x.1 i‖

/-- A dual vector `y` of `x` for the norm `N`: `‖y‖_D = 1` and `y^* x = N x`. -/
def CondDualVector {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (N : (Fin n → 𝕜) → ℝ) (x y : Fin n → 𝕜) :
    Prop :=
  condDualNorm N y = 1 ∧ ∑ i, star (y i) * x i = (N x : 𝕜)

/-- **The dual of the dual.** The dual of the dual norm is the original norm:
$\lVert x \rVert_{DD} = \lVert x \rVert$ for all $x \in F^n$. Equivalently, every $x \ne 0$ has a
dual vector.

In Lean: for any normed space `E` over an `RCLike` field. The continuous linear functionals take
the place of the vectors `y`, with the operator norm as the dual norm, so `‖x‖_DD` is the norm of
the image of `x` in the double dual. The two parts are Mathlib's `inclusionInDoubleDualLi`, an
isometry, and `exists_dual_vector`. -/
@[book "prop:cond-dual-dual"]
theorem cond_dual_dual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : E) :
    ‖NormedSpace.inclusionInDoubleDualLi 𝕜 x‖ = ‖x‖ ∧
      (x ≠ 0 → ∃ g : StrongDual 𝕜 E, ‖g‖ = 1 ∧ g x = ‖x‖) :=
  ⟨(NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x,
    fun hx => exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)⟩

/-- **Absolute and monotone norms.** A norm on $F^n$ is absolute if
$\lVert\, |x| \,\rVert = \lVert x \rVert$ for all $x$. It is monotone if $|x| \le |y|$ implies
$\lVert x \rVert \le \lVert y \rVert$.

In Lean: the norm is a function `N`, and `|x|` is the vector of the numbers `‖x i‖`. The
monotone norms are `CondMonotoneNorm`, just below. -/
@[book "def:cond-absolute-norm"]
def CondAbsoluteNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (N : (Fin n → 𝕜) → ℝ) : Prop :=
  ∀ x : Fin n → 𝕜, N (fun i => (‖x i‖ : 𝕜)) = N x

/-- A monotone norm: `|x| ≤ |y|` entry by entry gives `N x ≤ N y`. -/
def CondMonotoneNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (N : (Fin n → 𝕜) → ℝ) : Prop :=
  ∀ x y : Fin n → 𝕜, (∀ i, ‖x i‖ ≤ ‖y i‖) → N x ≤ N y

/-- **The norm of a rank-one matrix.** Let $a \in F^m$ and $b \in F^n$, with norms on $F^n$ and
$F^m$ and the dual norm $\lVert \cdot \rVert_D$ of the norm on $F^n$. Then
$\lVert a b^* \rVert = \lVert a \rVert \, \lVert b \rVert_D$.

In Lean: for normed spaces `E` and `F`. The vector `b` is the functional `x ↦ b^* x`, a continuous
linear functional whose operator norm is the dual norm of `b`, and `a b^*` is the map
`x ↦ (b^* x) a`, which is `b.smulRight a`. The norm is the operator norm, and the statement is
Mathlib's `ContinuousLinearMap.norm_smulRight_apply`. -/
@[book "lem:cond-rank-one"]
theorem cond_rank_one {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (b : StrongDual 𝕜 E) (a : F) :
    ‖b.smulRight a‖ = ‖a‖ * ‖b‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]

/-- **Consistent norm.** A family of norms, one on the $m \times n$ matrices for each $m$ and $n$,
is consistent if $\lVert AB \rVert \le \lVert A \rVert \, \lVert B \rVert$ whenever the product
$AB$ is defined.

In Lean: the family is a function `N m n` on the matrices of each size. -/
@[book "def:cond-consistent-norm"]
def CondConsistent {𝕜 : Type*} [RCLike 𝕜] (N : ∀ m n : ℕ, Matrix (Fin m) (Fin n) 𝕜 → ℝ) :
    Prop :=
  ∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜),
    N m p (A * B) ≤ N m n A * N n p B

/-- **Unitarily invariant norm.** A norm on the $m \times n$ matrices is unitarily invariant if
$\lVert UAV \rVert = \lVert A \rVert$ for all $A$ and all unitary $U$ of order $m$ and $V$ of
order $n$.

In Lean: the norm is a function `N`, and the unitary matrices are Mathlib's `unitaryGroup`. -/
@[book "def:cond-unitarily-invariant"]
def CondUnitarilyInvariant {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) 𝕜 → ℝ) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin n) 𝕜) (U : unitaryGroup (Fin m) 𝕜) (V : unitaryGroup (Fin n) 𝕜),
    N ((U : Matrix (Fin m) (Fin m) 𝕜) * A * (V : Matrix (Fin n) (Fin n) 𝕜)) = N A

/-- The singular values of `A`, as the square roots of the eigenvalues of the Hermitian matrix
`Aᴴ A`. There are `n` of them: the `ν = min(m, n)` singular values and `n - ν` zeros. -/
noncomputable def condSingularValues {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : Fin n → ℝ :=
  fun j => Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues j)

/-- **Schatten and Ky Fan norms.** Let $A$ have the singular values
$\sigma_1 \ge \sigma_2 \ge \dots \ge \sigma_\nu \ge 0$, with $\nu = \min(m, n)$. For
$1 \le p \le \infty$ the Schatten $p$-norm of $A$ is the $p$-norm of the vector of its singular
values, $\lVert A \rVert_{S_p} = (\sum_{i=1}^\nu \sigma_i^p)^{1/p}$ and
$\lVert A \rVert_{S_\infty} = \sigma_1$. For $1 \le k \le \nu$ the Ky Fan $k$-norm is the sum of
the $k$ largest singular values, $\lVert A \rVert_{(k)} = \sigma_1 + \dots + \sigma_k$.

In Lean: `condSchatten p A` for `p < ∞`. The singular values are `condSingularValues A`, with
`n - ν` extra zeros, which change none of the sums. The norm for `p = ∞` is `condSchattenInf`
and the Ky Fan norm is `condKyFan`, just below; the sum of the `k` largest values is the largest
sum over `k` of the indices. -/
@[book "def:cond-schatten"]
noncomputable def condSchatten {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (p : ℝ)
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  (∑ j, condSingularValues A j ^ p) ^ (1 / p)

/-- The Schatten `∞`-norm, the largest singular value. -/
noncomputable def condSchattenInf {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ⨆ j, condSingularValues A j

/-- The Ky Fan `k`-norm, the sum of the `k` largest singular values. -/
noncomputable def condKyFan {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ⨆ s : {s : Finset (Fin n) // s.card = k}, ∑ j ∈ s.1, condSingularValues A j

/-- The relative condition number of a linear map `f` at `x`: the largest ratio of the relative
change `‖f d‖ / ‖f x‖` of the value to the relative change `‖d‖ / ‖x‖` of the data. Since `f` is
linear, the ratio does not depend on the size of the change `d`. -/
noncomputable def condLinCond {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (x : E) : ℝ :=
  ⨆ d : E, (‖f d‖ / ‖f x‖) / (‖d‖ / ‖x‖)

theorem condLinCond_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (x : E) :
    condLinCond f x = ‖f‖ * ‖x‖ / ‖f x‖ := by
  have hle : ∀ d : E, ‖f d‖ / ‖d‖ ≤ ‖f‖ := fun d =>
    div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (f.le_opNorm d)
  have hb : BddAbove (Set.range fun d : E => ‖f d‖ / ‖d‖) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hle d
  have key : (⨆ d : E, ‖f d‖ / ‖d‖) = ‖f‖ := by
    apply le_antisymm (ciSup_le hle)
    refine f.opNorm_le_bound (Real.iSup_nonneg fun d => by positivity) fun d => ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · exact (div_le_iff₀ (norm_pos_iff.mpr hd)).mp (le_ciSup hb d)
  have hr : ∀ d : E, (‖f d‖ / ‖f x‖) / (‖d‖ / ‖x‖) = ‖x‖ / ‖f x‖ * (‖f d‖ / ‖d‖) := fun d => by
    rw [div_div_eq_mul_div]
    ring
  have hnn : 0 ≤ ‖x‖ / ‖f x‖ := by positivity
  unfold condLinCond
  simp_rw [hr]
  rw [← Real.mul_iSup_of_nonneg hnn, key]
  ring

theorem cond_le_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E →L[ℝ] E)
    (hgf : ∀ y, g (f y) = y) (x : E) : ‖f‖ * ‖x‖ / ‖f x‖ ≤ ‖f‖ * ‖g‖ := by
  rcases eq_or_ne ‖f x‖ 0 with h0 | h0
  · rw [h0, div_zero]
    positivity
  · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖x‖ = ‖g (f x)‖ := by rw [hgf]
      _ ≤ ‖g‖ * ‖f x‖ := g.le_opNorm _

/-- **The condition of a product and of a solution.** Let $A$ be invertible.
1. The condition number of $x \mapsto Ax$ at $x \ne 0$ is
   $\lVert A \rVert \, \lVert x \rVert / \lVert Ax \rVert$, and it is at most $\kappa(A)$.
2. The condition number of $b \mapsto A^{-1} b$ at $b \ne 0$ is
   $\lVert A^{-1} \rVert \, \lVert b \rVert / \lVert A^{-1} b \rVert$, and it is at most
   $\kappa(A)$.
In both cases the bound $\kappa(A)$ is reached for some data.

In Lean: `A` is a continuous linear map `f` of a normed space with the inverse `g`, the norm is
the operator norm and `κ(A) = ‖f‖ ‖g‖`. The condition number is `condLinCond`: as the map is
linear, the supremum is over all changes `d`.

Partial: The data for which the bound `κ(A)` is reached are left out. -/
@[book "prop:cond-matvec"]
theorem cond_matvec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E →L[ℝ] E)
    (hgf : ∀ y, g (f y) = y) (hfg : ∀ y, f (g y) = y) (x b : E) :
    condLinCond f x = ‖f‖ * ‖x‖ / ‖f x‖ ∧ condLinCond f x ≤ ‖f‖ * ‖g‖ ∧
      condLinCond g b = ‖g‖ * ‖b‖ / ‖g b‖ ∧ condLinCond g b ≤ ‖f‖ * ‖g‖ := by
  refine ⟨condLinCond_eq f x, ?_, condLinCond_eq g b, ?_⟩
  · rw [condLinCond_eq]
    exact cond_le_kappa f g hgf x
  · rw [condLinCond_eq, mul_comm ‖f‖]
    exact cond_le_kappa g f hfg b

/-- **Perturbation of a linear system.** Let $A$ be invertible, $Ax = b$ with $b \ne 0$, and
$(A + \Delta A)(x + \Delta x) = b + \Delta b$, $\lVert \Delta A \rVert \le \varepsilon \lVert A
\rVert$, $\lVert \Delta b \rVert \le \varepsilon \lVert b \rVert$, with
$\varepsilon \kappa(A) < 1$. Then
$\lVert \Delta x \rVert / \lVert x \rVert \le \frac{\varepsilon}{1 - \varepsilon \kappa(A)}
(\kappa(A) + \lVert A^{-1} \rVert \, \lVert b \rVert / \lVert x \rVert) \le
\frac{2 \varepsilon \kappa(A)}{1 - \varepsilon \kappa(A)}$. For every $A$ and $\varepsilon$ with
$\varepsilon \kappa(A) < 1$ there are $b$, $\Delta A$ and $\Delta b$ for which the first
inequality is an equality.

In Lean: `A` is a continuous linear map `f` of a normed space with the left inverse `g`, the norm
is the operator norm and `κ(A) = ‖f‖ ‖g‖`; the hypothesis `b ≠ 0` is `x ≠ 0`.

Partial: The data for which the first inequality is an equality are left out. -/
@[book "thm:cond-perturbation"]
theorem cond_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g ΔA : E →L[ℝ] E) (hgf : ∀ y, g (f y) = y) {x Δx b Δb : E} {ε : ℝ}
    (hb : f x = b) (hx : x ≠ 0) (hsys : (f + ΔA) (x + Δx) = b + Δb)
    (hA : ‖ΔA‖ ≤ ε * ‖f‖) (hΔb : ‖Δb‖ ≤ ε * ‖b‖) (hε : 0 ≤ ε)
    (hκ : ε * (‖f‖ * ‖g‖) < 1) :
    ‖Δx‖ / ‖x‖ ≤ ε / (1 - ε * (‖f‖ * ‖g‖)) * (‖f‖ * ‖g‖ + ‖g‖ * ‖b‖ / ‖x‖) ∧
      ε / (1 - ε * (‖f‖ * ‖g‖)) * (‖f‖ * ‖g‖ + ‖g‖ * ‖b‖ / ‖x‖) ≤
        2 * ε * (‖f‖ * ‖g‖) / (1 - ε * (‖f‖ * ‖g‖)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hD : 0 < 1 - ε * (‖f‖ * ‖g‖) := by linarith
  have hg := norm_nonneg g
  have h : f x + f Δx + (ΔA x + ΔA Δx) = b + Δb := by
    rw [← hsys, _root_.add_apply, map_add, map_add]
  rw [hb] at h
  have hfΔ : f Δx = Δb - ΔA x - ΔA Δx := by
    calc f Δx = (b + f Δx + (ΔA x + ΔA Δx)) - b - ΔA x - ΔA Δx := by abel
      _ = (b + Δb) - b - ΔA x - ΔA Δx := by rw [h]
      _ = Δb - ΔA x - ΔA Δx := by abel
  have hΔx : Δx = g (Δb - ΔA x - ΔA Δx) := by rw [← hfΔ, hgf]
  have h1 : ‖Δx‖ ≤ ‖g‖ * (‖Δb‖ + ‖ΔA‖ * ‖x‖ + ‖ΔA‖ * ‖Δx‖) := by
    have e1 := norm_sub_le (Δb - ΔA x) (ΔA Δx)
    have e2 := norm_sub_le Δb (ΔA x)
    have e3 := ΔA.le_opNorm x
    have e4 := ΔA.le_opNorm Δx
    calc ‖Δx‖ = ‖g (Δb - ΔA x - ΔA Δx)‖ := congrArg norm hΔx
      _ ≤ ‖g‖ * ‖Δb - ΔA x - ΔA Δx‖ := g.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hg
  have t1 : ‖ΔA‖ * ‖x‖ ≤ ε * ‖f‖ * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have t2 : ‖ΔA‖ * ‖Δx‖ ≤ ε * ‖f‖ * ‖Δx‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have t3 : ‖g‖ * (‖Δb‖ + ‖ΔA‖ * ‖x‖ + ‖ΔA‖ * ‖Δx‖) ≤
      ‖g‖ * (ε * ‖b‖ + ε * ‖f‖ * ‖x‖ + ε * ‖f‖ * ‖Δx‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hg
  have h2 : ‖Δx‖ * (1 - ε * (‖f‖ * ‖g‖)) ≤ ε * (‖f‖ * ‖g‖ * ‖x‖ + ‖g‖ * ‖b‖) := by
    nlinarith [h1, t3]
  have hbx : ‖g‖ * ‖b‖ / ‖x‖ ≤ ‖f‖ * ‖g‖ := by
    rw [div_le_iff₀ hxpos, ← hb]
    calc ‖g‖ * ‖f x‖ ≤ ‖g‖ * (‖f‖ * ‖x‖) := mul_le_mul_of_nonneg_left (f.le_opNorm x) hg
      _ = ‖f‖ * ‖g‖ * ‖x‖ := by ring
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hxpos, mul_assoc, add_mul, div_mul_cancel₀ _ hxpos.ne',
      div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith [h2]
  · have hc : 0 ≤ ε / (1 - ε * (‖f‖ * ‖g‖)) := div_nonneg hε hD.le
    calc ε / (1 - ε * (‖f‖ * ‖g‖)) * (‖f‖ * ‖g‖ + ‖g‖ * ‖b‖ / ‖x‖)
        ≤ ε / (1 - ε * (‖f‖ * ‖g‖)) * (‖f‖ * ‖g‖ + ‖f‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hc
      _ = 2 * ε * (‖f‖ * ‖g‖) / (1 - ε * (‖f‖ * ‖g‖)) := by ring

/-- **Componentwise condition numbers.** Let $A$ be invertible and $x \ne 0$. The componentwise
condition number of $Ax = b$ at $x$ is $\operatorname{cond}(A, x) = \lVert\, |A^{-1}| \, |A| \,
|x| \,\rVert_\infty / \lVert x \rVert_\infty$, and Skeel's condition number of $A$ is
$\operatorname{cond}(A) = \lVert\, |A^{-1}| \, |A| \,\rVert_\infty$.

In Lean: real matrices, with `|A|` the matrix `A.map abs`. The matrix `∞`-norm is the largest row
sum. Skeel's number is `condSkeel`, just below. -/
@[book "def:cond-skeel"]
noncomputable def condComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (⨆ i, |((A⁻¹.map abs * A.map abs) *ᵥ fun j => |x j|) i|) / ⨆ i, |x i|

/-- Skeel's condition number `‖ |A⁻¹| |A| ‖_∞`. -/
noncomputable def condSkeel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ i, ∑ j, |(A⁻¹.map abs * A.map abs) i j|

end Math3.C3
