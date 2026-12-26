/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 9: classical iterative methods

This file states the chapter on splittings and the classical iterations. It covers:

* Z-matrices, M-matrices and regular splittings;
* property A, consistent ordering and the red-black order;
* Richardson iteration and its best step;
* the Chebyshev iteration;
* SSOR and its splitting.

Not stated here: the Perron-Frobenius facts for nonnegative matrices, the three forms of an
M-matrix, the 5-point matrix as an M-matrix, the theorems of Varga and of Stein and Rosenberg, the
comparison of splittings, Young's theorem, the relation between Gauss-Seidel and Jacobi, the best
SOR parameter and the bound of the Chebyshev semi-iteration. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix

namespace Math3.C3

/-- A real square matrix is a Z-matrix if its entries off the diagonal are at most 0. -/
def CitZMatrix {n : Type*} (A : Matrix n n ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

/-- **M-matrix.** A real square matrix $A$ is a Z-matrix if $a_{ij} \le 0$ for all $i \ne j$. It
is an M-matrix if $A = sI - B$ with $B \ge 0$ and $s > \rho(B)$.

In Lean: the Z-matrices are `CitZMatrix`, just above. `CitMMatrix A` says that `A = s • 1 - B`
with every entry of `B` at least 0 and `ρ(B) < s`, where `ρ(B)` is Mathlib's `spectralRadius` of
`B` seen as a complex matrix, a number in `ℝ≥0∞`. An M-matrix is a Z-matrix, by
`cit_m_matrix_z`. -/
@[book "def:cit-m-matrix"]
def CitMMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  ∃ (s : ℝ) (B : Matrix n n ℝ), (∀ i j, 0 ≤ B i j) ∧ A = s • (1 : Matrix n n ℝ) - B ∧
    spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) < ENNReal.ofReal s

/-- An M-matrix is a Z-matrix. -/
theorem cit_m_matrix_z {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : CitMMatrix A) : CitZMatrix A := by
  obtain ⟨s, B, hB, hA, -⟩ := h
  intro i j hij
  rw [hA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
    neg_nonpos]
  exact hB i j

/-- **Regular splitting.** A splitting $A = M - N$ is a regular splitting if $M$ is invertible,
$M^{-1} \ge 0$ and $N \ge 0$.

In Lean: `CitRegularSplitting A M N`, with the order `≥ 0` entry by entry. -/
@[book "def:cit-regular-splitting"]
def CitRegularSplitting {n : Type*} [Fintype n] [DecidableEq n] (A M N : Matrix n n ℝ) :
    Prop :=
  A = M - N ∧ IsUnit M ∧ (∀ i j, 0 ≤ M⁻¹ i j) ∧ ∀ i j, 0 ≤ N i j

/-- **Property A.** A square matrix $A$ has property A if its indices split into two sets $S_1$
and $S_2$ such that $a_{ij} \ne 0$ with $i \ne j$ implies that $i$ and $j$ lie in different sets.

In Lean: `CitPropertyA A`, with `S₁ = S` and `S₂` the complement of `S`. -/
@[book "def:cit-property-a"]
def CitPropertyA {n R : Type*} [Zero R] (A : Matrix n n R) : Prop :=
  ∃ S : Set n, ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ S ↔ j ∉ S)

/-- The matrix `J(α) = α D⁻¹ L + α⁻¹ D⁻¹ U` of the splitting `A = D - L - U`, with `D` the
diagonal of `A` and `-L`, `-U` its strictly lower and strictly upper parts, entry by entry. -/
noncomputable def citJ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  of fun i j => if j < i then α * (-A i j / A i i) else if i < j then α⁻¹ * (-A i j / A i i)
    else 0

/-- **Consistent ordering.** Let $A = D - L - U$ with $D$ invertible. For every complex
$\alpha \ne 0$ let $J(\alpha) = \alpha D^{-1} L + \alpha^{-1} D^{-1} U$. The matrix $A$ is
consistently ordered if the eigenvalues of $J(\alpha)$, with their multiplicities, do not depend
on $\alpha$.

In Lean: `CitConsistentlyOrdered A` for a complex matrix `A` indexed by `Fin m`, whose order is
the order of the indices. The diagonal `D` is invertible when no diagonal entry is 0, and the
eigenvalues with their multiplicities are the roots of the characteristic polynomial, so the
condition is that `(citJ A α).charpoly` does not depend on `α ≠ 0`. -/
@[book "def:cit-consistently-ordered"]
def CitConsistentlyOrdered {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ i, A i i ≠ 0) ∧ ∀ α : ℂ, α ≠ 0 → (citJ A α).charpoly = (citJ A 1).charpoly

/-- **Red-black order.** Let $A$ have property A and a nonzero diagonal, and number the indices
of $S_1$ first. Then $A = \begin{pmatrix} D_1 & -C \\ -E & D_2 \end{pmatrix}$ with $D_1$ and
$D_2$ diagonal, and $A$ is consistently ordered.

In Lean: the indices of `S₁` are those below `p`, so property A for this split is the hypothesis
`hA`. The first part says that the two diagonal blocks are diagonal. The proof conjugates
`J(1)` by the diagonal matrix with the entries 1 on `S₁` and `α` on `S₂`. -/
@[book "prop:cit-red-black"]
theorem cit_red_black {m : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j : Fin m, i ≠ j → A i j ≠ 0 → ((i : ℕ) < p ↔ ¬ (j : ℕ) < p))
    (hd : ∀ i, A i i ≠ 0) :
    (∀ i j : Fin m, i ≠ j → ((i : ℕ) < p ↔ (j : ℕ) < p) → A i j = 0) ∧
      CitConsistentlyOrdered A := by
  refine ⟨fun i j hij hs => ?_, ?_⟩
  · by_contra h
    have := hA i j hij h
    tauto
  unfold CitConsistentlyOrdered
  refine ⟨hd, fun α hα => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin m → ℂ, s = fun i : Fin m => if (i : ℕ) < p then 1 else α := ⟨_, rfl⟩
  have hsne : ∀ i, s i ≠ 0 := fun i => by
    rw [hs]
    dsimp only
    split_ifs
    · exact one_ne_zero
    · exact hα
  have hdet : (diagonal s).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hsne i
  have hmul : citJ A α * diagonal s = diagonal s * citJ A 1 := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp only [citJ, of_apply]
    rcases eq_or_ne i j with rfl | hne
    · simp
    by_cases h0 : A i j = 0
    · simp [h0]
    have hij := hA i j hne h0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (i : ℕ) < p := by
        by_contra h1
        exact h1 (hij.mpr fun hj => h1 (lt_trans (Fin.lt_def.mp hlt) hj))
      have h2 : ¬ (j : ℕ) < p := hij.mp h1
      have h3 : ¬ j < i := not_lt.mpr hlt.le
      simp only [hs, h1, h2, h3, hlt, ↓reduceIte, inv_one, one_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hα, one_mul]
    · have h3 : j < i := hlt
      have h2 : (j : ℕ) < p := by
        by_contra h2
        exact h2 (lt_trans (Fin.lt_def.mp h3) (hij.mpr h2))
      have h1 : ¬ (i : ℕ) < p := fun hi => hij.mp hi h2
      simp only [hs, h1, h2, h3, ↓reduceIte, one_mul, mul_one]
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hdet) (C_det_mul_charpoly_of_mul_eq_mul hmul)

/-- **Richardson iteration.** Richardson iteration with the step $\alpha > 0$ is
$x_{k+1} = x_k + \alpha (b - A x_k)$. Its iteration matrix is $I - \alpha A$.

In Lean: `citRichardson A b α x` is the next iterate. The iteration matrix comes from
`cit_richardson_error`, just below: the error is multiplied by `1 - α • A` at each step. -/
@[book "def:cit-richardson"]
def citRichardson {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (α : ℝ) (x : n → ℝ) :
    n → ℝ :=
  x + α • (b - A *ᵥ x)

/-- The error of Richardson iteration is multiplied by the iteration matrix `I - α A`. -/
theorem cit_richardson_error {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (b xs x : n → ℝ) (α : ℝ) (h : A *ᵥ xs = b) :
    citRichardson A b α x - xs = (1 - α • A) *ᵥ (x - xs) := by
  subst h
  rw [citRichardson, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub]
  module

/-- The spectral radius `max(|1 - α λ_min|, |1 - α λ_max|)` of `I - α A`. -/
noncomputable def citRichardsonRate (lo hi α : ℝ) : ℝ :=
  max |1 - α * lo| |1 - α * hi|

/-- **The best step.** The spectral radius of $I - \alpha A$ is
$\max(\lvert 1 - \alpha \lambda_{\min} \rvert, \lvert 1 - \alpha \lambda_{\max} \rvert)$. It is
least for $\alpha = 2/(\lambda_{\min} + \lambda_{\max})$, and then it is
$(\kappa - 1)/(\kappa + 1)$, with $\kappa$ for the interval $[\lambda_{\min}, \lambda_{\max}]$.

In Lean: `citRichardsonRate lo hi α` is the maximum, for `0 < lo < hi`, and `κ = hi / lo`. The
theorem gives its value at `2 / (lo + hi)` and says that no step does better.

Partial: The first sentence, that the spectral radius of `I - α A` is this maximum for `A` symmetric
with the extreme eigenvalues `lo` and `hi`, is not formalized. -/
@[book "prop:cit-richardson-optimal"]
theorem cit_richardson_optimal {lo hi : ℝ} (h0 : 0 < lo) (h1 : lo < hi) :
    citRichardsonRate lo hi (2 / (lo + hi)) = (hi / lo - 1) / (hi / lo + 1) ∧
      ∀ α, citRichardsonRate lo hi (2 / (lo + hi)) ≤ citRichardsonRate lo hi α := by
  have hs : 0 < lo + hi := by linarith
  have ht : 2 / (lo + hi) * (lo + hi) = 2 := div_mul_cancel₀ 2 hs.ne'
  have e1 : 1 - 2 / (lo + hi) * lo = (hi - lo) / (lo + hi) := by
    rw [eq_div_iff hs.ne']
    linear_combination (-lo) * ht
  have e3 : 2 / (lo + hi) * hi - 1 = (hi - lo) / (lo + hi) := by
    rw [eq_div_iff hs.ne']
    linear_combination hi * ht
  have hp : 0 ≤ (hi - lo) / (lo + hi) := div_nonneg (by linarith) hs.le
  have hval : citRichardsonRate lo hi (2 / (lo + hi)) = (hi - lo) / (lo + hi) := by
    rw [citRichardsonRate, e1, abs_sub_comm 1, e3, abs_of_nonneg hp, max_self]
  refine ⟨?_, fun α => ?_⟩
  · have hk : (0 : ℝ) < hi / lo + 1 := by linarith [div_pos (by linarith : (0 : ℝ) < hi) h0]
    rw [hval, eq_div_iff hk.ne']
    apply mul_right_cancel₀ h0.ne'
    have hu : hi / lo * lo = hi := div_mul_cancel₀ hi h0.ne'
    have hq : (hi - lo) / (lo + hi) * (lo + hi) = hi - lo := div_mul_cancel₀ _ hs.ne'
    linear_combination ((hi - lo) / (lo + hi)) * hu + hq - hu
  rw [hval, citRichardsonRate]
  rcases le_total α (2 / (lo + hi)) with hα | hα
  · apply le_max_of_le_left
    rw [← e1]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hα h0.le]) (le_abs_self _)
  · apply le_max_of_le_right
    rw [← e3, abs_sub_comm]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hα (by linarith : (0 : ℝ) ≤ hi)])
      (le_abs_self _)

/-- The weights `ω_k` of the Chebyshev iteration, with the parameter `σ`. The entries for `k = 0`
and `k = 1` are not used. -/
noncomputable def citChebOmega (σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / (1 - 1 / (2 * σ ^ 2))
  | k + 3 => 1 / (1 - citChebOmega σ (k + 2) / (4 * σ ^ 2))

/-- The pairs `(x_k, x_{k+1})` of the Chebyshev iteration. -/
noncomputable def citChebPair {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (lo hi : ℝ) (x0 : n → ℝ) : ℕ → (n → ℝ) × (n → ℝ)
  | 0 => (x0, x0 + (2 / (lo + hi)) • (b - A *ᵥ x0))
  | k + 1 =>
    ((citChebPair A b lo hi x0 k).2,
      citChebOmega ((hi + lo) / (hi - lo)) (k + 2) •
          ((citChebPair A b lo hi x0 k).2 +
            (2 / (lo + hi)) • (b - A *ᵥ (citChebPair A b lo hi x0 k).2) -
            (citChebPair A b lo hi x0 k).1) +
        (citChebPair A b lo hi x0 k).1)

/-- **Chebyshev iteration.** Let $\gamma = 2/(\lambda_{\mathrm{lo}} + \lambda_{\mathrm{hi}})$ and
$\sigma = (\lambda_{\mathrm{hi}} + \lambda_{\mathrm{lo}})/(\lambda_{\mathrm{hi}} -
\lambda_{\mathrm{lo}})$. The Chebyshev iteration is $x_1 = x_0 + \gamma r_0$ and
$x_{k+1} = \omega_{k+1} ( x_k + \gamma r_k - x_{k-1} ) + x_{k-1}$ for $k \ge 1$, where
$r_k = b - A x_k$, $\omega_2 = 1/( 1 - 1/(2\sigma^{2}) )$ and
$\omega_{k+1} = 1/( 1 - \omega_k/(4\sigma^{2}) )$.

In Lean: `citChebyshev A b lo hi x0 k` is `x_k`, with the weights `citChebOmega σ`. The
recurrence is `cit_chebyshev_succ`, just below. -/
@[book "def:cit-chebyshev-iteration"]
noncomputable def citChebyshev {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (lo hi : ℝ) (x0 : n → ℝ) (k : ℕ) : n → ℝ :=
  (citChebPair A b lo hi x0 k).1

/-- The recurrence of the Chebyshev iteration. -/
theorem cit_chebyshev_succ {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (lo hi : ℝ)
    (x0 : n → ℝ) (k : ℕ) :
    citChebyshev A b lo hi x0 1 = x0 + (2 / (lo + hi)) • (b - A *ᵥ x0) ∧
      citChebyshev A b lo hi x0 (k + 2) =
        citChebOmega ((hi + lo) / (hi - lo)) (k + 2) •
            (citChebyshev A b lo hi x0 (k + 1) +
              (2 / (lo + hi)) • (b - A *ᵥ citChebyshev A b lo hi x0 (k + 1)) -
              citChebyshev A b lo hi x0 k) +
          citChebyshev A b lo hi x0 k :=
  ⟨rfl, rfl⟩

/-- One forward SOR sweep from `x` to `y`, in the order `1, …, n`: each `y i` uses the new values
`y j` for `j < i` and the old values `x j` for `j > i`. -/
def CitSorForward {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (ω : ℝ)
    (x y : Fin m → ℝ) : Prop :=
  ∀ i, y i = (1 - ω) * x i + ω / A i i *
    (b i - ∑ j ∈ univ.filter (· < i), A i j * y j - ∑ j ∈ univ.filter (i < ·), A i j * x j)

/-- One backward SOR sweep from `x` to `y`, in the order `n, …, 1`: each `y i` uses the new
values `y j` for `j > i` and the old values `x j` for `j < i`. -/
def CitSorBackward {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (ω : ℝ)
    (x y : Fin m → ℝ) : Prop :=
  ∀ i, y i = (1 - ω) * x i + ω / A i i *
    (b i - ∑ j ∈ univ.filter (· < i), A i j * x j - ∑ j ∈ univ.filter (i < ·), A i j * y j)

/-- **SSOR.** One step of symmetric successive over-relaxation (SSOR) is one SOR sweep in the
order $1, \dots, n$ and then one SOR sweep in the order $n, \dots, 1$, with the same $\omega$.

In Lean: `CitSSOR A b ω x y` says that one SSOR step takes `x` to `y`. A sweep is given by the
equations it solves one entry at a time, `CitSorForward` and `CitSorBackward`; when no diagonal
entry is 0 they fix the result of the sweep. -/
@[book "def:cit-ssor"]
def CitSSOR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (ω : ℝ) (x y : Fin m → ℝ) :
    Prop :=
  ∃ z, CitSorForward A b ω x z ∧ CitSorBackward A b ω z y

/-- The diagonal part `D` of `A`. -/
def citD {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i => A i i

/-- The part `L` of `A = D - L - Lᵀ`: minus the strictly lower part. -/
def citL {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => if j < i then -A i j else 0

/-- The matrix `M` of the SSOR splitting. -/
noncomputable def citSsorM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / (ω * (2 - ω))) • ((citD A - ω • citL A) * (citD A)⁻¹ * (citD A - ω • (citL A)ᵀ))

/-- The matrix `N` of the SSOR splitting. -/
noncomputable def citSsorN {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / (ω * (2 - ω))) •
    (((1 - ω) • citD A + ω • citL A) * (citD A)⁻¹ * ((1 - ω) • citD A + ω • (citL A)ᵀ))

/-- An identity in a ring: `(d - ω l) e ((1 - ω) d + ω l) = ((1 - ω) d + ω l) e (d - ω l)` when
`e` is a two-sided inverse of `d`. -/
theorem cit_ssor_comm {R : Type*} [Ring R] [Algebra ℝ R] (d e l : R) (ω : ℝ) (h1 : d * e = 1)
    (h2 : e * d = 1) :
    (d - ω • l) * e * ((1 - ω) • d + ω • l) = ((1 - ω) • d + ω • l) * e * (d - ω • l) := by
  have k1 : ∀ x : R, d * (e * x) = x := fun x => by rw [← mul_assoc, h1, one_mul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, k1,
    h2, mul_one]
  module

/-- The forward sweep in matrix form: `(D - ω L) y = ((1 - ω) D + ω Lᵀ) x + ω b`. -/
theorem cit_sor_forward_mat {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} {ω : ℝ}
    {x y : Fin m → ℝ} (hsym : ∀ i j, A j i = A i j) (hd : ∀ i, A i i ≠ 0)
    (h : CitSorForward A b ω x y) :
    (citD A - ω • citL A) *ᵥ y = ((1 - ω) • citD A + ω • (citL A)ᵀ) *ᵥ x + ω • b := by
  ext i
  have hL : (citL A *ᵥ y) i = -∑ j ∈ univ.filter (· < i), A i j * y j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [citL, of_apply]
    split_ifs <;> ring
  have hU : ((citL A)ᵀ *ᵥ x) i = -∑ j ∈ univ.filter (i < ·), A i j * x j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [transpose_apply, citL, of_apply]
    split_ifs
    · rw [hsym i j]
      ring
    · ring
  have hq : A i i * (ω / A i i) = ω := by rw [mul_div_assoc', mul_div_cancel_left₀ ω (hd i)]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hL, hU, citD, mulVec_diagonal]
  linear_combination (A i i) * h i +
    (b i - ∑ j ∈ univ.filter (· < i), A i j * y j - ∑ j ∈ univ.filter (i < ·), A i j * x j) * hq

/-- The backward sweep in matrix form: `(D - ω Lᵀ) y = ((1 - ω) D + ω L) x + ω b`. -/
theorem cit_sor_backward_mat {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} {ω : ℝ}
    {x y : Fin m → ℝ} (hsym : ∀ i j, A j i = A i j) (hd : ∀ i, A i i ≠ 0)
    (h : CitSorBackward A b ω x y) :
    (citD A - ω • (citL A)ᵀ) *ᵥ y = ((1 - ω) • citD A + ω • citL A) *ᵥ x + ω • b := by
  ext i
  have hL : (citL A *ᵥ x) i = -∑ j ∈ univ.filter (· < i), A i j * x j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [citL, of_apply]
    split_ifs <;> ring
  have hU : ((citL A)ᵀ *ᵥ y) i = -∑ j ∈ univ.filter (i < ·), A i j * y j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [transpose_apply, citL, of_apply]
    split_ifs
    · rw [hsym i j]
      ring
    · ring
  have hq : A i i * (ω / A i i) = ω := by rw [mul_div_assoc', mul_div_cancel_left₀ ω (hd i)]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hL, hU, citD, mulVec_diagonal]
  linear_combination (A i i) * h i +
    (b i - ∑ j ∈ univ.filter (· < i), A i j * x j - ∑ j ∈ univ.filter (i < ·), A i j * y j) * hq

/-- The SSOR splitting in a ring of matrices: `M - N = D - L - Lᵀ` when `Di` is a two-sided
inverse of `D`. -/
theorem cit_ssor_mat {k : Type*} [Fintype k] [DecidableEq k] (D Di L : Matrix k k ℝ) (ω : ℝ)
    (hω : ω * (2 - ω) ≠ 0) (h1 : D * Di = 1) (h2 : Di * D = 1) :
    (1 / (ω * (2 - ω))) • ((D - ω • L) * Di * (D - ω • Lᵀ)) -
        (1 / (ω * (2 - ω))) • (((1 - ω) • D + ω • L) * Di * ((1 - ω) • D + ω • Lᵀ)) =
      D - L - Lᵀ := by
  have k1 : ∀ X : Matrix k k ℝ, D * (Di * X) = X := fun X => by rw [← mul_assoc, h1, one_mul]
  have key : (D - ω • L) * Di * (D - ω • Lᵀ) -
      ((1 - ω) • D + ω • L) * Di * ((1 - ω) • D + ω • Lᵀ) = (ω * (2 - ω)) • (D - L - Lᵀ) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, k1,
      h2, mul_one]
    module
  rw [← smul_sub, key, smul_smul, one_div_mul_cancel hω, one_smul]

/-- One SSOR step in a ring of matrices: the two sweeps in matrix form give `M y = N x + b`. -/
theorem cit_ssor_step {k : Type*} [Fintype k] [DecidableEq k] (D Di L : Matrix k k ℝ) (ω : ℝ)
    (hω : ω * (2 - ω) ≠ 0) (h1 : D * Di = 1) (h2 : Di * D = 1) (b x y z : k → ℝ)
    (hF : (D - ω • L) *ᵥ z = ((1 - ω) • D + ω • Lᵀ) *ᵥ x + ω • b)
    (hB : (D - ω • Lᵀ) *ᵥ y = ((1 - ω) • D + ω • L) *ᵥ z + ω • b) :
    ((1 / (ω * (2 - ω))) • ((D - ω • L) * Di * (D - ω • Lᵀ))) *ᵥ y =
      ((1 / (ω * (2 - ω))) • (((1 - ω) • D + ω • L) * Di * ((1 - ω) • D + ω • Lᵀ))) *ᵥ x +
        b := by
  have hcomm := cit_ssor_comm D Di L ω h1 h2
  have hPQ : (((1 - ω) • D + ω • L) * Di) *ᵥ b + ((D - ω • L) * Di) *ᵥ b = (2 - ω) • b := by
    rw [← add_mulVec, ← Matrix.add_mul,
      show (1 - ω) • D + ω • L + (D - ω • L) = (2 - ω) • D by module, Matrix.smul_mul, h1,
      smul_mulVec, one_mulVec]
  calc ((1 / (ω * (2 - ω))) • ((D - ω • L) * Di * (D - ω • Lᵀ))) *ᵥ y
      = (1 / (ω * (2 - ω))) • (((D - ω • L) * Di) *ᵥ ((D - ω • Lᵀ) *ᵥ y)) := by
        rw [smul_mulVec, mulVec_mulVec]
    _ = (1 / (ω * (2 - ω))) • (((D - ω • L) * Di * ((1 - ω) • D + ω • L)) *ᵥ z +
          ω • (((D - ω • L) * Di) *ᵥ b)) := by
        rw [hB, mulVec_add, mulVec_smul, mulVec_mulVec]
    _ = (1 / (ω * (2 - ω))) • ((((1 - ω) • D + ω • L) * Di) *ᵥ ((D - ω • L) *ᵥ z) +
          ω • (((D - ω • L) * Di) *ᵥ b)) := by
        rw [hcomm, mulVec_mulVec]
    _ = (1 / (ω * (2 - ω))) •
            ((((1 - ω) • D + ω • L) * Di * ((1 - ω) • D + ω • Lᵀ)) *ᵥ x) +
          (1 / (ω * (2 - ω)) * ω * (2 - ω)) • b := by
        rw [hF, mulVec_add, mulVec_smul, mulVec_mulVec]
        simp only [smul_add, smul_smul]
        rw [add_assoc, ← smul_add, hPQ, smul_smul]
    _ = ((1 / (ω * (2 - ω))) • (((1 - ω) • D + ω • L) * Di * ((1 - ω) • D + ω • Lᵀ))) *ᵥ x +
          b := by
        rw [smul_mulVec, mul_assoc (1 / (ω * (2 - ω))) ω (2 - ω), one_div_mul_cancel hω, one_smul]

/-- **The SSOR splitting.** Let $A = D - L - L^{\mathsf T}$ be symmetric positive definite and
$0 < \omega < 2$. SSOR is the splitting $A = M - N$ with
$M = \frac{1}{\omega(2 - \omega)} (D - \omega L) D^{-1} (D - \omega L^{\mathsf T})$ and
$N = \frac{1}{\omega(2 - \omega)} ( (1 - \omega) D + \omega L ) D^{-1}
( (1 - \omega) D + \omega L^{\mathsf T} )$. The matrix $M$ is symmetric positive definite, $N$ is
symmetric positive semidefinite, and the eigenvalues of $M^{-1} A$ lie in $(0, 1]$.

In Lean: `citSsorM A ω` and `citSsorN A ω` are `M` and `N`, with `D = citD A` and `L = citL A`.
The theorem says that `A = M - N` and that one SSOR step from `x` to `y` solves `M y = N x + b`.

Partial: The claims that `M` is symmetric positive definite, that `N` is symmetric positive
semidefinite and that the eigenvalues of `M⁻¹ A` lie in `(0, 1]` are not formalized. -/
@[book "prop:cit-ssor-split"]
theorem cit_ssor_split {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hω0 : 0 < ω) (hω2 : ω < 2) {b x y : Fin m → ℝ} (h : CitSSOR A b ω x y) :
    A = citSsorM A ω - citSsorN A ω ∧ citSsorM A ω *ᵥ y = citSsorN A ω *ᵥ x + b := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by simpa using hA.1.apply i j
  have hd : ∀ i, A i i ≠ 0 := fun i => hA.diag_pos.ne'
  have hdet : IsUnit (citD A).det := by
    rw [citD, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have h1 : citD A * (citD A)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h2 : (citD A)⁻¹ * citD A = 1 := nonsing_inv_mul _ hdet
  have hω : ω * (2 - ω) ≠ 0 := (mul_pos hω0 (by linarith)).ne'
  have hsplit : A = citD A - citL A - (citL A)ᵀ := by
    ext i j
    simp only [citD, citL, Matrix.sub_apply, diagonal_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, not_lt.mpr hij.le, hij, hsym i j]
    · simp
    · simp [hij.ne', not_lt.mpr hij.le, hij]
  obtain ⟨z, hf, hb⟩ := h
  refine ⟨?_, ?_⟩
  · rw [citSsorM, citSsorN, cit_ssor_mat _ _ _ ω hω h1 h2]
    exact hsplit
  · exact cit_ssor_step _ _ _ ω hω h1 h2 b x y z (cit_sor_forward_mat hsym hd hf)
      (cit_sor_backward_mat hsym hd hb)

end Math3.C3
