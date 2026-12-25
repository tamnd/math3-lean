/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# C1 Chapter 7: Direct Methods for Linear Systems

The statements of Chapter 7 of C1 Numerical Analysis. The chapter defines forward and back
substitution, counts the flops of elimination and of a solve, defines the pivot growth factor,
iterative refinement with its convergence, band matrices, strictly diagonally dominant matrices
with one step of elimination on them, and fill-in.

Growth under partial pivoting `prop:dls-growth-bound` is stated for a matrix whose rows are in
the order that partial pivoting chooses, and the matrix `W_n` that attains the bound is not
stated. Of the Thomas algorithm `prop:dls-thomas` the solution is stated, and the count of
`8n - 7` flops is not.

These statements are not stated here: the backward error of a triangular solve
`thm:dls-triangular-backward`, the backward error of Gaussian elimination `thm:dls-wilkinson`
and `cor:dls-normwise`, the LU factors of a band matrix `prop:dls-band-lu`, the backward error
of Cholesky `thm:dls-cholesky-stable`, elimination on the graph `prop:dls-graph-elimination`,
and the condition of the normal equations `prop:dls-normal-equations-condition`.
-/

namespace Math3.C1

open Finset Matrix Filter Topology

/-! ### Triangular systems -/

/-- Forward substitution (`def:dls-forward-substitution`) for a lower triangular `L`:
`y_i = (b_i - ∑_{j < i} l_{ij} y_j) / l_{ii}`, from the top down. -/
@[book "def:dls-forward-substitution"]
noncomputable def dlsForwardSub {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (b i - ∑ j ∈ (univ.filter (· < i)).attach, L i j * dlsForwardSub L b j) / L i i
termination_by i.val
decreasing_by exact (mem_filter.mp j.2).2

/-- Back substitution for an upper triangular `U`:
`x_i = (y_i - ∑_{j > i} u_{ij} x_j) / u_{ii}`, from the bottom up. -/
noncomputable def dlsBackSub {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (y i - ∑ j ∈ (univ.filter (i < ·)).attach, U i j * dlsBackSub U y j) / U i i
termination_by n - i.val
decreasing_by
  have h1 : i.val < (j : Fin n).val := (mem_filter.mp j.2).2
  omega

/-- Forward substitution solves `L y = b` when `L` is lower triangular with a nonzero
diagonal. -/
theorem dlsForwardSub_spec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i ≠ 0) (b : Fin n → ℝ) :
    L *ᵥ dlsForwardSub L b = b := by
  funext i
  have hy : L i i * dlsForwardSub L b i =
      b i - ∑ j ∈ univ.filter (· < i), L i j * dlsForwardSub L b j := by
    rw [dlsForwardSub, sum_attach (univ.filter (· < i)) (fun j => L i j * dlsForwardSub L b j)]
    field_simp [hd i]
  rw [mulVec, dotProduct, ← sum_filter_add_sum_filter_not univ (· < i)]
  have hrest : ∑ j ∈ univ.filter (fun j => ¬ j < i), L i j * dlsForwardSub L b j =
      L i i * dlsForwardSub L b i := by
    rw [sum_eq_single i]
    · intro j hj hji
      have : i < j := lt_of_le_of_ne (not_lt.mp (mem_filter.mp hj).2) (Ne.symm hji)
      rw [hL i j this, zero_mul]
    · intro hi
      exact absurd (mem_filter.mpr ⟨mem_univ i, lt_irrefl i⟩) hi
  rw [hrest, hy]
  ring

/-! ### Flop counts -/

/-- The flops of LU factorization: step `k` makes `n - k` multipliers and updates an
`(n - k) × (n - k)` block with one multiplication and one subtraction per entry. With
`m = n - k` the step costs `m + 2 m²`. -/
def dlsLUFlops (n : ℕ) : ℕ :=
  ∑ m ∈ range n, (m + 2 * m ^ 2)

/-- The flops of back substitution: row `n - m` costs `m` multiplications, `m` subtractions and
one division. -/
def dlsBackFlops (n : ℕ) : ℕ :=
  ∑ m ∈ range n, (2 * m + 1)

/-- The flops of forward substitution with a unit diagonal: no division. -/
def dlsForwardUnitFlops (n : ℕ) : ℕ :=
  ∑ m ∈ range n, 2 * m

/-- The cost of elimination and of a solve (`prop:dls-flops`): LU factorization costs
`(2/3) n³ - (1/2) n² - (1/6) n` flops, back substitution `n²`, and forward substitution with a
unit diagonal `n² - n`. -/
@[book "prop:dls-flops"]
theorem dls_flops (n : ℕ) :
    (dlsLUFlops n : ℝ) = 2 / 3 * n ^ 3 - 1 / 2 * n ^ 2 - 1 / 6 * n ∧
    (dlsBackFlops n : ℝ) = n ^ 2 ∧ (dlsForwardUnitFlops n : ℝ) = n ^ 2 - n := by
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero => simp [dlsLUFlops]
    | succ n ih =>
      rw [dlsLUFlops, sum_range_succ, Nat.cast_add, ← dlsLUFlops, ih]
      push_cast
      ring
  · induction n with
    | zero => simp [dlsBackFlops]
    | succ n ih =>
      rw [dlsBackFlops, sum_range_succ, Nat.cast_add, ← dlsBackFlops, ih]
      push_cast
      ring
  · induction n with
    | zero => simp [dlsForwardUnitFlops]
    | succ n ih =>
      rw [dlsForwardUnitFlops, sum_range_succ, Nat.cast_add, ← dlsForwardUnitFlops, ih]
      push_cast
      ring

/-! ### Elimination and the growth factor -/

/-- One step of elimination without pivoting at the pivot `k`: every row `i > k` takes away
`a_{ik} / a_{kk}` times the row `k`. -/
noncomputable def dlsElimStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if k < i then A i j - A i k / A k k * A k j else A i j

/-- The matrices of elimination: `dlsElim A 0 = A` is `A^{(1)}`, and `dlsElim A (n - 1)` is
`A^{(n)} = U`. -/
noncomputable def dlsElim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | m + 1 => if h : m < n then dlsElimStep (dlsElim A m) ⟨m, h⟩ else dlsElim A m

/-- The pivot growth factor (`def:dls-growth-factor`): the largest entry of all the matrices of
elimination over the largest entry of `A`. -/
@[book "def:dls-growth-factor"]
noncomputable def dlsGrowthFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (⨆ (k : Fin n) (i : Fin n) (j : Fin n), |dlsElim A k i j|) / ⨆ (i : Fin n) (j : Fin n), |A i j|

/-- Partial pivoting asks for no row exchange: at every step `k` of elimination the pivot is an
entry of largest size in its column, on and below the diagonal. A matrix whose rows are first
put in the order that partial pivoting chooses has this property. -/
def DlsPivoted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (h : k < n) (i : Fin n), k < (i : ℕ) →
    |dlsElim A k i ⟨k, h⟩| ≤ |dlsElim A k ⟨k, h⟩ ⟨k, h⟩|

/-- Under partial pivoting every step of elimination at most doubles the largest entry. -/
theorem dlsElim_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : DlsPivoted A) {M : ℝ}
    (hMA : ∀ i j, |A i j| ≤ M) (hM : 0 ≤ M) (m : ℕ) (i j : Fin n) :
    |dlsElim A m i j| ≤ 2 ^ m * M := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, one_mul]
    exact hMA i j
  | succ m ih =>
    have hm2 : 2 ^ m * M ≤ 2 ^ (m + 1) * M := by
      rw [pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
    rw [dlsElim]
    split_ifs with h
    · simp only [dlsElimStep]
      split_ifs with hk
      · have hl : |dlsElim A m i ⟨m, h⟩ / dlsElim A m ⟨m, h⟩ ⟨m, h⟩| ≤ 1 := by
          rw [abs_div]
          rcases eq_or_ne (dlsElim A m ⟨m, h⟩ ⟨m, h⟩) 0 with h0 | h0
          · rw [h0, abs_zero, div_zero]
            exact zero_le_one
          · exact (div_le_one (abs_pos.2 h0)).2 (hA m h i hk)
        have h1 := ih i j
        have h2 : |dlsElim A m i ⟨m, h⟩ / dlsElim A m ⟨m, h⟩ ⟨m, h⟩ * dlsElim A m ⟨m, h⟩ j| ≤
            2 ^ m * M := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (ih _ j)
        rw [pow_succ]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · exact (ih i j).trans hm2
    · exact (ih i j).trans hm2

/-- Growth under partial pivoting (`prop:dls-growth-bound`): elimination with partial pivoting
on an `n × n` matrix has the growth factor `ρ_n ≤ 2^{n-1}`. The matrix is taken with its rows
in the order that partial pivoting chooses (`DlsPivoted`).

Partial: That the bound is attained by the matrix `W_n`, with `1` on the diagonal and in the last
column and `-1` below the diagonal, is left out. -/
@[book "prop:dls-growth-bound"]
theorem dls_growth_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : DlsPivoted A) :
    dlsGrowthFactor A ≤ 2 ^ (n - 1) := by
  have hM : 0 ≤ ⨆ (i : Fin n) (j : Fin n), |A i j| :=
    Real.iSup_nonneg fun i => Real.iSup_nonneg fun _ => abs_nonneg _
  have hMA : ∀ i j, |A i j| ≤ ⨆ (i : Fin n) (j : Fin n), |A i j| := fun i j =>
    (le_ciSup (Finite.bddAbove_range (fun j => |A i j|)) j).trans
      (le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, |A i j|)) i)
  have hP : (0 : ℝ) ≤ 2 ^ (n - 1) * ⨆ (i : Fin n) (j : Fin n), |A i j| :=
    mul_nonneg (by positivity) hM
  rcases hM.eq_or_lt with h0 | hpos
  · rw [dlsGrowthFactor, ← h0, div_zero]
    positivity
  · rw [dlsGrowthFactor, div_le_iff₀ hpos]
    refine Real.iSup_le (fun k => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) hP) hP) hP
    have hk : (k : ℕ) ≤ n - 1 := by
      have := k.isLt
      omega
    exact (dlsElim_abs_le hA hMA hM k i j).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hM)

/-! ### Iterative refinement -/

/-- Iterative refinement (`def:dls-refinement`): `solve` stands for the solve with the computed
factors, and each step adds the correction `solve (b - A x_k)`. -/
@[book "def:dls-refinement"]
noncomputable def dlsRefine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (solve : (Fin n → ℝ) → Fin n → ℝ) (b x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => dlsRefine A solve b x₀ k + solve (b - A *ᵥ dlsRefine A solve b x₀ k)

/-- The convergence of iterative refinement (`thm:dls-refinement`). The computed correction
satisfies `(A + E_k) d_k = r_k + f_k` with the exact residual `r_k = b - A x_k`, the update
`x_{k+1} = x_k + d_k` is exact, `‖A⁻¹ E_k‖ ≤ η < 1/2` and `‖A⁻¹ f_k‖ ≤ φ`. Then
`‖e_{k+1}‖ ≤ η/(1-η) ‖e_k‖ + φ/(1-η)`, and for every `ε > 0` eventually
`‖e_k‖ ≤ φ/(1 - 2η) + ε`, that is, `limsup ‖e_k‖ ≤ φ/(1 - 2η)`.

In Lean `A` and `E_k` are continuous linear maps of a normed space, and `Ainv` is a left
inverse of `A`. -/
@[book "thm:dls-refinement"]
theorem dls_refinement {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A Ainv : V →L[ℝ] V) (hA : ∀ v, Ainv (A v) = v) (E : ℕ → V →L[ℝ] V) (f : ℕ → V)
    {x b : V} (hx : A x = b) (xs d : ℕ → V) (hd : ∀ k, A (d k) + E k (d k) = (b - A (xs k)) + f k)
    (hxs : ∀ k, xs (k + 1) = xs k + d k) {η φ : ℝ} (hη : η < 1 / 2)
    (hE : ∀ k, ‖Ainv.comp (E k)‖ ≤ η) (hf : ∀ k, ‖Ainv (f k)‖ ≤ φ) :
    (∀ k, ‖xs (k + 1) - x‖ ≤ η / (1 - η) * ‖xs k - x‖ + φ / (1 - η)) ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ‖xs k - x‖ ≤ φ / (1 - 2 * η) + ε := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hE 0)
  have h1η : 0 < 1 - η := by linarith
  have hdk : ∀ k, d k = (x - xs k) + Ainv (f k) - Ainv.comp (E k) (d k) := by
    intro k
    have h1 := congrArg Ainv (hd k)
    rw [map_add, map_add, hA, ← hx, ← map_sub, hA] at h1
    rw [ContinuousLinearMap.comp_apply, ← h1]
    abel
  have hek : ∀ k, xs (k + 1) - x = Ainv (f k) - Ainv.comp (E k) (d k) := by
    intro k
    rw [hxs]
    nth_rw 1 [hdk k]
    abel
  have hop : ∀ k, ‖Ainv.comp (E k) (d k)‖ ≤ η * ‖d k‖ := fun k =>
    ((Ainv.comp (E k)).le_opNorm (d k)).trans (mul_le_mul_of_nonneg_right (hE k) (norm_nonneg _))
  have hstep : ∀ k, ‖xs (k + 1) - x‖ ≤ η / (1 - η) * ‖xs k - x‖ + φ / (1 - η) := by
    intro k
    have n1 : ‖d k‖ ≤ ‖xs k - x‖ + φ + η * ‖d k‖ := by
      have a1 := norm_sub_le ((x - xs k) + Ainv (f k)) (Ainv.comp (E k) (d k))
      have a2 := norm_add_le (x - xs k) (Ainv (f k))
      rw [norm_sub_rev] at a2
      rw [← hdk k] at a1
      linarith [hf k, hop k]
    have n2 : ‖xs (k + 1) - x‖ ≤ φ + η * ‖d k‖ := by
      rw [hek k]
      linarith [norm_sub_le (Ainv (f k)) (Ainv.comp (E k) (d k)), hf k, hop k]
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1η]
    have m1 := mul_le_mul_of_nonneg_left n2 h1η.le
    have m2 := mul_le_mul_of_nonneg_left n1 hη0
    nlinarith
  refine ⟨hstep, fun ε hε => ?_⟩
  set q := η / (1 - η) with hq
  set C := φ / (1 - 2 * η) with hCdef
  have h2η : 0 < 1 - 2 * η := by linarith
  have hq0 : 0 ≤ q := div_nonneg hη0 h1η.le
  have hq1 : q < 1 := by rw [hq, div_lt_one h1η]; linarith
  have hC : q * C + φ / (1 - η) = C := by
    rw [hq, hCdef, div_mul_div_comm, div_add_div _ _ (mul_pos h1η h2η).ne' h1η.ne',
      div_eq_div_iff (mul_pos (mul_pos h1η h2η) h1η).ne' h2η.ne']
    ring
  have hbound : ∀ k, ‖xs k - x‖ ≤ q ^ k * ‖xs 0 - x‖ + C := by
    intro k
    induction k with
    | zero =>
      have hC0 : 0 ≤ C := div_nonneg ((norm_nonneg _).trans (hf 0)) h2η.le
      rw [pow_zero, one_mul]
      linarith
    | succ k ih =>
      calc ‖xs (k + 1) - x‖ ≤ q * ‖xs k - x‖ + φ / (1 - η) := hstep k
        _ ≤ q * (q ^ k * ‖xs 0 - x‖ + C) + φ / (1 - η) := by gcongr
        _ = q ^ (k + 1) * ‖xs 0 - x‖ + C := by rw [pow_succ]; linear_combination hC
  have ht : Tendsto (fun k => q ^ k * ‖xs 0 - x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖xs 0 - x‖
  filter_upwards [ht.eventually_lt_const hε] with k hk
  linarith [hbound k]

/-! ### Band matrices and diagonal dominance -/

/-- A band matrix (`def:dls-band`) with the lower bandwidth `p` and the upper bandwidth `q`:
`a_{ij} = 0` whenever `i > j + p` or `j > i + q`. -/
@[book "def:dls-band"]
def DlsBand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : ℕ) : Prop :=
  ∀ i j : Fin n, (j.val + p < i.val ∨ i.val + q < j.val) → A i j = 0

/-- A tridiagonal matrix: a band matrix with `p = q = 1`. -/
def DlsTridiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  DlsBand A 1 1

/-- Strictly diagonally dominant by rows (`def:dls-diagonally-dominant`):
`|a_{ii}| > ∑_{j ≠ i} |a_{ij}|` for every `i`. -/
@[book "def:dls-diagonally-dominant"]
def DlsStrictDiagDom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, ∑ j ∈ univ.erase i, |A i j| < |A i i|

/-- Strictly diagonally dominant by columns: the transpose is strictly diagonally dominant by
rows. -/
def DlsStrictDiagDomCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  DlsStrictDiagDom Aᵀ

/-- The block that remains after one step of elimination with the pivot `a_{00}`:
`s_{ij} = a_{i+1,j+1} - a_{i+1,0} / a_{00} · a_{0,j+1}`. -/
noncomputable def dlsSchur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

/-- One step of elimination on a matrix that is strictly diagonally dominant by rows: if `A`
is strictly diagonally dominant by rows, the pivot `a_{00}` is not zero, the remaining block is
strictly diagonally dominant by rows, and its row sums `∑_j |s_{ij}|` are at most those of `A`.

Repeating the step, elimination without pivoting runs to the end. Every entry of every block is
at most its row sum, which is at most the row sum `∑_j |a_{ij}| < 2 |a_{ii}|` of `A`, so the
growth factor is at most `2` (`dls_diagonal_dominance_elim`). -/
theorem dls_diagonal_dominance {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : DlsStrictDiagDom A) :
    A 0 0 ≠ 0 ∧ DlsStrictDiagDom (dlsSchur A) ∧
      ∀ i, ∑ j, |dlsSchur A i j| ≤ ∑ j, |A i.succ j| := by
  have hrow : ∀ i, ∑ j, |A i j| - |A i i| < |A i i| := fun i => by
    have := hA i
    rwa [sum_erase_eq_sub (mem_univ i)] at this
  have h0 := hrow 0
  rw [Fin.sum_univ_succ] at h0
  have hR0 : 0 ≤ ∑ j : Fin n, |A 0 j.succ| := sum_nonneg fun j _ => abs_nonneg _
  have hp : A 0 0 ≠ 0 := by
    intro h
    rw [h, abs_zero] at h0
    linarith
  have hpabs : 0 < |A 0 0| := abs_pos.mpr hp
  have hr : ∀ i : Fin n, |A i.succ 0 / A 0 0| * |A 0 0| = |A i.succ 0| := fun i => by
    rw [abs_div, div_mul_cancel₀ _ hpabs.ne']
  have hrR : ∀ i : Fin n, |A i.succ 0 / A 0 0| * ∑ j : Fin n, |A 0 j.succ| ≤ |A i.succ 0| :=
    fun i => by
      rw [← hr i]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hterm : ∀ (i j : Fin n),
      |dlsSchur A i j| ≤ |A i.succ j.succ| + |A i.succ 0 / A 0 0| * |A 0 j.succ| := by
    intro i j
    rw [dlsSchur, ← abs_mul]
    exact abs_sub _ _
  refine ⟨hp, fun i => ?_, fun i => ?_⟩
  · have hsum : ∑ j ∈ univ.erase i, |dlsSchur A i j| ≤
        (∑ j : Fin n, |A i.succ j.succ| - |A i.succ i.succ|) +
          |A i.succ 0 / A 0 0| * (∑ j : Fin n, |A 0 j.succ| - |A 0 i.succ|) := by
      refine (sum_le_sum fun j _ => hterm i j).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, sum_erase_eq_sub (mem_univ i),
        sum_erase_eq_sub (mem_univ i)]
    have hdiag : |A i.succ i.succ| - |A i.succ 0 / A 0 0| * |A 0 i.succ| ≤ |dlsSchur A i i| := by
      rw [dlsSchur, ← abs_mul]
      exact abs_sub_abs_le_abs_sub _ _
    have hi := hrow i.succ
    rw [Fin.sum_univ_succ] at hi
    have := hrR i
    linarith
  · calc ∑ j, |dlsSchur A i j|
        ≤ ∑ j, (|A i.succ j.succ| + |A i.succ 0 / A 0 0| * |A 0 j.succ|) :=
          sum_le_sum fun j _ => hterm i j
      _ = ∑ j : Fin n, |A i.succ j.succ| + |A i.succ 0 / A 0 0| * ∑ j : Fin n, |A 0 j.succ| := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ ∑ j : Fin n, |A i.succ j.succ| + |A i.succ 0| := by linarith [hrR i]
      _ = ∑ j, |A i.succ j| := by rw [Fin.sum_univ_succ]; ring

/-- One step of elimination on a row `r` with the pivot row `p` and the pivot `p_k`: if `p` is
strictly diagonally dominant at `k`, the new row `r - (r_k / p_k) p` keeps strict diagonal
dominance at `i ≠ k`, and its sum of absolute values is at most that of `r`. -/
theorem dls_step_row {n : ℕ} {r p : Fin n → ℝ} {k i : Fin n} (hki : k ≠ i)
    (hp : ∑ j ∈ univ.erase k, |p j| < |p k|) :
    (∑ j ∈ univ.erase i, |r j| < |r i| →
      ∑ j ∈ univ.erase i, |r j - r k / p k * p j| < |r i - r k / p k * p i|) ∧
    ∑ j, |r j - r k / p k * p j| ≤ ∑ j, |r j| := by
  have hpk : 0 < |p k| := lt_of_le_of_lt (sum_nonneg fun _ _ => abs_nonneg _) hp
  have hzero : r k - r k / p k * p k = 0 := by
    rw [div_mul_cancel₀ _ (abs_pos.1 hpk), sub_self]
  have hlp : |r k / p k| * ∑ j ∈ univ.erase k, |p j| ≤ |r k| := by
    rw [abs_div, div_mul_eq_mul_div, div_le_iff₀ hpk]
    exact mul_le_mul_of_nonneg_left hp.le (abs_nonneg _)
  have hsum : ∀ s : Finset (Fin n), ∑ j ∈ s, |r j - r k / p k * p j| ≤
      ∑ j ∈ s, |r j| + |r k / p k| * ∑ j ∈ s, |p j| := fun s => by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← abs_mul]
    exact abs_sub _ _
  have hk : k ∈ univ.erase i := mem_erase.2 ⟨hki, mem_univ k⟩
  have hi : i ∈ univ.erase k := mem_erase.2 ⟨hki.symm, mem_univ i⟩
  constructor
  · intro hr
    have e1 := add_sum_erase (univ.erase i) (fun j => |r j - r k / p k * p j|) hk
    have e2 := add_sum_erase (univ.erase i) (fun j => |r j|) hk
    have e3 := add_sum_erase (univ.erase k) (fun j => |p j|) hi
    rw [erase_right_comm] at e3
    simp only [hzero, abs_zero, zero_add] at e1
    have e4 : |r k / p k| * |p i| + |r k / p k| * ∑ j ∈ (univ.erase i).erase k, |p j| =
        |r k / p k| * ∑ j ∈ univ.erase k, |p j| := by
      rw [← e3, mul_add]
    have h4 := hsum ((univ.erase i).erase k)
    have h5 : |r i| - |r k / p k| * |p i| ≤ |r i - r k / p k * p i| := by
      rw [← abs_mul]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  · have e1 := add_sum_erase univ (fun j => |r j - r k / p k * p j|) (mem_univ k)
    have e2 := add_sum_erase univ (fun j => |r j|) (mem_univ k)
    simp only [hzero, abs_zero, zero_add] at e1
    have h4 := hsum (univ.erase k)
    linarith

/-- Elimination without pivoting on a matrix that is strictly diagonally dominant by rows: after
`m` steps every row `i ≥ m` is still strictly diagonally dominant, and no row sum of absolute
values has grown. -/
theorem dlsElim_diagDom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : DlsStrictDiagDom A)
    (m : ℕ) :
    (∀ i : Fin n, m ≤ (i : ℕ) → ∑ j ∈ univ.erase i, |dlsElim A m i j| < |dlsElim A m i i|) ∧
      ∀ i, ∑ j, |dlsElim A m i j| ≤ ∑ j, |A i j| := by
  induction m with
  | zero => exact ⟨fun i _ => hA i, fun i => le_rfl⟩
  | succ m ih =>
    rw [dlsElim]
    split_ifs with h
    · have hp := ih.1 ⟨m, h⟩ le_rfl
      refine ⟨fun i hi => ?_, fun i => ?_⟩
      · have hki : (⟨m, h⟩ : Fin n) < i := by
          change m < (i : ℕ)
          omega
        simp only [dlsElimStep, ite_eq_left hki]
        exact (dls_step_row hki.ne hp).1 (ih.1 i (by omega))
      · by_cases hki : (⟨m, h⟩ : Fin n) < i
        · simp only [dlsElimStep, ite_eq_left hki]
          exact (dls_step_row hki.ne hp).2.trans (ih.2 i)
        · simp only [dlsElimStep, ite_eq_right hki]
          exact ih.2 i
    · exact ⟨fun i hi => ih.1 i (by omega), ih.2⟩

/-- Elimination on diagonally dominant matrices (`thm:dls-diagonal-dominance`): let `A` be
strictly diagonally dominant by rows. Then elimination without pivoting runs to the end, every
remaining block is strictly diagonally dominant by rows, and the growth factor satisfies
`ρ_n ≤ 2`.

In Lean: elimination runs to the end since every pivot `a^{(k)}_{kk}` is not zero. The remaining
block after `m` steps is made of the rows and columns from `m` on. -/
@[book "thm:dls-diagonal-dominance"]
theorem dls_diagonal_dominance_elim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DlsStrictDiagDom A) :
    (∀ (k : ℕ) (h : k < n), dlsElim A k ⟨k, h⟩ ⟨k, h⟩ ≠ 0) ∧
      (∀ (m : ℕ) (i : Fin n), m ≤ (i : ℕ) →
        ∑ j ∈ univ.filter (fun j : Fin n => m ≤ (j : ℕ) ∧ j ≠ i), |dlsElim A m i j| <
          |dlsElim A m i i|) ∧
      dlsGrowthFactor A ≤ 2 := by
  refine ⟨fun k h => ?_, fun m i hi => ?_, ?_⟩
  · have := (dlsElim_diagDom hA k).1 ⟨k, h⟩ le_rfl
    exact abs_pos.1 (lt_of_le_of_lt (sum_nonneg fun _ _ => abs_nonneg _) this)
  · refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun _ _ _ => abs_nonneg _) ((dlsElim_diagDom hA m).1 i hi)
    exact mem_erase.2 ⟨(mem_filter.1 hj).2.2, mem_univ j⟩
  · have hM : 0 ≤ ⨆ (i : Fin n) (j : Fin n), |A i j| :=
      Real.iSup_nonneg fun i => Real.iSup_nonneg fun _ => abs_nonneg _
    have hMA : ∀ i j, |A i j| ≤ ⨆ (i : Fin n) (j : Fin n), |A i j| := fun i j =>
      (le_ciSup (Finite.bddAbove_range (fun j => |A i j|)) j).trans
        (le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, |A i j|)) i)
    have hP : (0 : ℝ) ≤ 2 * ⨆ (i : Fin n) (j : Fin n), |A i j| := mul_nonneg zero_le_two hM
    rcases hM.eq_or_lt with h0 | hpos
    · rw [dlsGrowthFactor, ← h0, div_zero]
      exact zero_le_two
    · rw [dlsGrowthFactor, div_le_iff₀ hpos]
      refine Real.iSup_le (fun k => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) hP) hP) hP
      have h1 : |dlsElim A k i j| ≤ ∑ j', |dlsElim A k i j'| :=
        single_le_sum (f := fun j' => |dlsElim A k i j'|) (fun j' _ => abs_nonneg _) (mem_univ j)
      have h2 := (dlsElim_diagDom hA k).2 i
      have h3 := hA i
      rw [sum_erase_eq_sub (mem_univ i)] at h3
      linarith [hMA i i]

/-- The tridiagonal matrix with the subdiagonal `a`, the diagonal `b` and the superdiagonal
`c`: its row `i` is `a_i x_{i-1} + b_i x_i + c_i x_{i+1}`. The indices start at `0`. -/
def dlsTridiagMatrix (n : ℕ) (a b c : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (j : ℕ) = i then b i else if (j : ℕ) + 1 = i then a i else
    if (j : ℕ) = (i : ℕ) + 1 then c i else 0

/-- The pivots `u_0 = b_0`, `u_i = b_i - m_i c_{i-1}` of the Thomas algorithm, with the
multipliers `m_i = a_i / u_{i-1}`. -/
noncomputable def dlsThomasU (a b c : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | i + 1 => b (i + 1) - a (i + 1) / dlsThomasU a b c i * c i

/-- The forward sweep `y_0 = d_0`, `y_i = d_i - m_i y_{i-1}` of the Thomas algorithm. -/
noncomputable def dlsThomasY (a b c d : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0
  | i + 1 => d (i + 1) - a (i + 1) / dlsThomasU a b c i * dlsThomasY a b c d i

/-- A sum over `Fin n` of a term that is zero except at one index. -/
theorem dls_sum_fin_ite (n a : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) = a then f j else 0) = if a < n then f a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = a then f j else 0) n, sum_ite_eq']
  simp only [mem_range]

/-- The Thomas algorithm (`prop:dls-thomas`): if the pivots `u_i` are not zero, the vector `x`
of the back sweep `x_{n-1} = y_{n-1} / u_{n-1}`, `x_i = (y_i - c_i x_{i+1}) / u_i` solves the
tridiagonal system `A x = d`.

Partial: The count of `8n - 7` flops is left out. -/
@[book "prop:dls-thomas"]
theorem dls_thomas {n : ℕ} {a b c d x : ℕ → ℝ} (hu : ∀ i < n, dlsThomasU a b c i ≠ 0)
    (hlast : x (n - 1) = dlsThomasY a b c d (n - 1) / dlsThomasU a b c (n - 1))
    (hback : ∀ i, i + 1 < n →
      x i = (dlsThomasY a b c d i - c i * x (i + 1)) / dlsThomasU a b c i) :
    (dlsTridiagMatrix n a b c *ᵥ fun j : Fin n => x j) = fun i : Fin n => d i := by
  have key : ∀ i, i < n → dlsThomasU a b c i * x i +
      (if i + 1 < n then c i * x (i + 1) else 0) = dlsThomasY a b c d i := by
    intro i hi
    split_ifs with h
    · rw [hback i h, mul_div_assoc', mul_div_cancel_left₀ _ (hu i hi)]
      ring
    · have e : i = n - 1 := by omega
      rw [add_zero, e, hlast, mul_div_assoc', mul_div_cancel_left₀ _ (hu (n - 1) (by omega))]
  funext i
  obtain ⟨i, hi⟩ := i
  have hrow : ∀ j : Fin n, dlsTridiagMatrix n a b c ⟨i, hi⟩ j * x j =
      (if (j : ℕ) = i then b i * x j else 0) + (if (j : ℕ) + 1 = i then a i * x j else 0) +
        (if (j : ℕ) = i + 1 then c i * x j else 0) := by
    intro j
    simp only [dlsTridiagMatrix]
    split_ifs <;> first | omega | ring
  rw [mulVec, dotProduct, sum_congr rfl fun j _ => hrow j, sum_add_distrib, sum_add_distrib,
    dls_sum_fin_ite n i (fun j => b i * x j), dls_sum_fin_ite n (i + 1) (fun j => c i * x j),
    ite_eq_left hi]
  change _ = d i
  cases i with
  | zero =>
    have hz : ∑ j : Fin n, (if (j : ℕ) + 1 = 0 then a 0 * x j else 0) = 0 :=
      sum_eq_zero fun j _ => ite_eq_right (by omega)
    rw [hz, add_zero]
    exact key 0 hi
  | succ i =>
    have e : ∀ j : Fin n, (if (j : ℕ) + 1 = i + 1 then a (i + 1) * x j else 0) =
        if (j : ℕ) = i then a (i + 1) * x j else 0 := fun j => by
      simp only [Nat.add_right_cancel_iff]
    rw [sum_congr rfl fun j _ => e j, dls_sum_fin_ite n i (fun j => a (i + 1) * x j),
      ite_eq_left (show i < n by omega)]
    have k0 := key i (by omega)
    have k1 := key (i + 1) hi
    rw [ite_eq_left hi] at k0
    rw [dlsThomasU, dlsThomasY] at k1
    have hq : a (i + 1) / dlsThomasU a b c i * dlsThomasU a b c i = a (i + 1) :=
      div_mul_cancel₀ _ (hu i (by omega))
    linear_combination k1 + (a (i + 1) / dlsThomasU a b c i) * k0 - x i * hq

/-! ### Fill-in -/

/-- The fill-in (`def:dls-fill-in`) of a factorization `A = L U`: the entries `(i, j)` with
`a_{ij} = 0` and `l_{ij} ≠ 0` or `u_{ij} ≠ 0`. -/
@[book "def:dls-fill-in"]
def dlsFillIn {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {p | A p.1 p.2 = 0 ∧ (L p.1 p.2 ≠ 0 ∨ U p.1 p.2 ≠ 0)}

end Math3.C1
