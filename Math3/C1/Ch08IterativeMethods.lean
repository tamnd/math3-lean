/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Math3.Core
import Math3.C1.Ch07DirectMethods

/-!
# C1 Chapter 8: Iterative Methods for Linear Systems

The statements of Chapter 8 of C1 Numerical Analysis. The chapter defines the discrete
Laplacian of the model problem, splittings and their iteration, the Jacobi iteration with its
convergence for strictly diagonally dominant matrices, the Gauss-Seidel iteration and SOR, the
quadratic of a positive definite system, steepest descent, preconditioners and GMRES.

These statements are not stated here: the eigenvalues of the discrete Laplacian
`prop:itm-laplacian-eigen`, the convergence of a splitting `thm:itm-splitting-converges`,
Gauss-Seidel for positive definite matrices `prop:itm-gauss-seidel-spd`, the rates on the model
problem `prop:itm-model-rates`, Kahan's bound `prop:itm-kahan-bound`, the Ostrowski-Reich
theorem `thm:itm-ostrowski-reich`, the optimal relaxation parameter `prop:itm-optimal-omega`,
the rate of steepest descent `thm:itm-descent-rate`, conjugate gradients and polynomials
`prop:itm-cg-polynomial`, `cor:itm-cg-distinct` and `thm:itm-cg-chebyshev`, and preconditioned
conjugate gradients `prop:itm-pcg`.
-/

namespace Math3.C1

open Finset Matrix Filter Topology

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-! ### The model problem -/

/-- The one-dimensional discrete Laplacian (`def:itm-discrete-laplacian`) of order `m`, with
`h = 1/(m + 1)`: `2/h²` on the diagonal and `-1/h²` next to it. -/
@[book "def:itm-discrete-laplacian"]
noncomputable def itmLaplacian1 (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0) *
    ((m : ℝ) + 1) ^ 2

/-- The two-dimensional discrete Laplacian on the grid values `u_{ij}`, `1 ≤ i, j ≤ m`: the
Kronecker sum `A_1 ⊗ I + I ⊗ A_1`. Its row `(i, j)` has `4/h²` at `(i, j)` and `-1/h²` at the
four neighbours of `(i, j)` in the grid, which is the five point formula with zero boundary
values. -/
noncomputable def itmLaplacian2 (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  fun p q => itmLaplacian1 m p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
    (if p.1 = q.1 then 1 else 0) * itmLaplacian1 m p.2 q.2

/-! ### Splittings -/

/-- A splitting (`def:itm-splitting`) of a square matrix `A`: `A = M - N` with `M`
invertible. -/
@[book "def:itm-splitting"]
structure ItmSplitting {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) where
  /-- The part that the iteration inverts. -/
  M : Matrix (Fin n) (Fin n) ℝ
  /-- The rest, `M - A`. -/
  N : Matrix (Fin n) (Fin n) ℝ
  eq : A = M - N
  isUnit : IsUnit M.det

namespace ItmSplitting

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- One step of the iteration of a splitting: `x_{k+1} = x_k + M⁻¹ (b - A x_k)`. -/
noncomputable def step (S : ItmSplitting A) (b x : Fin n → ℝ) : Fin n → ℝ :=
  x + S.M⁻¹ *ᵥ (b - A *ᵥ x)

/-- The iteration matrix `G = M⁻¹ N` of a splitting. -/
noncomputable def iterMatrix (S : ItmSplitting A) : Matrix (Fin n) (Fin n) ℝ :=
  S.M⁻¹ * S.N

/-- The step solves `M x_{k+1} = N x_k + b`. -/
theorem M_mulVec_step (S : ItmSplitting A) (b x : Fin n → ℝ) :
    S.M *ᵥ S.step b x = S.N *ᵥ x + b := by
  have hAx : A *ᵥ x = (S.M - S.N) *ᵥ x := congrArg (· *ᵥ x) S.eq
  rw [step, mulVec_add, mulVec_mulVec, mul_nonsing_inv _ S.isUnit, one_mulVec, hAx,
    sub_mulVec]
  abel

/-- The iteration matrix is `I - M⁻¹ A`. -/
theorem iterMatrix_eq (S : ItmSplitting A) : S.iterMatrix = 1 - S.M⁻¹ * A := by
  have hMA : S.M⁻¹ * A = S.M⁻¹ * (S.M - S.N) := congrArg (S.M⁻¹ * ·) S.eq
  rw [iterMatrix, hMA, mul_sub, nonsing_inv_mul _ S.isUnit, sub_sub_cancel]

end ItmSplitting

/-! ### Jacobi, Gauss-Seidel and SOR -/

/-- The Jacobi iteration (`def:itm-jacobi`):
`(x_{k+1})_i = (b_i - ∑_{j ≠ i} a_{ij} (x_k)_j) / a_{ii}`. -/
@[book "def:itm-jacobi"]
noncomputable def itmJacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => (b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i

/-- The iteration matrix of Jacobi, `G_J = D⁻¹ (L + U) = I - D⁻¹ A`. -/
noncomputable def itmJacobiMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else -(A i j / A i i)

/-- The error of a Jacobi step is `G_J` times the error before it. -/
theorem itmJacobi_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, A i i ≠ 0)
    {b xs : Fin n → ℝ} (hxs : A *ᵥ xs = b) (x : Fin n → ℝ) :
    itmJacobi A b x - xs = itmJacobiMatrix A *ᵥ (x - xs) := by
  funext i
  have hb : b i = A i i * xs i + ∑ j ∈ univ.erase i, A i j * xs j := by
    rw [← hxs, mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
  have hG : (itmJacobiMatrix A *ᵥ (x - xs)) i =
      ∑ j ∈ univ.erase i, -(A i j / A i i) * (x j - xs j) := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
    have h0 : itmJacobiMatrix A i i = 0 := by simp [itmJacobiMatrix]
    rw [h0, zero_mul, zero_add]
    refine sum_congr rfl fun j hj => ?_
    simp [itmJacobiMatrix, Ne.symm (ne_of_mem_erase hj)]
  have hs : ∑ j ∈ univ.erase i, -(A i j / A i i) * (x j - xs j) =
      (∑ j ∈ univ.erase i, A i j * xs j - ∑ j ∈ univ.erase i, A i j * x j) / A i i := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [Pi.sub_apply, hG, hs, itmJacobi, hb, add_sub_assoc, add_div,
    mul_div_cancel_left₀ _ (hd i)]
  ring

/-- Jacobi converges for strictly diagonally dominant matrices (`thm:itm-jacobi-dominant`): if
`A` is strictly diagonally dominant by rows, then `‖G_J‖_∞ < 1`, the errors satisfy
`‖e_k‖_∞ ≤ ‖G_J‖_∞^k ‖e_0‖_∞`, and the iteration converges for every start. -/
@[book "thm:itm-jacobi-dominant"]
theorem itm_jacobi_dominant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : DlsStrictDiagDom A)
    {b xs : Fin n → ℝ} (hxs : A *ᵥ xs = b) (x₀ : Fin n → ℝ) :
    ‖itmJacobiMatrix A‖ < 1 ∧
      (∀ k, ‖(itmJacobi A b)^[k] x₀ - xs‖ ≤ ‖itmJacobiMatrix A‖ ^ k * ‖x₀ - xs‖) ∧
      Tendsto (fun k => (itmJacobi A b)^[k] x₀) atTop (𝓝 xs) := by
  have hpos : ∀ i, 0 < |A i i| := fun i =>
    lt_of_le_of_lt (sum_nonneg fun j _ => abs_nonneg _) (hA i)
  have hd : ∀ i, A i i ≠ 0 := fun i => abs_pos.mp (hpos i)
  have hrow : ∀ i, ∑ j, |itmJacobiMatrix A i j| < 1 := by
    intro i
    have hs : ∑ j ∈ univ.erase i, |itmJacobiMatrix A i j| =
        (∑ j ∈ univ.erase i, |A i j|) / |A i i| := by
      rw [sum_div]
      refine sum_congr rfl fun j hj => ?_
      simp [itmJacobiMatrix, Ne.symm (ne_of_mem_erase hj), abs_div]
    have h0 : itmJacobiMatrix A i i = 0 := by simp [itmJacobiMatrix]
    rw [← add_sum_erase _ _ (mem_univ i), h0, abs_zero, zero_add, hs, div_lt_one (hpos i)]
    exact hA i
  have hG : ‖itmJacobiMatrix A‖ < 1 := by
    rw [linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff (by simp)]
    intro i _
    rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
    simpa [Real.norm_eq_abs] using hrow i
  have hbound : ∀ k, ‖(itmJacobi A b)^[k] x₀ - xs‖ ≤ ‖itmJacobiMatrix A‖ ^ k * ‖x₀ - xs‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', itmJacobi_sub hd hxs, pow_succ]
      calc ‖itmJacobiMatrix A *ᵥ ((itmJacobi A b)^[k] x₀ - xs)‖
          ≤ ‖itmJacobiMatrix A‖ * ‖(itmJacobi A b)^[k] x₀ - xs‖ := linfty_opNorm_mulVec _ _
        _ ≤ ‖itmJacobiMatrix A‖ * (‖itmJacobiMatrix A‖ ^ k * ‖x₀ - xs‖) := by gcongr
        _ = ‖itmJacobiMatrix A‖ ^ k * ‖itmJacobiMatrix A‖ * ‖x₀ - xs‖ := by ring
  refine ⟨hG, hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun k => ‖itmJacobiMatrix A‖ ^ k * ‖x₀ - xs‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hG).mul_const ‖x₀ - xs‖
  exact squeeze_zero (fun k => norm_nonneg _) hbound ht

/-- The value that the equation `i` gives for `x_i` from the current values of the others:
`(b_i - ∑_{j ≠ i} a_{ij} y_j) / a_{ii}`. -/
noncomputable def itmRowSolve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i

/-- The Gauss-Seidel iteration (`def:itm-gauss-seidel`): one sweep goes through
`i = 1, ..., n` in turn and puts the value of equation `i` in place, so it uses the new values
`(x_{k+1})_j` for `j < i` and the old values `(x_k)_j` for `j > i`. -/
@[book "def:itm-gauss-seidel"]
noncomputable def itmGaussSeidel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    Fin n → ℝ :=
  (List.finRange n).foldl (fun y i => Function.update y i (itmRowSolve A b y i)) x

/-- Successive over-relaxation (`def:itm-sor`) with the parameter `ω`: the sweep of
Gauss-Seidel, where each new value is `(x_k)_i + ω (x̃_i - (x_k)_i)`. -/
@[book "def:itm-sor"]
noncomputable def itmSor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (b x : Fin n → ℝ) :
    Fin n → ℝ :=
  (List.finRange n).foldl
    (fun y i => Function.update y i (y i + ω * (itmRowSolve A b y i - y i))) x

/-! ### Descent methods -/

/-- The quadratic `f(y) = (1/2) yᵀ A y - bᵀ y` of the system `A x = b`. -/
noncomputable def itmQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : ℝ :=
  1 / 2 * (y ⬝ᵥ A *ᵥ y) - b ⬝ᵥ y

/-- The quadratic of a positive definite system (`prop:itm-quadratic`): if `A` is positive
definite and `A x* = b`, then `f(y) - f(x*) = (1/2) ‖y - x*‖_A²`, the derivative of `f` at `y`
in the direction `v` is `(A y - b)ᵀ v`, so that `∇f(y) = A y - b = -r(y)`, and `x*` is the
unique minimum of `f`. -/
@[book "prop:itm-quadratic"]
theorem itm_quadratic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b xs : Fin n → ℝ} (hxs : A *ᵥ xs = b) :
    (∀ y, itmQuad A b y - itmQuad A b xs = 1 / 2 * ((y - xs) ⬝ᵥ A *ᵥ (y - xs))) ∧
    (∀ y v, HasDerivAt (fun t : ℝ => itmQuad A b (y + t • v)) ((A *ᵥ y - b) ⬝ᵥ v) 0) ∧
    ∀ y, y ≠ xs → itmQuad A b xs < itmQuad A b y := by
  have hsymm : A.IsSymm := by
    have h1 : Aᴴ = A := hA.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hval : ∀ y, itmQuad A b y - itmQuad A b xs = 1 / 2 * ((y - xs) ⬝ᵥ A *ᵥ (y - xs)) := by
    intro y
    simp only [itmQuad, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hsymm.dotProduct_mulVec_comm (x := xs) (y := y), hxs, dotProduct_comm b y,
      dotProduct_comm b xs]
    ring
  refine ⟨hval, fun y v => ?_, fun y hy => ?_⟩
  · have he : (fun t : ℝ => itmQuad A b (y + t • v)) =
        fun t => itmQuad A b y + t * ((A *ᵥ y - b) ⬝ᵥ v) + t ^ 2 * (1 / 2 * (v ⬝ᵥ A *ᵥ v)) := by
      funext t
      simp only [itmQuad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, sub_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (A *ᵥ y) v, hsymm.dotProduct_mulVec_comm (x := v) (y := y),
        dotProduct_comm b v]
      ring
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => t * ((A *ᵥ y - b) ⬝ᵥ v)) (1 * ((A *ᵥ y - b) ⬝ᵥ v)) 0 :=
      HasDerivAt.mul_const (hasDerivAt_id' 0) _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 / 2 * (v ⬝ᵥ A *ᵥ v)))
        (((2 : ℕ) : ℝ) * 0 ^ (2 - 1) * (1 / 2 * (v ⬝ᵥ A *ᵥ v))) 0 :=
      HasDerivAt.mul_const (hasDerivAt_pow 2 0) _
    have h3 := HasDerivAt.add (HasDerivAt.const_add (itmQuad A b y) h1) h2
    exact HasDerivAt.congr_deriv h3 (by norm_num)
  · have hp := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hy)
    rw [star_trivial] at hp
    linarith [hval y]

/-- Steepest descent for a linear system (`def:itm-steepest-descent`):
`r_k = b - A x_k`, `α_k = r_kᵀ r_k / r_kᵀ A r_k` and `x_{k+1} = x_k + α_k r_k`. -/
@[book "def:itm-steepest-descent"]
noncomputable def itmSteepest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    let x := itmSteepest A b x₀ k
    let r := b - A *ᵥ x
    x + ((r ⬝ᵥ r) / (r ⬝ᵥ A *ᵥ r)) • r

/-! ### Preconditioning and GMRES -/

/-- A preconditioner (`def:itm-preconditioner`) for a positive definite `A`: a positive definite
`M`. The book asks in addition that systems `M z = r` are cheap to solve and that the
eigenvalues of `M⁻¹ A` are clustered; these are aims, not conditions, and Lean does not
state them. -/
@[book "def:itm-preconditioner"]
def ItmPreconditioner {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.PosDef ∧ M.PosDef

/-- The Krylov subspace `𝒦_k(A, b) = span {b, A b, ..., A^{k-1} b}`. -/
def itmKrylov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin k => (A ^ (i : ℕ)) *ᵥ b)

/-- GMRES (`def:itm-gmres`): `x` is the iterate `x_k` of GMRES when it lies in `𝒦_k(A, b)` and
has the smallest residual there. The residual is measured by `‖r‖₂² = r ⬝ᵥ r`. -/
@[book "def:itm-gmres"]
def ItmGmres {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    Prop :=
  x ∈ itmKrylov A b k ∧
    ∀ y ∈ itmKrylov A b k, (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)

end Math3.C1
