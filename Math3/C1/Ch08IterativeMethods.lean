/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.Core
import Math3.C1.Ch07DirectMethods

/-!
# C1 Chapter 8: Iterative Methods for Linear Systems

The statements of Chapter 8 of C1 Numerical Analysis. The chapter defines the discrete
Laplacian of the model problem, splittings and their iteration, the Jacobi iteration with its
convergence for strictly diagonally dominant matrices, the Gauss-Seidel iteration and SOR, the
quadratic of a positive definite system, steepest descent, preconditioners and GMRES.

Of the eigenvalues of the discrete Laplacian `prop:itm-laplacian-eigen`, the eigenvectors of
`A_1` and `A_2`, and the order `0 < λ_1 < ... < λ_m`, are stated; that these are all the
eigenvalues, the positive definiteness, and the condition number are not stated.

These statements are not stated here: the convergence of a splitting
`thm:itm-splitting-converges`, Gauss-Seidel for positive definite matrices
`prop:itm-gauss-seidel-spd`, the rates on the model problem `prop:itm-model-rates`, Kahan's
bound `prop:itm-kahan-bound`, the Ostrowski-Reich theorem `thm:itm-ostrowski-reich`, the optimal
relaxation parameter `prop:itm-optimal-omega`,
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

/-! ### Eigenvalues of the model problem -/

/-- The sine vector `v_k` with the entries `(v_k)_j = sin (j k π h)`, `j = 1, ..., m`, and
`h = 1/(m + 1)`. The entry of index `j : Fin m` is `sin ((j + 1) k π h)`. -/
noncomputable def itmSineVec (m k : ℕ) : Fin m → ℝ :=
  fun j => Real.sin ((((j : ℕ) + 1 : ℕ) : ℝ) * (k * Real.pi / (m + 1)))

/-- The eigenvalue `λ_k = (4 / h²) sin² (k π h / 2)` of the discrete Laplacian. -/
noncomputable def itmLaplacianEig (m k : ℕ) : ℝ :=
  4 * ((m : ℝ) + 1) ^ 2 * Real.sin (k * Real.pi / (2 * (m + 1))) ^ 2

/-- A row of `A_1 v` for `v_j = V (j + 1)` with `V 0 = 0` and `V (m + 1) = 0`:
`(A_1 v)_i = (2 V(i + 1) - V i - V(i + 2)) / h²`. -/
theorem itmLaplacian1_mulVec {m : ℕ} {V : ℕ → ℝ} (h0 : V 0 = 0) (hm : V (m + 1) = 0)
    (i : Fin m) :
    (itmLaplacian1 m *ᵥ fun j => V ((j : ℕ) + 1)) i =
      ((m : ℝ) + 1) ^ 2 * (2 * V ((i : ℕ) + 1) - V i - V ((i : ℕ) + 2)) := by
  have hrow : ∀ j : Fin m, itmLaplacian1 m i j * V ((j : ℕ) + 1) =
      ((m : ℝ) + 1) ^ 2 * (2 * (if (j : ℕ) = i then V ((j : ℕ) + 1) else 0) -
        (if (j : ℕ) + 1 = i then V ((j : ℕ) + 1) else 0) -
        (if (j : ℕ) = (i : ℕ) + 1 then V ((j : ℕ) + 1) else 0)) := fun j => by
    simp only [itmLaplacian1, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  have hsum : ∀ a : ℕ,
      ∑ j : Fin m, (if (j : ℕ) = a then V ((j : ℕ) + 1) else 0) =
        if a < m then V (a + 1) else 0 := fun a =>
    calc ∑ j : Fin m, (if (j : ℕ) = a then V ((j : ℕ) + 1) else 0)
        = ∑ j ∈ range m, (if j = a then V (j + 1) else 0) :=
          Fin.sum_univ_eq_sum_range (fun j => if j = a then V (j + 1) else 0) m
      _ = if a < m then V (a + 1) else 0 := by
          rw [sum_ite_eq']
          simp only [mem_range]
  have h1 : ∑ j : Fin m, (if (j : ℕ) + 1 = i then V ((j : ℕ) + 1) else 0) = V i := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi, h0]
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
    · have e : ∀ j : Fin m, (if (j : ℕ) + 1 = i then V ((j : ℕ) + 1) else 0) =
          if (j : ℕ) = (i : ℕ) - 1 then V ((j : ℕ) + 1) else 0 := fun j => by
        by_cases hj : (j : ℕ) = (i : ℕ) - 1
        · rw [ite_eq_left (show (j : ℕ) + 1 = i by omega), ite_eq_left hj]
        · rw [ite_eq_right (show ¬((j : ℕ) + 1 = i) by omega), ite_eq_right hj]
      rw [sum_congr rfl fun j _ => e j, hsum ((i : ℕ) - 1),
        ite_eq_left (show (i : ℕ) - 1 < m by omega),
        Nat.sub_add_cancel (show 1 ≤ (i : ℕ) by omega)]
  have h2 : ∑ j : Fin m, (if (j : ℕ) = (i : ℕ) + 1 then V ((j : ℕ) + 1) else 0) =
      V ((i : ℕ) + 2) := by
    rw [hsum ((i : ℕ) + 1)]
    by_cases hi : (i : ℕ) + 1 < m
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, show (i : ℕ) + 2 = m + 1 by omega, hm]
  have h3 : ∑ j : Fin m, (if (j : ℕ) = i then V ((j : ℕ) + 1) else 0) = V ((i : ℕ) + 1) := by
    rw [hsum i, ite_eq_left i.isLt]
  rw [mulVec, dotProduct, sum_congr rfl fun j _ => hrow j, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, ← mul_sum, h1, h2, h3]

/-- The two-dimensional Laplacian on a product grid function `u_{(a, b)} = v_a w_b`:
`A_2 u = (A_1 v) w + v (A_1 w)`. -/
theorem itmLaplacian2_mulVec (m : ℕ) (v w : Fin m → ℝ) :
    itmLaplacian2 m *ᵥ (fun p => v p.1 * w p.2) =
      fun p => (itmLaplacian1 m *ᵥ v) p.1 * w p.2 + v p.1 * (itmLaplacian1 m *ᵥ w) p.2 := by
  funext p
  simp only [mulVec, dotProduct, itmLaplacian2, Fintype.sum_prod_type, add_mul,
    sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq,
    sum_ite_irrel, sum_const_zero, mem_univ, ↓reduceIte, sum_mul, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

/-- The sine identity behind the eigenvectors:
`2 sin(nθ) - sin((n - 1)θ) - sin((n + 1)θ) = 4 sin²(θ/2) sin(nθ)`. -/
theorem itm_sine_identity (n θ : ℝ) :
    2 * Real.sin (n * θ) - Real.sin ((n - 1) * θ) - Real.sin ((n + 1) * θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin (n * θ) := by
  have e1 : (n - 1) * θ = n * θ - θ := by ring
  have e2 : (n + 1) * θ = n * θ + θ := by ring
  have e3 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [e1, e2, Real.sin_sub, Real.sin_add, e3]
  ring

/-- The sine identity at the grid points `n + 1`. -/
theorem itm_sine_identity_nat (n : ℕ) (θ : ℝ) :
    2 * Real.sin (((n + 1 : ℕ) : ℝ) * θ) - Real.sin ((n : ℝ) * θ) -
        Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  have h := itm_sine_identity ((n : ℝ) + 1) θ
  have e1 : ((n : ℝ) + 1 - 1) * θ = n * θ := by ring
  have e2 : ((n : ℝ) + 1 + 1) * θ = ((n + 2 : ℕ) : ℝ) * θ := by
    rw [Nat.cast_add, Nat.cast_two]
    ring
  rw [e1, e2, ← Nat.cast_add_one] at h
  exact h

/-- The sine vectors are eigenvectors of `A_1`, for every `k`. -/
theorem itmLaplacian1_mulVec_sineVec (m k : ℕ) :
    itmLaplacian1 m *ᵥ itmSineVec m k = itmLaplacianEig m k • itmSineVec m k := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hθ : Real.sin (((m + 1 : ℕ) : ℝ) * (k * Real.pi / (m + 1))) = 0 := by
    rw [Nat.cast_add_one, mul_div_assoc', mul_div_cancel_left₀ _ hm1]
    exact Real.sin_nat_mul_pi k
  have heig : itmLaplacianEig m k =
      4 * ((m : ℝ) + 1) ^ 2 * Real.sin (k * Real.pi / (m + 1) / 2) ^ 2 := by
    rw [itmLaplacianEig, div_div, mul_comm ((m : ℝ) + 1) 2]
  funext i
  have key : (itmLaplacian1 m *ᵥ itmSineVec m k) i = ((m : ℝ) + 1) ^ 2 *
      (2 * Real.sin ((((i : ℕ) + 1 : ℕ) : ℝ) * (k * Real.pi / (m + 1))) -
        Real.sin (((i : ℕ) : ℝ) * (k * Real.pi / (m + 1))) -
        Real.sin ((((i : ℕ) + 2 : ℕ) : ℝ) * (k * Real.pi / (m + 1)))) :=
    itmLaplacian1_mulVec (V := fun n : ℕ => Real.sin ((n : ℝ) * (k * Real.pi / (m + 1))))
      (by simp) hθ i
  rw [key, itm_sine_identity_nat, Pi.smul_apply, smul_eq_mul, heig]
  simp only [itmSineVec]
  ring

/-- The eigenvalues of the discrete Laplacian (`prop:itm-laplacian-eigen`): for `1 ≤ k ≤ m`
the sine vector `v_k` is a nonzero vector with `A_1 v_k = λ_k v_k`, where
`λ_k = (4 / h²) sin² (k π h / 2)`; the eigenvalues increase, `0 < λ_1 < ... < λ_m`; and the
grid function `v_{kl}` with the values `(v_k)_a (v_l)_b` satisfies
`A_2 v_{kl} = (λ_k + λ_l) v_{kl}`.

Partial: That these are all the eigenvalues of `A_1` and of `A_2` is left out, and so is part 3:
that `A_1` and `A_2` are symmetric positive definite with the condition number
`κ_2 = cot² (π h / 2)`. -/
@[book "prop:itm-laplacian-eigen"]
theorem itm_laplacian_eigen (m : ℕ) :
    (∀ k, 1 ≤ k → k ≤ m → itmSineVec m k ≠ 0 ∧
      itmLaplacian1 m *ᵥ itmSineVec m k = itmLaplacianEig m k • itmSineVec m k) ∧
    0 < itmLaplacianEig m 1 ∧ StrictMonoOn (itmLaplacianEig m) (Set.Icc 1 m) ∧
    ∀ k l, itmLaplacian2 m *ᵥ (fun p => itmSineVec m k p.1 * itmSineVec m l p.2) =
      (itmLaplacianEig m k + itmLaplacianEig m l) •
        fun p => itmSineVec m k p.1 * itmSineVec m l p.2 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨fun k hk hkm => ⟨?_, itmLaplacian1_mulVec_sineVec m k⟩, ?_, ?_, fun k l => ?_⟩
  · have hpos : 0 < itmSineVec m k ⟨0, by omega⟩ := by
      change 0 < Real.sin ((((0 : ℕ) + 1 : ℕ) : ℝ) * (k * Real.pi / (m + 1)))
      rw [Nat.zero_add, Nat.cast_one, one_mul]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hk0 Real.pi_pos) hm) ?_
      rw [div_lt_iff₀ hm]
      nlinarith [Real.pi_pos]
    intro h
    rw [h, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  · have h2m : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have hs : 0 < Real.sin (Real.pi / (2 * (m + 1))) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos h2m) ?_
      rw [div_lt_iff₀ h2m]
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
    rw [itmLaplacianEig, Nat.cast_one, one_mul]
    exact mul_pos (by positivity) (pow_pos hs 2)
  · have h2m : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have hx : ∀ c : ℕ, c ≤ m →
        0 ≤ c * Real.pi / (2 * (m + 1)) ∧ c * Real.pi / (2 * (m + 1)) ≤ Real.pi / 2 := by
      intro c hc
      have hc' : (c : ℝ) ≤ m := by exact_mod_cast hc
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ h2m (show (0 : ℝ) < 2 by norm_num)]
      nlinarith [Real.pi_pos]
    intro a ha b hb hab
    have hxa := hx a ha.2
    have hxb := hx b hb.2
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hlt : (a : ℝ) * Real.pi / (2 * (m + 1)) < b * Real.pi / (2 * (m + 1)) := by
      gcongr
    have h0 : 0 ≤ Real.sin (a * Real.pi / (2 * (m + 1))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hxa.1 (by linarith [Real.pi_pos, hxa.2])
    have h1 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hxa.1], hxa.2⟩
      ⟨by linarith [Real.pi_pos, hxb.1], hxb.2⟩ hlt
    have hsq : Real.sin (a * Real.pi / (2 * (m + 1))) ^ 2 <
        Real.sin (b * Real.pi / (2 * (m + 1))) ^ 2 := by nlinarith
    unfold itmLaplacianEig
    exact mul_lt_mul_of_pos_left hsq (by positivity)
  · rw [itmLaplacian2_mulVec m (itmSineVec m k) (itmSineVec m l),
      itmLaplacian1_mulVec_sineVec m k, itmLaplacian1_mulVec_sineVec m l]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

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
