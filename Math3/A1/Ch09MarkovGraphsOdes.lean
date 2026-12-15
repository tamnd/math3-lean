/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Module
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Math3.A1.Ch03Matrices
import Math3.A1.Ch08Eigenvalues

/-!
# A1 Chapter 9: Markov matrices, graphs and differential equations

This module states and proves the results of Chapter 9 of the volume A1. Square matrices are
`Matrix (Fin n) (Fin n) ℝ`; complex eigenvalues of a real matrix `A` are the eigenvalues of
`A.map (↑)`, its copy over `ℂ`.

* `IsProbVector x` and `IsMarkovMatrix P`: probability vectors and stochastic matrices, the
  latter Mathlib's `Matrix.colStochastic`. A stochastic matrix has the eigenvalue 1 and
  no eigenvalue of size more than 1. A stochastic matrix with positive entries has one steady
  state, and its chain converges to it (Perron). The Google matrix `pageRankMatrix M α`.
* `graphIncidence o` and `graphLaplacian G`: the incidence matrix of an oriented graph and the
  Laplacian `D - A`, which is Mathlib's `SimpleGraph.lapMatrix`. `L = BᵀB`, the quadratic form of
  `L`, and the null space of `L` from the connected components.
* `IsOdeSolution A x` says `x' = A x`. The scalar equation, solutions from eigenvectors, the
  rotation-scaling system, the matrix exponential `matrixExp A`, which is Mathlib's
  `NormedSpace.exp`, and the solution `e^(tA) x₀` of `x' = A x`.
* `IsStableOde A` and `IsStableIter A`: stability of `x' = A x` and of `u (k + 1) = A u k`, read
  off from the eigenvalues, and the trace and determinant test for `2 × 2` systems.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset Filter Topology

namespace Math3.A1

variable {n : ℕ}

/-! ### Stochastic matrices -/

/-- A probability vector is a vector in `ℝⁿ` whose entries are at least 0 and add up to 1. -/
@[book "def:stochastic-matrix"]
def IsProbVector (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- A stochastic matrix, or Markov matrix, is an `n × n` matrix `P` whose columns are probability
vectors: `p_ij ≥ 0` for all `i, j`, and `p_1j + ... + p_nj = 1` for each `j`. -/
@[book "def:stochastic-matrix"]
def IsMarkovMatrix (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ j, ∑ i, P i j = 1

/-- The stochastic matrices of the book are Mathlib's column stochastic matrices. -/
theorem isMarkovMatrix_iff_mem_colStochastic (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovMatrix P ↔ P ∈ colStochastic ℝ (Fin n) :=
  mem_colStochastic_iff_sum.symm

/-- If `P` is a stochastic matrix and `x` is a probability vector, then `P x` is a probability
vector. The product of two stochastic matrices is stochastic, so each power `P^k` is
stochastic. -/
@[book "prop:mk-probability"]
theorem markov_probability {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) :
    (∀ x, IsProbVector x → IsProbVector (P *ᵥ x)) ∧
      (∀ Q, IsMarkovMatrix Q → IsMarkovMatrix (P * Q)) ∧ ∀ k : ℕ, IsMarkovMatrix (P ^ k) := by
  rw [isMarkovMatrix_iff_mem_colStochastic] at hP
  refine ⟨fun x hx => ⟨fun i => ?_, ?_⟩, fun Q hQ => ?_, fun k => ?_⟩
  · change 0 ≤ ∑ j, P i j * x j
    exact sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_colStochastic hP) (hx.1 j)
  · rw [sum_mulVec_of_mem_colStochastic hP, hx.2]
  · rw [isMarkovMatrix_iff_mem_colStochastic] at hQ ⊢
    exact Submonoid.mul_mem _ hP hQ
  · rw [isMarkovMatrix_iff_mem_colStochastic]
    exact Submonoid.pow_mem _ hP k

/-- The entries of `B v` have a total size at most `s` times that of `v` when each column of `B`
has a total size at most `s`. -/
theorem markov_sum_norm_mulVec_le {𝕜 : Type*} [NormedRing 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜)
    {s : ℝ} (hs : ∀ j, ∑ i, ‖B i j‖ ≤ s) (v : Fin n → 𝕜) :
    ∑ i, ‖(B *ᵥ v) i‖ ≤ s * ∑ j, ‖v j‖ :=
  calc ∑ i, ‖(B *ᵥ v) i‖ ≤ ∑ i, ∑ j, ‖B i j‖ * ‖v j‖ := by
        gcongr with i
        change ‖∑ j, B i j * v j‖ ≤ _
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_mul_le _ _)
    _ = ∑ j, (∑ i, ‖B i j‖) * ‖v j‖ := by rw [sum_comm]; simp [sum_mul]
    _ ≤ ∑ j, s * ‖v j‖ := by gcongr with j; exact hs j
    _ = s * ∑ j, ‖v j‖ := by rw [mul_sum]

/-- The copy over `ℂ` of a real matrix acts on real vectors as the real matrix does. -/
theorem markov_map_ofReal_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    A.map (↑) *ᵥ (fun j => (w j : ℂ)) = fun i => ((A *ᵥ w) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

/-- Each column of a stochastic matrix, seen over `ℂ`, has total size 1. -/
theorem markov_sum_norm_col {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) (j : Fin n) :
    ∑ i, ‖(P.map ((↑) : ℝ → ℂ)) i j‖ = 1 := by
  simp only [map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.1 _ j)]
  exact hP.2 j

/-- A stochastic matrix keeps the sum of the entries. -/
theorem markov_sum_mulVec {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P)
    (v : Fin n → ℂ) : ∑ i, (P.map ((↑) : ℝ → ℂ) *ᵥ v) i = ∑ i, v i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, hP.2 j, Complex.ofReal_one, one_mul]

/-- If each entry of a stochastic matrix `P` is at least `δ`, then on the vectors with entry sum
0 the matrix `P` shrinks the total size by the factor `1 - n δ`. -/
theorem markov_contraction {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) {δ : ℝ}
    (hδ : ∀ i j, δ ≤ P i j) (v : Fin n → ℂ) (hv : ∑ i, v i = 0) :
    ∑ i, ‖(P.map ((↑) : ℝ → ℂ) *ᵥ v) i‖ ≤ (1 - n * δ) * ∑ i, ‖v i‖ := by
  set B : Matrix (Fin n) (Fin n) ℂ := of fun i j => ((P i j - δ : ℝ) : ℂ)
  have hB : P.map ((↑) : ℝ → ℂ) *ᵥ v = B *ᵥ v := by
    funext i
    simp only [mulVec, dotProduct, map_apply, B, of_apply, Complex.ofReal_sub, sub_mul,
      sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero]
  rw [hB]
  refine markov_sum_norm_mulVec_le B (fun j => le_of_eq ?_) v
  simp only [B, of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hδ _ j)), sum_sub_distrib, hP.2 j, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The real form of `markov_contraction`. -/
theorem markov_contraction_real {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) {δ : ℝ}
    (hδ : ∀ i j, δ ≤ P i j) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, |(P *ᵥ v) i| ≤ (1 - n * δ) * ∑ i, |v i| := by
  have h := markov_contraction hP hδ (fun i => (v i : ℂ)) (by exact_mod_cast hv)
  rw [markov_map_ofReal_mulVec] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- The total size of a nonzero vector is positive. -/
theorem markov_sum_norm_pos {𝕜 : Type*} [NormedAddCommGroup 𝕜] {v : Fin n → 𝕜} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun j _ => norm_nonneg _) ⟨i, mem_univ _, norm_pos_iff.mpr hi⟩

/-- Let `P` be an `n × n` stochastic matrix. Then 1 is an eigenvalue of `P`, and each eigenvalue
`λ` of `P`, real or complex, has `|λ| ≤ 1`.

In Lean: the complex eigenvalues of `P` are the eigenvalues of `P.map (↑)`, and `n ≥ 1`. -/
@[book "thm:stochastic-eigenvalue"]
theorem stochastic_eigenvalue [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P) :
    IsEigenvalue P 1 ∧ ∀ c : ℂ, IsEigenvalue (P.map (↑)) c → ‖c‖ ≤ 1 := by
  refine ⟨?_, fun c ⟨v, hv, hcv⟩ => ?_⟩
  · have h1 : (1 : Fin n → ℝ) ᵥ* (P - 1) = 0 := by
      rw [vecMul_sub, one_vecMul_of_mem_colStochastic
        ((isMarkovMatrix_iff_mem_colStochastic P).mp hP), vecMul_one, sub_self]
    have hdet : (P - 1).det = 0 :=
      exists_vecMul_eq_zero_iff.mp ⟨1, fun h => one_ne_zero (congrFun h 0), h1⟩
    obtain ⟨v, hv, hPv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hPv
    rw [hPv, one_smul]
  · have h := markov_sum_norm_mulVec_le _ (fun j => (markov_sum_norm_col hP j).le) v
    simp only [hcv, Pi.smul_apply, smul_eq_mul, norm_mul, ← mul_sum] at h
    exact le_of_mul_le_mul_right h (markov_sum_norm_pos hv)

/-- A steady state of a stochastic matrix `P` is a probability vector `q` with `P q = q`. -/
@[book "def:steady-state"]
def IsSteadyState (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Prop :=
  IsProbVector q ∧ P *ᵥ q = q

/-- A stochastic matrix `P` is regular if some power `P^m` has all its entries positive. Its
Markov chain is then a regular chain. -/
@[book "def:regular-chain"]
def IsRegularChain (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMarkovMatrix P ∧ ∃ m : ℕ, ∀ i j, 0 < (P ^ m) i j

/-- The algebraic multiplicity of `c` equals the geometric one when `(A - c I)² y = 0` forces
`(A - c I) y = 0`. -/
theorem algMult_eq_geomMult_of_ker_sq {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (c : K) (h : ∀ y, (A - c • 1) *ᵥ ((A - c • 1) *ᵥ y) = 0 → (A - c • 1) *ᵥ y = 0) :
    algMult A c = geomMult A c := by
  set N := A - c • (1 : Matrix (Fin n) (Fin n) K)
  have hpow : ∀ k y, (N ^ (k + 1)) *ᵥ y = 0 → N *ᵥ y = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      rw [pow_succ, ← mulVec_mulVec] at hy
      exact h y (ih _ hy)
  have key : Module.End.maxGenEigenspace (toLin' A) c = Module.End.eigenspace (toLin' A) c := by
    refine le_antisymm (fun x hx => ?_) Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    have hN : toLin' A - c • 1 = toLin' N := by
      rw [map_sub, map_smul, toLin'_one]
      rfl
    rw [hN, ← toLin'_pow, toLin'_apply] at hk
    rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    have hx0 : N *ᵥ x = 0 := by
      rcases k with _ | k
      · simp only [pow_zero, one_mulVec] at hk
        rw [hk, mulVec_zero]
      · exact hpow k x hk
    simpa [N, sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] using hx0
  rw [algMult, geomMult, eigenspace_eq, ← key, LinearMap.finrank_maxGenEigenspace_eq,
    charPoly_eq_charpoly, charpoly_toLin']

/-- Let `P` be a stochastic matrix whose entries are all positive. Then:

1. `P` has exactly one steady state `q`, and all the entries of `q` are positive;
2. each eigenvalue `λ ≠ 1` of `P` has `|λ| < 1`, and the eigenvalue 1 has algebraic multiplicity
   1;
3. for each probability vector `x`, the vectors `P^k x` converge to `q` as `k → ∞`.

In Lean: `n ≥ 1`, and the complex eigenvalues of `P` are those of `P.map (↑)`. -/
@[book "thm:perron-positive"]
theorem perron_positive [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkovMatrix P)
    (hpos : ∀ i j, 0 < P i j) :
    ∃ q, (IsSteadyState P q ∧ (∀ i, 0 < q i) ∧ ∀ q', IsSteadyState P q' → q' = q) ∧
      ((∀ c : ℂ, IsEigenvalue (P.map (↑)) c → c ≠ 1 → ‖c‖ < 1) ∧ algMult P 1 = 1) ∧
      ∀ x, IsProbVector x → Tendsto (fun k : ℕ => (P ^ k) *ᵥ x) atTop (𝓝 q) := by
  -- the smallest entry `δ` and the factor `r = 1 - n δ`
  obtain ⟨⟨i₀, j₀⟩, hmin⟩ := Finite.exists_min (fun p : Fin n × Fin n => P p.1 p.2)
  set δ := P i₀ j₀
  have hδ : ∀ i j, δ ≤ P i j := fun i j => hmin (i, j)
  have hδpos : 0 < δ := hpos i₀ j₀
  set r : ℝ := 1 - n * δ
  have hr0 : 0 ≤ r := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => hδ i j₀
    rw [hP.2 j₀, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [r]
    linarith
  have hr1 : r < 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [r]
    nlinarith
  have hcontr := markov_contraction_real hP hδ
  -- a fixed vector with entry sum 0 is 0
  have hfix0 : ∀ v : Fin n → ℝ, P *ᵥ v = v → ∑ i, v i = 0 → v = 0 := by
    intro v hPv hv
    by_contra hne
    have h := hcontr v hv
    rw [hPv] at h
    have h1 := markov_sum_norm_pos hne
    simp only [Real.norm_eq_abs] at h1
    have hn : (0 : ℝ) < n * δ :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) hδpos
    nlinarith [mul_pos hn h1]
  have hsum : ∀ v : Fin n → ℝ, ∑ i, (P *ᵥ v) i = ∑ i, v i := fun v =>
    sum_mulVec_of_mem_colStochastic ((isMarkovMatrix_iff_mem_colStochastic P).mp hP)
  -- a fixed vector with entry sum 1
  obtain ⟨v₀, hv₀, hPv₀⟩ := (stochastic_eigenvalue hP).1
  rw [one_smul] at hPv₀
  have hs₀ : ∑ i, v₀ i ≠ 0 := fun h => hv₀ (hfix0 v₀ hPv₀ h)
  set q := (∑ i, v₀ i)⁻¹ • v₀
  have hPq : P *ᵥ q = q := by rw [mulVec_smul, hPv₀]
  have hq1 : ∑ i, q i = 1 := by
    simp only [q, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs₀]
  have hfix : ∀ v, P *ᵥ v = v → v = (∑ i, v i) • q := by
    intro v hv
    have h := hfix0 (v - (∑ i, v i) • q) (by rw [mulVec_sub, mulVec_smul, hv, hPq])
      (by simp [sum_sub_distrib, ← mul_sum, hq1])
    exact sub_eq_zero.mp h
  -- the entries of `q` are at least 0
  set a : Fin n → ℝ := fun i => |q i|
  have hPa : P *ᵥ a = a := by
    have hle : ∀ i, a i ≤ (P *ᵥ a) i := by
      intro i
      calc a i = |(P *ᵥ q) i| := by rw [hPq]
        _ = |∑ j, P i j * q j| := rfl
        _ ≤ ∑ j, |P i j * q j| := abs_sum_le_sum_abs _ _
        _ = (P *ᵥ a) i := by
          simp only [mulVec, dotProduct, a, abs_mul, abs_of_nonneg (hP.1 i _)]
    have h0 : ∑ i, ((P *ᵥ a) i - a i) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
    rw [sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)] at h0
    exact funext fun i => sub_eq_zero.mp (h0 i (mem_univ i))
  have ha1 : 1 ≤ ∑ i, a i := by
    rw [← hq1]
    exact (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
  have hq0 : ∀ i, 0 ≤ q i := by
    intro i
    have h := congrFun (hfix a hPa) i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have : 0 ≤ a i := abs_nonneg _
    nlinarith
  have hqpos : ∀ i, 0 < q i := by
    intro i
    rw [← hPq]
    calc (0 : ℝ) < δ := hδpos
      _ = ∑ j, δ * q j := by rw [← mul_sum, hq1, mul_one]
      _ ≤ (P *ᵥ q) i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ i j) (hq0 j)
  refine ⟨q, ⟨⟨⟨hq0, hq1⟩, hPq⟩, hqpos, fun q' hq' => ?_⟩, ⟨fun c ⟨v, hv, hcv⟩ hc1 => ?_, ?_⟩,
    fun x hx => ?_⟩
  · rw [hfix q' hq'.2, hq'.1.2, one_smul]
  · -- the eigenvalues `λ ≠ 1`
    have hs : ∑ i, v i = 0 := by
      have h := markov_sum_mulVec hP v
      rw [hcv] at h
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
      have h' : (c - 1) * ∑ i, v i = 0 := by rw [sub_mul, h, one_mul, sub_self]
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc1)
    have h := markov_contraction hP hδ v hs
    simp only [hcv, Pi.smul_apply, smul_eq_mul, norm_mul, ← mul_sum] at h
    exact lt_of_le_of_lt (le_of_mul_le_mul_right h (markov_sum_norm_pos hv)) hr1
  · -- the algebraic multiplicity of 1
    rw [algMult_eq_geomMult_of_ker_sq]
    · have hE : eigenspace P 1 = Submodule.span ℝ {q} := by
        ext v
        rw [mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
        constructor
        · exact fun h => ⟨_, (hfix v h).symm⟩
        · rintro ⟨b, rfl⟩
          rw [mulVec_smul, hPq]
      have hq : q ≠ 0 := fun h => by simp [h] at hq1
      rw [geomMult, hE, finrank_span_singleton hq]
    · intro y hy
      simp only [one_smul] at hy ⊢
      apply hfix0
      · rw [sub_mulVec, one_mulVec, sub_eq_zero] at hy
        exact hy
      · rw [sub_mulVec, one_mulVec]
        simp [sum_sub_distrib, hsum]
  · -- the convergence
    set d := x - q
    have hd : ∑ i, d i = 0 := by simp [d, sum_sub_distrib, hx.2, hq1]
    have hPk : ∀ k : ℕ, (P ^ k) *ᵥ q = q := fun k => by
      have := pow_mulVec_of_eigen (c := (1 : ℝ)) (by rw [one_smul]; exact hPq) k
      rwa [one_pow, one_smul] at this
    have hsk : ∀ k : ℕ, ∑ i, ((P ^ k) *ᵥ d) i = 0 := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, hsum, ih]
    have hbound : ∀ k : ℕ, ∑ i, |((P ^ k) *ᵥ d) i| ≤ r ^ k * ∑ i, |d i| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, pow_succ, mul_comm (r ^ k) r, mul_assoc]
        exact (hcontr _ (hsk k)).trans (mul_le_mul_of_nonneg_left ih hr0)
    have hx' : ∀ k : ℕ, (P ^ k) *ᵥ x - q = (P ^ k) *ᵥ d := fun k => by
      simp only [d, mulVec_sub, hPk]
    have hlim : Tendsto (fun k : ℕ => r ^ k * ∑ j, |d j|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (∑ j, |d j|)
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim)
    rw [← Pi.sub_apply, hx' k, Real.norm_eq_abs]
    exact (single_le_sum (fun j _ => abs_nonneg (((P ^ k) *ᵥ d) j)) (mem_univ i)).trans
      (hbound k)

/-! ### PageRank -/

/-- The Google matrix `G = α M + ((1 - α) / n) J` of the book, where `J` is the `n × n` matrix
of ones. -/
noncomputable def pageRankMatrix (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • M + ((1 - α) / n) • of fun _ _ => 1

/-- Let `M` be a stochastic matrix, `0 ≤ α < 1`, and `G = α M + ((1 - α) / n) J`. Each eigenvalue
`λ ≠ 1` of `G` has `|λ| ≤ α`.

In Lean: the complex eigenvalues of `G` are those of `G.map (↑)`; the bound `α < 1` is not
needed. -/
@[book "prop:mk-pagerank-rate"]
theorem pagerank_rate {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsMarkovMatrix M) {α : ℝ}
    (hα : 0 ≤ α) {c : ℂ} (hc : IsEigenvalue ((pageRankMatrix M α).map (↑)) c) (hc1 : c ≠ 1) :
    ‖c‖ ≤ α := by
  obtain ⟨v, hv, hcv⟩ := hc
  have hn : (n : ℂ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (Subsingleton.elim v 0) hv
    · exact_mod_cast h.ne'
  set s := ∑ i, v i
  have hG : ∀ i, ((pageRankMatrix M α).map (↑) *ᵥ v) i =
      α * (M.map (↑) *ᵥ v) i + (((1 - α) / n : ℝ) : ℂ) * s := by
    intro i
    have he : ∀ j, pageRankMatrix M α i j = α * M i j + (1 - α) / n := fun j => by
      simp [pageRankMatrix]
    simp only [mulVec, dotProduct, map_apply, he, s, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hsum : ∑ i, ((pageRankMatrix M α).map (↑) *ᵥ v) i = s := by
    simp only [hG, sum_add_distrib, ← mul_sum, markov_sum_mulVec hM, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hs : s = 0 := by
    rw [hcv] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hsum
    have h' : (c - 1) * s = 0 := by rw [sub_mul, hsum, one_mul, sub_self]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc1)
  have h1 : ∀ i, c * v i = α * (M.map (↑) *ᵥ v) i := fun i => by
    have h := hG i
    rw [hcv, hs, mul_zero, add_zero] at h
    simpa using h
  have h2 := markov_sum_norm_mulVec_le _ (fun j => (markov_sum_norm_col hM j).le) v
  have h3 : ‖c‖ * ∑ i, ‖v i‖ = α * ∑ i, ‖(M.map (↑) *ᵥ v) i‖ := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← norm_mul, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
  have h4 : ‖c‖ * ∑ i, ‖v i‖ ≤ α * ∑ i, ‖v i‖ :=
    calc ‖c‖ * ∑ i, ‖v i‖ = α * ∑ i, ‖(M.map (↑) *ᵥ v) i‖ := h3
      _ ≤ α * (1 * ∑ i, ‖v i‖) := mul_le_mul_of_nonneg_left h2 hα
      _ = α * ∑ i, ‖v i‖ := by rw [one_mul]
  exact le_of_mul_le_mul_right h4 (markov_sum_norm_pos hv)

/-! ### Graphs and the Laplacian -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Let a graph have `n` vertices and `m` edges, each with a direction. Its incidence matrix is
the `m × n` matrix `B` with one row for each edge. Row `k` has the entry `-1` in the column of
the start of edge `k`, the entry `1` in the column of its end, and 0 elsewhere.

In Lean: the edges form a type `E`, and `o k = (start, end)` gives the direction of the edge
`k`. -/
@[book "def:lap-incidence"]
def graphIncidence {E : Type*} (o : E → V × V) : Matrix E V ℝ :=
  of fun k v => (if v = (o k).2 then 1 else 0) - (if v = (o k).1 then 1 else 0)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Let a graph have the adjacency matrix `A` and the degrees `d_1, ..., d_n`, and let
`D = diag(d_1, ..., d_n)`. The Laplacian matrix of the graph is `L = D - A`. -/
@[book "def:graph-laplacian"]
def graphLaplacian : Matrix V V ℝ :=
  diagonal (fun i => (G.degree i : ℝ)) - (adjMat G).map (↑)

/-- The Laplacian of the book is Mathlib's `SimpleGraph.lapMatrix`. -/
theorem graphLaplacian_eq : graphLaplacian G = G.lapMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;>
    simp [graphLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, adjMat, h,
      SimpleGraph.adjMatrix_apply]

omit [Fintype V] in
/-- A product of two entries of one row of an incidence matrix. -/
theorem graph_incidence_term {a b : V} (hab : a ≠ b) (i j : V) :
    ((if i = b then (1 : ℝ) else 0) - if i = a then 1 else 0) *
        ((if j = b then 1 else 0) - if j = a then 1 else 0) =
      if i = j then (if i ∈ s(a, b) then 1 else 0) else
        (if s(a, b) = s(i, j) then -1 else 0) := by
  by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hi' : i = b <;>
    by_cases hj' : j = b <;> simp_all <;> grind

/-- For each choice of the directions of the edges, the incidence matrix `B` and the Laplacian
`L` of a graph satisfy `L = BᵀB`.

In Lean: `o e = (a, b)` with `e = {a, b}` gives the direction of the edge `e`. -/
@[book "prop:lap-incidence"]
theorem lap_incidence (o : G.edgeFinset → V × V) (ho : ∀ e, s((o e).1, (o e).2) = e) :
    graphLaplacian G = (graphIncidence o)ᵀ * graphIncidence o := by
  have hterm : ∀ (e : G.edgeFinset) (i j : V), graphIncidence o e i * graphIncidence o e j =
      if i = j then (if i ∈ (e : Sym2 V) then 1 else 0) else
        (if (e : Sym2 V) = s(i, j) then -1 else 0) := by
    intro e i j
    have hab : (o e).1 ≠ (o e).2 := by
      have h := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.2)
      rwa [← ho e, Sym2.mk_isDiag_iff] at h
    simp only [graphIncidence, of_apply]
    rw [← ho e]
    exact graph_incidence_term hab i j
  ext i j
  calc graphLaplacian G i j = ∑ e ∈ G.edgeFinset, (if i = j then (if i ∈ e then (1 : ℝ) else 0)
        else (if e = s(i, j) then -1 else 0)) := by
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          rw [sum_boole, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
          simp [graphLaplacian, adjMat]
        · simp only [hij, ite_false]
          rw [sum_ite_eq']
          by_cases hadj : G.Adj i j <;> simp [graphLaplacian, adjMat, hij, hadj]
    _ = ∑ e : G.edgeFinset, (if i = j then (if i ∈ (e : Sym2 V) then (1 : ℝ) else 0)
        else (if (e : Sym2 V) = s(i, j) then -1 else 0)) := (sum_coe_sort _ _).symm
    _ = ((graphIncidence o)ᵀ * graphIncidence o) i j := by
        rw [Matrix.mul_apply]
        simp only [transpose_apply, hterm]

/-- The square `(x_i - x_j)²` along the edge `{i, j}`. -/
def graphEdgeSq (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (x i - x j) ^ 2, fun i j => by ring⟩

omit [Fintype V] [DecidableEq V] in
theorem graphEdgeSq_mk (x : V → ℝ) (i j : V) : graphEdgeSq x s(i, j) = (x i - x j) ^ 2 :=
  rfl

/-- For each vector `x ∈ ℝⁿ`, `xᵀ L x = ∑_{edges {i, j}} (x_i - x_j)²`. -/
@[book "prop:laplacian-form"]
theorem laplacian_form (x : V → ℝ) :
    x ⬝ᵥ (graphLaplacian G *ᵥ x) = ∑ e ∈ G.edgeFinset, graphEdgeSq x e := by
  set o : G.edgeFinset → V × V := fun e => Quot.out (e : Sym2 V)
  have ho : ∀ e, s((o e).1, (o e).2) = e := fun e => Quot.out_eq _
  rw [lap_incidence G o ho, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  calc ∑ e, (graphIncidence o *ᵥ x) e * (graphIncidence o *ᵥ x) e
      = ∑ e : G.edgeFinset, graphEdgeSq x (e : Sym2 V) := sum_congr rfl fun e _ => ?_
    _ = ∑ e ∈ G.edgeFinset, graphEdgeSq x e := sum_coe_sort _ _
  have hB : (graphIncidence o *ᵥ x) e = x (o e).2 - x (o e).1 := by
    simp [graphIncidence, mulVec, dotProduct, sub_mul, sum_sub_distrib, ite_mul]
  rw [hB, ← ho e, graphEdgeSq_mk]
  ring

/-- The indicator vector of the connected component `c`. -/
def graphComponentIndicator [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    V → ℝ :=
  fun i => if G.connectedComponentMk i = c then 1 else 0

end Graph

/-- The null space of the Laplacian `L` of a graph has the indicator vectors of the connected
components as a basis. So `dim N(L)` is the number of connected components, and the graph is
connected exactly when `λ_2 > 0`.

In Lean: the vertices are `Fin n`. With the eigenvalues of `L` listed as
`0 = λ_1 ≤ λ_2 ≤ ... ≤ λ_n`, `λ_2 > 0` says that the eigenvalue 0 has algebraic multiplicity 1. -/
@[book "thm:laplacian-components"]
theorem laplacian_components (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableEq G.ConnectedComponent] :
    LinearIndependent ℝ (graphComponentIndicator G) ∧
      Submodule.span ℝ (Set.range (graphComponentIndicator G)) = nullSpace (graphLaplacian G) ∧
      Module.finrank ℝ (nullSpace (graphLaplacian G)) = Fintype.card G.ConnectedComponent ∧
      (G.Connected ↔ algMult (graphLaplacian G) 0 = 1) := by
  have hker : nullSpace (graphLaplacian G) = LinearMap.ker (toLin' (G.lapMatrix ℝ)) := by
    rw [nullSpace, graphLaplacian_eq, toLin'_apply']
  have hind : graphComponentIndicator G =
      (LinearMap.ker (toLin' (G.lapMatrix ℝ))).subtype ∘ G.lapMatrix_ker_basis_aux := rfl
  have hli : LinearIndependent ℝ (graphComponentIndicator G) := by
    rw [hind]
    exact G.linearIndependent_lapMatrix_ker_basis_aux.map' _ (Submodule.ker_subtype _)
  have hspan : Submodule.span ℝ (Set.range (graphComponentIndicator G)) =
      nullSpace (graphLaplacian G) := by
    rw [hind, Set.range_comp, ← Submodule.map_span,
      eq_top_iff.mpr G.top_le_span_range_lapMatrix_ker_basis_aux, Submodule.map_subtype_top, hker]
  have hfin : Module.finrank ℝ (nullSpace (graphLaplacian G)) =
      Fintype.card G.ConnectedComponent := by
    rw [hker, G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  refine ⟨hli, hspan, hfin, ?_⟩
  have hsymm : (graphLaplacian G)ᵀ = graphLaplacian G := by
    rw [graphLaplacian_eq]
    exact G.isSymm_lapMatrix ℝ
  have halg : algMult (graphLaplacian G) 0 = Fintype.card G.ConnectedComponent := by
    rw [algMult_eq_geomMult_of_ker_sq, geomMult, eigenspace, zero_smul, sub_zero, hfin]
    intro y hy
    simp only [zero_smul, sub_zero] at hy ⊢
    set L := graphLaplacian G
    have h : (L *ᵥ y) ⬝ᵥ (L *ᵥ y) = 0 :=
      calc (L *ᵥ y) ⬝ᵥ (L *ᵥ y) = (y ᵥ* Lᵀ) ⬝ᵥ (L *ᵥ y) := by rw [vecMul_transpose]
        _ = y ⬝ᵥ (Lᵀ *ᵥ (L *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [hsymm, hy, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h
  rw [halg, ← Nat.card_eq_fintype_card, SimpleGraph.card_connectedComponent_eq_one_iff]

/-! ### Linear differential equations -/

/-- The function `x : ℝ → ℝⁿ` solves `x' = A x` at each time `t`. -/
def IsOdeSolution (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A *ᵥ x t) t

/-- Two solutions of `x' = L x` with the same value at `0` agree, for a continuous linear map
`L`. -/
theorem ode_unique_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {x y : ℝ → E} (hx : ∀ t, HasDerivAt x (L (x t)) t)
    (hy : ∀ t, HasDerivAt y (L (y t)) t) (h0 : x 0 = y 0) : x = y :=
  ODE_solution_unique_univ (v := fun _ z => L z) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨hx t, Set.mem_univ _⟩)
    (fun t => ⟨hy t, Set.mem_univ _⟩) h0

/-- Two solutions of `x' = A x` with the same value at `0` agree. -/
theorem ode_unique {A : Matrix (Fin n) (Fin n) ℝ} {x y : ℝ → Fin n → ℝ}
    (hx : IsOdeSolution A x) (hy : IsOdeSolution A y) (h0 : x 0 = y 0) : x = y :=
  ode_unique_of_clm (LinearMap.toContinuousLinearMap (toLin' A)) (fun t => by simpa using hx t)
    (fun t => by simpa using hy t) h0

/-- Let `a` and `x_0` be real numbers. The only function `x` on `ℝ` with `x' = a x` and
`x(0) = x_0` is `x(t) = x_0 e^{at}`. -/
@[book "prop:dyn-scalar"]
theorem dyn_scalar (a x₀ : ℝ) (x : ℝ → ℝ) :
    ((∀ t, HasDerivAt x (a * x t) t) ∧ x 0 = x₀) ↔ x = fun t => x₀ * Real.exp (a * t) := by
  have hsol : ∀ t, HasDerivAt (fun t => x₀ * Real.exp (a * t))
      (a * (x₀ * Real.exp (a * t))) t := by
    intro t
    have h := (((hasDerivAt_id' t).const_mul a).exp).const_mul x₀
    convert h using 1
    ring
  constructor
  · rintro ⟨hx, h0⟩
    refine ode_unique_of_clm (ContinuousLinearMap.mul ℝ ℝ a) (fun t => ?_) (fun t => ?_) ?_
    · simpa using hx t
    · simpa using hsol t
    · simp [h0]
  · rintro rfl
    exact ⟨hsol, by simp⟩

/-- If `A v = λ v`, then `x(t) = e^{λt} v` solves `x' = A x` with `x(0) = v`. -/
@[book "prop:dyn-eigen-solution"]
theorem dyn_eigen_solution {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} {v : Fin n → ℝ}
    (h : A *ᵥ v = c • v) :
    IsOdeSolution A (fun t => Real.exp (c * t) • v) ∧
      (fun t => Real.exp (c * t) • v) 0 = v := by
  refine ⟨fun t => ?_, by simp⟩
  have h1 := (((hasDerivAt_id' t).const_mul c).exp).smul_const v
  convert h1 using 1
  simp only [mulVec_smul, h, smul_smul, mul_one]

/-- Let `A` have a basis of eigenvectors `v_1, ..., v_n` with the eigenvalues
`λ_1, ..., λ_n`, and write `x_0 = c_1 v_1 + ... + c_n v_n`. Then the only solution of `x' = A x`
with `x(0) = x_0` is `x(t) = c_1 e^{λ_1 t} v_1 + ... + c_n e^{λ_n t} v_n`.

In Lean: the basis only serves to give the numbers `c_i`, so we take any eigenvectors and any
`c_i`. -/
@[book "prop:dyn-diagonalizable"]
theorem dyn_diagonalizable {A : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {v : Fin m → Fin n → ℝ}
    {lam : Fin m → ℝ} (hv : ∀ i, A *ᵥ v i = lam i • v i) (c : Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) :
    (IsOdeSolution A x ∧ x 0 = ∑ i, c i • v i) ↔
      x = fun t => ∑ i, (c i * Real.exp (lam i * t)) • v i := by
  have hsol : IsOdeSolution A (fun t => ∑ i, (c i * Real.exp (lam i * t)) • v i) := by
    intro t
    have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
      ((((hasDerivAt_id' t).const_mul (lam i)).exp).const_mul (c i)).smul_const (v i)
    convert h using 1
    simp only [mulVec_sum, mulVec_smul, hv, smul_smul, mul_one]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring
  constructor
  · rintro ⟨hx, h0⟩
    exact ode_unique hx hsol (by simp [h0])
  · rintro rfl
    exact ⟨hsol, by simp⟩

/-- Let `C = [a, -b; b, a]`. The function `y(t) = e^{at} [cos bt, -sin bt; sin bt, cos bt] y_0`
solves `y' = C y` with `y(0) = y_0`. -/
@[book "prop:dyn-rotation"]
theorem dyn_rotation (a b : ℝ) (y₀ : Fin 2 → ℝ) :
    IsOdeSolution !![a, -b; b, a] (fun t => Real.exp (a * t) •
        (!![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] *ᵥ y₀)) ∧
      (fun t => Real.exp (a * t) •
        (!![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] *ᵥ y₀))
        0 = y₀ := by
  refine ⟨fun t => ?_, ?_⟩
  · have he := ((hasDerivAt_id' t).const_mul a).exp
    have hc := ((hasDerivAt_id' t).const_mul b).cos
    have hs := ((hasDerivAt_id' t).const_mul b).sin
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := he.mul ((hc.mul_const (y₀ 0)).sub (hs.mul_const (y₀ 1)))
      convert h using 1
      · funext u
        simp [dotProduct, Fin.sum_univ_two]
        ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · have h := he.mul ((hs.mul_const (y₀ 0)).add (hc.mul_const (y₀ 1)))
      convert h using 1
      · funext u
        simp [dotProduct, Fin.sum_univ_two]
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
  · funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

/-! ### The matrix exponential -/

/-- The matrix exponential of an `n × n` matrix `A` is
`e^A = ∑_{k ≥ 0} A^k / k! = I + A + A²/2! + A³/3! + ...`, where the series converges entry by
entry. For a real number `t` we write `e^{tA}` for the exponential of `tA`. -/
@[book "def:matrix-exponential"]
noncomputable def matrixExp (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • A ^ k

/-- The matrix exponential of the book is Mathlib's `NormedSpace.exp`. -/
theorem matrixExp_eq_exp (A : Matrix (Fin n) (Fin n) ℝ) : matrixExp A = NormedSpace.exp A :=
  (congr_fun (NormedSpace.exp_eq_tsum ℝ) A).symm

/-- If `A = P D P⁻¹` with `D = diag(λ_1, ..., λ_n)`, then `e^{tA} = P e^{tD} P⁻¹` and
`e^{tD} = diag(e^{λ_1 t}, ..., e^{λ_n t})`. -/
@[book "thm:exp-diagonal"]
theorem exp_diagonal_conj {A P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hP : IsUnit P)
    (hA : A = P * diagonal d * P⁻¹) (t : ℝ) :
    matrixExp (t • A) = P * matrixExp (t • diagonal d) * P⁻¹ ∧
      matrixExp (t • diagonal d) = diagonal fun i => Real.exp (d i * t) := by
  constructor
  · rw [matrixExp_eq_exp, matrixExp_eq_exp, ← Matrix.exp_conj P _ hP, hA, Matrix.mul_smul,
      Matrix.smul_mul]
  · rw [matrixExp_eq_exp, ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← congr_fun Real.exp_eq_exp_ℝ, mul_comm]

/-- For each real `n × n` matrix `A` and each `x_0 ∈ ℝⁿ`, the only solution of `x' = A x` with
`x(0) = x_0` is `x(t) = e^{tA} x_0`. -/
@[book "thm:linear-ode"]
theorem linear_ode (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) :
    (IsOdeSolution A x ∧ x 0 = x₀) ↔ x = fun t => matrixExp (t • A) *ᵥ x₀ := by
  have hsol : IsOdeSolution A (fun t => matrixExp (t • A) *ᵥ x₀) := by
    intro t
    let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
    let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun M => M *ᵥ x₀
        map_add' := fun M N => add_mulVec M N x₀
        map_smul' := fun r M => smul_mulVec r M x₀ }
    let L := LinearMap.toContinuousLinearMap f
    have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
    have e1 : (fun u : ℝ => matrixExp (u • A) *ᵥ x₀) =
        L ∘ fun u : ℝ => NormedSpace.exp (u • A) := by
      funext u
      rw [matrixExp_eq_exp]
      rfl
    change HasDerivAt (fun u : ℝ => matrixExp (u • A) *ᵥ x₀) (A *ᵥ (matrixExp (t • A) *ᵥ x₀)) t
    rw [e1, mulVec_mulVec, matrixExp_eq_exp]
    exact h
  constructor
  · rintro ⟨hx, h0⟩
    exact ode_unique hx hsol (by simp [h0, matrixExp_eq_exp])
  · rintro rfl
    exact ⟨hsol, by simp [matrixExp_eq_exp]⟩

/-! ### Stability -/

/-- The system `x' = A x` is stable if each solution satisfies `x(t) → 0` as `t → ∞`. -/
@[book "def:stable"]
def IsStableOde (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, IsOdeSolution A x → Tendsto x atTop (𝓝 0)

/-- The iteration `u_{k+1} = A u_k` is stable if each solution satisfies `u_k → 0` as
`k → ∞`. -/
@[book "def:stable"]
def IsStableIter (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : ℕ → Fin n → ℝ, (∀ k, u (k + 1) = A *ᵥ u k) → Tendsto u atTop (𝓝 0)

/-- A real matrix commutes with each real linear map `ℂ → ℝ`, applied entry by entry. -/
theorem ode_mulVec_clm (A : Matrix (Fin n) (Fin n) ℝ) (f : ℂ →L[ℝ] ℝ) (w : Fin n → ℂ)
    (j : Fin n) : (A *ᵥ fun k => f (w k)) j = f ((A.map (↑) *ᵥ w) j) := by
  simp only [mulVec, dotProduct, map_apply, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]

/-- If the real and the imaginary parts tend to `0`, so does the complex vector. -/
theorem ode_tendsto_of_re_im {α : Type*} {l : Filter α} {z : α → Fin n → ℂ}
    (hr : Tendsto (fun t j => Complex.reCLM (z t j)) l (𝓝 0))
    (hi : Tendsto (fun t j => Complex.imCLM (z t j)) l (𝓝 0)) : Tendsto z l (𝓝 0) := by
  rw [tendsto_pi_nhds] at hr hi ⊢
  intro j
  have h := ((Complex.ofRealCLM.continuous.tendsto _).comp (hr j)).add
    (((Complex.ofRealCLM.continuous.tendsto _).comp (hi j)).mul_const Complex.I)
  simpa [Function.comp_def, Complex.re_add_im] using h

/-- A vector with an entry that stays away from `0` does not tend to `0`. -/
theorem ode_not_tendsto_of_le {α : Type*} {l : Filter α} [l.NeBot] {z : α → Fin n → ℂ}
    {j : Fin n} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in l, c ≤ ‖z t j‖) :
    ¬ Tendsto z l (𝓝 0) := by
  intro ht
  have h1 : Tendsto (fun t => ‖z t j‖) l (𝓝 0) := by
    simpa [Function.comp_def] using (((continuous_apply j).tendsto _).comp ht).norm
  obtain ⟨t, ht1, ht2⟩ := ((h1.eventually (gt_mem_nhds hc)).and h).exists
  linarith

/-- An eigenvalue with a real part at least `0` makes `x' = A x` unstable. -/
theorem ode_not_stable_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (hAv : A.map (↑) *ᵥ v = μ • v) (hμ : 0 ≤ μ.re) : ¬ IsStableOde A := by
  intro hst
  set z : ℝ → Fin n → ℂ := fun t => Complex.exp (μ * t) • v with hz
  have hder : ∀ (t : ℝ) j, HasDerivAt (fun s => z s j) (Complex.exp (μ * t) * μ * v j) t := by
    intro t j
    have h := (((hasDerivAt_id' t).ofReal_comp).const_mul μ).cexp.mul_const (v j)
    convert h using 1
    simp
  have hAz : ∀ t j, (A.map (↑) *ᵥ z t) j = Complex.exp (μ * t) * μ * v j := by
    intro t j
    simp only [hz, mulVec_smul, hAv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hsol : ∀ f : ℂ →L[ℝ] ℝ, IsOdeSolution A (fun t j => f (z t j)) := by
    intro f t
    rw [hasDerivAt_pi]
    intro j
    have h := f.hasFDerivAt.comp_hasDerivAt t (hder t j)
    change HasDerivAt (fun s => f (z s j)) ((A *ᵥ fun k => f (z t k)) j) t
    rw [ode_mulVec_clm, hAz]
    exact h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ode_not_tendsto_of_le (j := j) (norm_pos_iff.mpr hj) ?_
    (ode_tendsto_of_re_im (hst _ (hsol Complex.reCLM)) (hst _ (hsol Complex.imCLM)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [hz, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
  have h1 : 1 ≤ Real.exp (μ * t).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.one_le_exp (mul_nonneg hμ ht)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- An eigenvalue with `|λ| ≥ 1` makes `u_{k+1} = A u_k` unstable. -/
theorem iter_not_stable_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (hAv : A.map (↑) *ᵥ v = μ • v) (hμ : 1 ≤ ‖μ‖) : ¬ IsStableIter A := by
  intro hst
  set z : ℕ → Fin n → ℂ := fun k => μ ^ k • v with hz
  have hstep : ∀ k, A.map (↑) *ᵥ z k = z (k + 1) := fun k => by
    simp only [hz, mulVec_smul, hAv, smul_smul, pow_succ]
  have hsol : ∀ f : ℂ →L[ℝ] ℝ, ∀ k, (fun k j => f (z k j)) (k + 1) =
      A *ᵥ (fun k j => f (z k j)) k := by
    intro f k
    funext j
    change f (z (k + 1) j) = (A *ᵥ fun i => f (z k i)) j
    rw [ode_mulVec_clm, hstep]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ode_not_tendsto_of_le (j := j) (norm_pos_iff.mpr hj) (Eventually.of_forall fun k => ?_)
    (ode_tendsto_of_re_im (hst _ (hsol Complex.reCLM)) (hst _ (hsol Complex.imCLM)))
  simp only [hz, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)

/-- Let `A` be a real `n × n` matrix that is diagonalizable over the complex numbers, with the
eigenvalues `λ_1, ..., λ_n`.
1. The system `x' = A x` is stable exactly when each eigenvalue has a negative real part.
2. The iteration `u_{k+1} = A u_k` is stable exactly when each eigenvalue has `|λ_i| < 1`.

In Lean: `A = P D P⁻¹` over `ℂ` with `D = diag(d)`. -/
@[book "prop:stability"]
theorem ode_stability (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (hP : IsUnit P) (hA : A.map (↑) = P * diagonal d * P⁻¹) :
    (IsStableOde A ↔ ∀ i, (d i).re < 0) ∧ (IsStableIter A ↔ ∀ i, ‖d i‖ < 1) := by
  set Ac : Matrix (Fin n) (Fin n) ℂ := A.map (↑) with hAc
  have hcol : ∀ i, Ac *ᵥ P.col i = d i • P.col i :=
    (mul_eq_mul_diagonal_iff _ P d).mp ((eq_mul_mul_inv_iff _ P _ hP).mp hA)
  have hv : ∀ i, P.col i ≠ 0 := fun i =>
    (Matrix.linearIndependent_cols_of_isUnit hP).ne_zero i
  have hexp : ∀ w : Fin n → ℂ, ∑ i, (P⁻¹ *ᵥ w) i • P.col i = w := by
    intro w
    rw [sum_smul_col, mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP),
      one_mulVec]
  have hreal : ∀ w : Fin n → ℝ, Ac *ᵥ (fun j => (w j : ℂ)) = fun j => ((A *ᵥ w) j : ℂ) :=
    markov_map_ofReal_mulVec A
  refine ⟨⟨fun hst => ?_, fun hneg => ?_⟩, ⟨fun hst => ?_, fun hlt => ?_⟩⟩
  · intro i
    by_contra h
    exact ode_not_stable_of_eigen (hv i) (hcol i) (not_lt.mp h) hst
  · intro x hx
    set c := P⁻¹ *ᵥ fun j => (x 0 j : ℂ) with hc
    set z : ℝ → Fin n → ℂ := fun t => ∑ i, (Complex.exp (d i * t) * c i) • P.col i with hz
    set xc : ℝ → Fin n → ℂ := fun t j => (x t j : ℂ) with hxc
    let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap ((toLin' Ac).restrictScalars ℝ)
    have hL : ∀ w, L w = Ac *ᵥ w := fun w => rfl
    have hzd : ∀ t, HasDerivAt z (L (z t)) t := by
      intro t
      rw [hL, hz]
      have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
        ((((hasDerivAt_id' t).ofReal_comp).const_mul (d i)).cexp.mul_const (c i)).smul_const
          (P.col i)
      convert h using 1
      simp only [mulVec_sum, mulVec_smul, hcol, smul_smul, Complex.ofReal_one, mul_one]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      ring
    have hxd : ∀ t, HasDerivAt xc (L (xc t)) t := by
      intro t
      rw [hL, hasDerivAt_pi]
      intro j
      have h := (hasDerivAt_pi.mp (hx t) j).ofReal_comp
      have e : (Ac *ᵥ xc t) j = ((A *ᵥ x t) j : ℂ) := congr_fun (hreal (x t)) j
      rw [e]
      exact h
    have heq : xc = z := by
      refine ode_unique_of_clm L hxd hzd ?_
      change xc 0 = ∑ i, (Complex.exp (d i * ((0 : ℝ) : ℂ)) * c i) • P.col i
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact (hexp (xc 0)).symm
    have hscal : ∀ i, Tendsto (fun t : ℝ => Complex.exp (d i * t) * c i) atTop (𝓝 0) := by
      intro i
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun t : ℝ => Real.exp ((d i).re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (hneg i))
      simpa [Complex.norm_exp] using h1.mul_const ‖c i‖
    have hz0 : Tendsto z atTop (𝓝 0) := by
      have h := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
        (hscal i).smul_const (P.col i)
      simpa [hz] using h
    have hxc0 : Tendsto xc atTop (𝓝 0) := by
      rw [heq]
      exact hz0
    rw [tendsto_pi_nhds] at hxc0 ⊢
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hxc0 j)
    simpa [hxc, Function.comp_def] using h
  · intro i
    by_contra h
    exact iter_not_stable_of_eigen (hv i) (hcol i) (not_lt.mp h) hst
  · intro u hu
    set c := P⁻¹ *ᵥ fun j => (u 0 j : ℂ) with hc
    have hform : ∀ k, (fun j => (u k j : ℂ)) = ∑ i, (d i ^ k * c i) • P.col i := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, one_mul]
        exact (hexp _).symm
      | succ k ih =>
        rw [hu k, ← hreal (u k), ih, mulVec_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mulVec_smul, hcol, smul_smul, pow_succ]
        congr 1
        ring
    have hz0 : Tendsto (fun k => ∑ i, (d i ^ k * c i) • P.col i) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt i)).mul_const (c i)).smul_const
          (P.col i)
      simpa using h
    rw [tendsto_pi_nhds] at hz0 ⊢
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hz0 j)
    simp only [Pi.zero_apply, Complex.zero_re] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, ← hform k, Complex.ofReal_re]

/-- For a real `2 × 2` matrix, `μ` is an eigenvalue exactly when `μ² - (tr A) μ + det A = 0`. -/
theorem ode_isEigenvalue_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    IsEigenvalue (A.map ((↑) : ℝ → ℂ)) μ ↔
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
  have key : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map ((↑) : ℝ → ℂ)).det =
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) := by
    rw [det_fin_two, det_fin_two, trace_fin_two]
    simp
    ring
  rw [isEigenvalue_iff_eval_charPoly, charPoly_eval, key]

/-- A root of `μ² - τ μ + δ` with `τ < 0 < δ` has a negative real part. -/
theorem ode_re_neg_of_root {τ δ : ℝ} {μ : ℂ} (hτ : τ < 0) (hδ : 0 < δ)
    (h : μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ) = 0) : μ.re < 0 := by
  have hre : μ.re ^ 2 - μ.im ^ 2 - τ * μ.re + δ = 0 := by
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.zero_re] at h'
    linear_combination h'
  have him : μ.im * (2 * μ.re - τ) = 0 := by
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.zero_im] at h'
    linear_combination h'
  by_contra hc
  push Not at hc
  rcases mul_eq_zero.mp him with h3 | h3
  · rw [h3] at hre
    nlinarith [sq_nonneg μ.re, mul_nonneg hc (neg_nonneg.mpr hτ.le)]
  · linarith

/-- A real `2 × 2` system `x' = A x` is stable exactly when `tr A < 0` and `det A > 0`. -/
@[book "cor:dyn-trace-det"]
theorem dyn_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStableOde A ↔ A.trace < 0 ∧ 0 < A.det := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A.trace ^ 2 - 4 * A.det := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = if 0 ≤ D then (√D : ℂ) else (√(-D) : ℂ) * Complex.I :=
    ⟨_, rfl⟩
  have hs2 : s ^ 2 = (D : ℂ) := by
    rw [hs]
    split_ifs with h
    · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
    · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast
      ring
  have hDc : (D : ℂ) = (A.trace : ℂ) ^ 2 - 4 * (A.det : ℂ) := by
    rw [hD]
    push_cast
    ring
  have hroot : ∀ μ : ℂ, (μ = ((A.trace : ℂ) + s) / 2 ∨ μ = ((A.trace : ℂ) - s) / 2) →
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
    rintro μ (rfl | rfl)
    · linear_combination (1 / 4 : ℂ) * hs2 + (1 / 4 : ℂ) * hDc
    · linear_combination (1 / 4 : ℂ) * hs2 + (1 / 4 : ℂ) * hDc
  constructor
  · intro hst
    by_contra hc
    have hsre : 0 ≤ D → s.re = √D := fun h => by simp [hs, h]
    have hsre' : D < 0 → s.re = 0 := fun h => by simp [hs, not_le.mpr h]
    have key : 0 ≤ A.trace + s.re := by
      rcases le_or_gt 0 D with hD0 | hD0
      · rw [hsre hD0]
        rcases not_and_or.mp hc with h1 | h1
        · push Not at h1
          linarith [Real.sqrt_nonneg D]
        · push Not at h1
          have h2 : |A.trace| ≤ √D := Real.abs_le_sqrt (by rw [hD]; linarith)
          linarith [neg_abs_le A.trace]
      · rw [hsre' hD0, add_zero]
        rcases not_and_or.mp hc with h1 | h1
        · push Not at h1
          exact h1
        · push Not at h1
          rw [hD] at hD0
          nlinarith [sq_nonneg A.trace]
    have hμre : (((A.trace : ℂ) + s) / 2).re = (A.trace + s.re) / 2 := by simp
    obtain ⟨v, hv, hAv⟩ :=
      (ode_isEigenvalue_two_iff A (((A.trace : ℂ) + s) / 2)).mpr (hroot _ (Or.inl rfl))
    exact ode_not_stable_of_eigen hv hAv (by rw [hμre]; linarith) hst
  · rintro ⟨hτ, hδ⟩
    by_cases hD0 : D = 0
    · intro x hx
      have hD0' : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
        rw [hD, trace_fin_two, det_fin_two] at hD0
        exact hD0
      obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = A.trace / 2 := ⟨_, rfl⟩
      have hm : m < 0 := by rw [hm_def]; linarith
      obtain ⟨N, hN_def⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℝ, N = A - m • 1 := ⟨_, rfl⟩
      have hm2 : m = (A 0 0 + A 1 1) / 2 := by rw [hm_def, trace_fin_two]
      have hN : N = !![A 0 0 - m, A 0 1; A 1 0, A 1 1 - m] := by
        rw [hN_def]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have hN2 : N * N = 0 := by
        rw [hN, mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j
        · change (A 0 0 - m) * (A 0 0 - m) + A 0 1 * A 1 0 = 0
          rw [hm2]
          linear_combination (1 / 4 : ℝ) * hD0'
        · change (A 0 0 - m) * A 0 1 + A 0 1 * (A 1 1 - m) = 0
          rw [hm2]
          ring
        · change A 1 0 * (A 0 0 - m) + (A 1 1 - m) * A 1 0 = 0
          rw [hm2]
          ring
        · change A 1 0 * A 0 1 + (A 1 1 - m) * (A 1 1 - m) = 0
          rw [hm2]
          linear_combination (1 / 4 : ℝ) * hD0'
      have hAw : ∀ w, A *ᵥ w = N *ᵥ w + m • w := fun w => by
        rw [hN_def, sub_mulVec, smul_mulVec, one_mulVec, sub_add_cancel]
      have hNN : N *ᵥ (N *ᵥ x 0) = 0 := by rw [mulVec_mulVec, hN2, zero_mulVec]
      have hy : IsOdeSolution A
          (fun t => Real.exp (m * t) • x 0 + (t * Real.exp (m * t)) • (N *ᵥ x 0)) := by
        intro t
        have he := ((hasDerivAt_id' t).const_mul m).exp
        have h := (he.smul_const (x 0)).add (((hasDerivAt_id' t).mul he).smul_const (N *ᵥ x 0))
        convert h using 1
        change A *ᵥ (Real.exp (m * t) • x 0 + (t * Real.exp (m * t)) • (N *ᵥ x 0)) = _
        rw [hAw, mulVec_add, mulVec_smul, mulVec_smul, hNN]
        module
      have hxy := ode_unique hx hy (by simp)
      rw [hxy]
      have h1 : Tendsto (fun t : ℝ => Real.exp (m * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hm)
      have h2 : Tendsto (fun t : ℝ => t * Real.exp (m * t)) atTop (𝓝 0) := by
        have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (neg_pos.mpr hm))).const_mul (-m⁻¹)
        rw [mul_zero] at h
        refine h.congr fun t => ?_
        have e : -(-m * t) = m * t := by ring
        simp only [Function.comp_apply, id_eq, pow_one, e]
        calc _ = (m⁻¹ * m) * (t * Real.exp (m * t)) := by ring
          _ = t * Real.exp (m * t) := by rw [inv_mul_cancel₀ hm.ne, one_mul]
      simpa using (h1.smul_const (x 0)).add (h2.smul_const (N *ᵥ x 0))
    · have hs0 : s ≠ 0 := by
        intro h
        apply hD0
        have h' : (D : ℂ) = 0 := by rw [← hs2, h]; ring
        exact_mod_cast h'
      have hne : ((A.trace : ℂ) + s) / 2 ≠ ((A.trace : ℂ) - s) / 2 := by
        intro h
        apply hs0
        linear_combination h
      have hinj : Function.Injective ![((A.trace : ℂ) + s) / 2, ((A.trace : ℂ) - s) / 2] := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hne hij).elim
        · exact (hne hij.symm).elim
        · rfl
      have heig : ∀ i, IsEigenvalue (A.map ((↑) : ℝ → ℂ))
          (![((A.trace : ℂ) + s) / 2, ((A.trace : ℂ) - s) / 2] i) := by
        intro i
        fin_cases i
        · exact (ode_isEigenvalue_two_iff A _).mpr (hroot _ (Or.inl rfl))
        · exact (ode_isEigenvalue_two_iff A _).mpr (hroot _ (Or.inr rfl))
      classical
      obtain ⟨P, D', hP, hdiag, hA⟩ := isDiagonalizable_of_distinct _ _ hinj heig
      rw [← hdiag.diagonal_diag] at hA
      have hcol := (mul_eq_mul_diagonal_iff _ P _).mp ((eq_mul_mul_inv_iff _ P _ hP).mp hA)
      refine ((ode_stability A P _ hP hA).1).mpr fun i => ?_
      have hv : P.col i ≠ 0 := (Matrix.linearIndependent_cols_of_isUnit hP).ne_zero i
      exact ode_re_neg_of_root hτ hδ ((ode_isEigenvalue_two_iff A _).mp ⟨_, hv, hcol i⟩)

end Math3.A1
