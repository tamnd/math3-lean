/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import Math3.Core

/-!
# N23 Chapter 8: The orthonormal polynomials of a measure

The first half of Chapter 8 of N23 Special Functions, Asymptotics and Approximation: the orthonormal
polynomials of a measure on the line, their recurrence, the formula of Christoffel and Darboux, the
Christoffel function, the zeros and the Jacobi matrix.

The algebra uses only the linear functional `L f = ∫ f dμ` on the polynomials and the fact that
`L (f * f) > 0` for `f ≠ 0`. The structure `OrthoSeq L P` says that `P` is an orthonormal sequence
for `L`. In this way the theorem of Favard can use the same algebra.

The Gauss rule is in `Math3.N23.Ch08Gauss`, and the classical polynomials are in
`Math3.N23.Ch08Orthogonal`.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set Filter Topology

/-! ## The measure and its functional -/

/-- The two properties of the measures of Chapter 8: all moments are finite, and the support is an
infinite set. -/
structure IsMomentMeasure (μ : Measure ℝ) : Prop where
  integrable_pow : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ
  infinite_support : μ.support.Infinite

namespace IsMomentMeasure

variable {μ : Measure ℝ} (hμ : IsMomentMeasure μ)

include hμ

theorem integrable_eval (f : ℝ[X]) : Integrable (fun x => f.eval x) μ := by
  have h : (fun x : ℝ => f.eval x) =
      fun x => ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i :=
    funext fun x => f.eval_eq_sum_range x
  rw [h]
  exact integrable_finsetSum _ fun i _ => (hμ.integrable_pow i).const_mul _

theorem isFiniteMeasure : IsFiniteMeasure μ := by
  have h := hμ.integrable_pow 0
  simp only [pow_zero] at h
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 h

/-- The integral of a polynomial, as a linear functional. -/
noncomputable def functional : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.eval x ∂μ
  map_add' f g := by
    simp only [eval_add]
    exact integral_add (f := fun x => f.eval x) (g := fun x => g.eval x) (hμ.integrable_eval f)
      (hμ.integrable_eval g)
  map_smul' c f := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

theorem functional_apply (f : ℝ[X]) : hμ.functional f = ∫ x, f.eval x ∂μ := rfl

/-- A polynomial that is not `0` and not negative on the support has a positive integral. -/
theorem functional_pos {g : ℝ[X]} (hg : g ≠ 0) (h0 : ∀ x ∈ μ.support, 0 ≤ g.eval x) :
    0 < hμ.functional g := by
  have h1 : 0 ≤ᵐ[μ] fun x => g.eval x := by
    filter_upwards [Measure.support_mem_ae] with x hx using h0 x hx
  rw [hμ.functional_apply]
  refine lt_of_le_of_ne (integral_nonneg_of_ae h1) fun h => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg_ae h1 (hμ.integrable_eval g)).1 h.symm
  have h3 : μ {x | g.eval x ≠ 0} = 0 := ae_iff.1 h2
  have h4 : μ.support ⊆ {x | g.IsRoot x} := by
    intro x hx
    by_contra hne
    exact Measure.subset_compl_support_of_isOpen
      (isOpen_ne_fun g.continuous continuous_const) h3 hne hx
  exact hμ.infinite_support ((finite_setOfPred_isRoot hg).subset h4)

theorem functional_sq_pos {f : ℝ[X]} (hf : f ≠ 0) : 0 < hμ.functional (f * f) :=
  hμ.functional_pos (mul_ne_zero hf hf) fun x _ => by
    rw [eval_mul]
    exact mul_self_nonneg _

end IsMomentMeasure

/-! ## The algebra of an orthonormal sequence -/

theorem degree_lt_of_natDegree {K : Type*} [Semiring K] {f : K[X]} {n : ℕ}
    (h : f.natDegree < n) : f.degree < n :=
  degree_le_natDegree.trans_lt (Nat.cast_lt.2 h)

/-- Polynomials of the degrees `0, …, n - 1` span the polynomials of a degree less than `n`. -/
theorem exists_sum_of_degree_lt {K : Type*} [Field K] {P : ℕ → K[X]} {n : ℕ} :
    (∀ j < n, (P j).natDegree = j ∧ P j ≠ 0) → ∀ {f : K[X]}, f.degree < n →
      ∃ c : ℕ → K, f = ∑ j ∈ Finset.range n, C (c j) * P j := by
  induction n with
  | zero =>
    intro _ f hf
    refine ⟨0, ?_⟩
    have h : f = 0 := by
      ext m
      rw [(degree_lt_iff_coeff_zero f 0).1 hf m m.zero_le, coeff_zero]
    simp [h]
  | succ n ih =>
    intro hP f hf
    obtain ⟨hdn, h0⟩ := hP n n.lt_succ_self
    have hl : (P n).coeff n ≠ 0 := by
      have := leadingCoeff_ne_zero.2 h0
      rwa [leadingCoeff, hdn] at this
    have hlt : (f - C (f.coeff n / (P n).coeff n) * P n).degree < n := by
      refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
      rw [coeff_sub, coeff_C_mul]
      rcases hm.eq_or_lt with h | h
      · rw [← h, div_mul_cancel₀ _ hl, sub_self]
      · rw [(degree_lt_iff_coeff_zero f (n + 1)).1 hf m h,
          coeff_eq_zero_of_natDegree_lt (hdn.trans_lt h), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih (fun j hj => hP j (hj.trans n.lt_succ_self)) hlt
    refine ⟨fun j => if j < n then c j else f.coeff n / (P n).coeff n, ?_⟩
    have h1 : ∑ j ∈ Finset.range n, C (if j < n then c j else f.coeff n / (P n).coeff n) * P j =
        ∑ j ∈ Finset.range n, C (c j) * P j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    rw [Finset.sum_range_succ, h1]
    simp only [lt_irrefl, ite_false]
    rw [← hc]
    ring

/-- The sequence `P` has the degrees `0, 1, 2, …` with positive first coefficients, and it is
orthonormal for the linear functional `L`. -/
structure OrthoSeq (L : ℝ[X] →ₗ[ℝ] ℝ) (P : ℕ → ℝ[X]) : Prop where
  natDegree_eq : ∀ n, (P n).natDegree = n
  leadingCoeff_pos : ∀ n, 0 < (P n).leadingCoeff
  orth : ∀ m n, L (P m * P n) = if m = n then 1 else 0

/-- The number `a_n = κ_{n-1} / κ_n` for `n ≥ 1`, where `κ_n` is the first coefficient of `p_n`. -/
noncomputable def recA (P : ℕ → ℝ[X]) (n : ℕ) : ℝ := (P (n - 1)).leadingCoeff / (P n).leadingCoeff

/-- The polynomial `p_{n-1}`, with `p_{-1} = 0`. -/
noncomputable def prevPoly (P : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => 0
  | n + 1 => P n

/-- The kernel `K_n(x, t) = ∑_{j < n} p_j(x) p_j(t)` as a polynomial in `t`. -/
noncomputable def cdKernel (P : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range n, C ((P j).eval x) * P j

/-- The *Christoffel function* `λ_n(x) = 1 / ∑_{j < n} p_j(x)^2`. -/
noncomputable def christoffelFn (P : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  1 / ∑ j ∈ Finset.range n, (P j).eval x ^ 2

namespace OrthoSeq

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]} (hP : OrthoSeq L P)

include hP

theorem ne_zero (n : ℕ) : P n ≠ 0 := leadingCoeff_ne_zero.1 (hP.leadingCoeff_pos n).ne'

theorem coeff_self (n : ℕ) : (P n).coeff n = (P n).leadingCoeff := by
  rw [leadingCoeff, hP.natDegree_eq]

theorem coeff_of_lt {m n : ℕ} (h : n < m) : (P n).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt ((hP.natDegree_eq n).trans_lt h)

theorem degree_lt {j n : ℕ} (h : j < n) : (P j).degree < n :=
  degree_lt_of_natDegree ((hP.natDegree_eq j).trans_lt h)

theorem apply_sum (c : ℕ → ℝ) (n i : ℕ) :
    L (P i * ∑ j ∈ Finset.range n, C (c j) * P j) = if i < n then c i else 0 := by
  have h1 : ∀ j ∈ Finset.range n, L (P i * (C (c j) * P j)) = if i = j then c j else 0 := by
    intro j _
    have h2 : P i * (C (c j) * P j) = c j • (P i * P j) := by
      rw [smul_eq_C_mul]
      ring
    rw [h2, map_smul, hP.orth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem exists_sum {n : ℕ} {f : ℝ[X]} (hf : f.degree < n) :
    ∃ c : ℕ → ℝ, f = ∑ j ∈ Finset.range n, C (c j) * P j :=
  exists_sum_of_degree_lt (fun j _ => ⟨hP.natDegree_eq j, hP.ne_zero j⟩) hf

/-- A polynomial of a degree less than `n` is the sum of its first `n` terms. -/
theorem expansion {n : ℕ} {f : ℝ[X]} (hf : f.degree < n) :
    f = ∑ j ∈ Finset.range n, C (L (P j * f)) * P j := by
  obtain ⟨c, hc⟩ := hP.exists_sum hf
  have h : ∀ j ∈ Finset.range n, C (L (P j * f)) * P j = C (c j) * P j := by
    intro j hj
    rw [hc, hP.apply_sum, ite_eq_left (Finset.mem_range.1 hj)]
  rw [Finset.sum_congr rfl h]
  exact hc

/-- `p_n` is orthogonal to all polynomials of a degree less than `n`. -/
theorem apply_eq_zero {n : ℕ} {f : ℝ[X]} (hf : f.degree < n) : L (P n * f) = 0 := by
  obtain ⟨c, hc⟩ := hP.exists_sum hf
  rw [hc, hP.apply_sum, ite_eq_right (lt_irrefl n)]

/-- A polynomial that is orthogonal to `p_0, …, p_{n-1}` is orthogonal to all polynomials of a
degree less than `n`. -/
theorem apply_eq_zero_of_forall {n : ℕ} {g f : ℝ[X]} (hg : ∀ j < n, L (P j * g) = 0)
    (hf : f.degree < n) : L (g * f) = 0 := by
  obtain ⟨c, hc⟩ := hP.exists_sum hf
  rw [hc, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h2 : g * (C (c j) * P j) = c j • (P j * g) := by
    rw [smul_eq_C_mul]
    ring
  rw [h2, map_smul, hg j (Finset.mem_range.1 hj), smul_zero]

/-- The uniqueness of `p_n`. -/
theorem eq_of_orthogonal (hL : ∀ f : ℝ[X], f ≠ 0 → 0 < L (f * f)) {n : ℕ} {q : ℝ[X]}
    (hd : q.natDegree = n) (hc : 0 < q.leadingCoeff) (ho : ∀ f : ℝ[X], f.degree < n → L (q * f) = 0)
    (h1 : L (q * q) = 1) : q = P n := by
  set c := q.leadingCoeff / (P n).leadingCoeff with hcdef
  have hc0 : 0 < c := div_pos hc (hP.leadingCoeff_pos n)
  have hq : q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hd]
  have hlt : (q - C c * P n).degree < n := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with h | h
    · rw [← h, hP.coeff_self, hq, hcdef, div_mul_cancel₀ _ (hP.leadingCoeff_pos n).ne', sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), hP.coeff_of_lt h, mul_zero, sub_zero]
  have h2 : L ((q - C c * P n) * (q - C c * P n)) = 0 := by
    have h3 : (q - C c * P n) * (q - C c * P n) =
        q * (q - C c * P n) - c • (P n * (q - C c * P n)) := by
      rw [smul_eq_C_mul]
      ring
    rw [h3, map_sub, map_smul, ho _ hlt, hP.apply_eq_zero hlt, smul_zero, sub_zero]
  have h3 : q - C c * P n = 0 := by
    by_contra h
    exact (hL _ h).ne' h2
  have h4 : q = C c * P n := sub_eq_zero.1 h3
  have h5 : q * q = (c * c) • (P n * P n) := by
    rw [smul_eq_C_mul, C_mul, h4]
    ring
  rw [h5, map_smul, hP.orth, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
  have h6 : c = 1 := by nlinarith
  rw [h4, h6, C_1, one_mul]

theorem apply_X_succ (n : ℕ) : L (P (n + 1) * (X * P n)) = recA P (n + 1) := by
  have hc : recA P (n + 1) * (P (n + 1)).leadingCoeff = (P n).leadingCoeff :=
    div_mul_cancel₀ _ (hP.leadingCoeff_pos (n + 1)).ne'
  have h1 : (X * P n - C (recA P (n + 1)) * P (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (Nat.le_of_succ_le_succ hm).eq_or_lt with h | h
    · rw [← h, hP.coeff_self, hP.coeff_self, hc, sub_self]
    · rw [hP.coeff_of_lt h, hP.coeff_of_lt (Nat.succ_lt_succ h), mul_zero, sub_zero]
  have h2 := hP.apply_eq_zero h1
  have h3 : P (n + 1) * (X * P n - C (recA P (n + 1)) * P (n + 1)) =
      P (n + 1) * (X * P n) - recA P (n + 1) • (P (n + 1) * P (n + 1)) := by
    rw [smul_eq_C_mul]
    ring
  rw [h3, map_sub, map_smul, hP.orth, ite_eq_left rfl, smul_eq_mul, mul_one] at h2
  linarith

theorem recA_pos (n : ℕ) : 0 < recA P (n + 1) :=
  div_pos (hP.leadingCoeff_pos _) (hP.leadingCoeff_pos _)

theorem degree_X_mul_lt {j n : ℕ} (h : j + 1 < n) : (X * P j).degree < ((n : ℕ) : WithBot ℕ) :=
  degree_lt_of_natDegree (by rwa [natDegree_X_mul (hP.ne_zero j), hP.natDegree_eq])

/-- The recurrence with three terms. -/
theorem recurrence (n : ℕ) : X * P n =
    C (recA P (n + 1)) * P (n + 1) + C (L (X * (P n * P n))) * P n +
      C (recA P n) * prevPoly P n := by
  refine (hP.expansion (hP.degree_X_mul_lt (n + 1).lt_succ_self)).trans ?_
  have hn : P n * (X * P n) = X * (P n * P n) := by ring
  rcases n with _ | n
  · have h2 : ∀ g : ℕ → ℝ[X], ∑ j ∈ Finset.range (0 + 1).succ, g j = g 0 + g 1 :=
      fun g => by simp [Finset.sum_range_succ]
    have h3 : L (P 1 * (X * P 0)) = recA P 1 := hP.apply_X_succ 0
    rw [h2, hn, h3]
    simp only [prevPoly, mul_zero, zero_add]
    ring
  · have h2 : ∀ g : ℕ → ℝ[X], ∑ j ∈ Finset.range (n + 1 + 1).succ, g j =
        ∑ j ∈ Finset.range n, g j + g n + g (n + 1) + g (n + 1 + 1) :=
      fun g => by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h3 : ∀ j ∈ Finset.range n, C (L (P j * (X * P (n + 1)))) * P j = 0 := by
      intro j hj
      have h4 : P j * (X * P (n + 1)) = P (n + 1) * (X * P j) := by ring
      rw [h4, hP.apply_eq_zero (hP.degree_X_mul_lt (Nat.succ_lt_succ (Finset.mem_range.1 hj))),
        C_0, zero_mul]
    have h4 : P n * (X * P (n + 1)) = P (n + 1) * (X * P n) := by ring
    rw [h2, Finset.sum_eq_zero h3, h4, hP.apply_X_succ n, hP.apply_X_succ (n + 1), hn]
    simp only [prevPoly]
    ring

/-- The formula of Christoffel and Darboux in a field that contains `ℝ`. -/
theorem christoffel_darboux {K : Type*} [Field K] [Algebra ℝ K] (x y : K) (n : ℕ) :
    (x - y) * ∑ j ∈ Finset.range (n + 1), aeval x (P j) * aeval y (P j) =
      algebraMap ℝ K (recA P (n + 1)) *
        (aeval x (P (n + 1)) * aeval y (P n) - aeval x (P n) * aeval y (P (n + 1))) := by
  have hr : ∀ (z : K) (n : ℕ), z * aeval z (P n) =
      algebraMap ℝ K (recA P (n + 1)) * aeval z (P (n + 1)) +
        algebraMap ℝ K (L (X * (P n * P n))) * aeval z (P n) +
          algebraMap ℝ K (recA P n) * aeval z (prevPoly P n) := by
    intro z n
    have h := congrArg (aeval z) (hP.recurrence n)
    simpa only [map_add, map_mul, aeval_X, aeval_C] using h
  induction n with
  | zero =>
    have hx := hr x 0
    have hy := hr y 0
    simp only [prevPoly, map_zero, mul_zero, add_zero, zero_add] at hx hy
    simp only [zero_add, Finset.sum_range_one]
    linear_combination aeval y (P 0) * hx - aeval x (P 0) * hy
  | succ n ih =>
    have hx := hr x (n + 1)
    have hy := hr y (n + 1)
    simp only [prevPoly] at hx hy
    rw [Finset.sum_range_succ, mul_add, ih]
    linear_combination aeval y (P (n + 1)) * hx - aeval x (P (n + 1)) * hy

/-- The formula of Christoffel and Darboux on the diagonal, as an equation of polynomials. -/
theorem christoffel_darboux_diag (n : ℕ) : ∑ j ∈ Finset.range (n + 1), P j ^ 2 =
    C (recA P (n + 1)) *
      (derivative (P (n + 1)) * P n - derivative (P n) * P (n + 1)) := by
  have hd : ∀ n, P n + X * derivative (P n) =
      C (recA P (n + 1)) * derivative (P (n + 1)) +
        C (L (X * (P n * P n))) * derivative (P n) +
          C (recA P n) * derivative (prevPoly P n) := by
    intro n
    have h := congrArg derivative (hP.recurrence n)
    simpa only [derivative_add, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      one_mul] using h
  induction n with
  | zero =>
    have h := hP.recurrence 0
    have hx := hd 0
    simp only [prevPoly, derivative_zero, mul_zero, add_zero, zero_add] at h hx
    simp only [zero_add, Finset.sum_range_one]
    linear_combination P 0 * hx - derivative (P 0) * h
  | succ n ih =>
    have h := hP.recurrence (n + 1)
    have hx := hd (n + 1)
    simp only [prevPoly] at h hx
    rw [Finset.sum_range_succ, ih]
    linear_combination P (n + 1) * hx - derivative (P (n + 1)) * h

theorem eval_zero_ne {K : Type*} [Field K] [Algebra ℝ K] (x : K) : aeval x (P 0) ≠ 0 := by
  have h := eq_C_of_natDegree_eq_zero (hP.natDegree_eq 0)
  have h1 : (P 0).coeff 0 ≠ 0 := by
    rw [hP.coeff_self]
    exact (hP.leadingCoeff_pos 0).ne'
  rw [h, aeval_C]
  exact (_root_.map_ne_zero _).2 h1

theorem sum_sq_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    0 < ∑ j ∈ Finset.range n, (P j).eval x ^ 2 := by
  have h : (P 0).eval x ≠ 0 := by simpa using hP.eval_zero_ne x
  exact (pow_pos (abs_pos.2 h) 2).trans_le ((sq_abs _).le.trans
    (Finset.single_le_sum (f := fun j => (P j).eval x ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_range.2 hn)))

/-- The Wronskian of two neighbours is positive. -/
theorem wronskian_pos (n : ℕ) (x : ℝ) : 0 <
    (derivative (P (n + 1))).eval x * (P n).eval x -
      (derivative (P n)).eval x * (P (n + 1)).eval x := by
  have h := congrArg (eval x) (hP.christoffel_darboux_diag n)
  rw [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_mul, eval_mul] at h
  simp only [eval_pow] at h
  have h1 := hP.sum_sq_pos n.succ_pos x
  rw [Nat.succ_eq_add_one, h] at h1
  exact pos_of_mul_pos_right h1 (hP.recA_pos n).le

/-! ### The kernel -/

theorem degree_cdKernel_lt (n : ℕ) (x : ℝ) : (cdKernel P n x).degree < n := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
  rw [cdKernel, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [coeff_C_mul, hP.coeff_of_lt ((Finset.mem_range.1 hj).trans_le hm), mul_zero]

omit hP in
theorem eval_cdKernel_self (n : ℕ) (x : ℝ) :
    (cdKernel P n x).eval x = ∑ j ∈ Finset.range n, (P j).eval x ^ 2 := by
  rw [cdKernel, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C, sq]

/-- The kernel reproduces the polynomials of a degree less than `n`. -/
theorem apply_cdKernel {n : ℕ} {f : ℝ[X]} (hf : f.degree < n) (x : ℝ) :
    L (cdKernel P n x * f) = f.eval x := by
  have h1 : f.eval x = ∑ j ∈ Finset.range n, L (P j * f) * (P j).eval x := by
    conv_lhs => rw [hP.expansion hf]
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C]
  rw [h1, cdKernel, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : C ((P j).eval x) * P j * f = (P j).eval x • (P j * f) := by
    rw [smul_eq_C_mul]
    ring
  rw [h2, map_smul, smul_eq_mul, mul_comm]

/-- The identity behind the Christoffel function. -/
theorem apply_sq_eq {n : ℕ} (hn : 0 < n) {f : ℝ[X]} (hf : f.degree < n) (x : ℝ) :
    L (f * f) = christoffelFn P n x * f.eval x ^ 2 +
      L ((f - C (christoffelFn P n x * f.eval x) * cdKernel P n x) *
        (f - C (christoffelFn P n x * f.eval x) * cdKernel P n x)) := by
  have hpos := hP.sum_sq_pos hn x
  set c := christoffelFn P n x * f.eval x with hc
  have h1 : ∀ d : ℝ, (f - C d * cdKernel P n x) * (f - C d * cdKernel P n x) =
      f * f - (2 * d) • (cdKernel P n x * f) + (d * d) • (cdKernel P n x * cdKernel P n x) := by
    intro d
    rw [smul_eq_C_mul, smul_eq_C_mul, C_mul, C_mul, C_ofNat]
    ring
  rw [h1 c, map_add, map_sub, map_smul, map_smul, hP.apply_cdKernel hf,
    hP.apply_cdKernel (hP.degree_cdKernel_lt n x), eval_cdKernel_self, smul_eq_mul, smul_eq_mul, hc,
    christoffelFn]
  field_simp
  ring

/-! ### The zeros -/

/-- If `p_n = r q` with a `q` of a degree less than `n`, then `L (r q q) = 0`. -/
theorem apply_factor {n : ℕ} {r q : ℝ[X]} (h : P n = r * q) (hq : q.degree < n) :
    L (r * q * q) = 0 := by
  rw [← h]
  exact hP.apply_eq_zero hq

end OrthoSeq

/-- An orthonormal sequence exists for each positive functional. -/
theorem exists_orthoSeq {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : ∀ f : ℝ[X], f ≠ 0 → 0 < L (f * f)) :
    ∃ P, OrthoSeq L P := by
  have h : ∀ n : ℕ, ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      ∀ f : ℝ[X], f.degree < n → L (q * f) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      choose! q hm hd ho using ih
      set S := ∑ j ∈ Finset.range n, C (L (q j * X ^ n) / L (q j * q j)) * q j with hS
      have hSd : S.degree < n := by
        refine (degree_lt_iff_coeff_zero _ _).2 fun m hmn => ?_
        rw [hS, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hd j hj').trans_lt (hj'.trans_le hmn)),
          mul_zero]
      have hdeg : (X ^ n - S).degree = ((n : ℕ) : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
      refine ⟨X ^ n - S, monic_X_pow_sub hSd, natDegree_eq_of_degree_eq_some hdeg, ?_⟩
      intro f hf
      have hij : ∀ i < n, ∀ j < n, i ≠ j → L (q i * q j) = 0 := by
        intro i hi j hj hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · rw [mul_comm]
          exact ho j hj _ (degree_lt_of_natDegree ((hd i hi).trans_lt h1))
        · exact ho i hi _ (degree_lt_of_natDegree ((hd j hj).trans_lt h1))
      obtain ⟨c, hc⟩ := exists_sum_of_degree_lt (P := q)
        (fun j hj => ⟨hd j hj, (hm j hj).ne_zero⟩) hf
      rw [hc, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have h1 : (X ^ n - S) * (C (c j) * q j) = c j • (q j * X ^ n -
          ∑ i ∈ Finset.range n, (L (q i * X ^ n) / L (q i * q i)) • (q i * q j)) := by
        have h2 : ∑ i ∈ Finset.range n, (L (q i * X ^ n) / L (q i * q i)) • (q i * q j) =
            S * q j := by
          rw [hS, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul, mul_assoc]
        rw [h2, smul_eq_C_mul]
        ring
      have h3 : ∑ i ∈ Finset.range n, L ((L (q i * X ^ n) / L (q i * q i)) • (q i * q j)) =
          L (q j * X ^ n) := by
        rw [Finset.sum_eq_single j]
        · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hL _ (hm j hj').ne_zero).ne']
        · intro i hi hne
          rw [map_smul, hij i (Finset.mem_range.1 hi) j hj' hne, smul_zero]
        · exact fun h4 => absurd hj h4
      rw [h1, map_smul, map_sub, map_sum, h3, sub_self, smul_zero]
  choose q hm hd ho using h
  have hp : ∀ n, 0 < √(L (q n * q n)) := fun n => Real.sqrt_pos.2 (hL _ (hm n).ne_zero)
  refine ⟨fun n => C (√(L (q n * q n)))⁻¹ * q n, ⟨fun n => ?_, fun n => ?_, fun m n => ?_⟩⟩
  · rw [natDegree_C_mul (inv_pos.2 (hp n)).ne', hd]
  · rw [leadingCoeff_mul, leadingCoeff_C, (hm n).leadingCoeff, mul_one]
    exact inv_pos.2 (hp n)
  · have h1 : C (√(L (q m * q m)))⁻¹ * q m * (C (√(L (q n * q n)))⁻¹ * q n) =
        ((√(L (q m * q m)))⁻¹ * (√(L (q n * q n)))⁻¹) • (q m * q n) := by
      rw [smul_eq_C_mul, C_mul]
      ring
    rw [h1, map_smul, smul_eq_mul]
    rcases lt_trichotomy m n with hlt | heq | hlt
    · rw [ite_eq_right hlt.ne, mul_comm (q m) (q n), ho n _
        (degree_lt_of_natDegree ((hd m).trans_lt hlt)), mul_zero]
    · subst heq
      have h2 := Real.mul_self_sqrt (hL _ (hm m).ne_zero).le
      have h3 := (hp m).ne'
      rw [ite_eq_left rfl]
      nth_rewrite 3 [← h2]
      field_simp
    · rw [ite_eq_right hlt.ne', ho m _ (degree_lt_of_natDegree ((hd n).trans_lt hlt)), mul_zero]

/-! ## The orthonormal polynomials of a measure -/

/-- The *orthonormal polynomials of a measure* `μ` are the polynomials `p_0, p_1, p_2, …` such that
`p_n` has the degree `n` with a first coefficient `κ_n > 0`, and `∫ p_m p_n dμ` is `1` for `m = n`
and `0` for `m ≠ n`. The number `p_{-1} = 0` of the book is `prevPoly P 0`. The coefficients are
real here; `opol_recurrence_unique` shows that polynomials with complex coefficients give nothing
new. -/
@[book "def:opol-orthonormal"]
structure IsOrthonormalPolynomials (μ : Measure ℝ) (P : ℕ → ℝ[X]) : Prop where
  natDegree_eq : ∀ n, (P n).natDegree = n
  leadingCoeff_pos : ∀ n, 0 < (P n).leadingCoeff
  orth : ∀ m n, ∫ x, (P m).eval x * (P n).eval x ∂μ = if m = n then 1 else 0

/-- The number `b_n = ∫ x p_n(x)^2 dμ(x)`. -/
noncomputable def recB (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  ∫ x, x * (P n).eval x ^ 2 ∂μ

section Measure

variable {μ : Measure ℝ} (hμ : IsMomentMeasure μ)

include hμ

theorem isOrthonormalPolynomials_iff {P : ℕ → ℝ[X]} :
    IsOrthonormalPolynomials μ P ↔ OrthoSeq hμ.functional P := by
  have h : ∀ m n, ∫ x, (P m).eval x * (P n).eval x ∂μ = hμ.functional (P m * P n) := by
    intro m n
    rw [hμ.functional_apply]
    simp only [eval_mul]
  exact ⟨fun H => ⟨H.1, H.2, fun m n => (h m n).symm.trans (H.3 m n)⟩,
    fun H => ⟨H.1, H.2, fun m n => (h m n).trans (H.3 m n)⟩⟩

theorem recB_eq (P : ℕ → ℝ[X]) (n : ℕ) : recB μ P n = hμ.functional (X * (P n * P n)) := by
  rw [hμ.functional_apply, recB]
  simp only [eval_mul, eval_X, sq]

theorem IsOrthonormalPolynomials.orthoSeq {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) :
    OrthoSeq hμ.functional P := (isOrthonormalPolynomials_iff hμ).1 hP

omit hμ in
/-- A polynomial with complex coefficients has a real part and an imaginary part. -/
theorem exists_re_im (p : ℂ[X]) : ∃ u v : ℝ[X],
    p = u.map Complex.ofRealHom + C Complex.I * v.map Complex.ofRealHom ∧
      (∀ i, u.coeff i = (p.coeff i).re) ∧ ∀ i, v.coeff i = (p.coeff i).im := by
  have key : ∀ g : ℂ → ℝ, g 0 = 0 → ∀ i,
      (∑ j ∈ Finset.range (p.natDegree + 1), C (g (p.coeff j)) * X ^ j : ℝ[X]).coeff i =
        g (p.coeff i) := by
    intro g hg i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by lia), hg]
  refine ⟨_, _, ?_, key Complex.re Complex.zero_re, key Complex.im Complex.zero_im⟩
  ext i : 2
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, key Complex.re Complex.zero_re,
    key Complex.im Complex.zero_im]
  apply Complex.ext <;> simp

omit hμ in
theorem eval_ofReal_map (f : ℝ[X]) (x : ℝ) :
    (f.map Complex.ofRealHom).eval (x : ℂ) = (f.eval x : ℝ) := by
  have h : (x : ℂ) = Complex.ofRealHom x := rfl
  rw [h, eval_map_apply]
  rfl

theorem integral_re_im (f g : ℝ[X]) :
    ∫ x, (((f.eval x : ℝ) : ℂ) + Complex.I * ((g.eval x : ℝ) : ℂ)) ∂μ =
      (hμ.functional f : ℂ) + Complex.I * (hμ.functional g : ℂ) := by
  rw [integral_add (f := fun x => ((f.eval x : ℝ) : ℂ))
    (g := fun x => Complex.I * ((g.eval x : ℝ) : ℂ)) (hμ.integrable_eval f).ofReal
    ((hμ.integrable_eval g).ofReal.const_mul _)]
  rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  rfl

/-- The measure `μ` has exactly one sequence of orthonormal polynomials.

Partial: This is the existence and the uniqueness. Two parts are left out here: the coefficients
are real by `opol_recurrence_unique`, and the recurrence is `opol_recurrence`. -/
@[book "thm:opol-recurrence"]
theorem opol_recurrence_existsUnique : ∃! P, IsOrthonormalPolynomials μ P := by
  obtain ⟨P, hP⟩ := exists_orthoSeq fun f hf => hμ.functional_sq_pos hf
  refine ⟨P, (isOrthonormalPolynomials_iff hμ).2 hP, fun Q hQ => funext fun n => ?_⟩
  have hQ' := hQ.orthoSeq hμ
  refine hP.eq_of_orthogonal (fun f hf => hμ.functional_sq_pos hf) (hQ'.natDegree_eq n)
    (hQ'.leadingCoeff_pos n) (fun f hf => hQ'.apply_eq_zero hf) ?_
  rw [hQ'.orth, ite_eq_left rfl]

/-- The coefficients of the orthonormal polynomials are real: let the polynomials `q_n` have complex
coefficients, the degree `n` and a first coefficient `κ > 0`, and let `∫ q_m q_n dμ` be `1` for
`m = n` and `0` for `m ≠ n`. Then `q_n = p_n` for all `n`.

Partial: This is the part on the real coefficients. Two parts are left out here: the existence of
exactly one sequence is `opol_recurrence_existsUnique`, and the recurrence is `opol_recurrence`. -/
@[book "thm:opol-recurrence"]
theorem opol_recurrence_unique {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {Q : ℕ → ℂ[X]}
    (hd : ∀ n, (Q n).natDegree = n) (hc : ∀ n, ∃ κ : ℝ, 0 < κ ∧ (Q n).leadingCoeff = κ)
    (ho : ∀ m n, ∫ x : ℝ, (Q m).eval (x : ℂ) * (Q n).eval (x : ℂ) ∂μ = if m = n then 1 else 0)
    (n : ℕ) : Q n = (P n).map Complex.ofRealHom := by
  have hP' := hP.orthoSeq hμ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨u, v, huv, hu, hv⟩ := exists_re_im (Q n)
    obtain ⟨κ, hκ, hl⟩ := hc n
    have hln : (Q n).coeff n = κ := by rw [← hl, leadingCoeff, hd]
    have hvd : v.degree < n := by
      refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
      rw [hv]
      rcases hm.eq_or_lt with h | h
      · rw [← h, hln, Complex.ofReal_im]
      · rw [coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt h), Complex.zero_im]
    have hun : u.coeff n = κ := by rw [hu, hln, Complex.ofReal_re]
    have hud : u.natDegree = n := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
        (le_natDegree_of_ne_zero (hun.trans_ne hκ.ne'))
      rw [hu, coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt hm), Complex.zero_re]
    have hj : ∀ j < n, hμ.functional (P j * u) = 0 ∧ hμ.functional (P j * v) = 0 := by
      intro j hj
      have h1 := ho j n
      rw [ite_eq_right hj.ne] at h1
      have h2 : ∀ x : ℝ, (Q j).eval (x : ℂ) * (Q n).eval (x : ℂ) =
          (((P j * u).eval x : ℝ) : ℂ) + Complex.I * (((P j * v).eval x : ℝ) : ℂ) := by
        intro x
        rw [ih j hj, huv, eval_add, eval_mul, eval_C, eval_ofReal_map, eval_ofReal_map,
          eval_ofReal_map, eval_mul, eval_mul]
        push_cast
        ring
      simp only [h2] at h1
      rw [integral_re_im hμ] at h1
      have h3 := congrArg Complex.re h1
      have h4 := congrArg Complex.im h1
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at h3 h4
      exact ⟨h3, h4⟩
    have hv0 : v = 0 := by
      by_contra hne
      exact (hμ.functional_sq_pos hne).ne'
        (hP'.apply_eq_zero_of_forall (fun j h => (hj j h).2) hvd)
    have h1 : hμ.functional (u * u) = 1 := by
      have h1 := ho n n
      rw [ite_eq_left rfl] at h1
      have h2 : ∀ x : ℝ, (Q n).eval (x : ℂ) * (Q n).eval (x : ℂ) =
          (((u * u).eval x : ℝ) : ℂ) + Complex.I * (((0 : ℝ[X]).eval x : ℝ) : ℂ) := by
        intro x
        rw [huv, hv0, Polynomial.map_zero, mul_zero, add_zero, eval_ofReal_map, eval_mul,
          eval_zero]
        push_cast
        ring
      simp only [h2] at h1
      rw [integral_re_im hμ, map_zero, Complex.ofReal_zero, mul_zero, add_zero] at h1
      exact_mod_cast h1
    have hup : u = P n := by
      refine hP'.eq_of_orthogonal (fun f hf => hμ.functional_sq_pos hf) hud ?_
        (fun f hf => hP'.apply_eq_zero_of_forall (fun j h => (hj j h).1) hf) h1
      rw [leadingCoeff, hud, hun]
      exact hκ
    rw [huv, hv0, Polynomial.map_zero, mul_zero, add_zero, hup]

/-- With `a_n = κ_{n-1} / κ_n > 0` for `n ≥ 1` and `b_n = ∫ x p_n(x)^2 dμ(x)` the orthonormal
polynomials satisfy `x p_n = a_{n+1} p_{n+1} + b_n p_n + a_n p_{n-1}` for all `n ≥ 0`, where
`p_{-1} = 0`.

Partial: This is the recurrence. Two parts are left out here: the existence of exactly one sequence
is `opol_recurrence_existsUnique`, and the coefficients are real by `opol_recurrence_unique`. -/
@[book "thm:opol-recurrence"]
theorem opol_recurrence {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) (n : ℕ) :
    0 < recA P (n + 1) ∧ X * P n = C (recA P (n + 1)) * P (n + 1) + C (recB μ P n) * P n +
      C (recA P n) * prevPoly P n := by
  have hP' := hP.orthoSeq hμ
  refine ⟨hP'.recA_pos n, ?_⟩
  rw [recB_eq hμ]
  exact hP'.recurrence n

/-- The formula of Christoffel and Darboux. For all complex `x ≠ y` the sum of `p_j(x) p_j(y)` over
`j = 0, …, n` is `a_{n+1} (p_{n+1}(x) p_n(y) - p_n(x) p_{n+1}(y)) / (x - y)`, and for all complex
`x` the sum of `p_j(x)^2` is `a_{n+1} (p_{n+1}'(x) p_n(x) - p_n'(x) p_{n+1}(x))`. -/
@[book "thm:opol-christoffel-darboux"]
theorem opol_christoffel_darboux {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) (n : ℕ) :
    (∀ x y : ℂ, x ≠ y → ∑ j ∈ Finset.range (n + 1), aeval x (P j) * aeval y (P j) =
      recA P (n + 1) * ((aeval x (P (n + 1)) * aeval y (P n) -
        aeval x (P n) * aeval y (P (n + 1))) / (x - y))) ∧
    ∀ x : ℂ, ∑ j ∈ Finset.range (n + 1), aeval x (P j) ^ 2 =
      recA P (n + 1) * (aeval x (derivative (P (n + 1))) * aeval x (P n) -
        aeval x (derivative (P n)) * aeval x (P (n + 1))) := by
  have hP' := hP.orthoSeq hμ
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · have h := hP'.christoffel_darboux x y n
    rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.2 hxy), mul_comm]
    exact h
  · have h := congrArg (aeval x) (hP'.christoffel_darboux_diag n)
    simp only [map_sum, map_pow, map_mul, map_sub, aeval_C] at h
    exact h

/-- Let `n ≥ 1`. Among the polynomials `p` with complex coefficients, a degree less than `n` and
`p(x) = 1`, the least value of `∫ |p|^2 dμ` is `λ_n(x) = 1 / ∑_{j < n} p_j(x)^2 = 1 / K_n(x, x)`.
Only the polynomial `p(t) = λ_n(x) K_n(x, t)` has this value. -/
@[book "prop:opol-christoffel-function"]
theorem opol_christoffel_function {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ}
    (hn : 1 ≤ n) (x : ℝ) :
    IsLeast {I : ℝ | ∃ p : ℂ[X], p.degree < n ∧ p.eval (x : ℂ) = 1 ∧
        I = ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂μ} (christoffelFn P n x) ∧
      ∀ p : ℂ[X], p.degree < n → p.eval (x : ℂ) = 1 →
        ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂μ = christoffelFn P n x →
          p = (C (christoffelFn P n x) * cdKernel P n x).map Complex.ofRealHom := by
  have hP' := hP.orthoSeq hμ
  have hsq : ∀ f : ℝ[X], 0 ≤ hμ.functional (f * f) := by
    intro f
    rcases eq_or_ne f 0 with h | h
    · rw [h, mul_zero, map_zero]
    · exact (hμ.functional_sq_pos h).le
  have key : ∀ p : ℂ[X], p.degree < n → p.eval (x : ℂ) = 1 → ∃ u v : ℝ[X],
      p = u.map Complex.ofRealHom + C Complex.I * v.map Complex.ofRealHom ∧
      ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂μ = christoffelFn P n x +
        hμ.functional ((u - C (christoffelFn P n x) * cdKernel P n x) *
          (u - C (christoffelFn P n x) * cdKernel P n x)) + hμ.functional (v * v) := by
    intro p hp h1
    obtain ⟨u, v, huv, hu, hv⟩ := exists_re_im p
    refine ⟨u, v, huv, ?_⟩
    have hud : u.degree < n := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
      rw [hu, (degree_lt_iff_coeff_zero _ _).1 hp m hm, Complex.zero_re]
    have hev : ∀ t : ℝ,
        p.eval (t : ℂ) = ((u.eval t : ℝ) : ℂ) + Complex.I * ((v.eval t : ℝ) : ℂ) := by
      intro t
      rw [huv, eval_add, eval_mul, eval_C, eval_ofReal_map, eval_ofReal_map]
    have hux : u.eval x = 1 := by
      have h2 := congrArg Complex.re ((hev x).symm.trans h1)
      simpa using h2
    have hn2 : ∀ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 = (u * u + v * v).eval t := by
      intro t
      rw [hev, Complex.sq_norm, Complex.normSq_apply, eval_add, eval_mul, eval_mul]
      simp
    have h3 := hP'.apply_sq_eq hn hud x
    rw [hux, one_pow, mul_one] at h3
    simp only [hn2]
    rw [← hμ.functional_apply, map_add, h3]
  have hpos : 0 < ∑ j ∈ Finset.range n, (P j).eval x ^ 2 := hP'.sum_sq_pos hn x
  refine ⟨⟨⟨(C (christoffelFn P n x) * cdKernel P n x).map Complex.ofRealHom, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · refine degree_map_le.trans_lt ((degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
    rw [coeff_C_mul, (degree_lt_iff_coeff_zero _ _).1 (hP'.degree_cdKernel_lt n x) m hm, mul_zero]
  · rw [eval_ofReal_map, eval_mul, eval_C, OrthoSeq.eval_cdKernel_self, christoffelFn,
      one_div_mul_cancel hpos.ne', Complex.ofReal_one]
  · have h1 : ∀ t : ℝ, ‖((C (christoffelFn P n x) * cdKernel P n x).map
        Complex.ofRealHom).eval (t : ℂ)‖ ^ 2 =
        ((christoffelFn P n x * christoffelFn P n x) • (cdKernel P n x * cdKernel P n x)).eval
          t := by
      intro t
      rw [eval_ofReal_map, Complex.norm_real, Real.norm_eq_abs, sq_abs, eval_mul, eval_C, eval_smul,
        eval_mul, smul_eq_mul]
      ring
    simp only [h1]
    rw [← hμ.functional_apply, map_smul, hP'.apply_cdKernel (hP'.degree_cdKernel_lt n x),
      OrthoSeq.eval_cdKernel_self, smul_eq_mul, christoffelFn]
    field_simp
  · rintro I ⟨p, hp, h1, rfl⟩
    obtain ⟨u, v, -, h2⟩ := key p hp h1
    rw [h2, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (hsq _) (hsq _))
  · intro p hp h1 h2
    obtain ⟨u, v, huv, h3⟩ := key p hp h1
    have h4 := hsq (u - C (christoffelFn P n x) * cdKernel P n x)
    have h5 := hsq v
    have h6 : u - C (christoffelFn P n x) * cdKernel P n x = 0 := by
      by_contra h
      exact (hμ.functional_sq_pos h).ne' (by linarith)
    have h7 : v = 0 := by
      by_contra h
      exact (hμ.functional_sq_pos h).ne' (by linarith)
    rw [huv, h7, Polynomial.map_zero, mul_zero, add_zero, sub_eq_zero.1 h6]

/-! ## The zeros -/

omit hμ in
/-- Let the Wronskian `u' v - v' u` be positive. Then `v` has a zero between two zeros of `u`. -/
theorem exists_root_between {u v : ℝ[X]}
    (h : ∀ x, 0 < (derivative u).eval x * v.eval x - (derivative v).eval x * u.eval x) {x y : ℝ}
    (hxy : x < y) (hx : u.eval x = 0) (hy : u.eval y = 0) : ∃ z ∈ Ioo x y, v.eval z = 0 := by
  by_contra! hne
  have hv : ∀ z ∈ Icc x y, v.eval z ≠ 0 := by
    intro z hz hvz
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hz with h1 | h1 | h1
    · have h2 := h z
      rw [hvz, h1, hx] at h2
      simp at h2
    · have h2 := h z
      rw [hvz, h1, hy] at h2
      simp at h2
    · exact hne z h1 hvz
  have hder : ∀ z ∈ Icc x y, HasDerivAt (fun t => u.eval t / v.eval t)
      (((derivative u).eval z * v.eval z - u.eval z * (derivative v).eval z) / v.eval z ^ 2) z :=
    fun z hz => (u.hasDerivAt z).fun_div (v.hasDerivAt z) (hv z hz)
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hxy
    (fun z hz => (hder z hz).continuousAt.continuousWithinAt) (by simp only [hx, hy, zero_div])
    fun z hz => hder z (Ioo_subset_Icc_self hz)
  have h1 := h c
  rcases div_eq_zero_iff.1 h0 with h2 | h2
  · linarith [mul_comm (u.eval c) ((derivative v).eval c)]
  · exact hv c (Ioo_subset_Icc_self hc) (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- All complex zeros of `p_n` are real. -/
theorem im_eq_zero_of_root {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) {n : ℕ} {z : ℂ}
    (hz : aeval z (P n) = 0) : z.im = 0 := by
  by_contra him
  obtain ⟨q, hq⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero (P n) hz him
  set r : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) with hr
  have hr2 : r.natDegree = 2 := by
    rw [hr]
    compute_degree!
  have h0 := hP.ne_zero n
  have hq0 : q ≠ 0 := fun h => h0 (by rw [hq, h, mul_zero])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hq, h, zero_mul])
  have hdeg := hP.natDegree_eq n
  rw [hq, natDegree_mul hr0 hq0, hr2] at hdeg
  refine (hμ.functional_pos (mul_ne_zero (mul_ne_zero hr0 hq0) hq0) fun x _ => ?_).ne'
    (hP.apply_factor hq (degree_lt_of_natDegree (by lia)))
  rw [mul_assoc, eval_mul, eval_mul]
  refine mul_nonneg ?_ (mul_self_nonneg _)
  have h1 : r.eval x = (x - z.re) ^ 2 + z.im ^ 2 := by
    rw [hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [h1]
  positivity

theorem splits_orthonormal {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) (n : ℕ) :
    (P n).Splits := by
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_
  have h1 : aeval z (P n) = 0 := by
    have := (mem_roots'.1 hz).2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  exact ⟨z.re, Complex.ext rfl (im_eq_zero_of_root hμ hP h1).symm⟩

theorem derivative_ne_zero_of_root {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) {n : ℕ} {x : ℝ}
    (hx : (P n).eval x = 0) : (derivative (P n)).eval x ≠ 0 := by
  intro h
  rcases n with _ | n
  · exact hP.eval_zero_ne x (by simpa using hx)
  · have h1 := hP.wronskian_pos n x
    rw [h, hx] at h1
    simp at h1

theorem nodup_roots_orthonormal {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) (n : ℕ) :
    (P n).roots.Nodup := by
  refine Multiset.nodup_iff_count_le_one.2 fun x => ?_
  rw [count_roots]
  by_contra! h
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot (hP.ne_zero n)).1 h
  exact derivative_ne_zero_of_root hμ hP h1 h2

/-- The set of the zeros of `p_n` has `n` elements. -/
theorem card_roots_orthonormal {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) (n : ℕ) :
    (P n).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_orthonormal hμ hP n),
    splits_iff_card_roots.1 (splits_orthonormal hμ hP n), hP.natDegree_eq]

/-- On both sides of a zero of `p_n` there are points of the support. -/
theorem exists_support_lt_root {P : ℕ → ℝ[X]} (hP : OrthoSeq hμ.functional P) {n : ℕ} {z : ℝ}
    (hz : (P n).IsRoot z) : (∃ y ∈ μ.support, y < z) ∧ ∃ y ∈ μ.support, z < y := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hz
  have h0 := hP.ne_zero n
  have hq0 : q ≠ 0 := fun h => h0 (by rw [hq, h, mul_zero])
  have hr0 : (X - C z : ℝ[X]) ≠ 0 := X_sub_C_ne_zero z
  have hdeg := hP.natDegree_eq n
  rw [hq, natDegree_mul hr0 hq0, natDegree_X_sub_C] at hdeg
  have hqd : q.degree < n := degree_lt_of_natDegree (by lia)
  have h1 := hP.apply_factor hq hqd
  have hne := mul_ne_zero (mul_ne_zero hr0 hq0) hq0
  constructor
  · by_contra! h
    refine (hμ.functional_pos hne fun x hx => ?_).ne' h1
    rw [mul_assoc, eval_mul, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_nonneg (sub_nonneg.2 (h x hx)) (mul_self_nonneg _)
  · by_contra! h
    have h2 : 0 < hμ.functional (-((X - C z) * q * q)) := by
      refine hμ.functional_pos (neg_ne_zero.2 hne) fun x hx => ?_
      rw [eval_neg, mul_assoc, eval_mul, eval_mul, eval_sub, eval_X, eval_C, ← neg_mul, neg_sub]
      exact mul_nonneg (sub_nonneg.2 (h x hx)) (mul_self_nonneg _)
    rw [map_neg, h1, neg_zero] at h2
    exact lt_irrefl _ h2

/-- Let `n ≥ 1`, and let `I` be the smallest closed interval that contains the support of `μ`. It is
the closure of the convex hull.

1. The polynomial `p_n` has `n` different real zeros. All of them are simple and lie in the interior
   of `I`.
2. Between two zeros of `p_{n+1}` next to each other there is exactly one zero of `p_n`. -/
@[book "thm:opol-zeros"]
theorem opol_zeros {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) (n : ℕ) :
    ((P n).roots.toFinset.card = n ∧ ∀ x ∈ (P n).roots.toFinset, (P n).rootMultiplicity x = 1 ∧
      x ∈ interior (closure (convexHull ℝ μ.support))) ∧
    ∀ x y, x < y → (P (n + 1)).eval x = 0 → (P (n + 1)).eval y = 0 →
      (∀ z ∈ Ioo x y, (P (n + 1)).eval z ≠ 0) → ∃! z, z ∈ Ioo x y ∧ (P n).eval z = 0 := by
  have hP' := hP.orthoSeq hμ
  refine ⟨⟨card_roots_orthonormal hμ hP' n, fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
  · have h1 := Multiset.mem_toFinset.1 hx
    rw [← count_roots]
    exact Multiset.count_eq_one_of_mem (nodup_roots_orthonormal hμ hP' n) h1
  · have h1 := (mem_roots'.1 (Multiset.mem_toFinset.1 hx)).2
    obtain ⟨⟨a, ha, hax⟩, b, hb, hxb⟩ := exists_support_lt_root hμ hP' h1
    have h2 : Ioo a b ⊆ closure (convexHull ℝ μ.support) :=
      Ioo_subset_Icc_self.trans (((convex_convexHull ℝ _).ordConnected.out
        (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)).trans subset_closure)
    exact interior_maximal h2 isOpen_Ioo ⟨hax, hxb⟩
  · intro x y hxy hx hy hne
    obtain ⟨z, hz, hz0⟩ := exists_root_between (hP'.wronskian_pos n) hxy hx hy
    refine ⟨z, ⟨hz, hz0⟩, fun w ⟨hw, hw0⟩ => ?_⟩
    have hW : ∀ t, 0 < (derivative (P n)).eval t * (-P (n + 1)).eval t -
        (derivative (-P (n + 1))).eval t * (P n).eval t := by
      intro t
      rw [derivative_neg, eval_neg, eval_neg]
      linarith [hP'.wronskian_pos n t]
    by_contra hwz
    rcases lt_or_gt_of_ne hwz with h1 | h1
    · obtain ⟨t, ht, ht0⟩ := exists_root_between hW h1 hw0 hz0
      rw [eval_neg, neg_eq_zero] at ht0
      exact hne t ⟨hw.1.trans ht.1, ht.2.trans hz.2⟩ ht0
    · obtain ⟨t, ht, ht0⟩ := exists_root_between hW h1 hz0 hw0
      rw [eval_neg, neg_eq_zero] at ht0
      exact hne t ⟨hz.1.trans ht.1, ht.2.trans hw.2⟩ ht0

/-! ## The Jacobi matrix -/

/-- The `n × n` *Jacobi matrix* with the diagonal `b_0, …, b_{n-1}` and the numbers
`a_1, …, a_{n-1}` beside the diagonal. -/
def jacobiMatrix (a b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = j then b i else if (i : ℕ) + 1 = j then a j else
    if (j : ℕ) + 1 = i then a i else 0

omit hμ in
/-- One row of the Jacobi matrix times a vector. The vector is given by a sequence `w`. -/
theorem jacobiMatrix_mulVec {K : Type*} [Field K] [Algebra ℝ K] (a b : ℕ → ℝ) (n : ℕ) (w : ℕ → K)
    (j : Fin n) : ((jacobiMatrix a b n).map (algebraMap ℝ K)).mulVec (fun i : Fin n => w i) j =
      algebraMap ℝ K (b j) * w j +
        (if (j : ℕ) + 1 < n then algebraMap ℝ K (a (j + 1)) * w (j + 1) else 0) +
          if 0 < (j : ℕ) then algebraMap ℝ K (a j) * w (j - 1) else 0 := by
  obtain ⟨j, hj⟩ := j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jacobiMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap ℝ K (if j = i then b j else
    if j + 1 = i then a i else if i + 1 = j then a j else 0) * w i) n]
  have h1 : ∀ i ∈ Finset.range n, algebraMap ℝ K (if j = i then b j else
      if j + 1 = i then a i else if i + 1 = j then a j else 0) * w i =
      (if j = i then algebraMap ℝ K (b j) * w j else 0) +
        (if j + 1 = i then algebraMap ℝ K (a (j + 1)) * w (j + 1) else 0) +
          if j - 1 = i then (if 0 < j then algebraMap ℝ K (a j) * w (j - 1) else 0) else 0 := by
    intro i _
    rcases eq_or_ne j i with h | h
    · subst h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp
      · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by lia), ite_eq_right (by lia),
          add_zero, add_zero]
    rcases eq_or_ne (j + 1) i with h' | h'
    · subst h'
      rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right h, ite_eq_left rfl, ite_eq_right (by lia),
        zero_add, add_zero]
    rcases eq_or_ne (i + 1) j with h'' | h''
    · subst h''
      rw [ite_eq_right h, ite_eq_right h', ite_eq_left rfl, ite_eq_right h, ite_eq_right h',
        zero_add, zero_add, Nat.add_sub_cancel, ite_eq_left rfl, ite_eq_left i.succ_pos]
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h'', ite_eq_right h, ite_eq_right h',
        map_zero, zero_mul, add_zero, zero_add]
      split_ifs with h3 h4
      · lia
      · rfl
      · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hj),
    ite_eq_left (Finset.mem_range.2 (by lia : j - 1 < n))]
  simp only [Finset.mem_range]

omit hμ in
theorem jacobiMatrix_mulVec_real (a b : ℕ → ℝ) (n : ℕ) (w : ℕ → ℝ) (j : Fin n) :
    (jacobiMatrix a b n).mulVec (fun i : Fin n => w i) j =
      b j * w j + (if (j : ℕ) + 1 < n then a (j + 1) * w (j + 1) else 0) +
          if 0 < (j : ℕ) then a j * w (j - 1) else 0 := by
  have h := jacobiMatrix_mulVec (K := ℝ) a b n w j
  have h1 : (jacobiMatrix a b n).map (algebraMap ℝ ℝ) = jacobiMatrix a b n := by
    ext i k
    simp
  rw [h1] at h
  simpa using h

/-- Part 1 for a field that contains `ℝ`. -/
theorem jacobiMatrix_mulVec_eval {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {K : Type*}
    [Field K] [Algebra ℝ K] (n : ℕ) (x : K) :
    ((jacobiMatrix (recA P) (recB μ P) n).map (algebraMap ℝ K)).mulVec
        (fun i : Fin n => aeval x (P i)) =
      (x • fun i : Fin n => aeval x (P i)) -
        (algebraMap ℝ K (recA P n) * aeval x (P n)) •
          fun i : Fin n => if (i : ℕ) + 1 = n then 1 else 0 := by
  ext j
  rw [jacobiMatrix_mulVec _ _ _ (fun i => aeval x (P i))]
  have h := congrArg (aeval x) (opol_recurrence hμ hP j).2
  simp only [map_add, map_mul, aeval_X, aeval_C] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  have hj := j.2
  have h3 : (if 0 < (j : ℕ) then algebraMap ℝ K (recA P j) * aeval x (P (j - 1)) else 0) =
      algebraMap ℝ K (recA P j) * aeval x (prevPoly P j) := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · rw [h0]
      simp [prevPoly]
    · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by lia⟩
      rw [hk]
      simp [prevPoly]
  rw [h3]
  rcases eq_or_ne ((j : ℕ) + 1) n with h1 | h1
  · rw [ite_eq_right (by lia), ite_eq_left h1, h1]
    ring
  · rw [ite_eq_left (by lia), ite_eq_right h1]
    ring

theorem isRoot_charpoly_jacobiMatrix {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : (P n).IsRoot x) :
    Module.End.HasEigenvector (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x
      (fun i : Fin n => (P i).eval x) := by
  have hP' := hP.orthoSeq hμ
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
  · have h := jacobiMatrix_mulVec_eval hμ hP (K := ℝ) n x
    have h1 : (jacobiMatrix (recA P) (recB μ P) n).map (algebraMap ℝ ℝ) =
        jacobiMatrix (recA P) (recB μ P) n := by
      ext i k
      simp
    have h2 : aeval x (P n) = 0 := by simpa using hx
    rw [h1, h2, mul_zero, zero_smul, sub_zero] at h
    simpa using h
  · have h1 := congrFun h ⟨0, hn⟩
    exact hP'.eval_zero_ne x (by simpa using h1)

/-- `p_n(x) = κ_n det (x I - J_n)`. -/
theorem eq_C_mul_charpoly {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ}
    (hn : 1 ≤ n) : P n = C (P n).leadingCoeff *
      (jacobiMatrix (recA P) (recB μ P) n).charpoly := by
  have hP' := hP.orthoSeq hμ
  set J := jacobiMatrix (recA P) (recB μ P) n
  have hJ : J.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hκ := (hP'.leadingCoeff_pos n).ne'
  have hdvd : P n ∣ J.charpoly := by
    refine (splits_orthonormal hμ hP' n).dvd_of_roots_le_roots (hP'.ne_zero n) ?_
    refine (Multiset.le_iff_subset (nodup_roots_orthonormal hμ hP' n)).2 fun x hx => ?_
    refine (mem_roots J.charpoly_monic.ne_zero).2 ?_
    have h1 := Module.End.hasEigenvalue_of_hasEigenvector
      (isRoot_charpoly_jacobiMatrix hμ hP hn (mem_roots'.1 hx).2)
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at h1
    exact h1
  refine eq_of_dvd_of_natDegree_le_of_leadingCoeff (hdvd.mul_left _) ?_ ?_
  · rw [natDegree_C_mul hκ, hJ, hP'.natDegree_eq]
  · rw [leadingCoeff_mul, leadingCoeff_C, J.charpoly_monic.leadingCoeff, mul_one]

/-- Let `n ≥ 1`, let `J_n` be the Jacobi matrix of `μ`, let `v(x) = (p_0(x), …, p_{n-1}(x))`, and
let `e_n` be the last vector of the standard basis.

1. For all complex `x`, `J_n v(x) = x v(x) - a_n p_n(x) e_n`.
2. The eigenvalues of `J_n` are the `n` zeros of `p_n`. The eigenspace of the zero `x` has the
   dimension `1`, and `v(x)` spans it. Its length satisfies `|v(x)|^2 = 1 / λ_n(x)`.
3. `p_n(x) = κ_n det (x I - J_n)`. -/
@[book "prop:opol-jacobi-matrix"]
theorem opol_jacobi_matrix {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ}
    (hn : 1 ≤ n) :
    (∀ x : ℂ, ((jacobiMatrix (recA P) (recB μ P) n).map (algebraMap ℝ ℂ)).mulVec
        (fun i : Fin n => aeval x (P i)) = (x • fun i : Fin n => aeval x (P i)) -
          ((recA P n : ℂ) * aeval x (P n)) • fun i : Fin n => if (i : ℕ) + 1 = n then 1 else 0) ∧
    (∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x ↔
      (P n).IsRoot x) ∧
    (∀ x : ℝ, (P n).IsRoot x →
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x) = 1 ∧
      Module.End.eigenspace (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x =
        Submodule.span ℝ {fun i : Fin n => (P i).eval x} ∧
      ∑ i : Fin n, (P i).eval x ^ 2 = 1 / christoffelFn P n x) ∧
    P n = C (P n).leadingCoeff * (jacobiMatrix (recA P) (recB μ P) n).charpoly := by
  have hP' := hP.orthoSeq hμ
  refine ⟨fun x => jacobiMatrix_mulVec_eval hμ hP n x, fun x => ?_, fun x hx => ?_,
    eq_C_mul_charpoly hμ hP hn⟩
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    have h := congrArg (eval x) (eq_C_mul_charpoly hμ hP hn)
    rw [eval_mul, eval_C] at h
    rw [IsRoot.def, IsRoot.def, h, mul_eq_zero, or_iff_right (hP'.leadingCoeff_pos n).ne']
  have hv := isRoot_charpoly_jacobiMatrix hμ hP hn hx
  have hspan : Module.End.eigenspace (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x =
      Submodule.span ℝ {fun i : Fin n => (P i).eval x} := by
    refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hv.1)
    have hw' := Module.End.mem_eigenspace_iff.1 hw
    rw [Matrix.toLin'_apply] at hw'
    have h0 : (P 0).eval x ≠ 0 := by simpa using hP'.eval_zero_ne x
    set W : ℕ → ℝ := fun i => if h : i < n then w ⟨i, h⟩ else 0 with hW
    have hWw : (fun i : Fin n => W i) = w := by
      ext i
      simp only [hW, i.2, dite_true, Fin.eta]
    have hrow : ∀ j (hj : j < n), recB μ P j * W j +
        (if j + 1 < n then recA P (j + 1) * W (j + 1) else 0) +
          (if 0 < j then recA P j * W (j - 1) else 0) = x * W j := by
      intro j hj
      have h := jacobiMatrix_mulVec_real (recA P) (recB μ P) n W ⟨j, hj⟩
      rw [hWw, hw'] at h
      rw [← h, Pi.smul_apply, smul_eq_mul, ← hWw]
    have key : ∀ j, j < n → W j = W 0 / (P 0).eval x * (P j).eval x := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        rcases j with _ | k
        · rw [div_mul_cancel₀ _ h0]
        have hk := hrow k (by lia)
        have hr := congrArg (eval x) (opol_recurrence hμ hP k).2
        simp only [eval_add, eval_mul, eval_X, eval_C] at hr
        have ha := hP'.recA_pos k
        rw [ite_eq_left hj, ih k k.lt_succ_self (by lia)] at hk
        have hprev : (if 0 < k then recA P k * W (k - 1) else 0) =
            W 0 / (P 0).eval x * (recA P k * (prevPoly P k).eval x) := by
          rcases k with _ | i
          · simp [prevPoly]
          · rw [ite_eq_left i.succ_pos, Nat.add_sub_cancel, ih i (by lia) (by lia)]
            simp only [prevPoly]
            ring
        rw [hprev] at hk
        refine mul_left_cancel₀ ha.ne' ?_
        linear_combination hk + W 0 / (P 0).eval x * hr
    refine Submodule.mem_span_singleton.2 ⟨W 0 / (P 0).eval x, ?_⟩
    rw [← hWw]
    ext i
    rw [Pi.smul_apply, smul_eq_mul, key i i.2]
  refine ⟨?_, hspan, ?_⟩
  · rw [hspan, finrank_span_singleton hv.2]
  · rw [christoffelFn, one_div_one_div,
      Fin.sum_univ_eq_sum_range (fun i => (P i).eval x ^ 2) n]

end Measure

end Math3.N23
