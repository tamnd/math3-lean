/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 12: conjugate gradients

This file states the chapter on the method of conjugate gradients. It covers:

* the energy norm and its inner product;
* conjugate directions;
* the closed form of the Chebyshev polynomials outside `[-1, 1]`;
* the value of the Chebyshev min-max problem;
* the number of steps for a tolerance in the Chebyshev bound.

Not stated here: minimization along conjugate directions, CG from Lanczos, the Chebyshev bound
for CG, the bounds for one outlier and for clustered eigenvalues, the
theorem of Greenbaum, the error from the coefficients, CGNR and its rate, LSQR, and that LSQR and
CGLS agree. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Polynomial

namespace Math3.C3

/-- The inner product `⟨x, y⟩_A = xᵀ A y` of a matrix `A`. -/
def cgmEnergyInner {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x y : n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ y

/-- **Energy norm.** Let $A$ be symmetric positive definite. The energy norm or A-norm of a
vector $x$ is $\lVert x \rVert_A = (x^{\mathsf T} A x)^{1/2}$. It comes from the inner product
$\langle x, y \rangle_A = x^{\mathsf T} A y$.

In Lean: `cgmEnergyNorm A x = √⟨x, x⟩_A`, with the inner product `cgmEnergyInner` just above. -/
@[book "def:cgm-energy-norm"]
noncomputable def cgmEnergyNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  √(cgmEnergyInner A x x)

/-- Two vectors `p` and `q` are A-conjugate when `pᵀ A q = 0`. -/
def CgmConjugate {n : Type*} [Fintype n] (A : Matrix n n ℝ) (p q : n → ℝ) : Prop :=
  cgmEnergyInner A p q = 0

/-- **Conjugate directions.** Two vectors $p$ and $q$ are A-conjugate when
$p^{\mathsf T} A q = 0$, that is, when they are orthogonal in $\langle \cdot , \cdot \rangle_A$.
Nonzero vectors $p_0, \dots, p_{k - 1}$ that are A-conjugate in pairs are conjugate directions.

In Lean: `CgmConjugate A p q` is the first notion, and `CgmConjugateDirections A p` says that
the family `p : Fin k → (n → ℝ)` is made of conjugate directions. -/
@[book "def:cgm-conjugate"]
def CgmConjugateDirections {n : Type*} [Fintype n] {k : ℕ} (A : Matrix n n ℝ)
    (p : Fin k → n → ℝ) : Prop :=
  (∀ j, p j ≠ 0) ∧ ∀ i j, i ≠ j → CgmConjugate A (p i) (p j)

/-- The three-term recursion gives the closed form of `T_n(x)` from any `r` with
`r ^ 2 = x ^ 2 - 1`. -/
theorem cgm_T_eval_of_sq {x r : ℝ} (hr : r ^ 2 = x ^ 2 - 1) (k : ℕ) :
    (Chebyshev.T ℝ (k : ℤ)).eval x = ((x + r) ^ k + (x - r) ^ k) / 2 := by
  have ha : (x + r) ^ 2 = 2 * x * (x + r) - 1 := by linear_combination hr
  have hb : (x - r) ^ 2 = 2 * x * (x - r) - 1 := by linear_combination hr
  have key : ∀ m : ℕ, (Chebyshev.T ℝ (m : ℤ)).eval x = ((x + r) ^ m + (x - r) ^ m) / 2 ∧
      (Chebyshev.T ℝ ((m : ℤ) + 1)).eval x =
        ((x + r) ^ (m + 1) + (x - r) ^ (m + 1)) / 2 := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [Nat.cast_zero, Chebyshev.T_zero, eval_one]
        ring
      · rw [Nat.cast_zero, zero_add, Chebyshev.T_one, eval_X]
        ring
    | succ m ih =>
      refine ⟨by rw [Nat.cast_succ]; exact ih.2, ?_⟩
      have h2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      rw [h2, Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_X, ih.1, ih.2]
      have h22 : (2 : ℝ[X]).eval x = 2 := by norm_num
      rw [h22]
      linear_combination (-(1 : ℝ) / 2) * ((x + r) ^ m * ha + (x - r) ^ m * hb)
  exact (key k).1

/-- **Chebyshev polynomials outside the interval.** For $\lvert x \rvert \ge 1$,
$$ T_k(x) = \tfrac12 \Bigl( \bigl( x + \sqrt{x^{2} - 1} \bigr)^{k} +
\bigl( x - \sqrt{x^{2} - 1} \bigr)^{k} \Bigr) , $$
and for $x \ge 1$ this is $\cosh(k \operatorname{arccosh} x)$.

In Lean: `T_k` is `Polynomial.Chebyshev.T ℝ k` and `arccosh` is `Real.arcosh`. -/
@[book "prop:cgm-cosh-form"]
theorem cgm_cosh_form {x : ℝ} (hx : 1 ≤ |x|) (k : ℕ) :
    (Chebyshev.T ℝ (k : ℤ)).eval x = ((x + √(x ^ 2 - 1)) ^ k + (x - √(x ^ 2 - 1)) ^ k) / 2 ∧
      (1 ≤ x → (Chebyshev.T ℝ (k : ℤ)).eval x = Real.cosh (k * Real.arcosh x)) := by
  have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith [sq_abs x, abs_nonneg x]
  refine ⟨cgm_T_eval_of_sq (Real.sq_sqrt hx2) k, fun h1 => ?_⟩
  have h := Chebyshev.T_real_cosh (θ := Real.arcosh x) (k : ℤ)
  rw [Real.cosh_arcosh h1, Int.cast_natCast] at h
  exact h

/-- **The Chebyshev min-max theorem.** Let $0 < a < b$, $\kappa = b/a$ and
$\sigma = (\sqrt{\kappa} - 1)/(\sqrt{\kappa} + 1)$. Then
$$ E_k(a, b) = \frac{1}{T_k(\gamma)} = \frac{2}{\sigma^{k} + \sigma^{-k}} , $$
and $p^{*}_k$ of @eq:cgm-pstar is the only polynomial of $\mathcal{P}_k^0$ at which the minimum is
taken.

In Lean: `γ = (b + a) / (b - a)`, and `E_k(a, b)` is the least value of `max |p|` on `[a, b]` over
the real polynomials `p` of degree at most `k` with `p(0) = 1`. The first part says that every
bound `M` of `|p|` on `[a, b]` is at least `1 / T_k(γ)`. The second part gives a polynomial of
this kind, `p*_k`, with the bound `1 / T_k(γ)`. So `E_k(a, b) = 1 / T_k(γ)`.

Partial: The form `2 / (σ^k + σ^(-k))` of the value and the uniqueness of `p*_k` are not proved
here. -/
@[book "thm:cgm-chebyshev-minmax"]
theorem cgm_chebyshev_minmax {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    (∀ (p : ℝ[X]) (M : ℝ), p.degree ≤ k → p.eval 0 = 1 → (∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) →
      1 / (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) ≤ M) ∧
    ∃ q : ℝ[X], q.degree ≤ k ∧ q.eval 0 = 1 ∧
      ∀ x ∈ Set.Icc a b, |q.eval x| ≤ 1 / (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) := by
  have hba : 0 < b - a := by linarith
  have hγ1 : 1 ≤ (b + a) / (b - a) := by
    rw [le_div_iff₀ hba]
    linarith
  have hc1 : 1 ≤ (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) := by
    have hx : 1 ≤ |(b + a) / (b - a)| := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < (b + a) / (b - a))]
      exact hγ1
    rw [(cgm_cosh_form hx k).2 hγ1]
    exact Real.one_le_cosh _
  have hc : 0 < (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) := by linarith
  refine ⟨fun p M hdeg hp0 hM => ?_, ?_⟩
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
    by_contra hlt
    rw [not_le, lt_div_iff₀ hc] at hlt
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧
        u * (M + 1) = 1 - (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) * M :=
      ⟨(1 - (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) * M) / (M + 1),
        div_pos (by linarith) (by linarith), div_mul_cancel₀ _ (by linarith : 0 < M + 1).ne'⟩
    have hcu : 0 < (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) + u := by linarith
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ[X], Q = C ((Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) + u) *
        p.comp (C (-((b - a) / 2)) * X + C ((b + a) / 2)) := ⟨_, rfl⟩
    have hQdeg : Q.degree ≤ k := by
      apply degree_le_of_natDegree_le
      rw [hQ]
      calc _ ≤ (p.comp (C (-((b - a) / 2)) * X + C ((b + a) / 2))).natDegree :=
            natDegree_C_mul_le _ _
        _ ≤ p.natDegree * (C (-((b - a) / 2)) * X + C ((b + a) / 2)).natDegree :=
            natDegree_comp_le
        _ ≤ k * 1 := Nat.mul_le_mul (natDegree_le_of_degree_le hdeg) natDegree_linear_le
        _ = k := mul_one k
    have hQeval : ∀ y, Q.eval y = ((Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) + u) *
        p.eval (-((b - a) / 2) * y + (b + a) / 2) := by
      intro y
      rw [hQ, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
    have hQb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1 := by
      intro y hy
      have hmem : -((b - a) / 2) * y + (b + a) / 2 ∈ Set.Icc a b := by
        constructor
        · nlinarith [mul_nonneg hba.le (sub_nonneg.2 hy.2)]
        · nlinarith [mul_nonneg hba.le (neg_le_iff_add_nonneg.1 hy.1)]
      rw [hQeval, abs_mul, abs_of_pos hcu]
      calc _ ≤ ((Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) + u) * M :=
            mul_le_mul_of_nonneg_left (hM _ hmem) hcu.le
        _ ≤ 1 := by nlinarith
    have h0 : -((b - a) / 2) * ((b + a) / (b - a)) + (b + a) / 2 = 0 := by
      rw [neg_mul, div_mul_div_comm, mul_comm (b - a) (b + a), mul_div_mul_right _ _ hba.ne',
        neg_add_cancel]
    have hQγ : Q.eval ((b + a) / (b - a)) =
        (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) + u := by
      rw [hQeval, h0, hp0, mul_one]
    have hext : Q.eval ((b + a) / (b - a)) ≤ (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) :=
      Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hγ1 hQdeg hQb
    linarith
  · have hd : 0 < 1 / (b - a) := one_div_pos.2 hba
    have hdba : 1 / (b - a) * (b - a) = 1 := one_div_mul_cancel hba.ne'
    refine ⟨C (1 / (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a))) *
      (Chebyshev.T ℝ (k : ℤ)).comp (C (-(2 * (1 / (b - a)))) * X + C ((b + a) * (1 / (b - a)))),
      ?_, ?_, ?_⟩
    · apply degree_le_of_natDegree_le
      calc _ ≤ ((Chebyshev.T ℝ (k : ℤ)).comp
              (C (-(2 * (1 / (b - a)))) * X + C ((b + a) * (1 / (b - a))))).natDegree :=
            natDegree_C_mul_le _ _
        _ ≤ (Chebyshev.T ℝ (k : ℤ)).natDegree *
              (C (-(2 * (1 / (b - a)))) * X + C ((b + a) * (1 / (b - a)))).natDegree :=
            natDegree_comp_le
        _ ≤ k * 1 := by
            rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
            exact Nat.mul_le_mul le_rfl natDegree_linear_le
        _ = k := mul_one k
    · rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_zero,
        zero_add, mul_one_div, one_div_mul_cancel hc.ne']
    · intro x hx
      rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, abs_mul,
        abs_of_pos (one_div_pos.2 hc)]
      have hy : |-(2 * (1 / (b - a))) * x + (b + a) * (1 / (b - a))| ≤ 1 := by
        rw [abs_le]
        constructor
        · nlinarith [mul_nonneg hd.le (sub_nonneg.2 hx.2)]
        · nlinarith [mul_nonneg hd.le (sub_nonneg.2 hx.1)]
      calc _ ≤ 1 / (Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) * 1 :=
            mul_le_mul_of_nonneg_left (Chebyshev.abs_eval_T_real_le_one _ hy)
              (one_div_pos.2 hc).le
        _ = _ := mul_one _

/-- **Steps for a tolerance.** If $k \ge \tfrac12 (\sqrt{\kappa} + 1) \ln(2 / \varepsilon)$, then
$2 \sigma^{k} \le \varepsilon$.

In Lean: `σ = (√κ - 1) / (√κ + 1)` is the number of the Chebyshev bound for CG, with the
condition number `κ ≥ 1`, and the tolerance is `ε > 0`. -/
@[book "prop:cgm-steps"]
theorem cgm_steps {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) {k : ℕ}
    (hk : 1 / 2 * (√κ + 1) * Real.log (2 / ε) ≤ k) :
    2 * ((√κ - 1) / (√κ + 1)) ^ k ≤ ε := by
  have hs : 1 ≤ √κ := by
    rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hκ
  have hpos : 0 < √κ + 1 := by linarith
  have hσ0 : 0 ≤ (√κ - 1) / (√κ + 1) := div_nonneg (by linarith) hpos.le
  have hσ : (√κ - 1) / (√κ + 1) = -2 / (√κ + 1) + 1 := by
    rw [div_add_one hpos.ne']
    ring
  have hexp : (√κ - 1) / (√κ + 1) ≤ Real.exp (-2 / (√κ + 1)) := by
    rw [hσ]
    exact Real.add_one_le_exp _
  have hpow : ((√κ - 1) / (√κ + 1)) ^ k ≤ Real.exp (k * (-2 / (√κ + 1))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hσ0 hexp k
  have hkey : (k : ℝ) * (-2 / (√κ + 1)) ≤ -Real.log (2 / ε) := by
    rw [show (k : ℝ) * (-2 / (√κ + 1)) = -(2 * k / (√κ + 1)) by ring, neg_le_neg_iff,
      le_div_iff₀ hpos]
    linarith
  have hlog : Real.exp (-Real.log (2 / ε)) = ε / 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos two_pos hε), inv_div]
  have := (Real.exp_le_exp.2 hkey).trans_eq hlog
  linarith

end Math3.C3
