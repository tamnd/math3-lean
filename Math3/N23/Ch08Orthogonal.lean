/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core

/-!
# N23 Chapter 8: Orthogonal polynomials

The classical families of Chapter 8 of N23 Special Functions, Asymptotics and Approximation: the
polynomials of Jacobi, Gegenbauer, Laguerre and Hermite, the formulas of Rodrigues and the norms.

The three weights `w` satisfy `w' φ = w ψ` with polynomials `φ` and `ψ`, and `w φ` times a
polynomial vanishes at the ends of the interval. The structure `PearsonWeight` has these facts. All
steps that the three families share are proved for this structure: the derivatives of `w φ^n`, the
integration by parts, the orthogonality and the uniqueness.

The general theory is in the modules `Ch08Measure`, `Ch08Gauss`, `Ch08Favard`, `Ch08Complete` and
`Ch08Moments` of this folder. The differential equations, the generating functions and the
expansion in Hermite functions are in `Ch08Classical`, `Ch08Generating` and `Ch08Hermite`. The
distances of the zeros of the Legendre polynomials are in `Ch08Spacing`, and the formula of Mehler
and Heine is in `Ch08MehlerHeine`.

Not stated here: the asymptotic formula of the Legendre polynomials inside the interval. The
handbook gives the reason.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set Filter Topology

/-! ## The definitions -/

/-- The polynomial `P` has the degree `n`, and it is orthogonal to all polynomials of a degree less
than `n`, for the weight `w` on the set `S`. -/
structure IsOrthogonalOfDegree (S : Set ℝ) (w : ℝ → ℝ) (n : ℕ) (P : ℝ[X]) : Prop where
  natDegree_eq : P.natDegree = n
  orthogonal : ∀ q : ℝ[X], q.degree < n → ∫ x in S, P.eval x * q.eval x * w x = 0

/-- For `n ≥ 0` the polynomials of the table have the degree `n`. Each of them is orthogonal, for
its weight, to all polynomials of a degree less than `n`. The last column fixes the constant factor.
The *Jacobi polynomial* `P_n^{(α, β)}` has the weight `(1 - x)^α (1 + x)^β` on `(-1, 1)` and the
value `(α + 1)_n / n!` at `1`. The book has `α, β > -1`. There is exactly one such polynomial by
`existsUnique_isJacobi`.

Partial: This is the Jacobi polynomial. The other three lines of the table are left out here, they
are `IsGegenbauer`, `IsLaguerre` and `IsHermite`. -/
@[book "def:opol-classical"]
def IsJacobi (α β : ℝ) (n : ℕ) (P : ℝ[X]) : Prop :=
  IsOrthogonalOfDegree (Ioo (-1) 1) (fun x => (1 - x) ^ α * (1 + x) ^ β) n P ∧
    P.eval 1 = (ascPochhammer ℝ n).eval (α + 1) / n.factorial

/-- The *Gegenbauer polynomial* `C_n^{(lam)}` has the weight `(1 - x^2)^{lam - 1/2}` on `(-1, 1)`
and the value `(2 lam)_n / n!` at `1`. The book has `lam > -1/2` and `lam ≠ 0`. There is exactly one
such polynomial by `existsUnique_isGegenbauer`.

Partial: This is the Gegenbauer polynomial. The other three lines of the table are left out here,
they are `IsJacobi`, `IsLaguerre` and `IsHermite`. -/
@[book "def:opol-classical"]
def IsGegenbauer (lam : ℝ) (n : ℕ) (P : ℝ[X]) : Prop :=
  IsOrthogonalOfDegree (Ioo (-1) 1) (fun x => (1 - x ^ 2) ^ (lam - 1 / 2)) n P ∧
    P.eval 1 = (ascPochhammer ℝ n).eval (2 * lam) / n.factorial

/-- The *Laguerre polynomial* `L_n^{(α)}` has the weight `x^α e^{-x}` on `(0, ∞)` and the value
`(α + 1)_n / n!` at `0`. The book has `α > -1`. There is exactly one such polynomial by
`existsUnique_isLaguerre`.

Partial: This is the Laguerre polynomial. The other three lines of the table are left out here, they
are `IsJacobi`, `IsGegenbauer` and `IsHermite`. -/
@[book "def:opol-classical"]
def IsLaguerre (α : ℝ) (n : ℕ) (P : ℝ[X]) : Prop :=
  IsOrthogonalOfDegree (Ioi 0) (fun x => x ^ α * Real.exp (-x)) n P ∧
    P.eval 0 = (ascPochhammer ℝ n).eval (α + 1) / n.factorial

/-- The *Hermite polynomial* `H_n` has the weight `e^{-x^2}` on `ℝ`, and its coefficient of `x^n` is
`2^n`. There is exactly one such polynomial by `existsUnique_isHermite`.

Partial: This is the Hermite polynomial. The other three lines of the table are left out here, they
are `IsJacobi`, `IsGegenbauer` and `IsLaguerre`. -/
@[book "def:opol-classical"]
def IsHermite (n : ℕ) (P : ℝ[X]) : Prop :=
  IsOrthogonalOfDegree univ (fun x => Real.exp (-x ^ 2)) n P ∧ P.coeff n = 2 ^ n

/-! ## The polynomials `r_j` of the proof -/

/-- The polynomial `r` with `(w φ^{k+j})^{(j)} = w φ^k r`, where `w' φ = w ψ`. -/
noncomputable def rod (φ ψ : ℝ[X]) : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | j + 1, k => (ψ + C ((k : ℝ) + 1) * derivative φ) * rod φ ψ j (k + 1) +
      φ * derivative (rod φ ψ j (k + 1))

theorem rod_zero (φ ψ : ℝ[X]) (k : ℕ) : rod φ ψ 0 k = 1 := rfl

theorem rod_succ (φ ψ : ℝ[X]) (j k : ℕ) :
    rod φ ψ (j + 1) k = (ψ + C ((k : ℝ) + 1) * derivative φ) * rod φ ψ j (k + 1) +
      φ * derivative (rod φ ψ j (k + 1)) := rfl

/-- One derivative of the weight times a power of `φ` times a polynomial. -/
theorem hasDerivAt_weight {w : ℝ → ℝ} {φ ψ : ℝ[X]} {x : ℝ}
    (hw : HasDerivAt w (w x * ψ.eval x / φ.eval x) x) (hφ : φ.eval x ≠ 0) (q : ℝ[X]) (m : ℕ) :
    HasDerivAt (fun t => w t * (φ ^ (m + 1) * q).eval t)
      (w x * (φ ^ m * ((ψ + C ((m : ℝ) + 1) * derivative φ) * q + φ * derivative q)).eval x) x := by
  refine (hw.mul ((φ ^ (m + 1) * q).hasDerivAt x)).congr_deriv ?_
  rw [derivative_mul, derivative_pow, Nat.add_sub_cancel]
  simp only [eval_add, eval_mul, eval_pow, eval_C]
  push_cast
  field_simp
  ring

/-- The derivative of `w φ q`. -/
theorem hasDerivAt_weight_zero {w : ℝ → ℝ} {φ ψ : ℝ[X]} {x : ℝ}
    (hw : HasDerivAt w (w x * ψ.eval x / φ.eval x) x) (hφ : φ.eval x ≠ 0) (q : ℝ[X]) :
    HasDerivAt (fun t => w t * (φ * q).eval t)
      (w x * ((ψ + derivative φ) * q + φ * derivative q).eval x) x := by
  have h := hasDerivAt_weight hw hφ q 0
  simpa only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero, map_one] using h

section Degree

variable {φ ψ : ℝ[X]}

private theorem natDegree_factor (hφ : φ.natDegree ≤ 2) (hψ : ψ.natDegree ≤ 1) (k : ℕ) :
    (ψ + C ((k : ℝ) + 1) * derivative φ).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le hψ ((natDegree_C_mul_le _ _).trans ?_)
  exact (natDegree_derivative_le φ).trans (by omega)

/-- The degree of `r_j` is at most `j`. -/
theorem natDegree_rod_le (hφ : φ.natDegree ≤ 2) (hψ : ψ.natDegree ≤ 1) (j : ℕ) :
    ∀ k, (rod φ ψ j k).natDegree ≤ j := by
  induction j with
  | zero => intro k; simp [rod_zero]
  | succ j ih =>
    intro k
    rw [rod_succ]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le_of_le (natDegree_factor hφ hψ k) (ih (k + 1))).trans (by omega)
    · rcases j with _ | i
      · simp [rod_zero]
      · have h := (natDegree_derivative_le (rod φ ψ (i + 1) (k + 1))).trans
          (Nat.sub_le_sub_right (ih (k + 1)) 1)
        exact (natDegree_mul_le_of_le hφ h).trans (by omega)

/-- The coefficient of `x^j` in `r_j`. -/
theorem coeff_rod_succ (hφ : φ.natDegree ≤ 2) (hψ : ψ.natDegree ≤ 1) (j k : ℕ) :
    (rod φ ψ (j + 1) k).coeff (j + 1) =
      (ψ.coeff 1 + (2 * ((k : ℝ) + 1) + j) * φ.coeff 2) * (rod φ ψ j (k + 1)).coeff j := by
  have hr := natDegree_rod_le hφ hψ j (k + 1)
  have h1 : ((ψ + C ((k : ℝ) + 1) * derivative φ) * rod φ ψ j (k + 1)).coeff (j + 1) =
      (ψ.coeff 1 + 2 * ((k : ℝ) + 1) * φ.coeff 2) * (rod φ ψ j (k + 1)).coeff j := by
    rw [add_comm j 1, coeff_mul_add_eq_of_natDegree_le (natDegree_factor hφ hψ k) hr, coeff_add,
      coeff_C_mul, coeff_derivative]
    push_cast
    ring
  have h2 : (φ * derivative (rod φ ψ j (k + 1))).coeff (j + 1) =
      j * φ.coeff 2 * (rod φ ψ j (k + 1)).coeff j := by
    rcases j with _ | i
    · simp [rod_zero]
    · have h : (derivative (rod φ ψ (i + 1) (k + 1))).natDegree ≤ i :=
        (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hr 1)
      rw [show i + 1 + 1 = 2 + i by ring, coeff_mul_add_eq_of_natDegree_le hφ h, coeff_derivative]
      push_cast
      ring
  rw [rod_succ, coeff_add, h1, h2]
  ring

/-- The value of `r_j` at a zero of `φ`. -/
theorem eval_rod_succ {e : ℝ} (he : φ.eval e = 0) (j k : ℕ) :
    (rod φ ψ (j + 1) k).eval e =
      (ψ.eval e + ((k : ℝ) + 1) * (derivative φ).eval e) * (rod φ ψ j (k + 1)).eval e := by
  rw [rod_succ, eval_add, eval_mul, eval_mul, he, zero_mul, add_zero, eval_add, eval_mul, eval_C]

end Degree

/-! ## Weights with `w' φ = w ψ` -/

/-- A positive weight `w` on an open set `S` with `w' φ = w ψ` for polynomials `φ`, positive on `S`
and of a degree at most `2`, and `ψ` of a degree at most `1`. All moments are finite. The integral
of the derivative of `w φ q` over `S` is `0` for each polynomial `q`. -/
structure PearsonWeight where
  /-- The set. -/
  S : Set ℝ
  /-- The weight. -/
  w : ℝ → ℝ
  /-- The polynomial `φ`. -/
  φ : ℝ[X]
  /-- The polynomial `ψ`. -/
  ψ : ℝ[X]
  isOpen : IsOpen S
  nonempty : S.Nonempty
  w_pos : ∀ x ∈ S, 0 < w x
  φ_pos : ∀ x ∈ S, 0 < φ.eval x
  natDegree_φ : φ.natDegree ≤ 2
  natDegree_ψ : ψ.natDegree ≤ 1
  hasDerivAt : ∀ x ∈ S, HasDerivAt w (w x * ψ.eval x / φ.eval x) x
  integrable : ∀ q : ℝ[X], IntegrableOn (fun x => w x * q.eval x) S
  boundary : ∀ q : ℝ[X], ∫ x in S, w x * ((ψ + derivative φ) * q + φ * derivative q).eval x = 0

namespace PearsonWeight

variable (W : PearsonWeight)

/-- The derivatives of `w φ^{k+j}`. -/
theorem iteratedDeriv_eq (j : ℕ) : ∀ (k : ℕ) (x : ℝ), x ∈ W.S →
    iteratedDeriv j (fun t => W.w t * (W.φ ^ (k + j)).eval t) x =
      W.w x * (W.φ ^ k * rod W.φ W.ψ j k).eval x := by
  induction j with
  | zero => intro k x _; simp [iteratedDeriv_zero, rod_zero]
  | succ j ih =>
    intro k x hx
    have h : iteratedDeriv j (fun t => W.w t * (W.φ ^ (k + 1 + j)).eval t) =ᶠ[𝓝 x]
        fun t => W.w t * (W.φ ^ (k + 1) * rod W.φ W.ψ j (k + 1)).eval t := by
      filter_upwards [W.isOpen.mem_nhds hx] with t ht using ih (k + 1) t ht
    rw [show k + (j + 1) = k + 1 + j by ring, iteratedDeriv_succ, h.deriv_eq,
      (hasDerivAt_weight (W.hasDerivAt x hx) (W.φ_pos x hx).ne' _ k).deriv, rod_succ]

/-- The integral of a polynomial for the weight. -/
noncomputable def int (q : ℝ[X]) : ℝ := ∫ x in W.S, W.w x * q.eval x

theorem int_add (p q : ℝ[X]) : W.int (p + q) = W.int p + W.int q := by
  rw [int, int, int, ← integral_add (W.integrable p) (W.integrable q)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [eval_add]
  ring

theorem int_C_mul (c : ℝ) (q : ℝ[X]) : W.int (C c * q) = c * W.int q := by
  rw [int, int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_C]
  ring

/-- One integration by parts. -/
theorem int_rod_succ (q : ℝ[X]) (j k : ℕ) :
    W.int (q * (W.φ ^ k * rod W.φ W.ψ (j + 1) k)) =
      -W.int (derivative q * (W.φ ^ (k + 1) * rod W.φ W.ψ j (k + 1))) := by
  have hk : W.φ * derivative (W.φ ^ k) = C (k : ℝ) * W.φ ^ k * derivative W.φ := by
    rcases k with _ | m
    · simp
    · rw [derivative_pow, Nat.add_sub_cancel]
      ring
  have h := W.boundary (q * W.φ ^ k * rod W.φ W.ψ j (k + 1))
  have e : (W.ψ + derivative W.φ) * (q * W.φ ^ k * rod W.φ W.ψ j (k + 1)) +
      W.φ * derivative (q * W.φ ^ k * rod W.φ W.ψ j (k + 1)) =
      q * (W.φ ^ k * rod W.φ W.ψ (j + 1) k) +
        derivative q * (W.φ ^ (k + 1) * rod W.φ W.ψ j (k + 1)) := by
    rw [rod_succ, derivative_mul, derivative_mul, map_add, map_one]
    linear_combination (q * rod W.φ W.ψ j (k + 1)) * hk
  rw [e] at h
  have h' := W.int_add (q * (W.φ ^ k * rod W.φ W.ψ (j + 1) k))
    (derivative q * (W.φ ^ (k + 1) * rod W.φ W.ψ j (k + 1)))
  rw [int, h] at h'
  linarith

/-- All integrations by parts. -/
theorem int_rod (j : ℕ) : ∀ (k : ℕ) (q : ℝ[X]),
    W.int (q * (W.φ ^ k * rod W.φ W.ψ j k)) =
      (-1) ^ j * W.int (derivative^[j] q * W.φ ^ (k + j)) := by
  induction j with
  | zero => intro k q; simp [rod_zero]
  | succ j ih =>
    intro k q
    rw [int_rod_succ, ih, Function.iterate_succ_apply, show k + (j + 1) = k + 1 + j by ring]
    ring

theorem int_mul_rod (n : ℕ) (q : ℝ[X]) :
    W.int (q * rod W.φ W.ψ n 0) = (-1) ^ n * W.int (derivative^[n] q * W.φ ^ n) := by
  have h := W.int_rod n 0 q
  rwa [pow_zero, one_mul, zero_add] at h

/-- The polynomial `r_n` is orthogonal to all polynomials of a degree less than `n`. -/
theorem int_mul_rod_eq_zero (n : ℕ) {q : ℝ[X]} (hq : q.degree < n) :
    W.int (q * rod W.φ W.ψ n 0) = 0 := by
  rw [int_mul_rod, iterate_derivative_eq_zero_of_degree_lt hq, zero_mul]
  simp [int]

/-- A polynomial with the norm `0` is `0`. -/
theorem eq_zero_of_int_mul_self {D : ℝ[X]} (h : W.int (D * D) = 0) : D = 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict W.S] fun x => W.w x * (D * D).eval x := by
    refine ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx => ?_
    change 0 ≤ W.w x * (D * D).eval x
    rw [eval_mul]
    exact mul_nonneg (W.w_pos x hx).le (mul_self_nonneg _)
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn (W.integrable _)).1 h
  have hc : ContinuousOn (fun x => W.w x * (D * D).eval x) W.S := fun x hx =>
    ((W.hasDerivAt x hx).continuousAt.mul (D * D).continuous.continuousAt).continuousWithinAt
  have h2 := Measure.eqOn_open_of_ae_eq h1 W.isOpen hc continuousOn_const
  obtain ⟨x₀, hx₀⟩ := W.nonempty
  refine eq_zero_of_infinite_isRoot D
    ((infinite_of_mem_nhds x₀ (W.isOpen.mem_nhds hx₀)).mono fun x hx => ?_)
  have h3 : W.w x * (D * D).eval x = 0 := h2 hx
  rw [eval_mul] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (W.w_pos x hx).ne'
  exact mul_self_eq_zero.1 h4

/-- If `r_n ≠ 0`, its coefficient of `x^n` is not `0`. -/
theorem coeff_rod_ne_zero {n : ℕ} (hR : rod W.φ W.ψ n 0 ≠ 0) :
    (rod W.φ W.ψ n 0).coeff n ≠ 0 := by
  intro h0
  refine hR (W.eq_zero_of_int_mul_self (W.int_mul_rod_eq_zero n ?_))
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rcases hm.eq_or_lt with rfl | hm
  · exact h0
  · exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_rod_le W.natDegree_φ W.natDegree_ψ n 0).trans_lt hm)

theorem natDegree_rod {n : ℕ} (hR : rod W.φ W.ψ n 0 ≠ 0) : (rod W.φ W.ψ n 0).natDegree = n :=
  le_antisymm (natDegree_rod_le W.natDegree_φ W.natDegree_ψ n 0)
    (le_natDegree_of_ne_zero (W.coeff_rod_ne_zero hR))

theorem int_eq_orthogonal (P q : ℝ[X]) :
    W.int (q * P) = ∫ x in W.S, P.eval x * q.eval x * W.w x := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [eval_mul]
  ring

/-- The orthogonal polynomials of the degree `n` are the multiples of `r_n`. -/
theorem eq_C_mul_rod {n : ℕ} (hR : rod W.φ W.ψ n 0 ≠ 0) {P : ℝ[X]}
    (hP : IsOrthogonalOfDegree W.S W.w n P) :
    P = C (P.coeff n / (rod W.φ W.ψ n 0).coeff n) * rod W.φ W.ψ n 0 := by
  have hb := W.coeff_rod_ne_zero hR
  set R := rod W.φ W.ψ n 0 with hRdef
  set D := P + C (-(P.coeff n / R.coeff n)) * R with hD
  have hdeg : D.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hD, coeff_add, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hm
    · field_simp
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.le.trans_lt hm),
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_rod_le W.natDegree_φ W.natDegree_ψ n 0).trans_lt hm)]
      ring
  have h0 : D = 0 := by
    refine W.eq_zero_of_int_mul_self ?_
    have e : D * D = D * P + C (-(P.coeff n / R.coeff n)) * (D * R) := by
      conv_lhs => rw [hD]
      rw [hD]
      ring
    rw [e, int_add, int_C_mul, W.int_mul_rod_eq_zero n hdeg, int_eq_orthogonal,
      hP.orthogonal D hdeg]
    ring
  rw [hD, map_neg] at h0
  linear_combination h0

/-- Each multiple of `r_n` that is not `0` is an orthogonal polynomial of the degree `n`. -/
theorem isOrthogonalOfDegree {n : ℕ} (hR : rod W.φ W.ψ n 0 ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsOrthogonalOfDegree W.S W.w n (C c * rod W.φ W.ψ n 0) where
  natDegree_eq := by rw [natDegree_C_mul hc, W.natDegree_rod hR]
  orthogonal q hq := by
    rw [← int_eq_orthogonal, show q * (C c * rod W.φ W.ψ n 0) = C c * (q * rod W.φ W.ψ n 0) by ring,
      int_C_mul, W.int_mul_rod_eq_zero n hq, mul_zero]

/-- The value at a point fixes the factor. -/
theorem eq_of_eval {n : ℕ} {e : ℝ} (hR : (rod W.φ W.ψ n 0).eval e ≠ 0) {P : ℝ[X]}
    (hP : IsOrthogonalOfDegree W.S W.w n P) :
    P = C (P.eval e / (rod W.φ W.ψ n 0).eval e) * rod W.φ W.ψ n 0 := by
  have hR0 : rod W.φ W.ψ n 0 ≠ 0 := fun h => hR (by rw [h, eval_zero])
  have h := W.eq_C_mul_rod hR0 hP
  have he := congrArg (eval e) h
  rw [eval_mul, eval_C] at he
  rw [he, mul_div_assoc, div_self hR, mul_one]
  exact h

theorem existsUnique_of_eval {n : ℕ} {e v : ℝ} (hR : (rod W.φ W.ψ n 0).eval e ≠ 0) (hv : v ≠ 0) :
    ∃! P, IsOrthogonalOfDegree W.S W.w n P ∧ P.eval e = v := by
  have hR0 : rod W.φ W.ψ n 0 ≠ 0 := fun h => hR (by rw [h, eval_zero])
  refine ⟨C (v / (rod W.φ W.ψ n 0).eval e) * rod W.φ W.ψ n 0,
    ⟨W.isOrthogonalOfDegree hR0 (div_ne_zero hv hR), ?_⟩, ?_⟩
  · rw [eval_mul, eval_C, div_mul_cancel₀ _ hR]
  · rintro P ⟨hP, rfl⟩
    exact W.eq_of_eval hR hP

theorem iterate_derivative_eq_C {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    derivative^[n] P = C (n.factorial * P.coeff n) := by
  have h : (derivative^[n] P).natDegree ≤ 0 :=
    (natDegree_iterate_derivative P n).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- The square of the norm of a multiple of `r_n`. -/
theorem int_sq (n : ℕ) (c : ℝ) :
    W.int (C c * rod W.φ W.ψ n 0 * (C c * rod W.φ W.ψ n 0)) =
      c ^ 2 * (-1) ^ n * n.factorial * (rod W.φ W.ψ n 0).coeff n * W.int (W.φ ^ n) := by
  rw [show C c * rod W.φ W.ψ n 0 * (C c * rod W.φ W.ψ n 0) =
      C (c ^ 2) * (rod W.φ W.ψ n 0 * rod W.φ W.ψ n 0) by rw [C_pow]; ring, int_C_mul, int_mul_rod,
    iterate_derivative_eq_C (natDegree_rod_le W.natDegree_φ W.natDegree_ψ n 0), int_C_mul]
  ring

end PearsonWeight

/-! ## Integrals of the weights -/

/-- Euler's beta integral for real numbers. -/
theorem beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
        Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    intro x h0 h1
    rw [Complex.ofReal_mul, Complex.ofReal_cpow h0, Complex.ofReal_cpow (by linarith)]
    push_cast
    rfl
  have hint := Complex.betaIntegral_convergent ha' hb'
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint ⊢
    have h := hint.re
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioo
    simp only [key x hx.1.le hx.2.le]
    exact Complex.ofReal_re _
  · have h := Complex.Gamma_mul_Gamma_eq_betaIntegral ha' hb'
    have e : Complex.betaIntegral a b =
        ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact key x hx.1 hx.2
    rw [e, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal] at h
    have h' : Real.Gamma a * Real.Gamma b = Real.Gamma (a + b) *
        ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) := by exact_mod_cast h
    rw [h', mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']

/-- The integral of the Jacobi weight. -/
theorem jacobi_weight_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ α * (1 + x) ^ β) volume (-1) 1 ∧
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β =
        2 ^ (α + β + 1) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)) := by
  obtain ⟨h1, h2⟩ := beta_real (a := α + 1) (b := β + 1) (by linarith) (by linarith)
  simp only [add_sub_cancel_right] at h1 h2
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - (1 - 2 * t)) ^ α * (1 + (1 - 2 * t)) ^ β =
      2 ^ (α + β) * (t ^ α * (1 - t) ^ β) := by
    intro t h0 h1
    rw [show 1 - (1 - 2 * t) = 2 * t by ring, show 1 + (1 - 2 * t) = 2 * (1 - t) by ring,
      Real.mul_rpow zero_le_two h0, Real.mul_rpow zero_le_two (by linarith),
      Real.rpow_add zero_lt_two]
    ring
  constructor
  · have h3 := ((h1.comp_mul_left (c := 1 / 2)).comp_sub_left 1).symm
    rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num, show (1 : ℝ) - 0 / (1 / 2) = 1 by norm_num]
      at h3
    have h4 := h3.const_mul (2 ^ (α + β))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h4 ⊢
    refine h4.congr_fun (fun x hx => ?_) measurableSet_Ioo
    have h5 := key (1 / 2 * (1 - x)) (by linarith [hx.2]) (by linarith [hx.1])
    rw [show 1 - 2 * (1 / 2 * (1 - x)) = x by ring] at h5
    exact h5.symm
  · have h3 := intervalIntegral.integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
      (fun x : ℝ => (1 - x) ^ α * (1 + x) ^ β) (two_ne_zero' ℝ) 1
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, show (1 : ℝ) - 2 * 0 = 1 by norm_num] at h3
    have h4 : ∫ t in (0 : ℝ)..1, (1 - (1 - 2 * t)) ^ α * (1 + (1 - 2 * t)) ^ β =
        2 ^ (α + β) * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ β := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact key t ht.1 ht.2
    rw [h4, h2, smul_eq_mul, show α + 1 + (β + 1) = α + β + 2 by ring] at h3
    rw [Real.rpow_add_one two_ne_zero]
    linear_combination (-2 : ℝ) * h3

theorem laguerre_weight_integrable {α : ℝ} (hα : -1 < α) (q : ℝ[X]) :
    IntegrableOn (fun x : ℝ => x ^ α * Real.exp (-x) * q.eval x) (Ioi 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine IntegrableOn.congr_fun (Integrable.add hp hq) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, eval_add]
    ring
  | monomial n a =>
    have h := (Real.GammaIntegral_convergent (s := α + n + 1)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).const_mul a
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp only [eval_monomial]
    rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
    ring

theorem hermite_weight_integrable (q : ℝ[X]) :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2) * q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, eval_add]
    ring
  | monomial n a =>
    have h := (integrable_rpow_mul_exp_neg_mul_sq one_pos (s := n)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).const_mul a
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [eval_monomial, Real.rpow_natCast, neg_mul, one_mul]
    ring

/-! ## The three weights -/

private theorem hasDerivAt_jacobi {α β x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ α * (1 + x) ^ β)
      ((1 - x) ^ α * (1 + x) ^ β * (C (β - α) - C (α + β) * X : ℝ[X]).eval x /
        (1 - X ^ 2 : ℝ[X]).eval x) x := by
  have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have h2 : (1 + x) ≠ 0 := by linarith [hx.1]
  have h3 := (((hasDerivAt_id x).const_sub 1).rpow_const (p := α) (Or.inl h1)).mul
    (((hasDerivAt_id x).const_add 1).rpow_const (p := β) (Or.inl h2))
  refine h3.congr_deriv ?_
  simp only [id_eq, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  rw [Real.rpow_sub_one h1, Real.rpow_sub_one h2, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp
  ring

private theorem natDegree_one_sub_sq : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem natDegree_lin (a b : ℝ) : (C a - C b * X : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

/-- The Jacobi weight `(1 - x)^α (1 + x)^β` on `(-1, 1)`, with `φ = 1 - x^2`. -/
noncomputable def jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : PearsonWeight where
  S := Ioo (-1) 1
  w x := (1 - x) ^ α * (1 + x) ^ β
  φ := 1 - X ^ 2
  ψ := C (β - α) - C (α + β) * X
  isOpen := isOpen_Ioo
  nonempty := ⟨0, by norm_num⟩
  w_pos x hx := mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
  φ_pos x hx := by
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    nlinarith [hx.1, hx.2]
  natDegree_φ := natDegree_one_sub_sq
  natDegree_ψ := natDegree_lin _ _
  hasDerivAt x hx := hasDerivAt_jacobi hx
  integrable q := by
    have h := (jacobi_weight_integral hα hβ).1.mul_continuousOn (g := fun x => q.eval x)
      q.continuous.continuousOn
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h
  boundary q := by
    set F : ℝ → ℝ := fun x => (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * q.eval x with hF
    set r : ℝ[X] := (C (β - α) - C (α + β) * X + derivative (1 - X ^ 2)) * q +
      (1 - X ^ 2) * derivative q with hr
    have hint := (jacobi_weight_integral hα hβ).1.mul_continuousOn (g := fun x => r.eval x)
      r.continuous.continuousOn
    have hcont : Continuous F := by
      refine Continuous.mul (Continuous.mul ?_ ?_) q.continuous
      · exact (continuous_const.sub continuous_id).rpow_const fun x => Or.inr (by linarith)
      · exact (continuous_const.add continuous_id).rpow_const fun x => Or.inr (by linarith)
    have hd : ∀ x ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt F ((1 - x) ^ α * (1 + x) ^ β * r.eval x) x := by
      intro x hx
      have hφ : (1 - X ^ 2 : ℝ[X]).eval x ≠ 0 := by
        simp only [eval_sub, eval_one, eval_pow, eval_X]
        nlinarith [hx.1, hx.2]
      refine (hasDerivAt_weight_zero (hasDerivAt_jacobi hx) hφ q).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
      have h2 : (1 + t) ≠ 0 := by linarith [ht.1]
      simp only [hF, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
      rw [Real.rpow_add_one h1, Real.rpow_add_one h2]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont.continuousOn
      hd hint
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
    rw [h, hF]
    have e1 : α + 1 ≠ 0 := by linarith
    have e2 : β + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow e1, Real.zero_rpow e2]

private theorem hasDerivAt_laguerre {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ α * Real.exp (-x))
      (x ^ α * Real.exp (-x) * (C α - C 1 * X : ℝ[X]).eval x / (X : ℝ[X]).eval x) x := by
  have h3 := ((hasDerivAt_id x).rpow_const (p := α) (Or.inl hx.ne')).mul
    ((hasDerivAt_id x).neg.exp)
  refine h3.congr_deriv ?_
  simp only [id_eq, Pi.neg_apply, eval_sub, eval_mul, eval_C, eval_X]
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

/-- The Laguerre weight `x^α e^{-x}` on `(0, ∞)`, with `φ = x`. -/
noncomputable def laguerreWeight {α : ℝ} (hα : -1 < α) : PearsonWeight where
  S := Ioi 0
  w x := x ^ α * Real.exp (-x)
  φ := X
  ψ := C α - C 1 * X
  isOpen := isOpen_Ioi
  nonempty := ⟨1, by norm_num⟩
  w_pos x hx := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  φ_pos x hx := by simpa using hx
  natDegree_φ := by simp
  natDegree_ψ := natDegree_lin _ _
  hasDerivAt x hx := hasDerivAt_laguerre hx
  integrable := laguerre_weight_integrable hα
  boundary q := by
    set F : ℝ → ℝ := fun x => x ^ (α + 1) * Real.exp (-x) * q.eval x with hF
    set r : ℝ[X] := (C α - C 1 * X + derivative X) * q + X * derivative q with hr
    have hFeq : ∀ x ∈ Ioi (0 : ℝ), x ^ α * Real.exp (-x) * (X * q).eval x = F x := by
      intro x hx
      simp only [hF, eval_mul, eval_X]
      rw [Real.rpow_add_one (ne_of_gt hx)]
      ring
    have hcont : Continuous F := by
      refine Continuous.mul (Continuous.mul ?_ ?_) q.continuous
      · exact continuous_id.rpow_const fun x => Or.inr (by linarith)
      · exact Real.continuous_exp.comp continuous_neg
    have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (x ^ α * Real.exp (-x) * r.eval x) x := by
      intro x hx
      refine (hasDerivAt_weight_zero (hasDerivAt_laguerre hx)
        (by simpa using ne_of_gt hx) q).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using (hFeq t ht).symm
    have hint := laguerre_weight_integrable hα r
    have hFint : IntegrableOn F (Ioi 0) :=
      (laguerre_weight_integrable hα (X * q)).congr_fun hFeq measurableSet_Ioi
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd hint
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hint hFint)
    rw [h, hF]
    have e1 : α + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow e1]

private theorem hasDerivAt_hermite (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2))
      (Real.exp (-x ^ 2) * (C 0 - C 2 * X : ℝ[X]).eval x / (1 : ℝ[X]).eval x) x := by
  refine ((hasDerivAt_pow 2 x).neg.exp).congr_deriv ?_
  simp

/-- The Hermite weight `e^{-x^2}` on `ℝ`, with `φ = 1`. -/
noncomputable def hermiteWeight : PearsonWeight where
  S := univ
  w x := Real.exp (-x ^ 2)
  φ := 1
  ψ := C 0 - C 2 * X
  isOpen := isOpen_univ
  nonempty := ⟨0, trivial⟩
  w_pos x _ := Real.exp_pos _
  φ_pos x _ := by simp
  natDegree_φ := by simp
  natDegree_ψ := natDegree_lin _ _
  hasDerivAt x _ := hasDerivAt_hermite x
  integrable q := (hermite_weight_integrable q).integrableOn
  boundary q := by
    rw [Measure.restrict_univ]
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => hasDerivAt_weight_zero (hasDerivAt_hermite x) (by simp) q)
      (hermite_weight_integrable _) (hermite_weight_integrable _)

/-! ## Values and coefficients -/

theorem ascPochhammer_eval_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

theorem eval_rod_jacobi (α β : ℝ) (j : ℕ) : ∀ k : ℕ,
    (rod (1 - X ^ 2) (C (β - α) - C (α + β) * X) j k).eval 1 =
      (-2) ^ j * (ascPochhammer ℝ j).eval (α + k + 1) := by
  induction j with
  | zero => intro k; simp [rod_zero]
  | succ j ih =>
    intro k
    rw [eval_rod_succ (by simp), ih, ascPochhammer_eval_succ_left]
    simp only [derivative_sub, derivative_one, derivative_X_pow, eval_sub, eval_mul, eval_C, eval_X,
      eval_zero, eval_pow]
    push_cast
    rw [show α + (k + 1) + 1 = α + k + 1 + 1 by ring]
    ring

theorem eval_rod_laguerre (α : ℝ) (j : ℕ) : ∀ k : ℕ,
    (rod X (C α - C 1 * X) j k).eval 0 = (ascPochhammer ℝ j).eval (α + k + 1) := by
  induction j with
  | zero => intro k; simp [rod_zero]
  | succ j ih =>
    intro k
    rw [eval_rod_succ (by simp), ih, ascPochhammer_eval_succ_left]
    simp only [derivative_X, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    push_cast
    rw [show α + (k + 1) + 1 = α + k + 1 + 1 by ring]
    ring

theorem coeff_rod_jacobi (α β : ℝ) (j : ℕ) : ∀ k : ℕ,
    (rod (1 - X ^ 2) (C (β - α) - C (α + β) * X) j k).coeff j =
      (-1) ^ j * (ascPochhammer ℝ j).eval (α + β + 2 * k + j + 1) := by
  induction j with
  | zero => intro k; simp [rod_zero]
  | succ j ih =>
    intro k
    rw [coeff_rod_succ natDegree_one_sub_sq (natDegree_lin _ _), ih, ascPochhammer_eval_succ_left]
    have e1 : (C (β - α) - C (α + β) * X : ℝ[X]).coeff 1 = -(α + β) := by
      simp [coeff_C]
    have e2 : (1 - X ^ 2 : ℝ[X]).coeff 2 = -1 := by
      simp [coeff_one, coeff_X_pow]
    rw [e1, e2]
    push_cast
    rw [show α + β + 2 * (k + 1) + j + 1 = α + β + 2 * k + (j + 1) + 1 + 1 by ring]
    ring

theorem coeff_rod_of_lt_two {φ : ℝ[X]} (hφ : φ.natDegree ≤ 1) (a b : ℝ) (j : ℕ) : ∀ k : ℕ,
    (rod φ (C a - C b * X) j k).coeff j = (-b) ^ j := by
  induction j with
  | zero => intro k; simp [rod_zero]
  | succ j ih =>
    intro k
    rw [coeff_rod_succ (hφ.trans one_le_two) (natDegree_lin _ _), ih,
      coeff_eq_zero_of_natDegree_lt (hφ.trans_lt one_lt_two)]
    have e1 : (C a - C b * X : ℝ[X]).coeff 1 = -b := by simp [coeff_C]
    rw [e1]
    ring

theorem Gamma_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a + n ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h, ih, ascPochhammer_succ_eval]
    ring

/-! ## Existence and uniqueness -/

private theorem eval_rod_jacobi_ne_zero {α β : ℝ} (hα : -1 < α) (n : ℕ) :
    (rod (1 - X ^ 2) (C (β - α) - C (α + β) * X) n 0).eval 1 ≠ 0 := by
  rw [eval_rod_jacobi]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (ascPochhammer_pos n _ (by push_cast; linarith)).ne'

/-- There is exactly one Jacobi polynomial of each degree. -/
theorem existsUnique_isJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃! P, IsJacobi α β n P :=
  (jacobiWeight hα hβ).existsUnique_of_eval (eval_rod_jacobi_ne_zero hα n)
    (div_ne_zero (ascPochhammer_pos n _ (by linarith)).ne' (by positivity))

/-- There is exactly one Gegenbauer polynomial of each degree. -/
theorem existsUnique_isGegenbauer {lam : ℝ} (hlam : -(1 / 2) < lam) (h0 : lam ≠ 0) (n : ℕ) :
    ∃! P, IsGegenbauer lam n P := by
  have hα : -1 < lam - 1 / 2 := by linarith
  have hv : (ascPochhammer ℝ n).eval (2 * lam) / (n.factorial : ℝ) ≠ 0 := by
    refine div_ne_zero ?_ (by positivity)
    rcases n with _ | n
    · simp
    · rw [ascPochhammer_eval_succ_left]
      exact mul_ne_zero (by simpa using h0) (ascPochhammer_pos n _ (by linarith)).ne'
  have h := (jacobiWeight hα hα).existsUnique_of_eval (eval_rod_jacobi_ne_zero hα n) hv
  have e : ∀ P, IsGegenbauer lam n P ↔
      IsOrthogonalOfDegree (jacobiWeight hα hα).S (jacobiWeight hα hα).w n P ∧
        P.eval 1 = (ascPochhammer ℝ n).eval (2 * lam) / n.factorial := by
    intro P
    have hw : ∀ q : ℝ[X], ∫ x in Ioo (-1 : ℝ) 1,
        P.eval x * q.eval x * (1 - x ^ 2) ^ (lam - 1 / 2) =
        ∫ x in Ioo (-1 : ℝ) 1, P.eval x * q.eval x *
          ((1 - x) ^ (lam - 1 / 2) * (1 + x) ^ (lam - 1 / 2)) := by
      intro q
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [← Real.mul_rpow (by linarith [hx.2]) (by linarith [hx.1])]
      ring_nf
    refine and_congr_left fun _ =>
      ⟨fun hP => ⟨hP.1, fun q hq => ?_⟩, fun hP => ⟨hP.1, fun q hq => ?_⟩⟩
    · exact (hw q).symm.trans (hP.2 q hq)
    · exact (hw q).trans (hP.2 q hq)
  simpa only [e] using h

/-- There is exactly one Laguerre polynomial of each degree. -/
theorem existsUnique_isLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) : ∃! P, IsLaguerre α n P := by
  have h : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 := (ascPochhammer_pos n _ (by linarith)).ne'
  refine (laguerreWeight hα).existsUnique_of_eval (e := 0) ?_ (div_ne_zero h (by positivity))
  change (rod X (C α - C 1 * X) n 0).eval 0 ≠ 0
  rw [eval_rod_laguerre]
  simpa using h

private theorem rod_hermite_ne_zero (n : ℕ) : rod 1 (C 0 - C 2 * X) n 0 ≠ 0 := by
  intro h
  have h1 := coeff_rod_of_lt_two (φ := 1) (by simp) 0 2 n 0
  rw [h, coeff_zero] at h1
  exact pow_ne_zero n (by norm_num : (-2 : ℝ) ≠ 0) h1.symm

/-- The Hermite polynomial is `(-1)^n r_n`. -/
theorem IsHermite.eq {n : ℕ} {P : ℝ[X]} (hP : IsHermite n P) :
    P = C ((-1 : ℝ) ^ n) * rod 1 (C 0 - C 2 * X) n 0 := by
  have h := hermiteWeight.eq_C_mul_rod (rod_hermite_ne_zero n) hP.1
  have e : P.coeff n / (rod 1 (C 0 - C 2 * X) n 0).coeff n = (-1) ^ n := by
    rw [hP.2, coeff_rod_of_lt_two (by simp), ← div_pow]
    norm_num
  rw [← e]
  exact h

/-- There is exactly one Hermite polynomial of each degree. -/
theorem existsUnique_isHermite (n : ℕ) : ∃! P, IsHermite n P := by
  refine ⟨C ((-1 : ℝ) ^ n) * rod 1 (C 0 - C 2 * X) n 0,
    ⟨hermiteWeight.isOrthogonalOfDegree (rod_hermite_ne_zero n) (by simp), ?_⟩,
    fun P hP => hP.eq⟩
  rw [coeff_C_mul, coeff_rod_of_lt_two (by simp), ← mul_pow]
  norm_num

/-- The Jacobi polynomial is `(-1)^n / (2^n n!)` times `r_n`. -/
theorem IsJacobi.eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {P : ℝ[X]}
    (hP : IsJacobi α β n P) :
    P = C ((-1 : ℝ) ^ n / (2 ^ n * n.factorial)) *
      rod (1 - X ^ 2) (C (β - α) - C (α + β) * X) n 0 := by
  have h := (jacobiWeight hα hβ).eq_of_eval (eval_rod_jacobi_ne_zero hα n) hP.1
  have hp : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 := (ascPochhammer_pos n _ (by linarith)).ne'
  have e : P.eval 1 / (rod (1 - X ^ 2) (C (β - α) - C (α + β) * X) n 0).eval 1 =
      (-1) ^ n / (2 ^ n * n.factorial) := by
    rw [hP.2, eval_rod_jacobi, Nat.cast_zero, add_zero, show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
    have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h2 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    linear_combination -h1
  rw [← e]
  exact h

/-- The Laguerre polynomial is `1 / n!` times `r_n`. -/
theorem IsLaguerre.eq {α : ℝ} (hα : -1 < α) {n : ℕ} {P : ℝ[X]} (hP : IsLaguerre α n P) :
    P = C (1 / (n.factorial : ℝ)) * rod X (C α - C 1 * X) n 0 := by
  have hp : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 := (ascPochhammer_pos n _ (by linarith)).ne'
  have hv : (rod X (C α - C 1 * X) n 0).eval 0 = (ascPochhammer ℝ n).eval (α + 1) := by
    rw [eval_rod_laguerre, Nat.cast_zero, add_zero]
  have h := (laguerreWeight hα).eq_of_eval (e := 0) (n := n)
    (by change (rod X (C α - C 1 * X) n 0).eval 0 ≠ 0; rwa [hv]) hP.1
  have e : P.eval 0 / (rod X (C α - C 1 * X) n 0).eval 0 = 1 / n.factorial := by
    rw [hP.2, hv]
    field_simp
  rw [← e]
  exact h

/-! ## The formulas of Rodrigues -/

/-- For `n ≥ 0`, and `x` in the open interval of the weight, `P_n^{(α, β)}(x) = (-1)^n / (2^n n!) (1
- x)^{-α} (1 + x)^{-β} d^n/dx^n ((1 - x)^{α+n} (1 + x)^{β+n})`, `L_n^{(α)}(x) = x^{-α} e^x / n!
d^n/dx^n (x^{n+α} e^{-x})` and `H_n(x) = (-1)^n e^{x^2} d^n/dx^n e^{-x^2}`. -/
@[book "thm:opol-rodrigues"]
theorem opol_rodrigues (n : ℕ) (P : ℝ[X]) (x : ℝ) :
    (∀ α β : ℝ, -1 < α → -1 < β → IsJacobi α β n P → x ∈ Ioo (-1 : ℝ) 1 →
      P.eval x = (-1) ^ n / (2 ^ n * n.factorial) * (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        iteratedDeriv n (fun t => (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x) ∧
    (∀ α : ℝ, -1 < α → IsLaguerre α n P → 0 < x →
      P.eval x = x ^ (-α) * Real.exp x / n.factorial *
        iteratedDeriv n (fun t => t ^ (n + α) * Real.exp (-t)) x) ∧
    (IsHermite n P →
      P.eval x = (-1) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun t => Real.exp (-t ^ 2)) x) := by
  refine ⟨fun α β hα hβ hP hx => ?_, fun α hα hP hx => ?_, fun hP => ?_⟩
  · have h := (jacobiWeight hα hβ).iteratedDeriv_eq n 0 x hx
    have e : (fun t : ℝ => (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) =ᶠ[𝓝 x]
        fun t => (jacobiWeight hα hβ).w t * ((jacobiWeight hα hβ).φ ^ (0 + n)).eval t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      simp only [jacobiWeight, zero_add, eval_pow, eval_sub, eval_one, eval_X]
      rw [Real.rpow_add h1, Real.rpow_add h2, Real.rpow_natCast, Real.rpow_natCast,
        show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, mul_pow]
      ring
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [e.iteratedDeriv_eq, h, hP.eq hα hβ, Real.rpow_neg h1.le, Real.rpow_neg h2.le]
    simp only [jacobiWeight, pow_zero, one_mul, eval_mul, eval_C]
    have h3 := (Real.rpow_pos_of_pos h1 α).ne'
    have h4 := (Real.rpow_pos_of_pos h2 β).ne'
    field_simp
  · have h := (laguerreWeight hα).iteratedDeriv_eq n 0 x hx
    have e : (fun t : ℝ => t ^ (n + α) * Real.exp (-t)) =ᶠ[𝓝 x]
        fun t => (laguerreWeight hα).w t * ((laguerreWeight hα).φ ^ (0 + n)).eval t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp only [laguerreWeight, zero_add, eval_pow, eval_X]
      rw [Real.rpow_add ht, Real.rpow_natCast]
      ring
    rw [e.iteratedDeriv_eq, h, hP.eq hα, Real.rpow_neg hx.le]
    simp only [laguerreWeight, pow_zero, one_mul, eval_mul, eval_C, Real.exp_neg]
    have h3 := (Real.rpow_pos_of_pos hx α).ne'
    have h4 := (Real.exp_pos x).ne'
    field_simp
  · have h := hermiteWeight.iteratedDeriv_eq n 0 x (mem_univ x)
    simp only [hermiteWeight, one_pow, eval_one, mul_one, pow_zero, one_mul] at h
    rw [h, hP.eq, Real.exp_neg, eval_mul, eval_C]
    have h4 := (Real.exp_pos (x ^ 2)).ne'
    field_simp

/-! ## The norms -/

/-- For `n ≥ 1` the integral of `P_n^{(α, β)}(x)^2 (1 - x)^α (1 + x)^β` over `(-1, 1)` is
`2^{α+β+1} / (2n + α + β + 1) · Γ(n + α + 1) Γ(n + β + 1) / (n! Γ(n + α + β + 1))`. For `n = 0` the
integral is `2^{α+β+1} Γ(α + 1) Γ(β + 1) / Γ(α + β + 2)`. For `n ≥ 0` the integral of
`L_n^{(α)}(x)^2 x^α e^{-x}` over `(0, ∞)` is `Γ(n + α + 1) / n!`, and the integral of
`H_n(x)^2 e^{-x^2}` over `ℝ` is `2^n n! √π`. -/
@[book "prop:opol-norms"]
theorem opol_norms (n : ℕ) (P : ℝ[X]) :
    (∀ α β : ℝ, -1 < α → -1 < β → IsJacobi α β n P →
      (1 ≤ n → ∫ x in (-1 : ℝ)..1, P.eval x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β) =
        2 ^ (α + β + 1) / (2 * n + α + β + 1) *
          (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
            (n.factorial * Real.Gamma (n + α + β + 1)))) ∧
      (n = 0 → ∫ x in (-1 : ℝ)..1, P.eval x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β) =
        2 ^ (α + β + 1) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)))) ∧
    (∀ α : ℝ, -1 < α → IsLaguerre α n P →
      ∫ x in Ioi (0 : ℝ), P.eval x ^ 2 * (x ^ α * Real.exp (-x)) =
        Real.Gamma (n + α + 1) / n.factorial) ∧
    (IsHermite n P →
      ∫ x : ℝ, P.eval x ^ 2 * Real.exp (-x ^ 2) = 2 ^ n * n.factorial * √Real.pi) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsign : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  refine ⟨fun α β hα hβ hP => ?_, fun α hα hP => ?_, fun hP => ?_⟩
  · have main : ∫ x in (-1 : ℝ)..1, P.eval x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β) =
        (ascPochhammer ℝ n).eval (α + β + n + 1) / n.factorial * (2 ^ (α + β + 1) *
          (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) / Real.Gamma (2 * n + α + β + 2))) := by
      have h1 : ∫ x in (-1 : ℝ)..1, P.eval x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β) =
          (jacobiWeight hα hβ).int (P * P) := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [jacobiWeight, eval_mul]
        ring
      have h2 : (jacobiWeight hα hβ).int ((jacobiWeight hα hβ).φ ^ n) =
          2 ^ (2 * n) * (2 ^ (α + β + 1) * (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
            Real.Gamma (2 * n + α + β + 2))) := by
        have h3 := (jacobi_weight_integral (α := α + n) (β := β + n) (by linarith)
          (by linarith)).2
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h3
        have h4 : (jacobiWeight hα hβ).int ((jacobiWeight hα hβ).φ ^ n) =
            ∫ x in Ioo (-1 : ℝ) 1, (1 - x) ^ (α + n) * (1 + x) ^ (β + n) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have h1 : 0 < 1 - t := by linarith [ht.2]
          have h2 : 0 < 1 + t := by linarith [ht.1]
          simp only [jacobiWeight, eval_pow, eval_sub, eval_one, eval_X]
          rw [Real.rpow_add h1, Real.rpow_add h2, Real.rpow_natCast, Real.rpow_natCast,
            show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, mul_pow]
          ring
        rw [h4, h3, show α + n + (β + n) + 1 = α + β + 1 + ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_natCast,
          show α + n + (β + n) + 2 = 2 * n + α + β + 2 by ring,
          show α + n + 1 = n + α + 1 by ring, show β + n + 1 = n + β + 1 by ring]
        ring
      have h5 := (jacobiWeight hα hβ).int_sq n ((-1) ^ n / (2 ^ n * n.factorial))
      rw [h2] at h5
      have h6 : (rod (jacobiWeight hα hβ).φ (jacobiWeight hα hβ).ψ n 0).coeff n =
          (-1) ^ n * (ascPochhammer ℝ n).eval (α + β + n + 1) := by
        have h := coeff_rod_jacobi α β n 0
        rwa [Nat.cast_zero, mul_zero, add_zero] at h
      rw [h1, hP.eq hα hβ]
      refine h5.trans ?_
      rw [h6, pow_mul', div_pow]
      have h7 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [pow_two, hsign]
      rw [h7]
      field_simp
      linear_combination ((ascPochhammer ℝ n).eval (α + β + n + 1) *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1)) /
          Real.Gamma (n * 2 + α + β + 2)) * hsign
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < α + β + n + 1 := by linarith
      have hG := Gamma_add_nat hpos n
      have hG' := Real.Gamma_add_one (s := α + β + n + 1 + n) (by linarith)
      have hG0 := (Real.Gamma_pos_of_pos hpos).ne'
      have hp := (ascPochhammer_pos n _ hpos).ne'
      have hs : 2 * n + α + β + 1 ≠ 0 := by linarith
      rw [main, show 2 * n + α + β + 2 = α + β + n + 1 + n + 1 by ring, hG', hG,
        show n + α + β + 1 = α + β + n + 1 by ring,
        show α + β + n + 1 + n = 2 * n + α + β + 1 by ring]
      field_simp
    · subst hn
      rw [main]
      simp
  · have h1 : ∫ x in Ioi (0 : ℝ), P.eval x ^ 2 * (x ^ α * Real.exp (-x)) =
        (laguerreWeight hα).int (P * P) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [laguerreWeight, eval_mul]
      ring
    have h2 : (laguerreWeight hα).int ((laguerreWeight hα).φ ^ n) = Real.Gamma (n + α + 1) := by
      rw [Real.Gamma_eq_integral (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [laguerreWeight, eval_pow, eval_X]
      rw [add_sub_cancel_right, Real.rpow_add ht, Real.rpow_natCast]
      ring
    have h5 := (laguerreWeight hα).int_sq n (1 / n.factorial)
    have h6 : (rod (laguerreWeight hα).φ (laguerreWeight hα).ψ n 0).coeff n = (-1) ^ n :=
      coeff_rod_of_lt_two (φ := X) natDegree_X_le α 1 n 0
    rw [h2, h6] at h5
    rw [h1, hP.eq hα]
    refine h5.trans ?_
    field_simp
    linear_combination Real.Gamma (n + α + 1) * hsign
  · have h1 : ∫ x : ℝ, P.eval x ^ 2 * Real.exp (-x ^ 2) = hermiteWeight.int (P * P) := by
      rw [PearsonWeight.int, show hermiteWeight.S = univ from rfl, Measure.restrict_univ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hermiteWeight, eval_mul]
      ring
    have h2 : hermiteWeight.int (hermiteWeight.φ ^ n) = √Real.pi := by
      rw [PearsonWeight.int, show hermiteWeight.S = univ from rfl, Measure.restrict_univ]
      have h3 := integral_gaussian 1
      rw [div_one] at h3
      rw [← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [hermiteWeight]
    have h5 := hermiteWeight.int_sq n ((-1) ^ n)
    have h6 : (rod hermiteWeight.φ hermiteWeight.ψ n 0).coeff n = (-2) ^ n :=
      coeff_rod_of_lt_two (by simp [hermiteWeight]) 0 2 n 0
    rw [h2, h6] at h5
    rw [h1, hP.eq]
    refine h5.trans ?_
    rw [pow_two, hsign, one_mul, show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
    linear_combination (n.factorial * 2 ^ n * √Real.pi) * hsign

end Math3.N23
