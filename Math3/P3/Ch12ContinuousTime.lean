/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Math3.P1.Ch12MarkovChains
import Math3.P4.Ch06ContinuousTimeChains
import Math3.Core

/-!
# P3 Chapter 12: Markov processes, the Poisson process and chains in continuous time

This module states and proves results of Chapter 12 of the volume P3 on the Poisson process,
chains in continuous time and queues.

* The Poisson process, the Q-matrix, the jump chain with its holding times, and the chain in
  continuous time.
* The matrix `e^{tQ}` is stochastic and a semigroup, and it solves the forward and the backward
  equations. A law is invariant for `e^{tQ}` if and only if `πQ = 0`.
* The stationary laws of birth and death chains, and of the M/M/1 queue.

Not stated here: `thm:mkv-poisson-increments`, because the joint law of the arrival times of
the process built from independent exponential gaps, which the proof needs, is not written in
Lean yet; `prop:mkv-order-statistics`, because it needs the joint density of the first `n + 1`
arrival times and the law given `N_t = n`, which are not written in Lean yet; `alg:mkv-poisson`,
which is a program and not a statement; `thm:mkv-thinning`, because its proof builds the two
processes from the arrival times and the coins and rests on `thm:mkv-poisson-increments`, which
is not proved here; `prop:mkv-superposition`, because its proof needs the arrival times of the
two processes and the law of their joint increments, which are not written in Lean yet;
`prop:mkv-inspection`, because it needs the joint law of the arrival times around a fixed time,
which rests on `thm:mkv-poisson-increments`; `thm:mkv-matrix-exponential`, because the law of the
chain built from the jump chain and the holding times is not computed in Lean yet, so the formula
for the transition probabilities is not proved; `alg:mkv-gillespie` and `alg:mkv-mm1`, which are
programs and not statements; and `prop:mkv-little`, because the bounds of the area under the
path of the queue by the times in the system of the customers are not written in Lean yet.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (Poisson process).** Let `λ > 0`. A Poisson process of rate `λ` is a family
`(N_t)_{t ≥ 0}` of random variables with values in `{0, 1, 2, …}` such that

1. `N_0 = 0`, and each path `t ↦ N_t` is increasing, continuous from the right, and rises only
   by jumps of size `1`;
2. for `0 ≤ t_0 < t_1 < ⋯ < t_k` the increments `N_{t_1} - N_{t_0}, …, N_{t_k} - N_{t_{k-1}}`
   are independent;
3. `N_t - N_s ∼ Poisson(λ(t - s))` for `s < t`.

In Lean: the times are in `ℝ≥0`, and a jump of size at most `1` at `t > 0` says that
`N_t ≤ N_s + 1` for all `s < t` close to `t`. -/
@[book "def:mkv-poisson-process"]
structure IsMkvPoisson (P : Measure Ω) (lam : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) : Prop where
  rate_pos : 0 < lam
  measurable : ∀ t, Measurable (N t)
  zero : ∀ ω, N 0 ω = 0
  mono : ∀ ω, Monotone fun t => N t ω
  rightCts : ∀ ω t, ContinuousWithinAt (fun s => (N s ω : ℝ)) (Ici t) t
  jumps : ∀ ω t, 0 < t → ∃ ε > 0, ∀ s, t - ε < s → s < t → N t ω ≤ N s ω + 1
  indep : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t →
    iIndepFun (fun i : Fin k => fun ω => N (t i.succ) ω - N (t i.castSucc) ω) P
  law : ∀ s t : ℝ≥0, s < t → P.map (fun ω => N t ω - N s ω) = poissonMeasure (lam * (t - s))

end Poisson

section QMatrix

variable {S : Type*}

/-- **Definition (Q-matrix).** Let `S` be a countable set. A Q-matrix on `S` is a matrix
`Q = (q(x, y))` with `q(x, y) ≥ 0` for `x ≠ y` and `∑_y q(x, y) = 0` for each `x`. The number
`q(x) = -q(x, x) = ∑_{y ≠ x} q(x, y)` is the rate of leaving `x`, and it is finite.

In Lean: the rows are summable, and `q(x)` is `mkvLeaveRate Q x`; `mkvLeaveRate_eq` proves the
formula for it. -/
@[book "def:mkv-q-matrix"]
structure IsMkvQMatrix [Countable S] (Q : S → S → ℝ) : Prop where
  nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  summable : ∀ x, Summable (Q x)
  rowSum : ∀ x, ∑' y, Q x y = 0

/-- **Definition (Q-matrix), continued.** The rate `q(x) = -q(x, x)` of leaving `x`. -/
@[book "def:mkv-q-matrix"]
def mkvLeaveRate (Q : S → S → ℝ) (x : S) : ℝ := -Q x x

/-- The rate of leaving `x` is `∑_{y ≠ x} q(x, y)`, and it is `≥ 0`. -/
theorem mkvLeaveRate_eq [Countable S] [DecidableEq S] {Q : S → S → ℝ} (hQ : IsMkvQMatrix Q)
    (x : S) : mkvLeaveRate Q x = ∑' y, (if y = x then 0 else Q x y) ∧ 0 ≤ mkvLeaveRate Q x := by
  have hs : Summable fun y => if y = x then 0 else Q x y := by
    refine (hQ.summable x).congr_cofinite ?_
    filter_upwards [(Set.finite_singleton x).compl_mem_cofinite] with y hy
    exact (ite_eq_right (Set.mem_compl_singleton_iff.1 hy)).symm
  have h1 : ∑' y, Q x y = Q x x + ∑' y, (if y = x then 0 else Q x y) := by
    rw [← (hQ.summable x).tsum_eq_add_tsum_ite x]
  have h2 : mkvLeaveRate Q x = ∑' y, (if y = x then 0 else Q x y) := by
    rw [mkvLeaveRate]
    linarith [hQ.rowSum x]
  refine ⟨h2, ?_⟩
  rw [h2]
  exact tsum_nonneg fun y => by
    split_ifs with h
    · exact le_rfl
    · exact hQ.nonneg x y (Ne.symm h)

variable [DecidableEq S]

/-- **Definition (jump chain and holding times).** The jump matrix of `Q` has the entries
`Π(x, y) = q(x, y) / q(x)` for `y ≠ x` and `Π(x, x) = 0` when `q(x) > 0`, and `Π(x, x) = 1`
when `q(x) = 0`. -/
@[book "def:mkv-jump-chain"]
noncomputable def mkvJumpMatrix (Q : S → S → ℝ) (x y : S) : ℝ :=
  if mkvLeaveRate Q x = 0 then (if y = x then 1 else 0)
  else (if y = x then 0 else Q x y / mkvLeaveRate Q x)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Definition (jump chain and holding times), continued.** A Markov chain `(Y_n)` with the
matrix `Π` is a jump chain of `Q`.

In Lean: a Markov chain is `Math3.P1.McChain`, for some initial law. The state space `S` is
countable and all its subsets are measurable, which is `[Countable S]` with
`[MeasurableSingletonClass S]`. -/
@[book "def:mkv-jump-chain"]
def IsMkvJumpChain [Countable S] [MeasurableSingletonClass S] (P : Measure Ω) (Q : S → S → ℝ)
    (Y : ℕ → Ω → S) : Prop :=
  ∃ μ : S → ℝ≥0∞, Math3.P1.McChain P Y μ fun x y => ENNReal.ofReal (mkvJumpMatrix Q x y)

/-- **Definition (jump chain and holding times), continued.** The holding time in the state
`Y_{n-1}` is `S_n = E_n / q(Y_{n-1})`, with `S_n = ∞` when `q(Y_{n-1}) = 0`, for `n ≥ 1`. -/
@[book "def:mkv-jump-chain"]
noncomputable def mkvHolding (Q : S → S → ℝ) (Y : ℕ → Ω → S) (E : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  if mkvLeaveRate Q (Y (n - 1) ω) = 0 then ⊤
  else ENNReal.ofReal (E n ω / mkvLeaveRate Q (Y (n - 1) ω))

/-- **Definition (jump chain and holding times), continued.** Let `E_1, E_2, …` be independent
with the law `Exp(1)`, independent of the jump chain `(Y_n)`.

In Lean: as for `IsMkvJumpChain`, `S` is countable and all its subsets are measurable. -/
@[book "def:mkv-jump-chain"]
structure IsMkvHolding [Countable S] [MeasurableSingletonClass S] (P : Measure Ω) (Q : S → S → ℝ)
    (Y : ℕ → Ω → S) (E : ℕ → Ω → ℝ) : Prop where
  jump : IsMkvJumpChain P Q Y
  measurable : ∀ n, Measurable (E n)
  law : ∀ n, 1 ≤ n → P.map (E n) = expMeasure 1
  indep : iIndepFun (fun n : ℕ => E (n + 1)) P
  indepY : IndepFun (fun ω (n : ℕ) => E (n + 1) ω) (fun ω (n : ℕ) => Y n ω) P

/-- **Definition (Markov chain in continuous time).** The jump times are
`J_n = S_1 + ⋯ + S_n`, with `J_0 = 0`. -/
@[book "def:mkv-continuous-chain"]
noncomputable def mkvJumpTime (Q : S → S → ℝ) (Y : ℕ → Ω → S) (E : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, mkvHolding Q Y E (k + 1) ω

/-- **Definition (Markov chain in continuous time).** Let `Q` be a Q-matrix on a finite set `S`,
and let `(Y_n)` and `(S_n)` be as in the definition of the jump chain, with `Y_0 ∼ μ`. The process
`X_t = Y_n` for `J_n ≤ t < J_{n+1}` is the Markov chain in continuous time with the Q-matrix `Q`
and the initial law `μ`.

In Lean: as for `IsMkvJumpChain`, all subsets of `S` are measurable. -/
@[book "def:mkv-continuous-chain"]
structure IsMkvCtsChain [Fintype S] [MeasurableSingletonClass S] (P : Measure Ω) (Q : S → S → ℝ)
    (μ : S → ℝ≥0∞) (Y : ℕ → Ω → S) (E : ℕ → Ω → ℝ) (X : ℝ≥0 → Ω → S) : Prop where
  qMatrix : IsMkvQMatrix Q
  holding : IsMkvHolding P Q Y E
  init : ∀ x, P {ω | Y 0 ω = x} = μ x
  path : ∀ (t : ℝ≥0) (ω : Ω) (n : ℕ), mkvJumpTime Q Y E n ω ≤ t →
    (t : ℝ≥0∞) < mkvJumpTime Q Y E (n + 1) ω → X t ω = Y n ω

end QMatrix

section MatrixExp

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The entries of `e^{tQ}` have the derivatives `(Q e^{tQ})(x, y)` and `(e^{tQ} Q)(x, y)`. -/
theorem mkv_exp_hasDerivAt (Q : Matrix S S ℝ) (t : ℝ) (x y : S) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) x y)
        ((Q * NormedSpace.exp (t • Q)) x y) t ∧
      HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) x y)
        ((NormedSpace.exp (t • Q) * Q) x y) t := by
  let : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix S S ℝ) := FiniteDimensional.completeSpace ℝ _
  let f : Matrix S S ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := LinearMap.toContinuousLinearMap f
  exact ⟨L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t),
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q t)⟩

/-- The entries of `π e^{tQ}` have the derivatives `(π Q e^{tQ})(y)`. -/
theorem mkv_vecMul_exp_hasDerivAt (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) (y : S) :
    HasDerivAt (fun u : ℝ => (π ᵥ* NormedSpace.exp (u • Q)) y)
      ((π ᵥ* (Q * NormedSpace.exp (t • Q))) y) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
    ((mkv_exp_hasDerivAt Q t x y).1).const_mul (π x)
  simpa only [Matrix.vecMul, dotProduct] using h

/-- For a Q-matrix `Q` on a finite set, `e^{tQ}` has entries `≥ 0` for `t ≥ 0` and rows of sum
`1`, and `e^{(s + t)Q} = e^{sQ} e^{tQ}`. -/
theorem mkv_matrix_exponential {Q : Matrix S S ℝ} (hQ : IsMkvQMatrix Q) :
    (∀ t : ℝ, 0 ≤ t → ∀ x y, 0 ≤ NormedSpace.exp (t • Q) x y) ∧
      (∀ (t : ℝ) (x : S), ∑ y, NormedSpace.exp (t • Q) x y = 1) ∧
      ∀ s t : ℝ, NormedSpace.exp ((s + t) • Q) =
        NormedSpace.exp (s • Q) * NormedSpace.exp (t • Q) := by
  have hQ1 : ∀ x, ∑ y, Q x y = 0 := fun x => by
    have h := hQ.rowSum x
    rwa [tsum_fintype] at h
  refine ⟨fun t ht x y => ?_, fun t x => ?_, fun s t => ?_⟩
  · set θ : ℝ := 1 + ∑ z, |Q z z| with hθdef
    have hθ : 0 < θ := by
      have : 0 ≤ ∑ z, |Q z z| := Finset.sum_nonneg fun z _ => abs_nonneg _
      linarith
    have hq : ∀ z, -Q z z ≤ θ := fun z => by
      have h1 : |Q z z| ≤ ∑ w, |Q w w| :=
        Finset.single_le_sum (f := fun w => |Q w w|) (fun w _ => abs_nonneg _)
          (Finset.mem_univ z)
      have h2 := neg_le_abs (Q z z)
      linarith
    obtain ⟨hK0, -, hK⟩ := Math3.P4.uniformization_book Q hθ hQ.nonneg hQ1 hq t
    have hKn : ∀ (n : ℕ) (a b : S), 0 ≤ ((1 + θ⁻¹ • Q) ^ n) a b := by
      intro n
      induction n with
      | zero =>
        intro a b
        rw [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      | succ n ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (ih a z) (hK0 z b)
    rw [hK, Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hs : Summable fun n : ℕ =>
      ((n.factorial : ℝ)⁻¹ * (t * θ) ^ n) • (1 + θ⁻¹ • Q) ^ n
    · have hx := Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum x) y
      refine HasSum.nonneg (fun n => ?_) hx
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg ht hθ.le) _))
        (hKn n x y)
    · rw [tsum_eq_zero_of_not_summable hs]
      simp
  · have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => ∑ y, NormedSpace.exp (v • Q) x y) 0 u := by
      intro u
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) =>
        (mkv_exp_hasDerivAt Q u x y).2
      convert h using 1
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hQ1, mul_zero, Finset.sum_const_zero]
    have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    rw [hc, zero_smul, NormedSpace.exp_zero]
    simp [Matrix.one_apply]
  · rw [add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left s).smul_right t)

/-- **Proposition (forward and backward equations).** On a finite set, `P(t) = e^{tQ}` satisfies
the backward equation `P'(t) = Q P(t)` and the forward equation `P'(t) = P(t) Q`, with
`P(0) = I`. A law `π` satisfies `π P(t) = π` for all `t ≥ 0` if and only if `πQ = 0`.

In Lean: the derivatives are taken entry by entry, and the last claim holds for each vector
`π`. -/
@[book "prop:mkv-forward-backward"]
theorem mkv_forward_backward (Q : Matrix S S ℝ) :
    (∀ (t : ℝ) (x y : S), HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) x y)
        ((Q * NormedSpace.exp (t • Q)) x y) t) ∧
      (∀ (t : ℝ) (x y : S), HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) x y)
        ((NormedSpace.exp (t • Q) * Q) x y) t) ∧
      NormedSpace.exp ((0 : ℝ) • Q) = 1 ∧
      ∀ π : S → ℝ, (∀ t : ℝ, 0 ≤ t → π ᵥ* NormedSpace.exp (t • Q) = π) ↔ π ᵥ* Q = 0 := by
  refine ⟨fun t x y => (mkv_exp_hasDerivAt Q t x y).1,
    fun t x y => (mkv_exp_hasDerivAt Q t x y).2, by rw [zero_smul, NormedSpace.exp_zero],
    fun π => ⟨fun h => ?_, fun h t _ => ?_⟩⟩
  · have hall : ∀ t : ℝ, π ᵥ* NormedSpace.exp (t • Q) = π := by
      intro t
      rcases le_total 0 t with ht | ht
      · exact h t ht
      · have h1 := h (-t) (by linarith)
        have h2 : NormedSpace.exp ((-t) • Q) * NormedSpace.exp (t • Q) = 1 := by
          rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left (-t)).smul_right t),
            ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
        calc π ᵥ* NormedSpace.exp (t • Q)
            = (π ᵥ* NormedSpace.exp ((-t) • Q)) ᵥ* NormedSpace.exp (t • Q) := by rw [h1]
          _ = π := by rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
    funext y
    have hd := mkv_vecMul_exp_hasDerivAt Q π 0 y
    have hc : HasDerivAt (fun u : ℝ => (π ᵥ* NormedSpace.exp (u • Q)) y) 0 0 := by
      have : (fun u : ℝ => (π ᵥ* NormedSpace.exp (u • Q)) y) = fun _ => π y := by
        funext u
        rw [hall u]
      rw [this]
      exact hasDerivAt_const _ _
    have := hd.unique hc
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at this
    simpa using this
  · funext y
    have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => (π ᵥ* NormedSpace.exp (v • Q)) y) 0 u := by
      intro u
      have h1 := mkv_vecMul_exp_hasDerivAt Q π u y
      rwa [← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul] at h1
    have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    rw [hc, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]

end MatrixExp

section BirthDeath

/-- The Q-matrix of a birth and death chain on `{0, 1, 2, …}`, or on `{0, …, N}`: the rates are
`q(k, k + 1) = λ_k` and `q(k, k - 1) = μ_k`, the diagonal is `-(λ_k + μ_k)`, and all other
entries are `0`. -/
noncomputable def mkvBD (lam mu : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if y = x + 1 then lam x else if x = y + 1 then mu x else if x = y then -(lam x + mu x) else 0

/-- A law on `S = {k : k ≤ N}`, with `N = ⊤` for `S = {0, 1, 2, …}`, as a function on `ℕ` that
vanishes outside `S`. -/
def IsMkvBDLaw (N : ℕ∞) (π : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ π k) ∧ (∀ k : ℕ, ¬ (k : ℕ∞) ≤ N → π k = 0) ∧ HasSum π 1

/-- The equations `πQ = 0` of a birth and death chain on `S = {k : k ≤ N}`:
`∑_x π(x) q(x, y) = 0` for each `y ∈ S`. -/
def IsMkvBDStationary (lam mu : ℕ → ℝ) (N : ℕ∞) (π : ℕ → ℝ) : Prop :=
  ∀ y : ℕ, (y : ℕ∞) ≤ N → ∑' x, π x * mkvBD lam mu x y = 0

/-- The weights `∏_{j=1}^{k} λ_{j-1} / μ_j`. -/
noncomputable def mkvBDWeight (lam mu : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 k, lam (j - 1) / mu j

theorem mkvBD_col_zero {lam mu : ℕ → ℝ} (hmu0 : mu 0 = 0) (π : ℕ → ℝ) :
    ∑' x, π x * mkvBD lam mu x 0 = -(π 0 * lam 0 - π 1 * mu 1) := by
  rw [tsum_eq_sum (s := {0, 1}) ?_]
  · rw [Finset.sum_pair (by norm_num)]
    have e1 : mkvBD lam mu 0 0 = -lam 0 := by
      rw [mkvBD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hmu0, add_zero]
    have e2 : mkvBD lam mu 1 0 = mu 1 := by
      rw [mkvBD, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e1, e2]
    ring
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [mkvBD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

theorem mkvBD_col_succ (lam mu : ℕ → ℝ) (π : ℕ → ℝ) (m : ℕ) :
    ∑' x, π x * mkvBD lam mu x (m + 1) =
      (π m * lam m - π (m + 1) * mu (m + 1)) -
        (π (m + 1) * lam (m + 1) - π (m + 2) * mu (m + 2)) := by
  rw [tsum_eq_sum (s := {m, m + 1, m + 2}) ?_]
  · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    have e1 : mkvBD lam mu m (m + 1) = lam m := by rw [mkvBD, ite_eq_left rfl]
    have e2 : mkvBD lam mu (m + 1) (m + 1) = -(lam (m + 1) + mu (m + 1)) := by
      rw [mkvBD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have e3 : mkvBD lam mu (m + 2) (m + 1) = mu (m + 2) := by
      rw [mkvBD, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e1, e2, e3]
    ring
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [mkvBD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

theorem mkv_enat_eq_of_not_succ_le {N : ℕ∞} {k : ℕ} (h1 : (k : ℕ∞) ≤ N)
    (h2 : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ N) : N = k := by
  induction N using ENat.recTopCoe with
  | top => exact absurd le_top h2
  | coe n =>
    rw [Nat.cast_le] at h1 h2
    rw [Nat.cast_inj]
    omega

theorem mkv_enat_le_of_succ_le {N : ℕ∞} {k : ℕ} (h : ((k + 1 : ℕ) : ℕ∞) ≤ N) :
    (k : ℕ∞) ≤ N :=
  le_trans (Nat.cast_le.2 (Nat.le_succ k)) h

/-- **Proposition (stationary laws of birth and death chains).** Let `μ_k > 0` for each `k ≥ 1`
in `S`. A law `π` on `S` satisfies `πQ = 0` if and only if `π(k) λ_k = π(k + 1) μ_{k+1}` for
each `k` with `k + 1 ∈ S`, that is, `π(k) = π(0) ∏_{j=1}^{k} λ_{j-1} / μ_j`. So there is such a
law exactly when `∑_k ∏_{j=1}^{k} λ_{j-1} / μ_j < ∞`, and then it is unique.

In Lean: `S = {k : k ≤ N}` with `N : ℕ∞`, the rates are `λ_k ≥ 0` and `μ_k`, with `μ_0 = 0` and
`λ_N = 0` when `N` is finite, a law on `S` is `IsMkvBDLaw N`, the equations `πQ = 0` are
`IsMkvBDStationary`, and the sum over `S` of the weights is finite when they are summable. -/
@[book "prop:mkv-birth-death-stationary"]
theorem mkv_birth_death_stationary {N : ℕ∞} {lam mu : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hmu0 : mu 0 = 0) (hlamN : ∀ k : ℕ, (k : ℕ∞) = N → lam k = 0)
    (hmu : ∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N → 0 < mu k) :
    (∀ π : ℕ → ℝ, IsMkvBDLaw N π →
      (IsMkvBDStationary lam mu N π ↔
        ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ N → π k * lam k = π (k + 1) * mu (k + 1)) ∧
      ((∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ N → π k * lam k = π (k + 1) * mu (k + 1)) ↔
        ∀ k : ℕ, (k : ℕ∞) ≤ N → π k = π 0 * mkvBDWeight lam mu k)) ∧
    ((∃ π, IsMkvBDLaw N π ∧ IsMkvBDStationary lam mu N π) ↔
      Summable fun k : {k : ℕ | (k : ℕ∞) ≤ N} => mkvBDWeight lam mu k) ∧
    ∀ π π' : ℕ → ℝ, IsMkvBDLaw N π → IsMkvBDStationary lam mu N π → IsMkvBDLaw N π' →
      IsMkvBDStationary lam mu N π' → π = π' := by
  -- the flux through the cut between `k` and `k + 1`
  have hstat : ∀ π : ℕ → ℝ, IsMkvBDLaw N π → (IsMkvBDStationary lam mu N π ↔
      ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ N → π k * lam k = π (k + 1) * mu (k + 1)) := by
    intro π hπ
    constructor
    · intro h k
      induction k with
      | zero =>
        intro _
        have := h 0 (by simp)
        rw [mkvBD_col_zero hmu0] at this
        linarith
      | succ k ih =>
        intro hk
        have h1 := ih (mkv_enat_le_of_succ_le hk)
        have h2 := h (k + 1) (mkv_enat_le_of_succ_le hk)
        rw [mkvBD_col_succ] at h2
        linarith
    · intro h y hy
      have hall : ∀ k : ℕ, (k : ℕ∞) ≤ N → π k * lam k - π (k + 1) * mu (k + 1) = 0 := by
        intro k hk
        by_cases hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ N
        · rw [h k hk1, sub_self]
        · have hN := mkv_enat_eq_of_not_succ_le hk hk1
          rw [hlamN k hN.symm, hπ.2.1 (k + 1) hk1]
          ring
      rcases y with _ | m
      · rw [mkvBD_col_zero hmu0]
        have := hall 0 (by simp)
        linarith
      · rw [mkvBD_col_succ]
        rw [hall m (mkv_enat_le_of_succ_le hy), hall (m + 1) hy, sub_self]
  have hprod : ∀ π : ℕ → ℝ, ((∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ N →
      π k * lam k = π (k + 1) * mu (k + 1)) ↔
      ∀ k : ℕ, (k : ℕ∞) ≤ N → π k = π 0 * mkvBDWeight lam mu k) := by
    intro π
    have hw : ∀ k : ℕ,
        mkvBDWeight lam mu (k + 1) = mkvBDWeight lam mu k * (lam k / mu (k + 1)) := by
      intro k
      rw [mkvBDWeight, mkvBDWeight, Finset.prod_Icc_succ_top (by omega)]
      rfl
    constructor
    · intro h k
      induction k with
      | zero => intro _; simp [mkvBDWeight]
      | succ k ih =>
        intro hk
        have hm := hmu (k + 1) (by omega) hk
        have h1 := h k hk
        rw [hw, ← mul_assoc, ← ih (mkv_enat_le_of_succ_le hk)]
        field_simp
        linarith
    · intro h k hk
      have hm := hmu (k + 1) (by omega) hk
      rw [h (k + 1) hk, h k (mkv_enat_le_of_succ_le hk), hw]
      field_simp
  have hw0 : ∀ k : ℕ, (k : ℕ∞) ≤ N → 0 ≤ mkvBDWeight lam mu k := by
    intro k hk
    refine Finset.prod_nonneg fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact div_nonneg (hlam _) (hmu j hj.1 (le_trans (Nat.cast_le.2 hj.2) hk)).le
  -- a stationary law is `π(0)` times the weights
  have hform : ∀ π : ℕ → ℝ, IsMkvBDLaw N π → IsMkvBDStationary lam mu N π →
      ∀ k : ℕ, (k : ℕ∞) ≤ N → π k = π 0 * mkvBDWeight lam mu k :=
    fun π hπ hs => (hprod π).1 ((hstat π hπ).1 hs)
  have hsub : ∀ π : ℕ → ℝ, IsMkvBDLaw N π →
      HasSum (fun k : {k : ℕ | (k : ℕ∞) ≤ N} => π k) 1 := by
    intro π hπ
    have h1 : {k : ℕ | (k : ℕ∞) ≤ N}.indicator π = π := by
      funext k
      by_cases hk : (k : ℕ∞) ≤ N
      · exact Set.indicator_of_mem hk π
      · rw [Set.indicator_of_notMem hk, hπ.2.1 k hk]
    have h2 := hπ.2.2
    rw [← h1] at h2
    exact hasSum_subtype_iff_indicator.2 h2
  -- the weights are summable when there is a stationary law
  have hsumm : ∀ π : ℕ → ℝ, IsMkvBDLaw N π → IsMkvBDStationary lam mu N π →
      0 < π 0 ∧ Summable fun k : {k : ℕ | (k : ℕ∞) ≤ N} => mkvBDWeight lam mu k := by
    intro π hπ hs
    have hf := hform π hπ hs
    have hpos : 0 < π 0 := by
      rcases (hπ.1 0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : π = 0 := by
          funext k
          by_cases hk : (k : ℕ∞) ≤ N
          · rw [hf k hk, ← h, zero_mul, Pi.zero_apply]
          · rw [hπ.2.1 k hk, Pi.zero_apply]
        have := hπ.2.2
        rw [hz] at this
        exact one_ne_zero (this.unique hasSum_zero)
    refine ⟨hpos, ?_⟩
    have h1 := ((hsub π hπ).summable).div_const (π 0)
    refine h1.congr fun k => ?_
    rw [hf k k.2]
    field_simp
  refine ⟨fun π hπ => ⟨hstat π hπ, hprod π⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨π, hπ, hs⟩
    exact (hsumm π hπ hs).2
  · intro hs
    set W := ∑' k : {k : ℕ | (k : ℕ∞) ≤ N}, mkvBDWeight lam mu k with hW
    have h0mem : (0 : ℕ) ∈ {k : ℕ | (k : ℕ∞) ≤ N} := by
      simp only [Set.mem_ofPred_eq, Nat.cast_zero]
      exact zero_le
    have hw00 : mkvBDWeight lam mu 0 = 1 := by simp [mkvBDWeight]
    have hW1 : 1 ≤ W := by
      have := hs.le_tsum ⟨0, h0mem⟩ fun j _ => hw0 j j.2
      rwa [hw00] at this
    have hWpos : 0 < W := by linarith
    let π : ℕ → ℝ := {k : ℕ | (k : ℕ∞) ≤ N}.indicator fun k => mkvBDWeight lam mu k / W
    have hπ0 : π 0 = 1 / W := by
      simp only [π]
      rw [Set.indicator_of_mem h0mem, hw00]
    have hlaw : IsMkvBDLaw N π := by
      refine ⟨fun k => ?_, fun k hk => Set.indicator_of_notMem hk _, ?_⟩
      · by_cases hk : (k : ℕ∞) ≤ N
        · simp only [π]
          rw [Set.indicator_of_mem hk]
          exact div_nonneg (hw0 k hk) hWpos.le
        · simp only [π]
          rw [Set.indicator_of_notMem hk]
      · refine hasSum_subtype_iff_indicator.1 ?_
        have := hs.hasSum.div_const W
        rwa [div_self hWpos.ne'] at this
    refine ⟨π, hlaw, (hstat π hlaw).2 ((hprod π).2 fun k hk => ?_)⟩
    simp only [π]
    rw [Set.indicator_of_mem hk, Set.indicator_of_mem h0mem, hw00]
    ring
  · intro π π' hπ hs hπ' hs'
    obtain ⟨hp, hsw⟩ := hsumm π hπ hs
    have hf := hform π hπ hs
    have hf' := hform π' hπ' hs'
    have e1 : π 0 = π' 0 := by
      have h1 := hsub π hπ
      have h2 := hsub π' hπ'
      have h1' : HasSum (fun k : {k : ℕ | (k : ℕ∞) ≤ N} => π 0 * mkvBDWeight lam mu k) 1 :=
        h1.congr_fun fun k => (hf k k.2).symm
      have h2' : HasSum (fun k : {k : ℕ | (k : ℕ∞) ≤ N} => π' 0 * mkvBDWeight lam mu k) 1 :=
        h2.congr_fun fun k => (hf' k k.2).symm
      have u1 := h1'.unique (hsw.hasSum.mul_left (π 0))
      have u2 := h2'.unique (hsw.hasSum.mul_left (π' 0))
      have hWne : ∑' k : {k : ℕ | (k : ℕ∞) ≤ N}, mkvBDWeight lam mu k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at u1
        exact one_ne_zero u1
      have := u1.symm.trans u2
      exact mul_right_cancel₀ hWne this
    funext k
    by_cases hk : (k : ℕ∞) ≤ N
    · rw [hf k hk, hf' k hk, e1]
    · rw [hπ.2.1 k hk, hπ'.2.1 k hk]

/-- **Theorem (the M/M/1 queue).** Let `ρ = λ / μ`. If `ρ < 1`, there is exactly one law `π`
with `πQ = 0`, the geometric law `π(k) = (1 - ρ) ρ^k` for `k ≥ 0`, with the mean
`ρ / (1 - ρ) = λ / (μ - λ)`. If `ρ ≥ 1`, there is no law `π` with `πQ = 0`.

In Lean: the M/M/1 queue is the birth and death chain on `{0, 1, 2, …}` with `λ_k = λ` and
`μ_k = μ` for `k ≥ 1`. -/
@[book "thm:mkv-mm1"]
theorem mkv_mm1 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (lam / mu < 1 →
      (∃! π : ℕ → ℝ, IsMkvBDLaw ⊤ π ∧
        IsMkvBDStationary (fun _ => lam) (fun k => if k = 0 then 0 else mu) ⊤ π) ∧
      (IsMkvBDLaw ⊤ (fun k => (1 - lam / mu) * (lam / mu) ^ k) ∧
        IsMkvBDStationary (fun _ => lam) (fun k => if k = 0 then 0 else mu) ⊤
          (fun k => (1 - lam / mu) * (lam / mu) ^ k)) ∧
      HasSum (fun k : ℕ => (k : ℝ) * ((1 - lam / mu) * (lam / mu) ^ k))
        (lam / mu / (1 - lam / mu)) ∧
      lam / mu / (1 - lam / mu) = lam / (mu - lam)) ∧
    (1 ≤ lam / mu → ¬ ∃ π : ℕ → ℝ, IsMkvBDLaw ⊤ π ∧
      IsMkvBDStationary (fun _ => lam) (fun k => if k = 0 then 0 else mu) ⊤ π) := by
  set ρ := lam / mu with hρ
  have hρ0 : 0 ≤ ρ := (div_pos hlam hmu).le
  have hbd := mkv_birth_death_stationary (N := ⊤) (lam := fun _ => lam)
    (mu := fun k => if k = 0 then 0 else mu) (fun _ => hlam.le) (ite_eq_left rfl)
    (fun k hk => absurd hk (ENat.natCast_ne_top k))
    (fun k hk _ => by rw [ite_eq_right (by omega)]; exact hmu)
  have hwt : ∀ k, mkvBDWeight (fun _ => lam) (fun k => if k = 0 then 0 else mu) k = ρ ^ k := by
    intro k
    have hc : ∀ j ∈ Finset.Icc 1 k, (lam / if j = 0 then 0 else mu) = ρ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [ite_eq_right (by omega), hρ]
    rw [mkvBDWeight, Finset.prod_congr rfl hc, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hform : ∀ π : ℕ → ℝ, IsMkvBDLaw ⊤ π →
      IsMkvBDStationary (fun _ => lam) (fun k => if k = 0 then 0 else mu) ⊤ π →
      ∀ k, π k = π 0 * ρ ^ k := by
    intro π hπ hs k
    rw [← hwt]
    exact ((hbd.1 π hπ).2.1 ((hbd.1 π hπ).1.1 hs)) k le_top
  constructor
  · intro hρ1
    have hgeo : IsMkvBDLaw ⊤ (fun k => (1 - ρ) * ρ ^ k) := by
      refine ⟨fun k => mul_nonneg (by linarith) (pow_nonneg hρ0 k),
        fun k hk => absurd le_top hk, ?_⟩
      have := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 - ρ)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have hgs : IsMkvBDStationary (fun _ => lam) (fun k => if k = 0 then 0 else mu) ⊤
        (fun k => (1 - ρ) * ρ ^ k) := by
      refine (hbd.1 _ hgeo).1.2 ((hbd.1 _ hgeo).2.2 fun k _ => ?_)
      rw [hwt, pow_zero, mul_one]
    refine ⟨⟨_, ⟨hgeo, hgs⟩, fun π ⟨hπ, hs⟩ => hbd.2.2 π _ hπ hs hgeo hgs⟩, ⟨hgeo, hgs⟩, ?_, ?_⟩
    · have hn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
      have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - ρ)
      have hne : (1 - ρ) ≠ 0 := by linarith
      convert h using 1
      · funext k
        ring
      · field_simp
    · have hne : mu - lam ≠ 0 := by
        have : lam < mu := by rwa [hρ, div_lt_one hmu] at hρ1
        linarith
      rw [hρ]
      field_simp
  · rintro hρ1 ⟨π, hπ, hs⟩
    have hf := hform π hπ hs
    have hle : ∀ k, π 0 ≤ π k := fun k => by
      rw [hf k]
      exact le_mul_of_one_le_right (hπ.1 0) (one_le_pow₀ hρ1)
    have ht := hπ.2.2.summable.tendsto_atTop_zero
    have h0 : π 0 ≤ 0 := ge_of_tendsto' ht hle
    have hz : π = 0 := by
      funext k
      rw [hf k, le_antisymm h0 (hπ.1 0), zero_mul, Pi.zero_apply]
    have := hπ.2.2
    rw [hz] at this
    exact one_ne_zero (this.unique hasSum_zero)

end BirthDeath

end Math3.P3
