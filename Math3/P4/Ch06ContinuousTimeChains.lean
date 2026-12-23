/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Basic
import Math3.Core

/-!
# P4 Chapter 6: Continuous-time Markov chains and queues

This module states and proves results of Chapter 6 of the volume P4.

* The jump times, the explosion time and the minimal chain of a path that is given by a jump
  chain and holding times.
* A run of a chain from given random numbers (the algorithm of Gillespie).
* Uniformization on a finite set: `exp(tQ) = e^{-θt} ∑ (θt)^n / n! K^n` with `K = I + Q / θ`.
* The weights of the M/M/c queue and the detailed balance equations.
* Erlang's formula `C(c, a) = B_c / (1 - ρ (1 - B_c))` and the number of agents.
* The reversed rates `π(y) q(y, x) / π(x)`, the time reversal of a path, and the facts on the
  reversed rate matrix on a finite set.
* The data of a Jackson network.

Not stated here: the Markov property of the minimal chain, the criterion for explosion by the
jump chain and the conditions against explosion, the growth of the Yule process, the backward
and the forward equations, the uniqueness without explosion, recurrence by the jump chain,
invariant laws and positive recurrence, the ergodic theorem in continuous time, the arrivals in
a queue, Burke's theorem and the product form of a Jackson network. The algorithm for the
traffic equations and the product form is not given either.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory Filter Topology
open scoped ENNReal

section Paths

variable {S : Type*}

/-- The jump time `J_n = S_1 + ⋯ + S_n`, where `hold i` is the holding time `S_{i+1}` in the
state `Y_i`. -/
noncomputable def jumpTimeBook (hold : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑ i ∈ range n, hold i

theorem jumpTimeBook_mono (hold : ℕ → ℝ≥0∞) : Monotone (jumpTimeBook hold) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **Definition (explosion time).** The explosion time of the chain is
`ζ = lim_{n → ∞} J_n = ∑_{n=1}^∞ S_n ∈ (0, ∞]`. The path explodes if `ζ < ∞`. The Q-matrix `Q`
is explosive if `P_x(ζ < ∞) > 0` for some `x ∈ S`, and non-explosive otherwise.

In Lean: `ζ` is the sum in `ℝ≥0∞` of the holding times of one path, and it is the limit of the
jump times (`explosionTimeBook_eq_iSup`). For a family `P x` of laws of the paths, the chain is
explosive in the sense of `IsExplosiveBook`. -/
@[book "def:ctq-explosion-time"]
noncomputable def explosionTimeBook (hold : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' n, hold n

theorem explosionTimeBook_eq_iSup (hold : ℕ → ℝ≥0∞) :
    explosionTimeBook hold = ⨆ n, jumpTimeBook hold n :=
  ENNReal.tsum_eq_iSup_nat

/-- The chain is explosive if `P_x(ζ < ∞) > 0` for some start `x`. -/
def IsExplosiveBook {Ω : Type*} {m : MeasurableSpace Ω} (P : S → Measure Ω)
    (ζ : Ω → ℝ≥0∞) : Prop :=
  ∃ x, 0 < P x {ω | ζ ω < ∞}

open scoped Classical in
/-- **Definition (minimal chain).** Let `∂` be a point outside `S`. The minimal chain with the
Q-matrix `Q` is the process `X_t = Y_n` for `J_n ≤ t < J_{n+1}`, and `X_t = ∂` for `t ≥ ζ`.
Its transition matrices are `P_t(x, y) = P_x(X_t = y)` for `x, y ∈ S` and `t ≥ 0`.

In Lean: partial. The path of the minimal chain from a path `Y` of the jump chain and the
holding times, with the point `∂` as `none` in `Option S` and the time `t` in `ℝ≥0∞`. The two
cases are `minimalChainBook_eq_some` and `minimalChainBook_eq_none_iff`. The law of the jump
chain and of the holding times, and so the transition matrices, are not given. -/
@[book "def:ctq-minimal-chain"]
noncomputable def minimalChainBook (Y : ℕ → S) (hold : ℕ → ℝ≥0∞) (t : ℝ≥0∞) : Option S :=
  if h : ∃ n, t < jumpTimeBook hold (n + 1) then some (Y (Nat.find h)) else none

theorem minimalChainBook_eq_some {Y : ℕ → S} {hold : ℕ → ℝ≥0∞} {t : ℝ≥0∞} {n : ℕ}
    (h1 : jumpTimeBook hold n ≤ t) (h2 : t < jumpTimeBook hold (n + 1)) :
    minimalChainBook Y hold t = some (Y n) := by
  have h : ∃ n, t < jumpTimeBook hold (n + 1) := ⟨n, h2⟩
  have hfind : Nat.find h = n := by
    rw [Nat.find_eq_iff]
    refine ⟨h2, fun m hm ↦ not_lt.2 ?_⟩
    exact (jumpTimeBook_mono hold (by omega : m + 1 ≤ n)).trans h1
  simp [minimalChainBook, h, hfind]

theorem minimalChainBook_eq_none_iff {Y : ℕ → S} {hold : ℕ → ℝ≥0∞} {t : ℝ≥0∞} :
    minimalChainBook Y hold t = none ↔ explosionTimeBook hold ≤ t := by
  rw [explosionTimeBook_eq_iSup, iSup_le_iff]
  unfold minimalChainBook
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    obtain ⟨n, hn⟩ := h
    exact ⟨n + 1, hn⟩
  · refine iff_of_true rfl fun n ↦ ?_
    rcases n with _ | n
    · simp [jumpTimeBook]
    · exact not_lt.1 fun hlt ↦ h ⟨n, hlt⟩

/-- The total rate `q(x)` of a list of jumps with their rates. -/
noncomputable def rateSumBook (l : List (S × ℝ)) : ℝ := (l.map Prod.snd).sum

/-- The state that a number `u ∈ [0, q)` picks from a list of jumps: the first jump whose rate
is more than what is left of `u`, or the last jump. -/
noncomputable def gillespieChooseBook (x : S) : List (S × ℝ) → ℝ → S
  | [], _ => x
  | [(y, _)], _ => y
  | (y, r) :: l, u => if u < r then y else gillespieChooseBook x l (u - r)

/-- The time of the next jump: `min(t + e / q, horizon)` if `q > 0`, else the horizon. -/
noncomputable def gillespieOutBook (q horizon t e : ℝ) : ℝ :=
  if 0 < q then min (t + e / q) horizon else horizon

/-- **Algorithm (run a chain on a countable set).** The function follows the minimal chain from
`x`. It calls `visit` with each state, the time of entry and the time of the next jump. It stops
at the horizon, in a state of rate `0`, or when `visit` returns false.

In Lean: partial. `gillespieBook rates horizon e u k i x t` is the list of the visits
`(state, time of entry, time of the next jump)` from the state `x` at the time `t`, for at most
`k` steps. The step `i` uses the number `e i` (an exponential draw of mean `1`) and the number
`u i` (a uniform draw in `[0, 1)`). The list has at most `k` visits
(`length_gillespieBook_le`). The callback `visit` and the law of the output are not given. -/
@[book "alg:ctq-gillespie"]
noncomputable def gillespieBook (rates : S → List (S × ℝ)) (horizon : ℝ) (e u : ℕ → ℝ) :
    ℕ → ℕ → S → ℝ → List (S × ℝ × ℝ)
  | 0, _, _, _ => []
  | k + 1, i, x, t =>
    if horizon ≤ t then []
    else if gillespieOutBook (rateSumBook (rates x)) horizon t (e i) = horizon then
      [(x, t, horizon)]
    else (x, t, gillespieOutBook (rateSumBook (rates x)) horizon t (e i)) ::
      gillespieBook rates horizon e u k (i + 1)
        (gillespieChooseBook x (rates x) (u i * rateSumBook (rates x)))
        (gillespieOutBook (rateSumBook (rates x)) horizon t (e i))

theorem length_gillespieBook_le (rates : S → List (S × ℝ)) (horizon : ℝ) (e u : ℕ → ℝ)
    (k i : ℕ) (x : S) (t : ℝ) : (gillespieBook rates horizon e u k i x t).length ≤ k := by
  induction k generalizing i x t with
  | zero => simp [gillespieBook]
  | succ k ih =>
    rw [gillespieBook]
    split_ifs
    · simp
    · simp
    · simpa using ih _ _ _

end Paths

section Uniformization

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Proposition (uniformization).** Let `0 < θ < ∞` and `q(x) ≤ θ` for all `x`. Then
`K = I + Q / θ` is a stochastic matrix, and `P_t = ∑_{n=0}^∞ e^{-θt} (θt)^n / n! K^n`.

In Lean: partial. The set `S` is finite, `Q` is a rate matrix (entries `≥ 0` off the diagonal
and rows of sum `0`) with `q(x) = -Q(x, x) ≤ θ`, and `P_t` is taken as the matrix exponential
`exp(tQ)`. The matrix `K` has entries `≥ 0` and rows of sum `1`, and
`exp(tQ) = e^{-tθ} ∑_n ((tθ)^n / n!) K^n`. That `exp(tQ)` is the transition matrix of the
minimal chain is not stated. -/
@[book "prop:ctq-uniformization"]
theorem uniformization_book (Q : Matrix S S ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hQ0 : ∀ x y, x ≠ y → 0 ≤ Q x y) (hQ1 : ∀ x, ∑ y, Q x y = 0) (hq : ∀ x, -Q x x ≤ θ)
    (t : ℝ) :
    (∀ x y, 0 ≤ (1 + θ⁻¹ • Q) x y) ∧ (∀ x, ∑ y, (1 + θ⁻¹ • Q) x y = 1) ∧
      NormedSpace.exp (t • Q) = Real.exp (-(t * θ)) •
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (t * θ) ^ n) • (1 + θ⁻¹ • Q) ^ n := by
  have hθ' := hθ.ne'
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with h
    · subst h
      have h1 := mul_le_mul_of_nonneg_left (hq x) (inv_nonneg.2 hθ.le)
      rw [inv_mul_cancel₀ hθ', mul_neg] at h1
      linarith
    · simpa using mul_nonneg (inv_nonneg.2 hθ.le) (hQ0 x y h)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ1, mul_zero, add_zero]
    simp [Matrix.one_apply]
  · have hK : t • Q = (t * θ) • (1 + θ⁻¹ • Q) + (-(t * θ)) • (1 : Matrix S S ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ'
      linear_combination (-(t * Q i j)) * h1
    have hB : NormedSpace.exp ((-(t * θ)) • (1 : Matrix S S ℝ)) = Real.exp (-(t * θ)) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,
        Pi.exp_def, Real.exp_eq_exp_ℝ]
    rw [hK, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), hB,
      Matrix.mul_smul, mul_one, congr_fun (NormedSpace.exp_eq_tsum ℝ) _]
    simp_rw [smul_pow, smul_smul]

end Uniformization

section Queues

/-- The weights of the M/M/c queue with the load `a = λ / μ` and `ρ = a / c`:
`a^k / k!` for `k ≤ c` and `(a^c / c!) ρ^{k - c}` for `k ≥ c`. -/
noncomputable def mmcWeightBook (a : ℝ) (c k : ℕ) : ℝ :=
  if k ≤ c then a ^ k / k.factorial else a ^ c / c.factorial * (a / c) ^ (k - c)

theorem mmcWeightBook_of_ge {a : ℝ} {c k : ℕ} (h : c ≤ k) :
    mmcWeightBook a c k = a ^ c / c.factorial * (a / c) ^ (k - c) := by
  rcases h.eq_or_lt with rfl | hlt
  · simp [mmcWeightBook]
  · simp [mmcWeightBook, not_le.2 hlt]

/-- **Proposition (stationary law of the M/M/c queue).** The chain with the rates of the
M/M/c queue does not explode. 1. Let `c < ∞`. If `ρ < 1`, the chain is positive recurrent with
the stationary law `π(k) = π(0) a^k / k!` for `k ≤ c` and `π(k) = π(c) ρ^{k - c}` for `k ≥ c`,
where `1 / π(0) = ∑_{k=0}^{c-1} a^k / k! + a^c / (c! (1 - ρ))`. If `ρ ≥ 1`, the chain is not
positive recurrent. 2. Let `c = ∞`. For each `a > 0` the chain is positive recurrent, and its
stationary law is `Poisson(a)`.

In Lean: partial. For `c ≥ 1` servers, the arrival rate `λ` and the service rate `μ > 0`, the
weights `mmcWeightBook (λ / μ) c` satisfy the detailed balance equations
`λ π(k) = μ min(k + 1, c) π(k + 1)` of the birth and death chain, which give `πQ = 0`.
The absence of explosion, the norming, recurrence and the case `c = ∞` are not stated. -/
@[book "prop:ctq-mmc"]
theorem mmc_detailed_balance_book {lam μ : ℝ} (hμ : 0 < μ) {c : ℕ} (hc : 0 < c) (k : ℕ) :
    lam * mmcWeightBook (lam / μ) c k =
      μ * ((min (k + 1) c : ℕ) : ℝ) * mmcWeightBook (lam / μ) c (k + 1) := by
  have hμ' := hμ.ne'
  rcases Nat.lt_or_ge k c with hk | hk
  · have h1 : k + 1 ≤ c := hk
    simp only [mmcWeightBook, hk.le, h1, ↓reduceIte, min_eq_left h1]
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, div_mul_eq_div_div_swap]
    push_cast
    have e : μ * (lam / μ) = lam := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hμ']
    have e1 : ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-((lam / μ) ^ k / (k.factorial : ℝ))) * e +
      (-(μ * (lam / μ) * ((lam / μ) ^ k / (k.factorial : ℝ)))) * e1
  · rw [mmcWeightBook_of_ge hk, mmcWeightBook_of_ge (hk.trans (Nat.le_succ k)),
      min_eq_right (by omega : c ≤ k + 1), show k + 1 - c = (k - c) + 1 by omega, pow_succ]
    have hc' : (c : ℝ) ≠ 0 := by positivity
    have e2 : μ * (c : ℝ) * (lam / μ / c) = lam := by
      rw [div_div, mul_div_assoc', mul_div_cancel_left₀ _ (mul_ne_zero hμ' hc')]
    linear_combination (-((lam / μ) ^ c / (c.factorial : ℝ) * (lam / μ / c) ^ (k - c))) * e2

/-- The terms `T_k = a^k / k!`. -/
noncomputable def erlangTBook (a : ℝ) (k : ℕ) : ℝ := a ^ k / k.factorial

/-- The sums `S_k = ∑_{j ≤ k} a^j / j!`. -/
noncomputable def erlangSBook (a : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), erlangTBook a j

/-- Erlang's loss value `B_0 = 1` and `B_k = a B_{k-1} / (k + a B_{k-1})`. -/
noncomputable def erlangBBook (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => a * erlangBBook a k / ((k + 1 : ℝ) + a * erlangBBook a k)

/-- **Algorithm (Erlang's formula and the number of agents).** `ErlangC` is the probability of
waiting with `c` agents and the offered load `a < c`. `Agents` is the smallest number of agents
for which a caller waits with a probability below `p`.

In Lean: `erlangCBook c a` is the value `B_c / (1 - ρ (1 - B_c))` with the recursion
`erlangBBook`, and `agentsBook a p` is the least `c ≥ ⌊a⌋ + 1` with `erlangCBook c a < p`. The
spec `erlangCBook_eq_book` shows that the value is Erlang's `C(c, a)`. -/
@[book "alg:ctq-erlang"]
noncomputable def erlangCBook (c : ℕ) (a : ℝ) : ℝ :=
  erlangBBook a c / (1 - a / c * (1 - erlangBBook a c))

/-- The number of agents: the least `c ≥ ⌊a⌋ + 1` with `C(c, a) < p` (`0` if there is none). -/
noncomputable def agentsBook (a p : ℝ) : ℕ :=
  sInf {c : ℕ | ⌊a⌋₊ + 1 ≤ c ∧ erlangCBook c a < p}

/-- Erlang's `C(c, a) = a^c / (c! (1 - ρ)) π(0)`, with
`1 / π(0) = ∑_{k < c} a^k / k! + a^c / (c! (1 - ρ))`. -/
noncomputable def erlangCClosedBook (c : ℕ) (a : ℝ) : ℝ :=
  erlangTBook a c / (1 - a / c) / (∑ k ∈ range c, erlangTBook a k + erlangTBook a c / (1 - a / c))

theorem erlangBBook_spec {a : ℝ} (ha : 0 < a) (k : ℕ) :
    erlangBBook a k * erlangSBook a k = erlangTBook a k ∧ 0 ≤ erlangBBook a k := by
  induction k with
  | zero => simp [erlangBBook, erlangSBook, erlangTBook]
  | succ k ih =>
    obtain ⟨ih1, ih0⟩ := ih
    have hD : 0 < (k + 1 : ℝ) + a * erlangBBook a k := by
      have := mul_nonneg ha.le ih0
      linarith
    have hT : erlangTBook a (k + 1) = a * erlangTBook a k / (k + 1 : ℝ) := by
      unfold erlangTBook
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, div_mul_eq_div_div_swap]
      push_cast
      ring
    have hS : erlangSBook a (k + 1) = erlangSBook a k + erlangTBook a (k + 1) := by
      unfold erlangSBook
      rw [Finset.sum_range_succ _ (k + 1)]
    have e1 : ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    refine ⟨?_, ?_⟩
    · rw [hS, hT]
      simp only [erlangBBook]
      rw [div_mul_eq_mul_div, div_eq_iff hD.ne', ← ih1]
      linear_combination (-(a * erlangBBook a k * erlangSBook a k)) * e1
    · simp only [erlangBBook]
      exact div_nonneg (mul_nonneg ha.le ih0) hD.le

/-- **Proposition (Erlang's formula for waiting).** Let `c < ∞` and `ρ = a / c < 1`. Let
`C(c, a) = ∑_{k ≥ c} π(k) = a^c / (c! (1 - ρ)) π(0)`. 1. From each initial law, the fraction of
customers who find all servers busy tends to `C(c, a)` almost surely. 2. If a customer arrives
when the number in the system has the law `π`, then the waiting time `W` of this customer has
`P(W > s) = C(c, a) e^{-(cμ - λ) s}` for `s ≥ 0`. So `E[W] = C(c, a) / (cμ - λ)`. 3. Let
`B_0 = 1` and `B_k = a B_{k-1} / (k + a B_{k-1})` for `k ≥ 1`. Then
`C(c, a) = B_c / (1 - ρ (1 - B_c))`.

In Lean: partial. Only part 3 is proved: for `a > 0` and `a / c < 1`, the value
`erlangCBook c a = B_c / (1 - ρ (1 - B_c))` is equal to the closed formula
`erlangCClosedBook c a`. Parts 1 and 2 are not stated. -/
@[book "prop:ctq-erlang-c"]
theorem erlangCBook_eq_book {c : ℕ} {a : ℝ} (ha : 0 < a) (hρ : a / c < 1) :
    erlangCBook c a = erlangCClosedBook c a := by
  unfold erlangCBook erlangCClosedBook
  obtain ⟨hBT, hB0⟩ := erlangBBook_spec ha c
  set B := erlangBBook a c
  set T := erlangTBook a c
  set Sc := erlangSBook a c
  have hT0 : 0 < T := by
    change 0 < erlangTBook a c
    unfold erlangTBook
    positivity
  have hR0 : 0 ≤ ∑ k ∈ range c, erlangTBook a k :=
    Finset.sum_nonneg fun k _ ↦ by unfold erlangTBook; positivity
  have hSR : Sc = ∑ k ∈ range c, erlangTBook a k + T := Finset.sum_range_succ (erlangTBook a) c
  have hS0 : 0 < Sc := by linarith
  have hB1 : B ≤ 1 := by nlinarith
  have hρ0 : 0 ≤ a / c := div_nonneg ha.le (Nat.cast_nonneg c)
  have h1ρ : (1 - a / c) ≠ 0 := (by linarith : (0 : ℝ) < 1 - a / c).ne'
  have hden : 1 - a / c * (1 - B) ≠ 0 := by
    have := mul_le_of_le_one_right hρ0 (by linarith : 1 - B ≤ 1)
    exact (by linarith : (0 : ℝ) < 1 - a / c * (1 - B)).ne'
  have hden2 : ∑ k ∈ range c, erlangTBook a k + T / (1 - a / c) ≠ 0 := by
    have := div_pos hT0 (by linarith : 0 < 1 - a / c)
    exact (by linarith : (0 : ℝ) < ∑ k ∈ range c, erlangTBook a k + T / (1 - a / c)).ne'
  rw [div_eq_div_iff hden hden2]
  have hR : ∑ k ∈ range c, erlangTBook a k = Sc - T := by linarith
  rw [hR, ← hBT]
  linear_combination (B ^ 2 * Sc - B * Sc) * inv_mul_cancel₀ h1ρ

end Queues

section Reversal

variable {S : Type*}

/-- **Definition (time reversal).** Let `Q` be irreducible and positive recurrent with the
stationary law `π`. The reversed Q-matrix has the entries `q̂(x, y) = π(y) q(y, x) / π(x)`.
Let `X_0 ∼ π` and `T > 0`. The time reversal of the chain on `[0, T]` is the process
`X̂_t = lim_{s ↑ T - t} X_s` for `0 ≤ t < T`, with `X̂_T = X_0`.

In Lean: the reversed rates `reversedRateBook Q π`, and the time reversal of one path in
`timeReversalBook`, with the limit from the left as `limUnder` along `𝓝[<] (T - t)`. -/
@[book "def:ctq-reversal"]
noncomputable def reversedRateBook (Q : S → S → ℝ) (π : S → ℝ) (x y : S) : ℝ :=
  π y * Q y x / π x

/-- The time reversal `X̂_t = lim_{s ↑ T - t} X_s` for `t < T` and `X̂_T = X_0` of a path. -/
noncomputable def timeReversalBook [TopologicalSpace S] [Nonempty S] (X : ℝ → S) (T t : ℝ) : S :=
  if t = T then X 0 else limUnder (𝓝[<] (T - t)) X

/-- **Proposition (the reversed chain).** The matrix `Q̂` is an irreducible Q-matrix with
`q̂(x) = q(x)` and `π Q̂ = 0`, and it is non-explosive. The process `X̂` is the minimal chain
with the Q-matrix `Q̂` and the initial law `π` on `[0, T]`. In particular, if detailed balance
`π(x) q(x, y) = π(y) q(y, x)` holds for all `x ≠ y`, then `X̂` has the same law as `X`.

In Lean: partial. On a finite set, for a rate matrix `Q` and a law `π > 0` with `πQ = 0`: the
entries of `Q̂` off the diagonal are `≥ 0`, `q̂(x, x) = q(x, x)`, the rows of `Q̂` have sum `0`,
`π Q̂ = 0`, and `Q̂ = Q` under detailed balance. Irreducibility, the absence of explosion and
the law of the process `X̂` are not stated. -/
@[book "prop:ctq-reversal"]
theorem reversedRateBook_spec [Fintype S] {Q : S → S → ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hQ0 : ∀ x y, x ≠ y → 0 ≤ Q x y) (hQ1 : ∀ x, ∑ y, Q x y = 0)
    (hst : ∀ y, ∑ x, π x * Q x y = 0) :
    (∀ x y, x ≠ y → 0 ≤ reversedRateBook Q π x y) ∧
      (∀ x, reversedRateBook Q π x x = Q x x) ∧
      (∀ x, ∑ y, reversedRateBook Q π x y = 0) ∧
      (∀ y, ∑ x, π x * reversedRateBook Q π x y = 0) ∧
      ((∀ x y, π x * Q x y = π y * Q y x) → reversedRateBook Q π = Q) := by
  refine ⟨fun x y h ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun hdb ↦ ?_⟩
  · unfold reversedRateBook
    exact div_nonneg (mul_nonneg (hπ y).le (hQ0 y x (Ne.symm h))) (hπ x).le
  · unfold reversedRateBook
    exact mul_div_cancel_left₀ _ (hπ x).ne'
  · unfold reversedRateBook
    rw [← Finset.sum_div, hst x, zero_div]
  · unfold reversedRateBook
    calc ∑ x, π x * (π y * Q y x / π x) = ∑ x, π y * Q y x :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ (hπ x).ne']
      _ = 0 := by rw [← Finset.mul_sum, hQ1, mul_zero]
  · funext x y
    unfold reversedRateBook
    rw [← hdb x y]
    exact mul_div_cancel_left₀ _ (hπ x).ne'

end Reversal

section Jackson

/-- **Definition (Jackson network).** A Jackson network has stations `1, …, N`. Station `i` has
`c_i` servers with the service rate `μ_i`, and it gets customers from outside as a Poisson
process of rate `α_i ≥ 0`. A customer who is done at `i` goes to station `j ≠ i` with the
probability `r_{ij}`, and leaves the network with the probability `r_{i0} = 1 - ∑_j r_{ij}`.
All arrivals, services and routes are independent. The network is open if a customer can leave
from each station, perhaps after several moves.

In Lean: partial. The data `c_i ≥ 1`, `μ_i > 0`, `α_i ≥ 0` and the routing matrix `r` with
entries `≥ 0`, zero diagonal and rows of sum at most `1`. The probability to leave is
`JacksonNetworkBook.leaveBook`, and the network is open in the sense of
`JacksonNetworkBook.IsOpenBook`. The Poisson arrivals and the independence of arrivals,
services and routes are a part of the law of the network, and they are not given. -/
@[book "def:ctq-jackson"]
structure JacksonNetworkBook (N : ℕ) where
  /-- The number `c_i` of servers. -/
  servers : Fin N → ℕ
  /-- The service rate `μ_i`. -/
  service : Fin N → ℝ
  /-- The rate `α_i` of the arrivals from outside. -/
  arrival : Fin N → ℝ
  /-- The routing matrix `r_{ij}`. -/
  route : Matrix (Fin N) (Fin N) ℝ
  servers_pos : ∀ i, 0 < servers i
  service_pos : ∀ i, 0 < service i
  arrival_nonneg : ∀ i, 0 ≤ arrival i
  route_nonneg : ∀ i j, 0 ≤ route i j
  route_diag : ∀ i, route i i = 0
  route_sum_le : ∀ i, ∑ j, route i j ≤ 1

/-- The probability `r_{i0} = 1 - ∑_j r_{ij}` to leave the network from the station `i`. -/
noncomputable def JacksonNetworkBook.leaveBook {N : ℕ} (net : JacksonNetworkBook N)
    (i : Fin N) : ℝ :=
  1 - ∑ j, net.route i j

/-- The network is open: from each station a customer can reach, in some number of moves, a
station from which it leaves with a positive probability. -/
def JacksonNetworkBook.IsOpenBook {N : ℕ} (net : JacksonNetworkBook N) : Prop :=
  ∀ i, ∃ n j, 0 < (net.route ^ n) i j ∧ 0 < net.leaveBook j

end Jackson

end Math3.P4
