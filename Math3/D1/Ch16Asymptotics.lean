/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.Floor
import Math3.Core

/-!
# D1 Chapter 16: asymptotics and algorithms

This module states and proves the results of Chapter 16 of the volume D1.

* The running time of an algorithm, binary search with its correctness and its bound on the
  number of rounds, and loop invariants.
* Big O, big Omega and big Theta for sequences of real numbers, with the proof that they agree
  with `=O[atTop]` and `=Θ[atTop]` of Mathlib, the rules for O, polynomials, sums of powers, the
  order of growth and the harmonic numbers.
* Insertion sort with its number of shifts and comparisons, and merge sort with its
  correctness and the bound `n ⌈log₂ n⌉` on its comparisons.
* The master theorem, for the powers of `b` and for all sizes.
* Dijkstra's algorithm with the proof that it finds the distances.
* Decision trees and the lower bound `⌈log₂ n!⌉` for sorting by comparisons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset Filter Asymptotics Topology

/-! ### Measuring cost -/

/-- The running time of an algorithm: the largest number of steps on an input of size `n`.

In Lean: the inputs form a type `X`, `size x` is the size of `x` and `steps x` the number of
steps on `x`. The maximum is a supremum in `ℕ∞`, so it is `⊤` if the steps are not bounded. -/
@[book "def:running-time"]
noncomputable def runTime {X : Type*} (size steps : X → ℕ) (n : ℕ) : ℕ∞ :=
  ⨆ (x : X) (_ : size x = n), (steps x : ℕ∞)

theorem steps_le_runTime {X : Type*} (size steps : X → ℕ) (x : X) :
    (steps x : ℕ∞) ≤ runTime size steps (size x) :=
  le_iSup₂ (f := fun (y : X) (_ : size y = size x) => (steps y : ℕ∞)) x rfl

/-- Binary search for `x` among the positions `lo ≤ i < hi` of a sorted sequence `a`. -/
@[book "alg:binary-search"]
def bsearch (a : ℕ → ℤ) (x : ℤ) (lo hi : ℕ) : Option ℕ :=
  if lo < hi then
    if a (lo + (hi - lo) / 2) = x then some (lo + (hi - lo) / 2)
    else if a (lo + (hi - lo) / 2) < x then bsearch a x (lo + (hi - lo) / 2 + 1) hi
    else bsearch a x lo (lo + (hi - lo) / 2)
  else none
termination_by hi - lo

/-- The number of rounds of binary search. -/
def bsRounds (a : ℕ → ℤ) (x : ℤ) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    if a (lo + (hi - lo) / 2) = x then 1
    else if a (lo + (hi - lo) / 2) < x then bsRounds a x (lo + (hi - lo) / 2 + 1) hi + 1
    else bsRounds a x lo (lo + (hi - lo) / 2) + 1
  else 0
termination_by hi - lo

theorem bsearch_sound {a : ℕ → ℤ} {x : ℤ} {lo hi i : ℕ} (h : bsearch a x lo hi = some i) :
    lo ≤ i ∧ i < hi ∧ a i = x := by
  rw [bsearch] at h
  split_ifs at h with h1 h2 h3
  · cases h
    exact ⟨by omega, by omega, h2⟩
  · obtain ⟨p1, p2, p3⟩ := bsearch_sound h
    exact ⟨by omega, p2, p3⟩
  · obtain ⟨p1, p2, p3⟩ := bsearch_sound h
    exact ⟨p1, by omega, p3⟩
termination_by hi - lo

theorem bsearch_complete {a : ℕ → ℤ} {x : ℤ} (ha : Monotone a) {lo hi i : ℕ} (h1 : lo ≤ i)
    (h2 : i < hi) (hx : a i = x) : (bsearch a x lo hi).isSome := by
  rw [bsearch]
  split_ifs with h3 h4 h5
  · rfl
  · refine bsearch_complete ha ?_ h2 hx
    by_contra hc
    have := ha (show i ≤ lo + (hi - lo) / 2 by omega)
    omega
  · refine bsearch_complete ha h1 ?_ hx
    by_contra hc
    have := ha (show lo + (hi - lo) / 2 ≤ i by omega)
    omega
  · omega
termination_by hi - lo

private theorem log2_double {m : ℕ} (hm : m ≠ 0) : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
  rw [mul_comm]
  exact Nat.log_mul_base (by norm_num) hm

theorem bsRounds_le (a : ℕ → ℤ) (x : ℤ) (lo hi : ℕ) :
    bsRounds a x lo hi ≤ Nat.log 2 (2 * (hi - lo)) := by
  rw [bsRounds]
  split_ifs with h1 h2 h3
  · rw [log2_double (by omega)]
    omega
  · have ih := bsRounds_le a x (lo + (hi - lo) / 2 + 1) hi
    have := Nat.log_mono_right (b := 2)
      (show 2 * (hi - (lo + (hi - lo) / 2 + 1)) ≤ hi - lo by omega)
    rw [log2_double (by omega)]
    omega
  · have ih := bsRounds_le a x lo (lo + (hi - lo) / 2)
    have := Nat.log_mono_right (b := 2)
      (show 2 * (lo + (hi - lo) / 2 - lo) ≤ hi - lo by omega)
    rw [log2_double (by omega)]
    omega
  · omega
termination_by hi - lo

/-- Binary search is correct and fast: on a sorted list of length `n`, it returns a position of
`x` if `x` is in the list and "not found" otherwise, and it makes at most `⌊log₂ n⌋ + 1`
rounds.

In Lean: the list is a monotone sequence `a`, read at the positions `i < n`, and "not found" is
`none`. -/
@[book "prop:asy-binary-search"]
theorem binary_search {a : ℕ → ℤ} (ha : Monotone a) (x : ℤ) (n : ℕ) :
    (∀ i, bsearch a x 0 n = some i → i < n ∧ a i = x) ∧
    ((∃ i < n, a i = x) ↔ (bsearch a x 0 n).isSome) ∧
    bsRounds a x 0 n ≤ Nat.log 2 n + 1 := by
  refine ⟨fun i h => (bsearch_sound h).2, ⟨fun ⟨i, hi, hx⟩ =>
    bsearch_complete ha (Nat.zero_le i) hi hx, fun h => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    exact ⟨i, (bsearch_sound hi).2⟩
  · have := bsRounds_le a x 0 n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [bsRounds]
      simp
    · rw [Nat.sub_zero, log2_double (by omega)] at this
      exact this

/-- A loop invariant of a loop with the test `guard` and the body `step`, started at `start`:
the statement `P` holds at the start, and a pass through the loop keeps it. -/
@[book "def:loop-invariant"]
def LoopInv {σ : Type*} (guard : σ → Prop) (step : σ → σ) (start : σ) (P : σ → Prop) : Prop :=
  P start ∧ ∀ s, guard s → P s → P (step s)

/-- A loop invariant holds after each number of passes. -/
theorem LoopInv.holds {σ : Type*} {guard : σ → Prop} {step : σ → σ} {start : σ}
    {P : σ → Prop} (h : LoopInv guard step start P) (k : ℕ)
    (hk : ∀ j < k, guard (step^[j] start)) : P (step^[k] start) := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact h.2 _ (hk k (by omega)) (ih fun j hj => hk j (by omega))

/-! ### Big O, big Omega and big Theta -/

/-- Big O: `f(n) = O(g(n))` if `|f(n)| ≤ C |g(n)|` for all `n ≥ n₀`, with a constant
`C > 0`. -/
@[book "def:big-o"]
def BigO (f g : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ n₀, ∀ n ≥ n₀, |f n| ≤ C * |g n|

/-- Big Omega: `f(n) = Ω(g(n))` if `|f(n)| ≥ c |g(n)|` for all `n ≥ n₀`, with a constant
`c > 0`. -/
@[book "def:big-omega"]
def BigOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ n₀, ∀ n ≥ n₀, c * |g n| ≤ |f n|

/-- Big Theta: `f(n) = Θ(g(n))` if `f(n) = O(g(n))` and `f(n) = Ω(g(n))`. -/
@[book "def:big-theta"]
def BigTheta (f g : ℕ → ℝ) : Prop :=
  BigO f g ∧ BigOmega f g

theorem bigO_iff (f g : ℕ → ℝ) : BigO f g ↔ f =O[atTop] g := by
  simp only [BigO, isBigO_iff', Real.norm_eq_abs, eventually_atTop]

theorem bigOmega_iff (f g : ℕ → ℝ) : BigOmega f g ↔ BigO g f := by
  constructor
  · rintro ⟨c, hc, n₀, h⟩
    refine ⟨c⁻¹, inv_pos.2 hc, n₀, fun n hn => ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h n hn
  · rintro ⟨C, hC, n₀, h⟩
    refine ⟨C⁻¹, inv_pos.2 hC, n₀, fun n hn => ?_⟩
    rw [inv_mul_eq_div, div_le_iff₀ hC, mul_comm]
    exact h n hn

theorem bigTheta_iff (f g : ℕ → ℝ) : BigTheta f g ↔ f =Θ[atTop] g := by
  rw [BigTheta, bigOmega_iff, bigO_iff, bigO_iff]
  exact Iff.rfl

/-- The rules for O, parts 1 to 4: constant factors, sums, products and transitivity. -/
@[book "thm:big-o-rules"]
theorem bigO_rules {f₁ f₂ g₁ g₂ h : ℕ → ℝ} (h₁ : BigO f₁ g₁) (h₂ : BigO f₂ g₂) (a : ℝ) :
    BigO (fun n => a * f₁ n) g₁ ∧
    BigO (f₁ + f₂) (fun n => |g₁ n| + |g₂ n|) ∧
    ((∀ᶠ n in atTop, |g₁ n| ≤ |g₂ n|) → BigO (f₁ + f₂) g₂) ∧
    BigO (f₁ * f₂) (g₁ * g₂) ∧
    (BigO g₁ h → BigO f₁ h) := by
  simp only [bigO_iff] at *
  have e₁ : g₁ =O[atTop] fun n => |g₁ n| + |g₂ n| := isBigO_of_le _ fun n => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg (g₁ n)) (abs_nonneg (g₂ n)))]
    linarith [abs_nonneg (g₂ n)]
  have e₂ : g₂ =O[atTop] fun n => |g₁ n| + |g₂ n| := isBigO_of_le _ fun n => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg (g₁ n)) (abs_nonneg (g₂ n)))]
    linarith [abs_nonneg (g₁ n)]
  refine ⟨h₁.const_mul_left a, (h₁.trans e₁).add (h₂.trans e₂), fun hg => ?_,
    h₁.mul h₂, h₁.trans⟩
  refine (h₁.trans (IsBigO.of_bound 1 (hg.mono fun n hn => ?_))).add h₂
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hn

/-- The rules for O, part 5: if `|u(k)| ≤ C v(k)` for all `k ≥ 1`, then
`∑_{k=1}^n u(k) = O(∑_{k=1}^n v(k))`. -/
@[book "thm:big-o-rules"]
theorem bigO_sum {u v : ℕ → ℝ} {C : ℝ} (h : ∀ k ≥ 1, |u k| ≤ C * v k) :
    BigO (fun n => ∑ k ∈ Icc 1 n, u k) (fun n => ∑ k ∈ Icc 1 n, v k) := by
  refine ⟨|C| + 1, by positivity, 0, fun n _ => ?_⟩
  calc |∑ k ∈ Icc 1 n, u k| ≤ ∑ k ∈ Icc 1 n, |u k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 n, C * v k := sum_le_sum fun k hk => h k (mem_Icc.1 hk).1
    _ = C * ∑ k ∈ Icc 1 n, v k := (mul_sum _ _ _).symm
    _ ≤ |C * ∑ k ∈ Icc 1 n, v k| := le_abs_self _
    _ = |C| * |∑ k ∈ Icc 1 n, v k| := abs_mul _ _
    _ ≤ (|C| + 1) * |∑ k ∈ Icc 1 n, v k| := by gcongr; linarith

/-- A polynomial `p` with leading coefficient `a_d > 0` satisfies `p(n) = Θ(n^d)`. -/
@[book "cor:asy-polynomial"]
theorem bigTheta_poly (p : Polynomial ℝ) (hp : 0 < p.leadingCoeff) :
    BigTheta (fun n => p.eval (n : ℝ)) (fun n => (n : ℝ) ^ p.natDegree) := by
  rw [bigTheta_iff]
  refine (p.isEquivalent_atTop_lead.comp_tendsto tendsto_natCast_atTop_atTop).isTheta.trans ?_
  change (fun n : ℕ => p.leadingCoeff * (n : ℝ) ^ p.natDegree) =Θ[atTop] _
  exact (isTheta_const_mul_left hp.ne').2 (isTheta_refl _ _)

private theorem sum_Icc_eq (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private theorem power_sum_upper (n d : ℕ) : ∑ j ∈ range n, (j + 1) ^ d ≤ n ^ (d + 1) := by
  calc ∑ j ∈ range n, (j + 1) ^ d ≤ ∑ _j ∈ range n, n ^ d :=
        sum_le_sum fun j hj => Nat.pow_le_pow_left (by rw [mem_range] at hj; omega) d
    _ = n ^ (d + 1) := by rw [sum_const, card_range, smul_eq_mul, pow_succ, mul_comm]

private theorem power_sum_lower (n d : ℕ) :
    n ^ (d + 1) ≤ 2 ^ (d + 1) * ∑ j ∈ range n, (j + 1) ^ d := by
  have hr : ∑ j ∈ range n, (n - j) ^ d = ∑ j ∈ range n, (j + 1) ^ d := by
    rw [← sum_range_reflect (fun j => (j + 1) ^ d) n]
    exact sum_congr rfl fun j hj => by rw [mem_range] at hj; congr 1; omega
  have hp : ∀ j ∈ range n, n ^ d ≤ 2 ^ d * ((j + 1) ^ d + (n - j) ^ d) := by
    intro j hj
    rw [mem_range] at hj
    rcases le_total n (2 * (j + 1)) with h | h
    · calc n ^ d ≤ (2 * (j + 1)) ^ d := Nat.pow_le_pow_left h d
        _ = 2 ^ d * (j + 1) ^ d := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · calc n ^ d ≤ (2 * (n - j)) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * (n - j) ^ d := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  calc n ^ (d + 1) = ∑ _j ∈ range n, n ^ d := by
        rw [sum_const, card_range, smul_eq_mul, pow_succ, mul_comm]
    _ ≤ ∑ j ∈ range n, 2 ^ d * ((j + 1) ^ d + (n - j) ^ d) := sum_le_sum hp
    _ = 2 ^ (d + 1) * ∑ j ∈ range n, (j + 1) ^ d := by
        rw [← mul_sum, sum_add_distrib, hr, pow_succ]
        ring

/-- Sums of powers: `∑_{k=1}^n k^d = Θ(n^(d+1))`. -/
@[book "prop:asy-power-sum"]
theorem power_sum_theta (d : ℕ) :
    BigTheta (fun n => ∑ k ∈ Icc 1 n, (k : ℝ) ^ d) (fun n => (n : ℝ) ^ (d + 1)) := by
  have hc : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (k : ℝ) ^ d = ((∑ j ∈ range n, (j + 1) ^ d : ℕ) : ℝ) := by
    intro n
    rw [← sum_Icc_eq n (fun k => k ^ d)]
    push_cast
    rfl
  have h0 : ∀ n : ℕ, 0 ≤ ∑ k ∈ Icc 1 n, (k : ℝ) ^ d := fun n => by positivity
  have h1 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (d + 1) := fun n => by positivity
  have hu : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (k : ℝ) ^ d ≤ (n : ℝ) ^ (d + 1) := fun n => by
    rw [hc]
    exact_mod_cast power_sum_upper n d
  have hl : ∀ n : ℕ, (n : ℝ) ^ (d + 1) ≤ 2 ^ (d + 1) * ∑ k ∈ Icc 1 n, (k : ℝ) ^ d := fun n => by
    rw [hc]
    exact_mod_cast power_sum_lower n d
  refine ⟨⟨1, one_pos, 0, fun n _ => ?_⟩, ⟨(2 ^ (d + 1))⁻¹, by positivity, 0, fun n _ => ?_⟩⟩
  · beta_reduce
    rw [abs_of_nonneg (h0 n), abs_of_nonneg (h1 n), one_mul]
    exact hu n
  · beta_reduce
    rw [abs_of_nonneg (h0 n), abs_of_nonneg (h1 n), inv_mul_le_iff₀ (by positivity)]
    exact hl n

/-! ### Comparing growth -/

/-- The order of growth: for `c > 1`, `n^k / c^n → 0`, `c^n / n! → 0`, `n! / n^n → 0`, and
`(log₂ n)^k / n → 0`. -/
@[book "prop:growth-hierarchy"]
theorem growth_hierarchy (k : ℕ) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k / c ^ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => c ^ n / n.factorial) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n.factorial : ℝ) / (n : ℝ) ^ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.logb 2 n ^ k / n) atTop (𝓝 0) := by
  refine ⟨tendsto_pow_const_div_const_pow_of_one_lt k hc,
    FloorSemiring.tendsto_pow_div_factorial_atTop c, tendsto_factorial_div_pow_self_atTop, ?_⟩
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop).div_const (Real.log 2 ^ k)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, Real.logb, div_pow, one_mul, add_zero]
  ring

/-- In the list `log₂ n, n, n log₂ n, n^2, n^3, 2^n, 3^n, n!, n^n` each function grows faster
than the one before it: the quotient of each function by the next one tends to `0`. -/
@[book "prop:growth-hierarchy"]
theorem growth_hierarchy_list :
    Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) / (n * Real.logb 2 n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * Real.logb 2 n / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 / 2 ^ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n / 3 ^ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (3 : ℝ) ^ n / n.factorial) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n.factorial : ℝ) / (n : ℝ) ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) := by
    simpa using (growth_hierarchy 1 one_lt_two).2.2.2
  have hpos : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => by positivity
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  refine ⟨h1, ?_, ?_, ?_, (growth_hierarchy 3 one_lt_two).1, ?_,
    (growth_hierarchy 0 (by norm_num : (1 : ℝ) < 3)).2.1, tendsto_factorial_div_pow_self_atTop⟩
  · refine hlog.inv_tendsto_atTop.congr' (hpos.mono fun n hn => ?_)
    simp only [Pi.inv_apply]
    rw [div_mul_cancel_left₀ hn]
  · refine h1.congr' (hpos.mono fun n hn => ?_)
    rw [div_eq_div_iff hn (pow_ne_zero 2 hn)]
    ring
  · refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' (hpos.mono fun n hn => ?_)
    field_simp
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 : ℝ) / 3 < 1)
    exact h.congr fun n => div_pow 2 3 n

/-- Harmonic numbers: `ln(n + 1) ≤ H_n ≤ 1 + ln n`. -/
@[book "prop:harmonic-log"]
theorem harmonic_log (n : ℕ) :
    Real.log (n + 1) ≤ harmonic n ∧ (harmonic n : ℝ) ≤ 1 + Real.log n :=
  ⟨by simpa using log_add_one_le_harmonic n, harmonic_le_one_add_log n⟩

/-- Harmonic numbers: `H_n = Θ(log n)` and `H_n = ln n + O(1)`. -/
@[book "prop:harmonic-log"]
theorem harmonic_theta :
    BigTheta (fun n => (harmonic n : ℝ)) (fun n => Real.log n) ∧
    BigO (fun n => harmonic n - Real.log n) (fun _ => 1) := by
  have hlow : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ harmonic n := fun n hn =>
    (Real.log_le_log (by exact_mod_cast hn) (by linarith)).trans (harmonic_log n).1
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⟨⟨2, two_pos, 3, fun n hn => ?_⟩, ⟨1, one_pos, 1, fun n hn => ?_⟩⟩,
    ⟨1, one_pos, 1, fun n hn => ?_⟩⟩
  · have h3 : Real.log 3 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have := hlow n (by omega)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith [(harmonic_log n).2]
  · have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have := hlow n hn
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith), one_mul]
    exact this
  · have := hlow n hn
    rw [abs_le, abs_one, one_mul]
    constructor <;> linarith [(harmonic_log n).2]

/-! ### Sorting -/

section Sorting

variable {α : Type*} [LinearOrder α]

/-- One pass of insertion sort: insert `x` into the sorted list `s`. It returns the new list,
the number of shifts and the number of comparisons. -/
def insStep (x : α) : List α → List α × ℕ × ℕ
  | [] => ([x], 0, 0)
  | y :: ys =>
    if y < x then (y :: (insStep x ys).1, (insStep x ys).2.1 + 1, (insStep x ys).2.2 + 1)
    else (x :: y :: ys, 0, 1)

/-- Insertion sort, with the number of shifts and the number of comparisons.

In Lean: the list version sorts the tail and then inserts the head, so it runs the loop of the
book from the right end of the list. -/
@[book "alg:insertion-sort"]
def insSort : List α → List α × ℕ × ℕ
  | [] => ([], 0, 0)
  | x :: l =>
    ((insStep x (insSort l).1).1, (insSort l).2.1 + (insStep x (insSort l).1).2.1,
      (insSort l).2.2 + (insStep x (insSort l).1).2.2)

/-- The number of inversions of a list: the pairs of positions `i < j` with `l[i] > l[j]`. -/
def invs : List α → ℕ
  | [] => 0
  | x :: l => l.countP (fun y => decide (y < x)) + invs l

theorem insStep_fst (x : α) (s : List α) : (insStep x s).1 = s.orderedInsert (· ≤ ·) x := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y < x
    · simp [insStep, List.orderedInsert, h, not_le.2 h, ih]
    · simp [insStep, List.orderedInsert, h, not_lt.1 h]

theorem insSort_fst (l : List α) : (insSort l).1 = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [insSort, insStep_fst, ih]

/-- Insertion sort is correct: it returns a sorted list with the same elements. -/
@[book "prop:asy-insertion-correct"]
theorem insSort_correct (l : List α) : (insSort l).1.SortedLE ∧ (insSort l).1.Perm l := by
  rw [insSort_fst]
  exact ⟨List.sortedLE_insertionSort, List.perm_insertionSort _ _⟩

theorem insStep_shifts (x : α) {s : List α} (hs : s.Pairwise (· ≤ ·)) :
    (insStep x s).2.1 = s.countP (fun y => decide (y < x)) := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : y < x
    · simp [insStep, h, ih hs.2]
    · simp only [insStep, h, ↓reduceIte]
      rw [List.countP_cons_of_neg (by simpa using h), eq_comm, List.countP_eq_zero]
      intro z hz
      have := hs.1 z hz
      simp only [decide_eq_true_eq, not_lt]
      exact (not_lt.1 h).trans this

theorem insStep_comps_le_length (x : α) (s : List α) : (insStep x s).2.2 ≤ s.length := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y < x
    · simp [insStep, h, ih]
    · simp [insStep, h]

theorem insStep_shifts_le (x : α) (s : List α) :
    (insStep x s).2.1 ≤ (insStep x s).2.2 ∧ (insStep x s).2.2 ≤ (insStep x s).2.1 + 1 := by
  induction s with
  | nil => simp [insStep]
  | cons y ys ih =>
    by_cases h : y < x
    · simp [insStep, h]
      omega
    · simp [insStep, h]

theorem insStep_comps_of_lt (x : α) {s : List α} (hs : ∀ y ∈ s, y < x) :
    (insStep x s).2.2 = s.length := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    have h := hs y (by simp)
    simp [insStep, h, ih fun z hz => hs z (by simp [hz])]

theorem insSort_length (l : List α) : (insSort l).1.length = l.length :=
  (insSort_correct l).2.length_eq

theorem insSort_shifts (l : List α) : (insSort l).2.1 = invs l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hs : (insSort l).1.Pairwise (· ≤ ·) := by
      rw [← List.sortedLE_iff_pairwise]
      exact (insSort_correct l).1
    simp only [insSort, invs, ih, insStep_shifts x hs, ((insSort_correct l).2).countP_eq]
    omega

/-- The cost of insertion sort: with `I` inversions, it makes exactly `I` shifts and between `I`
and `I + n - 1` comparisons, and at most `n(n-1)/2` comparisons. -/
@[book "prop:asy-insertion-cost"]
theorem insSort_cost (l : List α) :
    (insSort l).2.1 = invs l ∧ invs l ≤ (insSort l).2.2 ∧
    (insSort l).2.2 ≤ invs l + (l.length - 1) ∧ (insSort l).2.2 ≤ l.length.choose 2 := by
  refine ⟨insSort_shifts l, ?_⟩
  rw [← insSort_shifts]
  induction l with
  | nil => simp [insSort]
  | cons x l ih =>
    have h1 := insStep_shifts_le x (insSort l).1
    have h2 := insStep_comps_le_length x (insSort l).1
    rw [insSort_length] at h2
    have hch : (l.length + 1).choose 2 = l.length + l.length.choose 2 := by
      rw [Nat.choose_succ_succ' l.length 1, Nat.choose_one_right]
    simp only [insSort, List.length_cons, hch]
    rcases Nat.eq_zero_or_pos l.length with h | h <;> omega

/-- The worst case of insertion sort: on a strictly decreasing list of length `n`, it makes
`n(n-1)/2` comparisons. -/
@[book "prop:asy-insertion-cost"]
theorem insSort_worst {l : List α} (hl : l.Pairwise (· > ·)) :
    (insSort l).2.2 = l.length.choose 2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    have h := insStep_comps_of_lt x (s := (insSort l).1) fun y hy =>
      hl.1 y ((insSort_correct l).2.subset hy)
    rw [insSort_length] at h
    have hch : (l.length + 1).choose 2 = l.length + l.length.choose 2 := by
      rw [Nat.choose_succ_succ' l.length 1, Nat.choose_one_right]
    simp only [insSort, h, ih hl.2, List.length_cons, hch]
    omega

/-- Merge two lists and count the comparisons. -/
def mergeC : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if x ≤ y then (x :: (mergeC xs (y :: ys)).1, (mergeC xs (y :: ys)).2 + 1)
    else (y :: (mergeC (x :: xs) ys).1, (mergeC (x :: xs) ys).2 + 1)

theorem mergeC_fst : ∀ xs ys : List α,
    (mergeC xs ys).1 = xs.merge ys (fun a b => decide (a ≤ b))
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    by_cases h : x ≤ y
    · simp [mergeC, h, mergeC_fst xs (y :: ys)]
    · simp [mergeC, h, mergeC_fst (x :: xs) ys]

theorem mergeC_snd : ∀ xs ys : List α, (mergeC xs ys).2 ≤ xs.length + ys.length - 1
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    have h1 := mergeC_snd xs (y :: ys)
    have h2 := mergeC_snd (x :: xs) ys
    simp only [List.length_cons] at h1 h2 ⊢
    by_cases h : x ≤ y
    · simp only [mergeC, h, ↓reduceIte]
      omega
    · simp only [mergeC, h, ↓reduceIte]
      omega

/-- Merging: the merge of sorted lists `x` and `y` of lengths `p` and `q` is sorted, contains
the elements of `x` and `y`, and takes at most `p + q - 1` comparisons. -/
@[book "lem:asy-merge"]
theorem merge_spec {xs ys : List α} (hx : xs.SortedLE) (hy : ys.SortedLE) :
    (mergeC xs ys).1.SortedLE ∧ (mergeC xs ys).1.Perm (xs ++ ys) ∧
    (mergeC xs ys).2 ≤ xs.length + ys.length - 1 := by
  refine ⟨?_, ?_, mergeC_snd xs ys⟩
  · rw [List.sortedLE_iff_pairwise] at *
    have := List.pairwise_merge (le := fun a b : α => decide (a ≤ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
      (fun a b => by simpa using le_total a b) xs ys (by simpa using hx) (by simpa using hy)
    simpa [mergeC_fst] using this
  · rw [mergeC_fst]
    exact List.merge_perm_append _

/-- Merge sort, with the number of comparisons. -/
@[book "alg:merge-sort"]
def msort (l : List α) : List α × ℕ :=
  if l.length ≤ 1 then (l, 0)
  else
    ((mergeC (msort (l.take (l.length / 2))).1 (msort (l.drop (l.length / 2))).1).1,
      (msort (l.take (l.length / 2))).2 + (msort (l.drop (l.length / 2))).2 +
        (mergeC (msort (l.take (l.length / 2))).1 (msort (l.drop (l.length / 2))).1).2)
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Merge sort is correct: it returns a sorted list with the same elements. -/
@[book "thm:merge-sort-correct"]
theorem msort_correct (l : List α) : (msort l).1.SortedLE ∧ (msort l).1.Perm l := by
  rw [msort]
  split_ifs with h
  · refine ⟨?_, List.Perm.refl _⟩
    rw [List.sortedLE_iff_pairwise]
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all
  · have ha := msort_correct (l.take (l.length / 2))
    have hb := msort_correct (l.drop (l.length / 2))
    obtain ⟨h1, h2, -⟩ := merge_spec ha.1 hb.1
    refine ⟨h1, h2.trans ?_⟩
    have := ha.2.append hb.2
    rwa [List.take_append_drop] at this
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- The cost of merge sort: on a list of length `n`, merge sort makes at most `n ⌈log₂ n⌉`
comparisons. -/
@[book "prop:asy-merge-cost"]
theorem msort_cost (l : List α) : (msort l).2 ≤ l.length * Nat.clog 2 l.length := by
  rw [msort]
  split_ifs with h
  · exact Nat.zero_le _
  · have ha := msort_cost (l.take (l.length / 2))
    have hb := msort_cost (l.drop (l.length / 2))
    have hm := mergeC_snd (msort (l.take (l.length / 2))).1 (msort (l.drop (l.length / 2))).1
    rw [(msort_correct _).2.length_eq, (msort_correct _).2.length_eq] at hm
    simp only [List.length_take, List.length_drop] at ha hb hm ⊢
    set n := l.length
    rw [min_eq_left (Nat.div_le_self n 2)] at ha hm
    have hk := Nat.le_pow_clog (b := 2) (by norm_num) n
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 := by
      refine ⟨Nat.clog 2 n - 1, ?_⟩
      have : Nat.clog 2 n ≠ 0 := by
        intro h0
        rw [h0] at hk
        omega
      omega
    rw [hj, pow_succ] at hk
    have e1 : Nat.clog 2 (n / 2) ≤ j := Nat.clog_le_of_le_pow (by omega)
    have e2 : Nat.clog 2 (n - n / 2) ≤ j := Nat.clog_le_of_le_pow (by omega)
    have f1 := Nat.mul_le_mul_left (n / 2) e1
    have f2 := Nat.mul_le_mul_left (n - n / 2) e2
    have e3 : n / 2 * j + (n - n / 2) * j = n * j := by
      rw [← add_mul]
      congr 1
      omega
    rw [hj, Nat.mul_succ]
    omega
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

end Sorting

/-! ### The master theorem -/

section Master

variable {a q c c₀ : ℝ} {t : ℕ → ℝ}

private theorem ms_nonneg (ha : 0 ≤ a) (hq : 0 ≤ q) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (h0 : t 0 = c₀)
    (ht : ∀ k, t (k + 1) = a * t k + c * q ^ (k + 1)) : ∀ k, 0 ≤ t k
  | 0 => h0 ▸ hc₀
  | k + 1 => by
    rw [ht]
    have := ms_nonneg ha hq hc hc₀ h0 ht k
    positivity

private theorem ms_closed (E : ℝ) (hE : E * (q - a) = c * q) (h0 : t 0 = c₀)
    (ht : ∀ k, t (k + 1) = a * t k + c * q ^ (k + 1)) :
    ∀ k, t k = (c₀ - E) * a ^ k + E * q ^ k
  | 0 => by simp [h0]
  | k + 1 => by
    rw [ht, ms_closed E hE h0 ht k]
    linear_combination (-q ^ k) * hE

private theorem ms_eq (h0 : t 0 = c₀) (ht : ∀ k, t (k + 1) = q * t k + c * q ^ (k + 1)) :
    ∀ k, t k = (c₀ + c * k) * q ^ k
  | 0 => by simp [h0]
  | k + 1 => by
    rw [ht, ms_eq h0 ht k]
    push_cast
    ring

/-- The bounds behind the master theorem, for `t k = T(b^k)` and `q = b^d`. -/
private theorem ms_bounds (ha : 1 ≤ a) (hq : 1 ≤ q) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (h0 : t 0 = c₀)
    (ht : ∀ k, t (k + 1) = a * t k + c * q ^ (k + 1)) :
    (a < q → ∃ C > 0, ∃ c' > 0, ∀ k ≥ 1, c' * q ^ k ≤ t k ∧ t k ≤ C * q ^ k) ∧
    (a = q → ∃ C > 0, ∃ c' > 0, ∀ k ≥ 1, c' * (q ^ k * k) ≤ t k ∧ t k ≤ C * (q ^ k * k)) ∧
    (q < a → ∃ C > 0, ∃ c' > 0, ∀ k ≥ 1, c' * a ^ k ≤ t k ∧ t k ≤ C * a ^ k) := by
  have hnn := ms_nonneg (by linarith) (by linarith) hc.le hc₀ h0 ht
  have hlow : ∀ k, c * q ^ (k + 1) ≤ t (k + 1) := fun k => by
    rw [ht]
    have := hnn k
    nlinarith
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hE : c * q / (q - a) * (q - a) = c * q := div_mul_cancel₀ _ (by linarith)
    have hE0 : 0 ≤ c * q / (q - a) := div_nonneg (by nlinarith) (by linarith)
    refine ⟨c₀ + c * q / (q - a) + 1, by linarith, c, hc, fun k hk => ⟨?_, ?_⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact hlow j
    · rw [ms_closed _ hE h0 ht k]
      have h1 : a ^ k ≤ q ^ k := pow_le_pow_left₀ (by linarith) hlt.le k
      have h2 : 0 ≤ q ^ k := by positivity
      have h3 : 0 ≤ a ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hc₀, mul_nonneg hE0 h3]
  · subst heq
    have hq' := ms_eq h0 ht
    refine ⟨c₀ + c, by linarith, c, hc, fun k hk => ⟨?_, ?_⟩⟩
    · rw [hq' k]
      have h2 : 0 ≤ a ^ k := by positivity
      nlinarith [mul_nonneg hc₀ h2]
    · rw [hq' k]
      have h2 : 0 ≤ a ^ k := by positivity
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg hc₀ h2, mul_le_mul_of_nonneg_left hk' (mul_nonneg hc₀ h2)]
  · have hE : -(c * q / (a - q)) * (q - a) = c * q := by
      rw [neg_mul, ← mul_neg, neg_sub, div_mul_cancel₀ _ (by linarith)]
    have hD : 0 ≤ c * q / (a - q) := div_nonneg (by nlinarith) (by linarith)
    have ha0 : 0 < a := by linarith
    refine ⟨c₀ + c * q / (a - q) + 1, by linarith, c * q / a, by positivity,
      fun k hk => ⟨?_, ?_⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hl : ∀ j, c * q * a ^ j ≤ t (j + 1) := by
        intro j
        induction j with
        | zero =>
          rw [ht, pow_zero, mul_one, zero_add, pow_one]
          nlinarith [hnn 0]
        | succ j ih =>
          rw [ht, pow_succ]
          nlinarith [pow_pos hc (j + 2), pow_pos (show 0 < q by linarith) (j + 2)]
      calc c * q / a * a ^ (j + 1) = c * q * a ^ j := by
            rw [pow_succ]
            field_simp
        _ ≤ t (j + 1) := hl j
    · rw [ms_closed _ hE h0 ht k]
      have h2 : 0 ≤ q ^ k := by positivity
      have h3 : 0 ≤ a ^ k := by positivity
      nlinarith [mul_nonneg hD h2, mul_nonneg hD h3]

end Master

private theorem theta_of_bounds {f g : ℕ → ℝ} {C c' : ℝ} (hC : 0 < C) (hc' : 0 < c') (n₀ : ℕ)
    (hg : ∀ n ≥ n₀, 0 ≤ g n) (hf : ∀ n ≥ n₀, c' * g n ≤ f n ∧ f n ≤ C * g n) :
    BigTheta f g := by
  refine ⟨⟨C, hC, n₀, fun n hn => ?_⟩, ⟨c', hc', n₀, fun n hn => ?_⟩⟩ <;>
  · have h1 := hg n hn
    have h2 := hf n hn
    rw [abs_of_nonneg h1, abs_of_nonneg (by nlinarith)]
    linarith

/-- The master theorem, simple form: for `T(1) = c₀` and `T(n) = a T(n/b) + c n^d` at the
powers `n = b^k`, `T(n)` is `Θ(n^d)`, `Θ(n^d log n)` or `Θ(n^(log_b a))` as `a < b^d`,
`a = b^d` or `a > b^d`.

In Lean: `T` is read at `n = b^k`, and the bounds are stated as functions of `k`. Then `n^d` is
`(b^k)^d`, `log n` is `k log b`, which differs from `k` by a constant factor, and
`n^(log_b a)` is `a^k`. -/
@[book "thm:master-theorem"]
theorem master_theorem {a b d : ℕ} {c c₀ : ℝ} {T : ℕ → ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hc : 0 < c) (hc₀ : 0 ≤ c₀) (h1 : T 1 = c₀)
    (hT : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + c * ((b : ℝ) ^ (k + 1)) ^ d) :
    (a < b ^ d → BigTheta (fun k => T (b ^ k)) fun k => ((b : ℝ) ^ k) ^ d) ∧
    (a = b ^ d → BigTheta (fun k => T (b ^ k)) fun k => ((b : ℝ) ^ k) ^ d * k) ∧
    (b ^ d < a → BigTheta (fun k => T (b ^ k)) fun k => (a : ℝ) ^ k) := by
  have hq : (1 : ℝ) ≤ (b : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hpow : ∀ k, ((b : ℝ) ^ k) ^ d = ((b : ℝ) ^ d) ^ k := fun k => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have ht : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + c * ((b : ℝ) ^ d) ^ (k + 1) := fun k => by
    rw [hT, hpow]
  obtain ⟨B1, B2, B3⟩ := ms_bounds (t := fun k => T (b ^ k)) (by exact_mod_cast ha) hq hc hc₀
    (by simpa using h1) ht
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨C, hC, c', hc', hb'⟩ := B1 (by exact_mod_cast h)
    refine theta_of_bounds hC hc' 1 (fun n _ => by positivity) fun k hk => ?_
    rw [hpow]
    exact hb' k hk
  · obtain ⟨C, hC, c', hc', hb'⟩ := B2 (by exact_mod_cast h)
    refine theta_of_bounds hC hc' 1 (fun n _ => by positivity) fun k hk => ?_
    rw [hpow]
    exact hb' k hk
  · obtain ⟨C, hC, c', hc', hb'⟩ := B3 (by exact_mod_cast h)
    exact theta_of_bounds hC hc' 1 (fun n _ => by positivity) hb'

/-- The master theorem for all sizes: if `T` is also nondecreasing, the conclusion of the
master theorem holds for all `n ≥ b`, where `n^(log_b a)` means `a^(log_b n)`.

In Lean: `log_b n` is rounded down to `Nat.log b n`. This changes `n^d log n` and
`a^(log_b n)` only by constant factors. -/
@[book "cor:asy-master-all-n"]
theorem master_all_n {a b d : ℕ} {c c₀ : ℝ} {T : ℕ → ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hc : 0 < c) (hc₀ : 0 ≤ c₀) (h1 : T 1 = c₀)
    (hT : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + c * ((b : ℝ) ^ (k + 1)) ^ d)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → T m ≤ T n) :
    (a < b ^ d → BigTheta T fun n => (n : ℝ) ^ d) ∧
    (a = b ^ d → BigTheta T fun n => (n : ℝ) ^ d * Nat.log b n) ∧
    (b ^ d < a → BigTheta T fun n => (a : ℝ) ^ Nat.log b n) := by
  set q : ℝ := (b : ℝ) ^ d with hqdef
  have hq : (1 : ℝ) ≤ q := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hpow : ∀ k, ((b : ℝ) ^ k) ^ d = q ^ k := fun k => by
    rw [hqdef, ← pow_mul, ← pow_mul, mul_comm]
  have ht : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + c * q ^ (k + 1) := fun k => by
    rw [hT, hpow]
  obtain ⟨B1, B2, B3⟩ := ms_bounds (t := fun k => T (b ^ k)) (by exact_mod_cast ha) hq hc hc₀
    (by simpa using h1) ht
  -- For `n ≥ b` let `k = Nat.log b n`, so that `b^k ≤ n < b^(k+1)` and `k ≥ 1`.
  have hk1 : ∀ n ≥ b, 1 ≤ Nat.log b n := fun n hn => Nat.log_pos (by omega) hn
  have hlo : ∀ n ≥ b, b ^ Nat.log b n ≤ n := fun n hn => Nat.pow_log_le_self b (by omega)
  have hhi : ∀ n, n < b ^ (Nat.log b n + 1) := fun n => Nat.lt_pow_succ_log_self (by omega) n
  have hTlo : ∀ n ≥ b, T (b ^ Nat.log b n) ≤ T n := fun n hn =>
    hmono _ _ (Nat.one_le_pow _ _ (by omega)) (hlo n hn)
  have hThi : ∀ n ≥ b, T n ≤ T (b ^ (Nat.log b n + 1)) := fun n hn =>
    hmono _ _ (by omega) (hhi n).le
  -- `q^k ≤ n^d < q^(k+1)`.
  have hdlo : ∀ n ≥ b, q ^ Nat.log b n ≤ (n : ℝ) ^ d := fun n hn => by
    rw [← hpow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlo n hn) d
  have hdhi : ∀ n : ℕ, (n : ℝ) ^ d ≤ q * q ^ Nat.log b n := fun n => by
    rw [← pow_succ', ← hpow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hhi n).le) d
  have hq0 : 0 < q := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨C, hC, c', hc', hb'⟩ := B1 (by rw [hqdef]; exact_mod_cast h)
    refine theta_of_bounds (C := C * q) (c' := c' / q) (by positivity) (by positivity) b
      (fun n _ => by positivity) fun n hn => ⟨?_, ?_⟩
    · have := (hb' _ (hk1 n hn)).1
      have := hTlo n hn
      have := hdhi n
      calc c' / q * (n : ℝ) ^ d ≤ c' / q * (q * q ^ Nat.log b n) := by gcongr
        _ = c' * q ^ Nat.log b n := by field_simp
        _ ≤ T n := by linarith
    · have := (hb' (Nat.log b n + 1) (by omega)).2
      have := hThi n hn
      have := hdlo n hn
      calc T n ≤ C * q ^ (Nat.log b n + 1) := by linarith
        _ = C * q * q ^ Nat.log b n := by ring
        _ ≤ C * q * (n : ℝ) ^ d := by gcongr
  · obtain ⟨C, hC, c', hc', hb'⟩ := B2 (by rw [hqdef]; exact_mod_cast h)
    refine theta_of_bounds (C := 2 * C * q) (c' := c' / q) (by positivity) (by positivity) b
      (fun n _ => by positivity) fun n hn => ⟨?_, ?_⟩
    · have := (hb' _ (hk1 n hn)).1
      have := hTlo n hn
      have := hdhi n
      have hk0 : (0 : ℝ) ≤ Nat.log b n := by positivity
      calc c' / q * ((n : ℝ) ^ d * Nat.log b n)
          ≤ c' / q * ((q * q ^ Nat.log b n) * Nat.log b n) := by gcongr
        _ = c' * (q ^ Nat.log b n * Nat.log b n) := by field_simp
        _ ≤ T n := by linarith
    · have := (hb' (Nat.log b n + 1) (by omega)).2
      have := hThi n hn
      have := hdlo n hn
      have hk : (1 : ℝ) ≤ Nat.log b n := by exact_mod_cast hk1 n hn
      have hqk : 0 ≤ q ^ Nat.log b n := by positivity
      calc T n ≤ C * (q ^ (Nat.log b n + 1) * ((Nat.log b n + 1 : ℕ) : ℝ)) := by linarith
        _ = C * q * (q ^ Nat.log b n * (Nat.log b n + 1)) := by push_cast; ring
        _ ≤ C * q * (q ^ Nat.log b n * (2 * Nat.log b n)) := by gcongr; linarith
        _ = 2 * C * q * (q ^ Nat.log b n * Nat.log b n) := by ring
        _ ≤ 2 * C * q * ((n : ℝ) ^ d * Nat.log b n) := by gcongr
  · obtain ⟨C, hC, c', hc', hb'⟩ := B3 (by rw [hqdef]; exact_mod_cast h)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    refine theta_of_bounds (C := C * a) (c' := c') (by positivity) hc' b
      (fun n _ => by positivity) fun n hn => ⟨?_, ?_⟩
    · exact (hb' _ (hk1 n hn)).1.trans (hTlo n hn)
    · have := (hb' (Nat.log b n + 1) (by omega)).2
      have := hThi n hn
      calc T n ≤ C * (a : ℝ) ^ (Nat.log b n + 1) := by linarith
        _ = C * a * (a : ℝ) ^ Nat.log b n := by ring

/-! ### Shortest paths -/

section Dijkstra

open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `WReach w s v x`: there is a walk from `s` to `v` of weight `x`, for the weights `w`. -/
inductive WReach (w : V → V → ℝ≥0∞) (s : V) : V → ℝ≥0∞ → Prop
  | refl : WReach w s s 0
  | step {u v : V} {x : ℝ≥0∞} : WReach w s u x → WReach w s v (x + w u v)

/-- The weighted distance `d_w(s, v)`: the least weight of a walk from `s` to `v`. -/
noncomputable def wdist (w : V → V → ℝ≥0∞) (s v : V) : ℝ≥0∞ :=
  sInf {x | WReach w s v x}

open Classical in
/-- The choice in line 3: a vertex `u ∉ F` with `D(u) < ∞` and the least `D(u)`. -/
noncomputable def dijPick (D : V → ℝ≥0∞) (F : Finset V) : Option V :=
  if h : ∃ u, u ∉ F ∧ D u ≠ ⊤ ∧ ∀ v ∉ F, D u ≤ D v then some (Classical.choose h) else none

theorem dijPick_some {D : V → ℝ≥0∞} {F : Finset V} {u : V} (h : dijPick D F = some u) :
    u ∉ F ∧ D u ≠ ⊤ ∧ ∀ v ∉ F, D u ≤ D v := by
  unfold dijPick at h
  split_ifs at h with hn
  cases h
  exact Classical.choose_spec hn

theorem dijPick_none {D : V → ℝ≥0∞} {F : Finset V} (h : dijPick D F = none) :
    ∀ v ∉ F, D v = ⊤ := by
  classical
  unfold dijPick at h
  split_ifs at h with hn
  intro v hv
  by_contra hv'
  obtain ⟨u, hu, hmin⟩ := exists_min_image (univ.filter fun v => v ∉ F ∧ D v ≠ ⊤) D
    ⟨v, by simp [hv, hv']⟩
  simp only [mem_filter, mem_univ, true_and] at hu hmin
  refine hn ⟨u, hu.1, hu.2, fun x hx => ?_⟩
  by_cases hx' : D x = ⊤
  · rw [hx']
    exact le_top
  · exact hmin x ⟨hx, hx'⟩

/-- Lines 4 and 5: the new value of `D` after the vertex `u` joins `F`. -/
def relax (w : V → V → ℝ≥0∞) (D : V → ℝ≥0∞) (F : Finset V) (u : V) : V → ℝ≥0∞ :=
  fun v => if v ∈ F then D v else min (D v) (D u + w u v)

/-- The loop of Dijkstra's algorithm, run for at most `k` rounds. -/
noncomputable def dijLoop (w : V → V → ℝ≥0∞) :
    ℕ → (V → ℝ≥0∞) × Finset V → (V → ℝ≥0∞) × Finset V
  | 0, st => st
  | k + 1, st =>
    match dijPick st.1 st.2 with
    | none => st
    | some u => dijLoop w k (relax w st.1 (insert u st.2) u, insert u st.2)

/-- Dijkstra's algorithm: it starts with `D(s) = 0`, `D(v) = ∞` for `v ≠ s`, `F = ∅`, and runs
the loop. It returns `D`.

In Lean: the weights form a function `w : V → V → ℝ≥0∞` on ordered pairs, with `w u v = ⊤` if there
is no edge `uv`, so the graph may also be directed.

Partial: The predecessors `P` are left out. -/
@[book "alg:dijkstra"]
noncomputable def dijkstra (w : V → V → ℝ≥0∞) (s : V) : V → ℝ≥0∞ :=
  (dijLoop w (Fintype.card V + 1) (Function.update (fun _ => ⊤) s 0, ∅)).1

/-- The invariant of the loop. -/
def DijInv (w : V → V → ℝ≥0∞) (s : V) (st : (V → ℝ≥0∞) × Finset V) : Prop :=
  (∀ v, st.1 v ≠ ⊤ → WReach w s v (st.1 v)) ∧ st.1 s = 0 ∧
  (∀ u ∈ st.2, ∀ v, st.1 v ≤ st.1 u + w u v) ∧ (∀ v ∈ st.2, ∀ x ∉ st.2, st.1 v ≤ st.1 x)

theorem dijInv_step {w : V → V → ℝ≥0∞} {s : V} {D : V → ℝ≥0∞} {F : Finset V} {u : V}
    (hI : DijInv w s (D, F)) (hu : dijPick D F = some u) :
    DijInv w s (relax w D (insert u F) u, insert u F) := by
  unfold DijInv at hI ⊢
  dsimp only at hI ⊢
  obtain ⟨hS, hZ, hR, hJ⟩ := hI
  obtain ⟨huF, huT, hmin⟩ := dijPick_some hu
  have hle : ∀ v, relax w D (insert u F) u v ≤ D v := fun v => by
    unfold relax
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hin : ∀ v ∈ insert u F, relax w D (insert u F) u v = D v := fun v hv => by
    simp [relax, hv]
  refine ⟨fun v hv => ?_, ?_, fun y hy v => ?_, fun v hv x hx => ?_⟩
  · by_cases hvF : v ∈ insert u F
    · rw [hin v hvF] at hv ⊢
      exact hS v hv
    · simp only [relax, hvF, ↓reduceIte] at hv ⊢
      rcases min_choice (D v) (D u + w u v) with h | h
      · rw [h] at hv ⊢
        exact hS v hv
      · rw [h]
        exact (hS u huT).step
  · exact le_antisymm ((hle s).trans hZ.le) bot_le
  · rw [hin y hy]
    rcases mem_insert.1 hy with rfl | hyF
    · by_cases hvF : v ∈ insert y F
      · rw [hin v hvF]
        rcases mem_insert.1 hvF with rfl | hvF'
        · exact le_self_add
        · exact (hJ v hvF' y huF).trans le_self_add
      · simp only [relax, hvF, ↓reduceIte]
        exact min_le_right _ _
    · exact (hle v).trans (hR y hyF v)
  · rw [hin v hv]
    have hxF : x ∉ F := fun h => hx (mem_insert_of_mem h)
    have hxu : x ≠ u := fun h => hx (h ▸ mem_insert_self u F)
    have hDu : D v ≤ D u := by
      rcases mem_insert.1 hv with rfl | hvF
      · exact le_rfl
      · exact hJ v hvF u huF
    simp only [relax, hx, ↓reduceIte]
    exact le_min (hDu.trans (hmin x hxF)) (hDu.trans le_self_add)

theorem dijLoop_spec (w : V → V → ℝ≥0∞) (s : V) :
    ∀ (k : ℕ) (st : (V → ℝ≥0∞) × Finset V), DijInv w s st →
      DijInv w s (dijLoop w k st) ∧
        ((∀ v ∉ (dijLoop w k st).2, (dijLoop w k st).1 v = ⊤) ∨
          #st.2 + k ≤ #(dijLoop w k st).2)
  | 0, st, hI => ⟨hI, Or.inr le_rfl⟩
  | k + 1, (D, F), hI => by
    unfold dijLoop
    split
    · next h => exact ⟨hI, Or.inl (dijPick_none h)⟩
    · next u h =>
      obtain ⟨h1, h2⟩ := dijLoop_spec w s k _ (dijInv_step hI h)
      refine ⟨h1, h2.imp_right fun h3 => ?_⟩
      rw [card_insert_of_notMem (dijPick_some h).1] at h3
      simp only at h3 ⊢
      omega

/-- Dijkstra's algorithm is correct: when it stops, `D(v) = d_w(s, v)` for every vertex `v`.

In Lean: the weights are as in `dijkstra`.

Partial: The second claim, that the walk back along the predecessors `P` is a shortest path, is left
out. -/
@[book "thm:dijkstra-correct"]
theorem dijkstra_correct (w : V → V → ℝ≥0∞) (s v : V) : dijkstra w s v = wdist w s v := by
  have hI0 : DijInv w s (Function.update (fun _ => ⊤) s 0, ∅) := by
    refine ⟨fun v hv => ?_, by simp, by simp, by simp⟩
    by_cases hvs : v = s
    · subst hvs
      simpa using WReach.refl
    · simp [hvs] at hv
  obtain ⟨⟨hS, hZ, hR, -⟩, hend⟩ := dijLoop_spec w s _ _ hI0
  have hall : ∀ v ∉ (dijLoop w (Fintype.card V + 1)
      (Function.update (fun _ => ⊤) s 0, ∅)).2, (dijLoop w (Fintype.card V + 1)
      (Function.update (fun _ => ⊤) s 0, ∅)).1 v = ⊤ := by
    refine hend.resolve_right fun h => ?_
    have := card_le_univ (dijLoop w (Fintype.card V + 1)
      (Function.update (fun _ => ⊤) s 0, ∅)).2
    simp only [card_empty] at h
    omega
  unfold dijkstra
  set D := (dijLoop w (Fintype.card V + 1) (Function.update (fun _ => ⊤) s 0, ∅)).1
  set F := (dijLoop w (Fintype.card V + 1) (Function.update (fun _ => ⊤) s 0, ∅)).2
  refine le_antisymm (le_sInf fun x hx => ?_) ?_
  · induction hx with
    | refl => exact hZ.le
    | @step u v x _ ih =>
      by_cases hu : D u = ⊤
      · rw [hu, top_le_iff] at ih
        rw [ih, top_add]
        exact le_top
      · have huF : u ∈ F := by
          by_contra h
          exact hu (hall u h)
        exact (hR u huF v).trans (by gcongr)
  · by_cases hv : D v = ⊤
    · rw [hv]
      exact le_top
    · exact sInf_le (hS v hv)

end Dijkstra

/-! ### Decision trees -/

/-- A decision tree for sorting `n` elements. A vertex with children asks `a_i ≤ a_j?`, with
the first child for yes and the second for no. A leaf carries a permutation `σ`, and the output
is `a_σ(0), ..., a_σ(n-1)`. -/
@[book "def:asy-decision-tree"]
inductive DTree (n : ℕ) : Type
  | leaf (σ : Equiv.Perm (Fin n)) : DTree n
  | node (i j : Fin n) (yes no : DTree n) : DTree n

namespace DTree

variable {n : ℕ}

/-- The permutation that the tree outputs on the input `a`. -/
def run : DTree n → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | leaf σ, _ => σ
  | node i j t₁ t₂, a => if a i ≤ a j then t₁.run a else t₂.run a

/-- The number of comparisons on the input `a`. -/
def comps : DTree n → (Fin n → ℕ) → ℕ
  | leaf _, _ => 0
  | node i j t₁ t₂, a => (if a i ≤ a j then t₁.comps a else t₂.comps a) + 1

/-- The tree sorts: on each input of distinct numbers, the output is increasing. -/
def Sorts (t : DTree n) : Prop :=
  ∀ a : Fin n → ℕ, Function.Injective a → StrictMono (a ∘ t.run a)

theorem card_image_run_le (t : DTree n) (S : Finset (Fin n → ℕ)) :
    #(S.image t.run) ≤ 2 ^ S.sup t.comps := by
  induction t generalizing S with
  | leaf σ =>
    calc #(S.image (leaf σ).run) ≤ 1 := card_le_one.2 fun x hx y hy => by
          simp only [mem_image, run] at hx hy
          obtain ⟨_, _, rfl⟩ := hx
          obtain ⟨_, _, rfl⟩ := hy
          rfl
      _ ≤ 2 ^ _ := Nat.one_le_two_pow
  | node i j t₁ t₂ ih₁ ih₂ =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    set M := S.sup (node i j t₁ t₂).comps
    set S₁ := S.filter fun a => a i ≤ a j
    set S₂ := S.filter fun a => ¬ a i ≤ a j
    have hM : 1 ≤ M := by
      obtain ⟨a, ha⟩ := hS
      have h1 : (node i j t₁ t₂).comps a ≤ M := le_sup ha
      have h2 : 1 ≤ (node i j t₁ t₂).comps a := by simp [comps]
      omega
    have e₁ : S₁.sup t₁.comps ≤ M - 1 := Finset.sup_le fun a ha => by
      rw [mem_filter] at ha
      have h1 : (node i j t₁ t₂).comps a ≤ M := le_sup ha.1
      have h2 : (node i j t₁ t₂).comps a = t₁.comps a + 1 := by simp [comps, ha.2]
      omega
    have e₂ : S₂.sup t₂.comps ≤ M - 1 := Finset.sup_le fun a ha => by
      rw [mem_filter] at ha
      have h1 : (node i j t₁ t₂).comps a ≤ M := le_sup ha.1
      have h2 : (node i j t₁ t₂).comps a = t₂.comps a + 1 := by simp [comps, ha.2]
      omega
    have hsub : S.image (node i j t₁ t₂).run ⊆ S₁.image t₁.run ∪ S₂.image t₂.run := by
      intro x hx
      simp only [mem_image, run] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      by_cases h : a i ≤ a j
      · simp only [h, ↓reduceIte]
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, h⟩))
      · simp only [h, ↓reduceIte]
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, h⟩))
    calc #(S.image (node i j t₁ t₂).run) ≤ #(S₁.image t₁.run ∪ S₂.image t₂.run) :=
          card_le_card hsub
      _ ≤ #(S₁.image t₁.run) + #(S₂.image t₂.run) := card_union_le _ _
      _ ≤ 2 ^ S₁.sup t₁.comps + 2 ^ S₂.sup t₂.comps := Nat.add_le_add (ih₁ S₁) (ih₂ S₂)
      _ ≤ 2 ^ (M - 1) + 2 ^ (M - 1) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) e₁)
            (Nat.pow_le_pow_right (by norm_num) e₂)
      _ = 2 ^ M := by
          rw [← two_mul, ← pow_succ']
          congr 1
          omega

/-- Lower bound for sorting: a decision tree that sorts `n` distinct numbers makes at least
`⌈log₂ n!⌉` comparisons on some input.

In Lean: the inputs are natural numbers.

Partial: The consequence that `Ω(n log n)` comparisons are needed in the worst case is left out. -/
@[book "thm:comparison-lower-bound"]
theorem lower_bound (t : DTree n) (ht : t.Sorts) :
    ∃ a : Fin n → ℕ, Function.Injective a ∧ Nat.clog 2 n.factorial ≤ t.comps a := by
  let inp : Equiv.Perm (Fin n) → Fin n → ℕ := fun π i => (π.symm i : ℕ)
  have hinj : ∀ π, Function.Injective (inp π) := fun π =>
    Fin.val_injective.comp π.symm.injective
  have hrun : ∀ π, t.run (inp π) = π := by
    intro π
    have hs := ht _ (hinj π)
    have hm : StrictMono fun k => π.symm (t.run (inp π) k) := fun x y hxy =>
      Fin.lt_def.2 (hs hxy)
    have h1 := orderEmbOfFin_unique (s := (univ : Finset (Fin n))) (by simp)
      (f := fun k => π.symm (t.run (inp π) k)) (fun _ => mem_univ _) hm
    have h2 := orderEmbOfFin_unique (s := (univ : Finset (Fin n))) (by simp)
      (f := id) (fun _ => mem_univ _) strictMono_id
    have h3 : ∀ k, π.symm (t.run (inp π) k) = k := fun k => by
      have := congrFun (h1.trans h2.symm) k
      simpa using this
    refine Equiv.ext fun k => ?_
    simpa using congrArg π (h3 k)
  set S := (univ : Finset (Equiv.Perm (Fin n))).image inp
  have hcard : #(S.image t.run) = n.factorial := by
    rw [image_image]
    have : (t.run ∘ inp) = id := funext hrun
    rw [this, image_id, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hS : S.Nonempty := (univ_nonempty).image _
  obtain ⟨a, ha, hsup⟩ := exists_mem_eq_sup S hS t.comps
  obtain ⟨π, -, rfl⟩ := mem_image.1 ha
  refine ⟨inp π, hinj π, Nat.clog_le_of_le_pow ?_⟩
  rw [← hsup, ← hcard]
  exact card_image_run_le t S

end DTree

end Math3.D1
