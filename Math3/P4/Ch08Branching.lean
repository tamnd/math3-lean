/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Math3.Core

/-!
# P4 Chapter 8: Branching processes

This module states and proves results of Chapter 8 of the volume P4.

* A run of a branching process from given numbers of children, with the fact that `0` stays
  `0`.
* The offspring law, its generating function `f`, its mean `m` and its variance, and the three
  cases `m < 1`, `m = 1` and `m > 1`.
* When `p_1 < 1`, the equation `f(s) = s` has a root in `[0, 1)` if and only if `m > 1`.
* The iterates `f^n(0)` increase to the least root of `f(s) = s`, and the program `Extinction`.
* The size-biased law and the total progeny.
* The cycle lemma.
* The data of a multitype branching process and the law of the next generation.
* The Reed-Frost model, a run of it, and the number `R_0 = n p`.

Not stated here: the iterates of the generating function, Kolmogorov's estimate in the critical
case, Yaglom's theorem, the theorem of Kesten and Stigum, the spine decomposition, the formula
of Dwass, the Borel law, the Perron-Frobenius lemma, the extinction of a multitype process and
the final size of a large epidemic.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset Filter Topology
open scoped ENNReal

section Simulate

/-- The sizes `Z_g` of the generations: `Z_0 = 1`, and the member `j` of the generation `g`
has `d g j` children. -/
def brpGenBook (d : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | g + 1 => ∑ j ∈ range (brpGenBook d g), d g j

theorem brpGenBook_zero_stays {d : ℕ → ℕ → ℕ} {g : ℕ} (h : brpGenBook d g = 0) :
    brpGenBook d (g + 1) = 0 := by
  change ∑ j ∈ range (brpGenBook d g), d g j = 0
  rw [h, Finset.sum_range_zero]

/-- The loop of `Generations`: `cur` is the size of the last generation `g`. -/
def brpLoopBook (d : ℕ → ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, z => z
  | fuel + 1, g, cur, z =>
    if 0 < cur ∧ cur ≤ limit then
      brpLoopBook d limit fuel (g + 1) (∑ j ∈ range cur, d g j) (z ++ [∑ j ∈ range cur, d g j])
    else z

/-- **Algorithm (simulate a branching process).** The function `draw` returns the number of
children of one individual. The limit stops a family that grows without bound: a large family
is unlikely to die out. `Generations` simulates `Z_0 = 1, Z_1, …, Z_n`. It stops early when the
line dies out or when a generation has more than `limit` members.

In Lean: the draws are given as `d g j`, the number of children of the member `j` of the
generation `g`. The spec `brpSimulateBook_spec` shows that the value is the list
`Z_0, …, Z_k` of the sizes `brpGenBook d` for some `k ≤ n`, and `brpGenBook_zero_stays` shows
that `0` stays `0`. -/
@[book "alg:brp-simulate"]
def brpSimulateBook (d : ℕ → ℕ → ℕ) (n limit : ℕ) : List ℕ := brpLoopBook d limit n 0 1 [1]

theorem brpLoopBook_spec (d : ℕ → ℕ → ℕ) (limit : ℕ) : ∀ fuel g : ℕ, ∃ k, g ≤ k ∧
    k ≤ g + fuel ∧ brpLoopBook d limit fuel g (brpGenBook d g)
      ((List.range (g + 1)).map (brpGenBook d)) = (List.range (k + 1)).map (brpGenBook d)
  | 0, g => ⟨g, le_rfl, by omega, rfl⟩
  | fuel + 1, g => by
    rw [brpLoopBook]
    split_ifs with h
    · obtain ⟨k, hk1, hk2, hk⟩ := brpLoopBook_spec d limit fuel (g + 1)
      refine ⟨k, by omega, by omega, ?_⟩
      have e : (List.range (g + 1)).map (brpGenBook d) ++
          [∑ j ∈ range (brpGenBook d g), d g j] = (List.range (g + 1 + 1)).map (brpGenBook d) := by
        rw [show List.range (g + 1 + 1) = List.range (g + 1) ++ [g + 1] from List.range_succ,
          List.map_append]
        rfl
      rw [e]
      exact hk
    · exact ⟨g, le_rfl, by omega, rfl⟩

theorem brpSimulateBook_spec (d : ℕ → ℕ → ℕ) (n limit : ℕ) :
    ∃ k ≤ n, brpSimulateBook d n limit = (List.range (k + 1)).map (brpGenBook d) := by
  obtain ⟨k, -, hk2, hk⟩ := brpLoopBook_spec d limit n 0
  exact ⟨k, by omega, hk⟩

end Simulate

section Offspring

/-- **Definition (offspring distribution).** The offspring distribution of a branching process
is the law `(p_k)_{k ≥ 0}` of the number `ξ` of children of one individual. We write
`f(s) = ∑_{k=0}^∞ p_k s^k` for `0 ≤ s ≤ 1`, `m = f'(1) = E[ξ] ∈ [0, ∞]`, and
`σ^2 = Var(ξ)` if `m < ∞`.

In Lean: the law is a `PMF ℕ`, and `offspringGFBook p s` is `f(s)`. The mean `m` is
`offspringMeanBook p`, the sum `∑ k p_k` in `[0, ∞]`, which is the value `f'(1)` of the book.
The variance is `offspringVarBook p`, in `ℝ≥0∞`. -/
@[book "def:brp-offspring"]
noncomputable def offspringGFBook (p : PMF ℕ) (s : ℝ) : ℝ := ∑' k, (p k).toReal * s ^ k

/-- The mean `m = E[ξ] = ∑ k p_k` of the offspring law, in `[0, ∞]`. -/
noncomputable def offspringMeanBook (p : PMF ℕ) : ℝ≥0∞ := ∑' k : ℕ, (k : ℝ≥0∞) * p k

/-- The variance `σ^2 = ∑ p_k (k - m)^2` of the offspring law, for `m < ∞`. -/
noncomputable def offspringVarBook (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, p k * ENNReal.ofReal (((k : ℝ) - (offspringMeanBook p).toReal) ^ 2)

/-- **Definition (criticality).** A branching process is subcritical if `m < 1`, critical if
`m = 1`, and supercritical if `m > 1`.

In Lean: the value is `.lt` in the subcritical case, `.eq` in the critical case and `.gt` in
the supercritical case. -/
@[book "def:brp-criticality"]
noncomputable def criticalityBook (p : PMF ℕ) : Ordering := compare (offspringMeanBook p) 1

theorem summable_offspringBook (p : PMF ℕ) : Summable fun k ↦ (p k).toReal :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

theorem tsum_offspringBook (p : PMF ℕ) : ∑' k, (p k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun k ↦ p.apply_ne_top k, p.tsum_coe, ENNReal.toReal_one]

theorem summable_offspringGFBook (p : PMF ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Summable fun k ↦ (p k).toReal * s ^ k :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 k))
    (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ h0 h1))
    (summable_offspringBook p)

theorem summable_one_sub_offspringBook (p : PMF ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Summable fun k ↦ (p k).toReal * (1 - s ^ k) :=
  ((summable_offspringBook p).sub (summable_offspringGFBook p h0 h1)).congr fun k ↦ by ring

theorem one_sub_offspringGFBook (p : PMF ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    1 - offspringGFBook p s = ∑' k, (p k).toReal * (1 - s ^ k) := by
  have h := ((summable_offspringBook p).hasSum.sub
    (summable_offspringGFBook p h0 h1).hasSum).tsum_eq
  rw [tsum_offspringBook] at h
  rw [offspringGFBook, ← h]
  exact tsum_congr fun k ↦ by ring

theorem hasSum_offspringMeanBook (p : PMF ℕ) (hm : offspringMeanBook p ≠ ∞) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) (offspringMeanBook p).toReal := by
  have hne : ∀ k : ℕ, (k : ℝ≥0∞) * p k ≠ ∞ := fun k ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (p.apply_ne_top k)
  have hs := ENNReal.summable_toReal (f := fun k : ℕ ↦ (k : ℝ≥0∞) * p k) hm
  have e : (fun k : ℕ ↦ ((k : ℝ≥0∞) * p k).toReal) = fun k : ℕ ↦ (k : ℝ) * (p k).toReal :=
    funext fun k ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [offspringMeanBook, ENNReal.tsum_toReal_eq hne, ← e]
  exact hs.hasSum

theorem one_sub_pow_le_book {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    1 - s ^ k ≤ k * (1 - s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : s ^ k ≤ 1 := pow_le_one₀ h0 h1
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.2 h1)]

theorem one_sub_pow_lt_book {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {k : ℕ} (hk : 2 ≤ k) :
    1 - s ^ k < k * (1 - s) := by
  induction k, hk using Nat.le_induction with
  | base =>
    push_cast
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]
  | succ k hk ih =>
    have hk' : s ^ k ≤ 1 := pow_le_one₀ h0 h1.le
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk' (sub_nonneg.2 h1.le)]

theorem offspringGFBook_nonneg (p : PMF ℕ) {s : ℝ} (h0 : 0 ≤ s) : 0 ≤ offspringGFBook p s :=
  tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 k)

theorem offspringGFBook_le_one (p : PMF ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    offspringGFBook p s ≤ 1 := by
  have h := one_sub_offspringGFBook p h0 h1
  have : 0 ≤ ∑' k, (p k).toReal * (1 - s ^ k) :=
    tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1))
  linarith

theorem offspringGFBook_mono (p : PMF ℕ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
    offspringGFBook p s ≤ offspringGFBook p t :=
  Summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hst k) ENNReal.toReal_nonneg)
    (summable_offspringGFBook p h0 (hst.trans h1))
    (summable_offspringGFBook p (h0.trans hst) h1)

theorem continuousOn_offspringGFBook (p : PMF ℕ) :
    ContinuousOn (offspringGFBook p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
    (summable_offspringBook p) fun k x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2)

/-- The limit `q = sup_n f^n(0)` of the iterates of the generating function from `0`. -/
noncomputable def extinctionLimitBook (p : PMF ℕ) : ℝ :=
  ⨆ n : ℕ, (offspringGFBook p)^[n] 0

theorem iterate_mem_book (p : PMF ℕ) (n : ℕ) :
    (offspringGFBook p)^[n] 0 ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨offspringGFBook_nonneg p ih.1, offspringGFBook_le_one p ih.1 ih.2⟩

theorem iterate_le_root_book (p : PMF ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hf : offspringGFBook p s = s) (n : ℕ) : (offspringGFBook p)^[n] 0 ≤ s := by
  induction n with
  | zero => exact hs.1
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hf]
    exact offspringGFBook_mono p (iterate_mem_book p n).1 ih hs.2

theorem monotone_iterate_book (p : PMF ℕ) :
    Monotone fun n ↦ (offspringGFBook p)^[n] 0 := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact (iterate_mem_book p 1).1
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n + 1)]
    exact offspringGFBook_mono p (iterate_mem_book p n).1 ih (iterate_mem_book p (n + 1)).2

theorem bddAbove_iterate_book (p : PMF ℕ) :
    BddAbove (Set.range fun n ↦ (offspringGFBook p)^[n] 0) :=
  ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (iterate_mem_book p n).2⟩

/-- The iterates `f^n(0)` increase to `q`, and `q` is the least root of `f(s) = s` in
`[0, 1]`. -/
theorem extinctionLimitBook_spec (p : PMF ℕ) :
    Monotone (fun n ↦ (offspringGFBook p)^[n] 0) ∧
    Tendsto (fun n ↦ (offspringGFBook p)^[n] 0) atTop (𝓝 (extinctionLimitBook p)) ∧
    extinctionLimitBook p ∈ Set.Icc (0 : ℝ) 1 ∧
    offspringGFBook p (extinctionLimitBook p) = extinctionLimitBook p ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, offspringGFBook p s = s → extinctionLimitBook p ≤ s := by
  have hT := tendsto_atTop_ciSup (monotone_iterate_book p) (bddAbove_iterate_book p)
  have hq : extinctionLimitBook p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(iterate_mem_book p 0).1.trans (le_ciSup (bddAbove_iterate_book p) 0),
      ciSup_le fun n ↦ (iterate_mem_book p n).2⟩
  refine ⟨monotone_iterate_book p, hT, hq, ?_, fun s hs hf ↦
    ciSup_le fun n ↦ iterate_le_root_book p hs hf n⟩
  have h1 : Tendsto (fun n ↦ (offspringGFBook p)^[n] 0) atTop
      (𝓝[Set.Icc 0 1] (extinctionLimitBook p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hT, Eventually.of_forall fun n ↦ iterate_mem_book p n⟩
  have h2 := ((continuousOn_offspringGFBook p) _ hq).tendsto.comp h1
  have h3 : Tendsto (fun n ↦ (offspringGFBook p)^[n + 1] 0) atTop
      (𝓝 (extinctionLimitBook p)) := hT.comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h2 (h3.congr fun n ↦ ?_)
  simp only [Function.comp_apply, Function.iterate_succ_apply']

/-- The loop of `Extinction`: `s` is the value after `n` steps. -/
noncomputable def extinctionLoopBook (f : ℝ → ℝ) (tol : ℝ) : ℕ → ℝ → ℕ → ℝ × ℕ
  | 0, s, n => (s, n)
  | fuel + 1, s, n => if f s - s < tol then (f s, n + 1) else
      extinctionLoopBook f tol fuel (f s) (n + 1)

/-- **Algorithm (iteration for the extinction probability).** `Extinction` iterates
`s = f(s)` from `0` until a step is below `tol`. It returns the last value and the number of
steps.

In Lean: the loop has at most `fuel` steps. The spec `extinctionBook_spec` shows that the
value is the pair `(f^n(0), n)` for some `n ≤ fuel`, and `extinctionLimitBook_spec` shows that
the iterates `f^n(0)` increase to the least root `q` of `f(s) = s` in `[0, 1]`. This is
partial: the error of the value at the stop is not bounded here. -/
@[book "alg:brp-extinction"]
noncomputable def extinctionBook (p : PMF ℕ) (tol : ℝ) (fuel : ℕ) : ℝ × ℕ :=
  extinctionLoopBook (offspringGFBook p) tol fuel 0 0

theorem extinctionLoopBook_spec (f : ℝ → ℝ) (tol : ℝ) : ∀ (fuel n : ℕ),
    (extinctionLoopBook f tol fuel (f^[n] 0) n).1 =
      f^[(extinctionLoopBook f tol fuel (f^[n] 0) n).2] 0 ∧
    (extinctionLoopBook f tol fuel (f^[n] 0) n).2 ≤ n + fuel
  | 0, n => ⟨rfl, by simp [extinctionLoopBook]⟩
  | fuel + 1, n => by
    rw [extinctionLoopBook]
    split_ifs with h
    · exact ⟨(Function.iterate_succ_apply' f n 0).symm, by simp⟩
    · have e : f (f^[n] 0) = f^[n + 1] 0 := (Function.iterate_succ_apply' f n 0).symm
      rw [e]
      obtain ⟨h1, h2⟩ := extinctionLoopBook_spec f tol fuel (n + 1)
      exact ⟨h1, by omega⟩

theorem extinctionBook_spec (p : PMF ℕ) (tol : ℝ) (fuel : ℕ) :
    (extinctionBook p tol fuel).1 = (offspringGFBook p)^[(extinctionBook p tol fuel).2] 0 ∧
    (extinctionBook p tol fuel).2 ≤ fuel := by
  have h := extinctionLoopBook_spec (offspringGFBook p) tol fuel 0
  simp only [Function.iterate_zero, id, zero_add] at h
  exact h

/-- If `m > 1`, then `f(s) < s` for some `s ∈ [0, 1)`. -/
theorem exists_lt_of_one_lt_mean_book (p : PMF ℕ) (hm : 1 < offspringMeanBook p) :
    ∃ s ∈ Set.Ico (0 : ℝ) 1, offspringGFBook p s < s := by
  rw [offspringMeanBook, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hm
  obtain ⟨N, hN⟩ := hm
  have hne : ∀ k ∈ range N, (k : ℝ≥0∞) * p k ≠ ∞ := fun k _ ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (p.apply_ne_top k)
  have hN' : 1 < ∑ k ∈ range N, (k : ℝ) * (p k).toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ENNReal.sum_ne_top.2 hne)).2 hN
    rw [ENNReal.toReal_one, ENNReal.toReal_sum hne] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  set r : ℝ → ℝ := fun s ↦ ∑ k ∈ range N, (p k).toReal * ∑ i ∈ range k, s ^ i with hr
  have hrc : Continuous r := by fun_prop
  have hr1 : r 1 = ∑ k ∈ range N, (k : ℝ) * (p k).toReal := by
    simp only [hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 < r s ∧ s ∈ Set.Ioo 0 1 :=
    ((hrc.tendsto 1).eventually_const_lt (hr1 ▸ hN')).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨s, hs1, hs0, hs⟩ := hev.exists
  refine ⟨s, ⟨hs0.le, hs⟩, ?_⟩
  have hpart : (1 - s) * r s = ∑ k ∈ range N, (p k).toReal * (1 - s ^ k) := by
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← geom_sum_mul_neg]
    ring
  have hle : ∑ k ∈ range N, (p k).toReal * (1 - s ^ k) ≤ ∑' k, (p k).toReal * (1 - s ^ k) :=
    Summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.2 (pow_le_one₀ hs0.le hs.le))) (summable_one_sub_offspringBook p hs0.le hs.le)
  have hlt : 1 - s < (1 - s) * r s := by nlinarith
  have h := one_sub_offspringGFBook p hs0.le hs.le
  linarith

/-- **Theorem (extinction or growth to infinity).** Let `p_1 < 1`. Almost surely, either
`Z_n = 0` for all large `n`, or `Z_n → ∞`. The first case has the probability `q`. In the
subcritical and in the critical case `q = 1`. In the supercritical case `q < 1`.

In Lean: `q` is `extinctionLimitBook p`, the limit of the iterates `f^n(0)`, which is the
least root of `f(s) = s` in `[0, 1]` by `extinctionLimitBook_spec`. The theorem shows that
`q < 1` if and only if `m > 1`, which gives the last two sentences. This is partial: the
process `Z_n`, the almost sure dichotomy and the fact that `q` is the probability of
extinction are not stated. -/
@[book "thm:brp-criticality"]
theorem brp_criticality_book (p : PMF ℕ) (hp1 : p 1 < 1) :
    extinctionLimitBook p < 1 ↔ 1 < offspringMeanBook p := by
  obtain ⟨-, -, hq, hfq, hleast⟩ := extinctionLimitBook_spec p
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hm : offspringMeanBook p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hm' : (offspringMeanBook p).toReal ≤ 1 := by
      have h := (ENNReal.toReal_le_toReal hm ENNReal.one_ne_top).2 hle
      rwa [ENNReal.toReal_one] at h
    have hp1' : (p 1).toReal < 1 := by
      have h := (ENNReal.toReal_lt_toReal (p.apply_ne_top 1) ENNReal.one_ne_top).2 hp1
      rwa [ENNReal.toReal_one] at h
    have hA := one_sub_offspringGFBook p hq.1 hq.2
    rw [hfq] at hA
    by_cases hk : ∃ k, 2 ≤ k ∧ 0 < (p k).toReal
    · obtain ⟨k, hk2, hkp⟩ := hk
      have hsum := (hasSum_offspringMeanBook p hm).mul_right (1 - extinctionLimitBook p)
      have hlt2 : ∑' j : ℕ, (p j).toReal * (1 - extinctionLimitBook p ^ j) <
          ∑' j : ℕ, (j : ℝ) * (p j).toReal * (1 - extinctionLimitBook p) := by
        refine Summable.tsum_lt_tsum (i := k) (fun j ↦ ?_) ?_
          (summable_one_sub_offspringBook p hq.1 hq.2) hsum.summable
        · have := mul_le_mul_of_nonneg_left (one_sub_pow_le_book hq.1 hq.2 j)
            (ENNReal.toReal_nonneg (a := p j))
          linarith
        · have := mul_lt_mul_of_pos_left (one_sub_pow_lt_book hq.1 hlt hk2) hkp
          linarith
      rw [hsum.tsum_eq, ← hA] at hlt2
      nlinarith [mul_le_mul_of_nonneg_right hm' (sub_nonneg.2 hq.2)]
    · have hB : ∀ k, 2 ≤ k → (p k).toReal = 0 := fun k hk2 ↦
        le_antisymm (not_lt.1 fun h ↦ hk ⟨k, hk2, h⟩) ENNReal.toReal_nonneg
      have hT : ∑' j : ℕ, (p j).toReal * (1 - extinctionLimitBook p ^ j) =
          (p 1).toReal * (1 - extinctionLimitBook p) := by
        rw [tsum_eq_single 1 fun j hj ↦ ?_]
        · rw [pow_one]
        · rcases j with _ | _ | j
          · rw [pow_zero, sub_self, mul_zero]
          · exact absurd rfl hj
          · rw [hB (j + 1 + 1) (by omega), zero_mul]
      rw [hT] at hA
      nlinarith [mul_pos (sub_pos.2 hp1') (sub_pos.2 hlt)]
  · intro hm
    obtain ⟨s0, hs0, hfs0⟩ := exists_lt_of_one_lt_mean_book p hm
    have hc : ContinuousOn (fun s ↦ offspringGFBook p s - s) (Set.Icc 0 s0) :=
      ((continuousOn_offspringGFBook p).mono (Set.Icc_subset_Icc le_rfl hs0.2.le)).sub
        continuousOn_id
    have hmem : (0 : ℝ) ∈ Set.Icc (offspringGFBook p s0 - s0) (offspringGFBook p 0 - 0) :=
      ⟨by linarith, by rw [sub_zero]; exact offspringGFBook_nonneg p le_rfl⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hs0.1 hc hmem
    have h := hleast s ⟨hs.1, hs.2.trans hs0.2.le⟩ (sub_eq_zero.1 hfs)
    linarith [hs.2, hs0.2]

/-- **Definition (size-biased law).** Let `0 < m < ∞`. The size-biased law of the offspring
distribution `(p_k)` is `p̂_k = k p_k / m`, `k = 1, 2, …`.

In Lean: the law is a `PMF ℕ` with the mass `k p_k / m` at `k`, which is `0` at `k = 0`. The
proof that the masses sum to `1` is part of the definition. -/
@[book "def:brp-size-biased"]
noncomputable def sizeBiasedBook (p : PMF ℕ) (h0 : offspringMeanBook p ≠ 0)
    (htop : offspringMeanBook p ≠ ∞) : PMF ℕ :=
  ⟨fun k ↦ (k : ℝ≥0∞) * p k / offspringMeanBook p, by
    have h : ∑' k : ℕ, (k : ℝ≥0∞) * p k / offspringMeanBook p = 1 := by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel h0 htop
    rw [← h]
    exact CompleteLattice.summable.hasSum⟩

theorem sizeBiasedBook_apply (p : PMF ℕ) (h0 : offspringMeanBook p ≠ 0)
    (htop : offspringMeanBook p ≠ ∞) (k : ℕ) :
    sizeBiasedBook p h0 htop k = k * p k / offspringMeanBook p := rfl

/-- **Definition (total progeny).** The total progeny of a branching process is
`N = Z_0 + Z_1 + Z_2 + ⋯ ∈ {1, 2, …} ∪ {∞}`.

In Lean: for the sizes `Z : ℕ → ℕ` of the generations, the value in `ℕ∞` is the supremum of
the partial sums. `one_le_totalProgenyBook` shows that `N ≥ 1` when `Z_0 = 1`. -/
@[book "def:brp-progeny"]
noncomputable def totalProgenyBook (Z : ℕ → ℕ) : ℕ∞ :=
  ⨆ N : ℕ, ((∑ n ∈ range N, Z n : ℕ) : ℕ∞)

theorem one_le_totalProgenyBook {Z : ℕ → ℕ} (h : Z 0 = 1) : 1 ≤ totalProgenyBook Z :=
  le_iSup_of_le 1 (by simp [h])

end Offspring

section Cycle

/-- The partial sum `x_r + x_{r+1} + ⋯` of the first `k` terms of the cyclic shift by `r`,
with the indices taken mod `n`. -/
def cycleSumBook (x : ℕ → ℤ) (n r k : ℕ) : ℤ := ∑ j ∈ range k, x ((r + j) % n)

/-- **Lemma (cycle lemma).** Let `x_1, …, x_n` be integers with `x_i ≥ -1` and
`x_1 + ⋯ + x_n = -1`. Exactly one of the `n` cyclic shifts `(x_{r+1}, …, x_n, x_1, …, x_r)`,
`0 ≤ r < n`, has the property that its partial sums reach `-1` for the first time at `n`.

In Lean: the numbers are `x 0, …, x (n - 1)`, and the shift by `r` is
`(x r, …, x (n - 1), x 0, …, x (r - 1))`. Its partial sums are `cycleSumBook x n r k`. -/
@[book "lem:brp-cycle"]
theorem cycle_lemma_book (x : ℕ → ℤ) {n : ℕ} (hn : 0 < n) (hx : ∀ i < n, -1 ≤ x i)
    (hs : ∑ i ∈ range n, x i = -1) :
    ∃! r, r < n ∧ (∀ k, 0 < k → k < n → cycleSumBook x n r k ≠ -1) ∧
      cycleSumBook x n r n = -1 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℤ, T = fun k ↦ ∑ i ∈ range k, x (i % n) := ⟨_, rfl⟩
  have hS : ∀ r k, cycleSumBook x n r k = T (r + k) - T r := by
    intro r k
    rw [hT]
    simp only [cycleSumBook, Finset.sum_range_add]
    ring
  have hstep : ∀ k, T (k + 1) = T k + x (k % n) := by
    intro k
    rw [hT]
    exact Finset.sum_range_succ _ _
  have hTn : T n = -1 := by
    rw [hT, ← hs]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
  have hper : ∀ i, T (n + i) = T i - 1 := by
    intro i
    have h : T (n + i) = T n + ∑ j ∈ range i, x ((n + j) % n) := by
      rw [hT]
      exact Finset.sum_range_add _ _ _
    have h2 : ∑ j ∈ range i, x ((n + j) % n) = T i := by
      rw [hT]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg x (by simp)
    rw [h, h2, hTn]
    ring
  have hQP : ∀ r < n, (∀ i < r, T r < T i) → (∀ i, r < i → i < n → T r ≤ T i) →
      (∀ k, 0 < k → k < n → cycleSumBook x n r k ≠ -1) ∧ cycleSumBook x n r n = -1 := by
    intro r _ h1 h2
    refine ⟨fun k hk0 hkn ↦ ?_, ?_⟩
    · rw [hS]
      by_cases hrk : r + k < n
      · have := h2 (r + k) (by omega) hrk
        omega
      · have e : r + k = n + (r + k - n) := by omega
        have := h1 (r + k - n) (by omega)
        rw [e, hper]
        omega
    · rw [hS, Nat.add_comm, hper]
      ring
  have hPQ : ∀ r < n, (∀ k, 0 < k → k < n → cycleSumBook x n r k ≠ -1) →
      (∀ i < r, T r < T i) ∧ (∀ i, r < i → i < n → T r ≤ T i) := by
    intro r hr hP
    have hnn : ∀ k < n, 0 ≤ T (r + k) - T r := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hx' := hx ((r + k) % n) (Nat.mod_lt _ hn)
        have hne := hP (k + 1) (by omega) hk
        rw [hS] at hne
        have := ih (by omega)
        rw [← Nat.add_assoc, hstep] at hne ⊢
        omega
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · have h := hnn (n + i - r) (by omega)
      rw [show r + (n + i - r) = n + i by omega, hper] at h
      omega
    · have h := hnn (i - r) (by omega)
      rw [show r + (i - r) = i by omega] at h
      omega
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (range n) T ⟨0, Finset.mem_range.2 hn⟩
  have hex : ∃ r, r < n ∧ ∀ i < n, T r ≤ T i :=
    ⟨i0, Finset.mem_range.1 hi0, fun i hi ↦ hmin i (Finset.mem_range.2 hi)⟩
  obtain ⟨hfn, hfle⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨hfn, hQP _ hfn (fun i hi ↦ ?_) (fun i _ hi2 ↦ hfle i hi2)⟩, ?_⟩
  · have hni := Nat.find_min hex hi
    by_contra hlt
    rw [not_lt] at hlt
    exact hni ⟨by omega, fun j hj ↦ hlt.trans (hfle j hj)⟩
  · rintro r ⟨hr, hP, -⟩
    obtain ⟨h1, h2⟩ := hPQ r hr hP
    rcases lt_trichotomy r (Nat.find hex) with h | h | h
    · refine absurd ⟨hr, fun i hi ↦ ?_⟩ (Nat.find_min hex h)
      rcases lt_trichotomy i r with hir | hir | hir
      · exact (h1 i hir).le
      · rw [hir]
      · exact h2 i hir hi
    · exact h
    · have := h1 _ h
      have := hfle r hr
      omega

end Cycle

section Multitype

/-- The law of the sum of two independent random vectors with the laws `μ` and `ν`. -/
noncomputable def pmfConvBook {d : ℕ} (μ ν : PMF (Fin d → ℕ)) : PMF (Fin d → ℕ) :=
  μ.bind fun a ↦ PMF.map (a + ·) ν

/-- The law of the sum of `k` independent random vectors with the law `μ`. -/
noncomputable def pmfPowBook {d : ℕ} (μ : PMF (Fin d → ℕ)) : ℕ → PMF (Fin d → ℕ)
  | 0 => PMF.pure 0
  | k + 1 => pmfConvBook μ (pmfPowBook μ k)

theorem pmfConvBook_pure_zero {d : ℕ} (ν : PMF (Fin d → ℕ)) :
    pmfConvBook (PMF.pure 0) ν = ν := by
  rw [pmfConvBook, PMF.pure_bind]
  simp only [zero_add]
  exact PMF.map_id ν

/-- **Definition (multitype branching process).** A multitype branching process with the types
`1, …, d` has for each type `i` a law of a random vector `ξ^{(i)} = (ξ^{(i)}_1, …, ξ^{(i)}_d)`
of nonnegative integers. An individual of type `i` has `ξ^{(i)}_j` children of type `j`,
independently of all other individuals. The row vector `Z_n ∈ {0, 1, …}^d` counts the members
of each type in generation `n`. The mean matrix `M` has the entries `M_{ij} = E[ξ^{(i)}_j]`,
which we assume to be finite.

In Lean: the types are `Fin d`, and `law i` is the law of `ξ^{(i)}`. The field `mean_ne_top`
says that the means are finite, and `meanMatrixBook` is `M`. Given `Z_n = z`, the law of
`Z_{n+1}` is `nextLawBook z`, the law of the sum of independent vectors, `z i` of them with
the law `law i` for each type `i`. `nextLawBook_zero` shows that `0` stays `0`. -/
@[book "def:brp-multitype"]
structure MultitypeBook (d : ℕ) where
  /-- The law of the vector of children of an individual of type `i`. -/
  law : Fin d → PMF (Fin d → ℕ)
  /-- The means are finite. -/
  mean_ne_top : ∀ i j, ∑' v : Fin d → ℕ, (v j : ℝ≥0∞) * law i v ≠ ∞

namespace MultitypeBook

variable {d : ℕ}

/-- The mean matrix `M_{ij} = E[ξ^{(i)}_j]`. -/
noncomputable def meanMatrixBook (B : MultitypeBook d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (∑' v : Fin d → ℕ, (v j : ℝ≥0∞) * B.law i v).toReal

/-- The law of the next generation, given that the generation has `z i` members of type `i`. -/
noncomputable def nextLawBook (B : MultitypeBook d) (z : Fin d → ℕ) : PMF (Fin d → ℕ) :=
  (List.finRange d).foldr (fun i acc ↦ pmfConvBook (pmfPowBook (B.law i) (z i)) acc)
    (PMF.pure 0)

theorem nextLawBook_zero (B : MultitypeBook d) : B.nextLawBook 0 = PMF.pure 0 := by
  have h : ∀ l : List (Fin d), l.foldr (fun i acc ↦
      pmfConvBook (pmfPowBook (B.law i) ((0 : Fin d → ℕ) i)) acc) (PMF.pure 0) = PMF.pure 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, ih]
      exact pmfConvBook_pure_zero _
  exact h _

end MultitypeBook

end Multitype

section ReedFrost

/-- The probability `1 - (1 - p)^i` that a susceptible person is infected by at least one of
`i` infective people. -/
noncomputable def reedFrostHitBook (p : ℝ) (i : ℕ) : ℝ := 1 - (1 - p) ^ i

/-- **Definition (Reed-Frost model).** Let `n ≥ 1` and `0 ≤ p ≤ 1`. In the Reed-Frost model
generation 0 consists of one infective person, and `n` other people are susceptible. Each
infective person infects each susceptible person with probability `p`, independently of all
other pairs. The newly infected people are the infective people of the next generation, and
those of the old generation are immune. The epidemic ends when a generation has no infective
people. Its final size `T` is the number of people infected in all, with the first one.

In Lean: the state of a generation is the pair `(s, i)` of the numbers of susceptible and
infective people, and the first state is `(n, 1)`. Given the state, the number `j` of newly
infected people has the binomial law `reedFrostStepBook p s i j`, with the probability
`1 - (1 - p)^i` for each susceptible person, and the next state is `(s - j, j)`.
`reedFrostStepBook_sum` shows that the masses sum to `1`. The final size is `n + 1 - s` at
the first state with `i = 0`. -/
@[book "def:brp-reed-frost"]
noncomputable def reedFrostStepBook (p : ℝ) (s i j : ℕ) : ℝ :=
  s.choose j * reedFrostHitBook p i ^ j * (1 - reedFrostHitBook p i) ^ (s - j)

theorem reedFrostStepBook_sum (p : ℝ) (s i : ℕ) :
    ∑ j ∈ range (s + 1), reedFrostStepBook p s i j = 1 := by
  have h := (add_pow (reedFrostHitBook p i) (1 - reedFrostHitBook p i) s).symm
  have h1 : reedFrostHitBook p i + (1 - reedFrostHitBook p i) = 1 := by ring
  rw [h1, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [reedFrostStepBook]; ring

/-- The loop of `ReedFrost`: `s` people are susceptible and `i` are infective in generation
`g`, and the person `k` is infected in this generation if `u g k < 1 - (1 - p)^i`. The value is
the number of susceptible people at the end. -/
noncomputable def reedFrostLoopBook (p : ℝ) (u : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, s, _ => s
  | fuel + 1, g, s, i =>
    if i = 0 then s else
      reedFrostLoopBook p u fuel (g + 1)
        (s - ((range s).filter fun k ↦ u g k < reedFrostHitBook p i).card)
        ((range s).filter fun k ↦ u g k < reedFrostHitBook p i).card

/-- **Algorithm (final size of an epidemic).** `ReedFrost` simulates an epidemic from one
infective and `n` susceptibles. It returns the final size, which counts the first infective.

In Lean: the uniform numbers of `rng` are given as `u g k`, for the generation `g` and the
susceptible person `k`. The loop runs for at most `n + 1` generations. `reedFrostBook_spec`
shows that the final size is between `1` and `n + 1`. This is partial: the fact that `n + 1`
generations are enough for the loop to end is not proved. -/
@[book "alg:brp-reed-frost"]
noncomputable def reedFrostBook (n : ℕ) (p : ℝ) (u : ℕ → ℕ → ℝ) : ℕ :=
  n + 1 - reedFrostLoopBook p u (n + 1) 0 n 1

theorem reedFrostLoopBook_le (p : ℝ) (u : ℕ → ℕ → ℝ) :
    ∀ fuel g s i, reedFrostLoopBook p u fuel g s i ≤ s
  | 0, _, _, _ => le_rfl
  | fuel + 1, g, s, i => by
    rw [reedFrostLoopBook]
    split_ifs
    · exact le_rfl
    · exact (reedFrostLoopBook_le p u fuel _ _ _).trans (Nat.sub_le _ _)

theorem reedFrostBook_spec (n : ℕ) (p : ℝ) (u : ℕ → ℕ → ℝ) :
    1 ≤ reedFrostBook n p u ∧ reedFrostBook n p u ≤ n + 1 := by
  have h := reedFrostLoopBook_le p u (n + 1) 0 n 1
  rw [reedFrostBook]
  omega

/-- **Definition (basic reproduction number).** The basic reproduction number `R_0` is the
mean number of people that one infective person infects when all others are susceptible. In
the Reed-Frost model `R_0 = n p`.

In Lean: the value is `n p`. This is partial: the fact that `n p` is the mean of the binomial
law of the number of people that the first person infects is not proved. -/
@[book "def:brp-reproduction"]
noncomputable def reproductionNumberBook (n : ℕ) (p : ℝ) : ℝ := n * p

end ReedFrost

end Math3.P4
