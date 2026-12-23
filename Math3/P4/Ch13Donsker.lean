/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Math3.Core

/-!
# P4 Chapter 13: The invariance principle of Donsker

This module states the results of Chapter 13 of the handbook volume P4 that Lean and Mathlib
can state and prove now:

* The rescaled walk as a polygon in `C[0, 1]`, and the program `Rescale`.
* Close random elements have the same limit in law.
* The modulus of continuity and laws with a uniformly small modulus.
* The bound of the modulus by the oscillations on blocks.
* The three functionals of a polygon of the program `Functionals`.
* The weights of the pairs of the program `Pair`.

Not stated here: the criterion of tightness in `C[0, 1]`, tightness and the finite-dimensional
laws, the convergence at finitely many times, the maximum of a block, the invariance principle
of Donsker, the limits of functionals, the maximum of a walk, the time above zero of the simple
walk, the arcsine laws, the embedding of Skorokhod, the proof of Donsker by embedding, the law
of the iterated logarithm of Hartman and Wintner, and the uniform empirical process.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory Filter Topology Real

section Polygon

/-- The hat function `max(0, 1 - |x|)`. -/
noncomputable def hatBook (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

theorem continuous_hatBook : Continuous hatBook :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem hatBook_zero : hatBook 0 = 1 := by
  simp [hatBook]

theorem hatBook_eq_zero {x : ℝ} (h : 1 ≤ |x|) : hatBook x = 0 :=
  max_eq_left (by linarith)

theorem hatBook_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : hatBook x = 1 - x := by
  rw [hatBook, abs_of_nonneg h0]
  exact max_eq_right (by linarith)

theorem hatBook_of_nonpos {x : ℝ} (h0 : x ≤ 0) (h1 : -1 ≤ x) : hatBook x = 1 + x := by
  rw [hatBook, abs_of_nonpos h0, max_eq_right (by linarith)]
  ring

/-- The polygon in `C[0, 1]` with the value `v k` at `k/n` for `k = 0, …, n`, linear on each
interval `[k/n, (k+1)/n]`. It is a sum of hat functions. -/
noncomputable def polygonBook (v : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) where
  toFun t := ∑ k ∈ range (n + 1), v k * hatBook (n * (t : ℝ) - k)
  continuous_toFun := continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_hatBook.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem one_le_abs_natCast_sub {j k : ℕ} (h : j ≠ k) : 1 ≤ |(k : ℝ) - j| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith

theorem polygonBook_grid (v : ℕ → ℝ) {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) (t : unitInterval)
    (ht : (t : ℝ) = k / n) : polygonBook v n t = v k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : (n : ℝ) * (t : ℝ) = k := by
    rw [ht]
    field_simp
  simp only [polygonBook, ContinuousMap.coe_mk]
  rw [Finset.sum_eq_single k]
  · rw [e, sub_self, hatBook_zero, mul_one]
  · intro j _ hj
    rw [e, hatBook_eq_zero (one_le_abs_natCast_sub hj), mul_zero]
  · intro h
    simp only [Finset.mem_range] at h
    omega

theorem polygonBook_linear (v : ℕ → ℝ) {n k : ℕ} (hk : k < n) (t : unitInterval)
    (h1 : (k : ℝ) ≤ n * t) (h2 : n * (t : ℝ) ≤ k + 1) :
    polygonBook v n t = v k + (n * t - k) * (v (k + 1) - v k) := by
  simp only [polygonBook, ContinuousMap.coe_mk]
  rw [Finset.sum_eq_add k (k + 1) (by omega)]
  · have ha : hatBook (n * t - k) = 1 - (n * t - k) := hatBook_of_nonneg (by linarith) (by linarith)
    have hb : hatBook (n * t - (k + 1)) = 1 + (n * t - (k + 1)) :=
      hatBook_of_nonpos (by linarith) (by linarith)
    push_cast
    rw [ha, hb]
    ring
  · intro j _ hj
    rw [hatBook_eq_zero, mul_zero]
    rcases Nat.lt_or_gt_of_ne hj.1 with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
    · have : (k : ℝ) + 2 ≤ j := by
        have : k + 2 ≤ j := by omega
        exact_mod_cast this
      exact le_abs.2 (Or.inr (by linarith))
  · intro h
    simp only [Finset.mem_range] at h
    omega
  · intro h
    simp only [Finset.mem_range] at h
    omega

/-- The walk `S_k = ξ_0 + ⋯ + ξ_{k-1}` of the steps `ξ`. -/
def donskerWalkBook (ξ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ξ i

/-- **Definition (rescaled walk).** Let `ξ_1, ξ_2, …` be i.i.d. with the mean `0` and the
variance `σ^2 ∈ (0, ∞)`, and let `S_k = ξ_1 + ⋯ + ξ_k`, `S_0 = 0`. The rescaled walk `W̃_n` is
the continuous function on `[0, 1]` with `W̃_n(k/n) = S_k/(σ√n)` for `k = 0, 1, …, n`, that is
linear on each interval `[(k-1)/n, k/n]`.

In Lean: the steps are any real numbers `ξ_0, ξ_1, …`, and `W̃_n` is the polygon
`polygonBook` of the values `S_k/(σ√n)`, an element of `C(unitInterval, ℝ)`. The lemmas
`polygonBook_grid` and `polygonBook_linear` give its values at the times `k/n` and its linear
form on each interval. -/
@[book "def:dnsk-rescaled-walk"]
noncomputable def rescaledWalkBook (ξ : ℕ → ℝ) (σ : ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  polygonBook (fun k ↦ donskerWalkBook ξ k / (σ * √n)) n

theorem rescaledWalkBook_grid (ξ : ℕ → ℝ) (σ : ℝ) {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n)
    (t : unitInterval) (ht : (t : ℝ) = k / n) :
    rescaledWalkBook ξ σ n t = donskerWalkBook ξ k / (σ * √n) :=
  polygonBook_grid _ hn hk t ht

/-- **Algorithm (rescaling a walk).** The program `Rescale` returns the values at the times
`k/n`, `k = 0, …, n`, of the rescaled walk with the given `n` steps. Between these times the
path is linear.

In Lean: the running sums are `List.scanl`, and the lemmas `length_rescaleBook` and
`getElem_rescaleBook` show that the list has `n + 1` values and that the value `k` is
`(ξ_0 + ⋯ + ξ_{k-1})/(σ√n)`. -/
@[book "alg:dnsk-rescale"]
noncomputable def rescaleBook (steps : List ℝ) (σ : ℝ) : List ℝ :=
  (steps.scanl (· + ·) 0).map (· / (σ * √steps.length))

theorem length_rescaleBook (steps : List ℝ) (σ : ℝ) :
    (rescaleBook steps σ).length = steps.length + 1 := by
  simp [rescaleBook]

theorem getElem_rescaleBook (steps : List ℝ) (σ : ℝ) {k : ℕ}
    (h : k < (rescaleBook steps σ).length) :
    (rescaleBook steps σ)[k] = (steps.take k).sum / (σ * √steps.length) := by
  simp only [rescaleBook, List.getElem_map, List.getElem_scanl, List.sum_eq_foldl]

end Polygon

section Close

variable {E Ω Ω' : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {m : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **Lemma (close random elements have the same limit).** Let `X_n` and `Y_n` be random
elements of a separable metric space `(M, d)` on one probability space for each `n`. If
`X_n ⇒ X` and `d(X_n, Y_n) → 0` in probability, then `Y_n ⇒ X`.

In Lean: this is `tendstoInDistribution_of_tendstoInMeasure_sub` of Mathlib. This is partial:
the space is a seminormed group with a countable base and its Borel sets, such as `C[0, 1]`,
and not any separable metric space; the distance is `‖Y_n - X_n‖`, and `Y_n` is almost
everywhere measurable. -/
@[book "lem:dnsk-close"]
theorem dnsk_close_book {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ μ) μ')
    (hXY : TendstoInMeasure μ (Y - X) atTop 0) (hY : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution Y atTop Z (fun _ ↦ μ) μ' :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ hXY hY

end Close

section Modulus

/-- The modulus of continuity `ω_x(δ) = sup {|x(s) - x(u)| : s, u ∈ [0, 1], |s - u| ≤ δ}`. -/
noncomputable def modulusBook (x : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ⨆ s ∈ Set.Icc (0 : ℝ) 1, ⨆ u ∈ Set.Icc (0 : ℝ) 1, ⨆ (_ : |s - u| ≤ δ), |x s - x u|

/-- **Definition (uniformly small modulus).** Let `μ_1, μ_2, …` be laws on `C[0, 1]`. They have
a uniformly small modulus if for each `ε > 0`,
`lim_{δ → 0} limsup_{n → ∞} μ_n {x : ω_x(δ) ≥ ε} = 0`.

In Lean: the laws are measures on `C(unitInterval, ℝ)` for a given measurable structure, the
modulus is `modulusBook` of the extension of `x` to `ℝ`, and `δ → 0` is `δ → 0` with `δ > 0`. -/
@[book "def:dnsk-modulus-tight"]
def HasSmallModulusBook {_ : MeasurableSpace C(unitInterval, ℝ)}
    (μ : ℕ → Measure C(unitInterval, ℝ)) : Prop :=
  ∀ ε > 0, Tendsto (fun δ ↦ limsup (fun n ↦ μ n
    {x | ε ≤ modulusBook (Set.IccExtend (by norm_num : (0 : ℝ) ≤ 1) x) δ}) atTop)
    (𝓝[>] 0) (𝓝 0)

variable {x : ℝ → ℝ} {t : ℕ → ℝ} {r : ℕ} {δ M : ℝ}

theorem dnsk_blocks_pair (ht0 : t 0 = 0) (htr : t r = 1)
    (hgap : ∀ j, j + 1 < r → δ ≤ t (j + 1) - t j)
    (hM : ∀ j < r, ∀ s, t j ≤ s → s ≤ t (j + 1) → |x s - x (t j)| ≤ M)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hsu : s ≤ u)
    (hd : u - s ≤ δ) : |x s - x u| ≤ 3 * M := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [ht0] at htr
    exact zero_ne_one htr
  set j := Nat.findGreatest (fun j ↦ t j ≤ s) (r - 1) with hj
  have hjs : t j ≤ s :=
    Nat.findGreatest_spec (P := fun j ↦ t j ≤ s) (Nat.zero_le _) (by simpa [ht0] using hs.1)
  have hjr : j < r := by
    have := Nat.findGreatest_le (P := fun j ↦ t j ≤ s) (r - 1)
    omega
  have hsj : s ≤ t (j + 1) := by
    by_cases h : j + 1 ≤ r - 1
    · exact (not_le.1 (Nat.findGreatest_is_greatest (P := fun j ↦ t j ≤ s)
        (Nat.lt_succ_self _) h)).le
    · have e : j + 1 = r := by omega
      rw [e, htr]
      exact hs.2
  have h1 := abs_le.1 (hM j hjr s hjs hsj)
  by_cases hu1 : u ≤ t (j + 1)
  · have h2 := abs_le.1 (hM j hjr u (hjs.trans hsu) hu1)
    rw [abs_le]
    constructor <;> linarith
  · push Not at hu1
    have hj1 : j + 1 < r := by
      by_contra h
      have e : j + 1 = r := by omega
      rw [e, htr] at hu1
      linarith [hu.2]
    have hu2 : u ≤ t (j + 1 + 1) := by
      by_cases h : j + 1 + 1 < r
      · have := hgap (j + 1) h
        linarith
      · have e : j + 1 + 1 = r := by omega
        rw [e, htr]
        exact hu.2
    have h2 := abs_le.1 (hM (j + 1) hj1 u hu1.le hu2)
    have h3 := abs_le.1 (hM j hjr (t (j + 1)) (hjs.trans hsj) le_rfl)
    rw [abs_le]
    constructor <;> linarith

/-- **Lemma (pairs and blocks).** Let `0 = t_0 < t_1 < ⋯ < t_r = 1` with `t_j - t_{j-1} ≥ δ`
for all `j < r`. Then for each `x ∈ C[0, 1]`,
`ω_x(δ) ≤ 3 max_{1 ≤ j ≤ r} max_{t_{j-1} ≤ s ≤ t_j} |x(s) - x(t_{j-1})|`.

In Lean: the blocks are `[t_j, t_{j+1}]` for `j < r`, and the gap condition is asked for the
blocks `j + 1 < r`. The function `x` is any real function, and `M` is any bound of the
oscillations `|x(s) - x(t_j)|` on the blocks, so the bound holds with `M` the maximum. The
order of the `t_j` follows from the other conditions where it is needed. -/
@[book "lem:dnsk-blocks"]
theorem dnsk_blocks_book (hδ : 0 ≤ δ) (ht0 : t 0 = 0) (htr : t r = 1)
    (hgap : ∀ j, j + 1 < r → δ ≤ t (j + 1) - t j)
    (hM : ∀ j < r, ∀ s, t j ≤ s → s ≤ t (j + 1) → |x s - x (t j)| ≤ M) :
    modulusBook x δ ≤ 3 * M := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h3 : 0 ≤ 3 * M := by
    have := dnsk_blocks_pair ht0 htr hgap hM h0 h0 le_rfl (by linarith)
    simpa using this
  refine Real.iSup_le (fun s ↦ Real.iSup_le (fun hs ↦ Real.iSup_le (fun u ↦ Real.iSup_le
    (fun hu ↦ Real.iSup_le (fun hd ↦ ?_) h3) h3) h3) h3) h3
  have hd' := abs_le.1 hd
  rcases le_total s u with h | h
  · exact dnsk_blocks_pair ht0 htr hgap hM hs hu h (by linarith [hd'.1])
  · rw [abs_sub_comm]
    exact dnsk_blocks_pair ht0 htr hgap hM hu hs h (by linarith [hd'.2])

end Modulus

section Functionals

/-- The share of the edge from `x` to `y` that lies above `0`. -/
noncomputable def shareBook (x y : ℝ) : ℝ :=
  if x ≠ y then (max y 0 - max x 0) / (y - x) else if 0 < x then 1 else 0

/-- The update of the last zero at the edge `k` from `x` to `y`. -/
noncomputable def lastStepBook (last : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  if y = 0 then k else if x * y < 0 then (k - 1 : ℝ) + x / (x - y) else last

/-- **Algorithm (three functionals of a polygon).** The program `Functionals` returns the
maximum, the time spent above `0` and the last zero of the path that joins the values `w[k]` at
the times `k/n` by lines.

In Lean: `w` is a list of `n + 1` values, and the three results are the maximum (with the start
value `0`), the sum of the shares of the edges above `0` divided by `n`, and the last zero
divided by `n`. The lemma `functionalsBook_positive_mem` shows that the time above `0` lies in
`[0, 1]`. -/
@[book "alg:dnsk-functionals"]
noncomputable def functionalsBook (w : List ℝ) : ℝ × ℝ × ℝ :=
  ((List.range (w.length - 1)).foldl (fun a k ↦ max a (w.getD (k + 1) 0)) 0,
   (∑ k ∈ range (w.length - 1), shareBook (w.getD k 0) (w.getD (k + 1) 0)) / (w.length - 1 : ℕ),
   (List.range (w.length - 1)).foldl
      (fun a k ↦ lastStepBook a (k + 1) (w.getD k 0) (w.getD (k + 1) 0)) 0 / (w.length - 1 : ℕ))

theorem max_sub_max_le_book {x y : ℝ} (h : x ≤ y) :
    0 ≤ max y 0 - max x 0 ∧ max y 0 - max x 0 ≤ y - x := by
  constructor
  · linarith [max_le_max h (le_refl (0 : ℝ))]
  · rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, max_eq_right (h.trans hy)]
      linarith
    · rw [max_eq_left hy]
      linarith [le_max_left x 0, le_max_right x 0]

theorem shareBook_mem (x y : ℝ) : shareBook x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shareBook
  split_ifs with h1 h2
  · rcases lt_or_gt_of_ne h1 with h | h
    · obtain ⟨a, b⟩ := max_sub_max_le_book h.le
      exact ⟨div_nonneg a (by linarith), (div_le_one (by linarith)).2 b⟩
    · obtain ⟨a, b⟩ := max_sub_max_le_book h.le
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact ⟨div_nonneg a (by linarith), (div_le_one (by linarith)).2 b⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem functionalsBook_positive_mem (w : List ℝ) :
    (functionalsBook w).2.1 ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [functionalsBook]
  set n := w.length - 1
  have h0 : 0 ≤ ∑ k ∈ range n, shareBook (w.getD k 0) (w.getD (k + 1) 0) :=
    Finset.sum_nonneg fun k _ ↦ (shareBook_mem _ _).1
  have h1 : ∑ k ∈ range n, shareBook (w.getD k 0) (w.getD (k + 1) 0) ≤ n := by
    calc ∑ k ∈ range n, shareBook (w.getD k 0) (w.getD (k + 1) 0) ≤ ∑ _k ∈ range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (shareBook_mem _ _).2
      _ = n := by simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨div_nonneg h0 hn'.le, (div_le_one hn').2 h1⟩

end Functionals

section Embed

/-- The constant `c = ∑_i p_i max(x_i, 0)` of the program `Pair`. -/
noncomputable def embedConstBook (m : ℕ) (x p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, p i * max (x i) 0

/-- **Algorithm (embedding a law with finitely many values).** The program `Pair` draws the two
levels `u = x_i < 0 < v = x_j` with the probability `p_i p_j (x_j - x_i)/c`, where
`c = ∑_i p_i max(x_i, 0)`, and returns `0, 0` with the probability of the value `0`. The program
`Embed` follows the path until it leaves `(u, v)`, with the test of `alg:ctm-exit`.

In Lean: for a law with the values `x_0, …, x_{m-1}`, the probabilities `p_i` with the sum `1`
and the mean `0`, and `c > 0`, the weights of the pairs sum to `1 - p(0)`, so the program
`Pair` uses a probability law. This is partial: only this identity of the weights is proved,
and the embedding and the loop of `Embed` are not stated. -/
@[book "alg:dnsk-embed"]
theorem dnsk_embed_book (m : ℕ) (x p : ℕ → ℝ) (hp : ∑ i ∈ range m, p i = 1)
    (hmean : ∑ i ∈ range m, p i * x i = 0) (hc : 0 < embedConstBook m x p) :
    ∑ i ∈ range m, ∑ j ∈ range m, (if x i < 0 ∧ 0 < x j then
      p i * p j * (x j - x i) / embedConstBook m x p else 0) =
      1 - ∑ i ∈ range m with x i = 0, p i := by
  set c := embedConstBook m x p with hcdef
  have hterm : ∀ i j, (if x i < 0 ∧ 0 < x j then p i * p j * (x j - x i) / c else 0) =
      ((if x i < 0 then p i else 0) * ((if 0 < x j then p j else 0) * x j) -
        (if x i < 0 then p i else 0) * x i * (if 0 < x j then p j else 0)) / c := by
    intro i j
    split_ifs <;> first | (exfalso; tauto) | ring1
  have hb : ∑ j ∈ range m, (if 0 < x j then p j else 0) * x j = c := by
    rw [hcdef, embedConstBook]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.1 h), mul_zero, zero_mul]
  have ha : ∑ i ∈ range m, (if x i < 0 then p i else 0) * x i = -c := by
    have e : ∀ i, (if x i < 0 then p i else 0) * x i =
        p i * x i - (if 0 < x i then p i else 0) * x i := by
      intro i
      rcases lt_trichotomy (x i) 0 with h | h | h
      · simp [h, h.asymm]
      · simp [h]
      · simp [h, h.asymm]
    rw [Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_sub_distrib, hmean, hb]
    ring
  have hz : ∑ i ∈ range m, (if x i < 0 then p i else 0) +
      ∑ i ∈ range m, (if 0 < x i then p i else 0) = 1 - ∑ i ∈ range m with x i = 0, p i := by
    rw [Finset.sum_filter, ← hp, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (x i) 0 with h | h | h
    · simp [h, h.asymm, h.ne]
    · simp [h]
    · simp [h, h.asymm, h.ne']
  have key : ∀ i, ∑ j ∈ range m, ((if x i < 0 then p i else 0) *
      ((if 0 < x j then p j else 0) * x j) -
        (if x i < 0 then p i else 0) * x i * (if 0 < x j then p j else 0)) / c =
      (if x i < 0 then p i else 0) - (if x i < 0 then p i else 0) * x i *
        (∑ j ∈ range m, (if 0 < x j then p j else 0)) / c := by
    intro i
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb, sub_div,
      mul_div_cancel_right₀ _ hc.ne']
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j,
    Finset.sum_congr rfl fun i _ ↦ key i, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ha, ← hz, neg_mul, neg_div, mul_div_cancel_left₀ _ hc.ne', sub_neg_eq_add]

end Embed

end Math3.P4
