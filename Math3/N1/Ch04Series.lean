/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.OrderIsoNat
import Math3.Core

/-!
# N1 Chapter 4: Series of numbers

This module states and proves the results of Chapter 4 of the volume N1.

* A series is given by its terms `a : ℕ → ℝ`, numbered from 0. Its partial sums are
  `∑ k ∈ Finset.range n, a k`, and it converges with the sum `L` when the partial sums tend to
  `L` in the sense of Mathlib's `Filter.Tendsto`. This is the convergence of the book, which is
  weaker than Mathlib's unconditional `HasSum`; for terms `≥ 0` the two agree.
* The geometric series, sums and multiples, tails, the terms of a convergent series, the
  harmonic series and the Cauchy criterion.
* Series with terms `≥ 0`: bounded partial sums, the comparison test, the limit comparison test,
  the Cauchy condensation test and the `p`-series.
* The ratio test and the root test, with examples where they do not decide.
* The alternating series test with the bound of the error.
* Absolute and conditional convergence, rearrangements, and Riemann's rearrangement theorem,
  proved by the greedy construction of the book.
* The Cauchy product of two absolutely convergent series.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Finset Topology

/-! ### Series and partial sums -/

/-- The `n`-th partial sum of the series `∑ aₙ` is the finite sum
`sₙ = a₁ + a₂ + ⋯ + aₙ = ∑_{k=1}^{n} a_k`.

In Lean: the terms are numbered from 0, so `seriesPartialSum a n = a 0 + ⋯ + a (n - 1)` is the
sum of the first `n` terms, and `seriesPartialSum a 0 = 0`. -/
@[book "def:partial-sum"]
def seriesPartialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, a k

/-- Let `(aₙ)` be a sequence of real numbers. The series with the terms `aₙ` is the pair made of
this sequence and the sequence of its partial sums. We write it as `∑_{n=1}^∞ aₙ` or
`a₁ + a₂ + a₃ + ⋯`.

In Lean: the terms are numbered from 0. -/
@[book "def:series"]
def seriesOf (a : ℕ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (a, seriesPartialSum a)

/-- The series `∑ aₙ` is a convergent series, or converges, when its sequence of partial sums
`(sₙ)` converges. A series that does not converge diverges. -/
@[book "def:series-converges"]
def SeriesConverges (a : ℕ → ℝ) : Prop :=
  ∃ L, Tendsto (seriesPartialSum a) atTop (𝓝 L)

/-- The limit `L = lim sₙ` of the partial sums is the sum of the series, and we write
`∑ aₙ = L`.

In Lean: the partial sums tend to `L`. This is weaker than Mathlib's `HasSum a L`, which asks
for unconditional convergence. -/
@[book "def:series-converges"]
def SeriesHasSum (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (seriesPartialSum a) atTop (𝓝 L)

/-- If `sₙ → ∞`, the series diverges to `∞`, and we write `∑ aₙ = ∞`. -/
@[book "def:series-converges"]
def SeriesDivergesToInfinity (a : ℕ → ℝ) : Prop :=
  Tendsto (seriesPartialSum a) atTop atTop

theorem seriesConverges_iff_exists (a : ℕ → ℝ) : SeriesConverges a ↔ ∃ L, SeriesHasSum a L :=
  Iff.rfl

theorem seriesHasSum_unique {a : ℕ → ℝ} {L M : ℝ} (hL : SeriesHasSum a L)
    (hM : SeriesHasSum a M) : L = M :=
  tendsto_nhds_unique hL hM

/-- A sum in the sense of Mathlib's `HasSum` is a sum of the series. -/
theorem seriesHasSum_of_hasSum {a : ℕ → ℝ} {L : ℝ} (h : HasSum a L) : SeriesHasSum a L :=
  h.tendsto_sum_nat

theorem seriesConverges_of_summable {a : ℕ → ℝ} (h : Summable a) : SeriesConverges a :=
  ⟨_, h.hasSum.tendsto_sum_nat⟩

/-- For terms `≥ 0`, the sum of the book is Mathlib's `HasSum`. -/
theorem seriesHasSum_iff_hasSum_of_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (L : ℝ) :
    SeriesHasSum a L ↔ HasSum a L :=
  (hasSum_iff_tendsto_nat_of_nonneg ha L).symm

/-- For terms `≥ 0`, a series converges exactly when it is `Summable` in Mathlib. -/
theorem seriesConverges_iff_summable_of_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    SeriesConverges a ↔ Summable a :=
  ⟨fun ⟨L, hL⟩ => ((seriesHasSum_iff_hasSum_of_nonneg ha L).mp hL).summable,
    seriesConverges_of_summable⟩

/-- The terms of a convergent series tend to 0. -/
theorem series_tendsto_zero_of_converges {a : ℕ → ℝ} (h : SeriesConverges a) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := h
  have h1 : Tendsto (fun n => seriesPartialSum a (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have h2 := h1.sub hL
  rw [sub_self] at h2
  refine h2.congr fun n => ?_
  simp [seriesPartialSum, sum_range_succ]

/-- The constant series `1 + 1 + 1 + ⋯` diverges. -/
theorem series_const_one_not_converges : ¬SeriesConverges fun _ => (1 : ℝ) := by
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (series_tendsto_zero_of_converges h))

/-- The geometric series. Let `r` be a real number. If `|r| < 1`, the geometric series converges
and `∑_{n=0}^∞ rⁿ = 1/(1 - r)`. If `|r| ≥ 1`, the geometric series diverges. -/
@[book "prop:ser-geometric"]
theorem series_geometric (r : ℝ) :
    (|r| < 1 → SeriesHasSum (fun n => r ^ n) (1 / (1 - r))) ∧
      (1 ≤ |r| → ¬SeriesConverges fun n => r ^ n) := by
  refine ⟨fun h => ?_, fun h hc => ?_⟩
  · rw [one_div]
    exact seriesHasSum_of_hasSum (hasSum_geometric_of_abs_lt_one h)
  · have h0 := (series_tendsto_zero_of_converges hc).abs
    rw [abs_zero] at h0
    obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds one_pos)).exists
    rw [abs_pow] at hn
    exact absurd (one_le_pow₀ h) (not_le.mpr hn)

/-- Sums and multiples of series. Let `∑ aₙ = A` and `∑ bₙ = B` be convergent series, and let `c`
be a real number. Then `∑ (aₙ + bₙ)` and `∑ c aₙ` converge, with `∑ (aₙ + bₙ) = A + B` and
`∑ c aₙ = c A`. -/
@[book "prop:ser-linear"]
theorem series_linear {a b : ℕ → ℝ} {A B : ℝ} (ha : SeriesHasSum a A) (hb : SeriesHasSum b B)
    (c : ℝ) :
    SeriesHasSum (fun n => a n + b n) (A + B) ∧ SeriesHasSum (fun n => c * a n) (c * A) := by
  constructor
  · refine (ha.add hb).congr fun n => ?_
    simp [seriesPartialSum, sum_add_distrib]
  · refine (ha.const_mul c).congr fun n => ?_
    simp [seriesPartialSum, mul_sum]

theorem seriesPartialSum_add (a : ℕ → ℝ) (N n : ℕ) :
    seriesPartialSum a (n + N) =
      seriesPartialSum a N + seriesPartialSum (fun k => a (k + N)) n := by
  simp only [seriesPartialSum]
  rw [add_comm n N, sum_range_add]
  congr 1
  exact sum_congr rfl fun k _ => by rw [add_comm]

/-- The tail after the first `N` terms has the sum `T` exactly when the series has the sum
`s_N + T`. -/
theorem seriesHasSum_tail_iff (a : ℕ → ℝ) (N : ℕ) (T : ℝ) :
    SeriesHasSum (fun n => a (n + N)) T ↔ SeriesHasSum a (seriesPartialSum a N + T) := by
  unfold SeriesHasSum
  rw [← tendsto_add_atTop_iff_nat (f := seriesPartialSum a) N]
  simp_rw [seriesPartialSum_add]
  constructor
  · intro h
    exact tendsto_const_nhds.add h
  · intro h
    have := h.sub (tendsto_const_nhds (x := seriesPartialSum a N))
    simpa using this

/-- A series and its tails. Let `N ≥ 1`. The series `∑_{n=1}^∞ aₙ` converges exactly when the
tail `∑_{n=N+1}^∞ aₙ` converges, and then
`∑_{n=1}^∞ aₙ = (a₁ + ⋯ + a_N) + ∑_{n=N+1}^∞ aₙ`. In particular, the tails of a convergent series
tend to 0 as `N → ∞`.

In Lean: the terms are numbered from 0, so the tail after the first `N` terms is
`fun n => a (n + N)`, and the statement holds for each `N`. The last part says that if `r N` is
the sum of the tail after `N` terms for each `N`, then `r N → 0`. -/
@[book "prop:ser-tail"]
theorem series_tail (a : ℕ → ℝ) (N : ℕ) :
    (SeriesConverges a ↔ SeriesConverges fun n => a (n + N)) ∧
      (∀ L T, SeriesHasSum a L → SeriesHasSum (fun n => a (n + N)) T →
        L = seriesPartialSum a N + T) ∧
      (∀ L, SeriesHasSum a L → ∀ r : ℕ → ℝ, (∀ M, SeriesHasSum (fun n => a (n + M)) (r M)) →
        Tendsto r atTop (𝓝 0)) := by
  refine ⟨⟨fun ⟨L, hL⟩ => ⟨L - seriesPartialSum a N, (seriesHasSum_tail_iff a N _).mpr ?_⟩,
    fun ⟨T, hT⟩ => ⟨_, (seriesHasSum_tail_iff a N T).mp hT⟩⟩,
    fun L T hL hT => seriesHasSum_unique hL ((seriesHasSum_tail_iff a N T).mp hT),
    fun L hL r hr => ?_⟩
  · have h : seriesPartialSum a N + (L - seriesPartialSum a N) = L := by ring
    rw [h]
    exact hL
  · have hr' : r = fun M => L - seriesPartialSum a M := by
      funext M
      have := seriesHasSum_unique hL ((seriesHasSum_tail_iff a M (r M)).mp (hr M))
      linarith
    rw [hr']
    have := (tendsto_const_nhds (x := L)).sub hL
    rwa [sub_self] at this

/-! ### The terms of a convergent series -/

/-- The terms of a convergent series tend to zero. If `∑ aₙ` converges, then `aₙ → 0`.
Equivalently, if `aₙ` does not tend to 0, the series diverges. -/
@[book "prop:ser-terms-to-zero"]
theorem series_terms_to_zero (a : ℕ → ℝ) :
    (SeriesConverges a → Tendsto a atTop (𝓝 0)) ∧
      (¬Tendsto a atTop (𝓝 0) → ¬SeriesConverges a) :=
  ⟨series_tendsto_zero_of_converges, fun h hc => h (series_tendsto_zero_of_converges hc)⟩

/-- The harmonic series diverges. The partial sums of the harmonic series satisfy
`s_{2^k} ≥ 1 + k/2` for every `k ≥ 0`. So `sₙ → ∞`, and `∑ 1/n = ∞`.

In Lean: the term with index `n` is `1/(n + 1)`. -/
@[book "prop:harmonic-diverges"]
theorem series_harmonic_diverges :
    (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ seriesPartialSum (fun n => 1 / ((n : ℝ) + 1)) (2 ^ k)) ∧
      SeriesDivergesToInfinity fun n => 1 / ((n : ℝ) + 1) := by
  refine ⟨fun k => ?_, Real.tendsto_sum_range_one_div_nat_succ_atTop⟩
  induction k with
  | zero => simp [seriesPartialSum]
  | succ k ih =>
    have hle : ∀ x ∈ range (2 ^ k),
        (1 : ℝ) / 2 ^ (k + 1) ≤ 1 / (((2 ^ k + x : ℕ) : ℝ) + 1) := by
      intro x hx
      rw [mem_range] at hx
      apply one_div_le_one_div_of_le (by positivity)
      have : 2 ^ k + x + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      exact_mod_cast this
    have hblock : (1 : ℝ) / 2 ≤ ∑ x ∈ range (2 ^ k), 1 / (((2 ^ k + x : ℕ) : ℝ) + 1) := by
      calc (1 : ℝ) / 2 = ∑ x ∈ range (2 ^ k), (1 : ℝ) / 2 ^ (k + 1) := by
            rw [sum_const, card_range, nsmul_eq_mul, pow_succ]
            push_cast
            field_simp
        _ ≤ _ := sum_le_sum hle
    have hsplit : seriesPartialSum (fun n => 1 / ((n : ℝ) + 1)) (2 ^ (k + 1)) =
        seriesPartialSum (fun n => 1 / ((n : ℝ) + 1)) (2 ^ k) +
          ∑ x ∈ range (2 ^ k), 1 / (((2 ^ k + x : ℕ) : ℝ) + 1) := by
      simp only [seriesPartialSum]
      rw [pow_succ, mul_two, sum_range_add]
    rw [hsplit]
    have hk : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    rw [hk]
    linarith

/-- Cauchy criterion for series. The series `∑ aₙ` converges if and only if for every `ε > 0`
there is an `N` such that `|a_{n+1} + a_{n+2} + ⋯ + a_m| < ε` for all `m > n ≥ N`.

In Lean: the terms are numbered from 0, and the block of terms is `a n + ⋯ + a (m - 1)`, the
difference `s_m - s_n` of two partial sums. -/
@[book "prop:ser-cauchy"]
theorem series_cauchy (a : ℕ → ℝ) :
    SeriesConverges a ↔ ∀ ε > 0, ∃ N, ∀ m n, N ≤ n → n < m → |∑ k ∈ Ico n m, a k| < ε := by
  have key : ∀ m n, n ≤ m →
      ∑ k ∈ Ico n m, a k = seriesPartialSum a m - seriesPartialSum a n :=
    fun m n h => sum_Ico_eq_sub _ h
  constructor
  · rintro ⟨L, hL⟩ ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq ε hε
    refine ⟨N, fun m n hn hnm => ?_⟩
    rw [key m n hnm.le, ← Real.dist_eq]
    exact hN m (hn.trans hnm.le) n hn
  · intro h
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · rw [abs_sub_comm, ← key n m hmn.le]
      exact hN n m hm hmn
    · simpa using hε
    · rw [← key m n hmn.le]
      exact hN m n hn hmn

/-! ### Series with nonnegative terms -/

/-- Nonnegative series. Let `aₙ ≥ 0` for all `n`. Then `∑ aₙ` converges if and only if its
partial sums are bounded above. If they are not bounded, `∑ aₙ = ∞`. -/
@[book "prop:ser-nonneg-bounded"]
theorem series_nonneg_bounded {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (SeriesConverges a ↔ BddAbove (Set.range (seriesPartialSum a))) ∧
      (¬BddAbove (Set.range (seriesPartialSum a)) → SeriesDivergesToInfinity a) := by
  have hmono : Monotone (seriesPartialSum a) := monotone_nat_of_le_succ fun n => by
    simp only [seriesPartialSum, sum_range_succ]
    linarith [ha n]
  refine ⟨⟨fun ⟨L, hL⟩ => ⟨L, ?_⟩, fun h => ⟨_, tendsto_atTop_ciSup hmono h⟩⟩,
    tendsto_atTop_atTop_of_monotone' hmono⟩
  rintro _ ⟨n, rfl⟩
  exact hmono.ge_of_tendsto hL n

/-- Comparison test. Let `0 ≤ aₙ ≤ bₙ` for all `n ≥ N`.

1. If `∑ bₙ` converges, then `∑ aₙ` converges, and `∑_{n=N}^∞ aₙ ≤ ∑_{n=N}^∞ bₙ`.
2. If `∑ aₙ` diverges, then `∑ bₙ` diverges.

In Lean: the sum `∑_{n=N}^∞ aₙ` of the terms from index `N` on is `∑' n, a (n + N)`. -/
@[book "thm:comparison-test"]
theorem series_comparison_test {a b : ℕ → ℝ} {N : ℕ}
    (hab : ∀ n, N ≤ n → 0 ≤ a n ∧ a n ≤ b n) :
    (SeriesConverges b → SeriesConverges a ∧ ∑' n, a (n + N) ≤ ∑' n, b (n + N)) ∧
      (¬SeriesConverges a → ¬SeriesConverges b) := by
  have h1 : SeriesConverges b → SeriesConverges a ∧ ∑' n, a (n + N) ≤ ∑' n, b (n + N) := by
    intro hb
    have hle : ∀ n, a (n + N) ≤ b (n + N) := fun n => (hab _ (Nat.le_add_left N n)).2
    have ha0 : ∀ n, 0 ≤ a (n + N) := fun n => (hab _ (Nat.le_add_left N n)).1
    have hb0 : ∀ n, 0 ≤ b (n + N) := fun n => (ha0 n).trans (hle n)
    have hbs : Summable fun n => b (n + N) :=
      (seriesConverges_iff_summable_of_nonneg hb0).mp ((series_tail b N).1.mp hb)
    have has : Summable fun n => a (n + N) := Summable.of_nonneg_of_le ha0 hle hbs
    exact ⟨(series_tail a N).1.mpr ((seriesConverges_iff_summable_of_nonneg ha0).mpr has),
      Summable.tsum_le_tsum hle has hbs⟩
  exact ⟨h1, fun ha hb => ha (h1 hb).1⟩

/-- Limit comparison test. Let `aₙ > 0` and `bₙ > 0`, and let `aₙ / bₙ → c` with `0 < c < ∞`.
Then `∑ aₙ` and `∑ bₙ` both converge or both diverge. -/
@[book "prop:ser-limit-comparison"]
theorem series_limit_comparison {a b : ℕ → ℝ} {c : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hc : 0 < c) (h : Tendsto (fun n => a n / b n) atTop (𝓝 c)) :
    SeriesConverges a ↔ SeriesConverges b := by
  rw [seriesConverges_iff_summable_of_nonneg fun n => (ha n).le,
    seriesConverges_iff_summable_of_nonneg fun n => (hb n).le]
  have hup : ∀ᶠ n in atTop, a n / b n < 2 * c := h.eventually (gt_mem_nhds (by linarith))
  have hlo : ∀ᶠ n in atTop, c / 2 < a n / b n := h.eventually (lt_mem_nhds (by linarith))
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (2 / c)) ?_
    filter_upwards [hlo] with n hn
    rw [Real.norm_of_nonneg (hb n).le, div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [lt_div_iff₀ (hb n)] at hn
    linarith
  · intro hs
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (2 * c)) ?_
    filter_upwards [hup] with n hn
    rw [Real.norm_of_nonneg (ha n).le]
    rw [div_lt_iff₀ (hb n)] at hn
    linarith

/-- Cauchy condensation test. Let `(aₙ)` be decreasing with `aₙ ≥ 0`. Then `∑_{n=1}^∞ aₙ`
converges if and only if `∑_{j=0}^∞ 2^j a_{2^j}` converges.

In Lean: the terms are numbered from 0 and the sequence has to decrease from index 1 on. The
term `a 0` does not change the convergence. -/
@[book "prop:ser-condensation"]
theorem series_condensation {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmono : ∀ m n, 0 < m → m ≤ n → a n ≤ a m) :
    SeriesConverges a ↔ SeriesConverges fun j => 2 ^ j * a (2 ^ j) := by
  rw [seriesConverges_iff_summable_of_nonneg ha,
    seriesConverges_iff_summable_of_nonneg fun j => mul_nonneg (by positivity) (ha _)]
  exact (summable_condensed_iff_of_nonneg ha fun m n hm hmn => hmono m n hm hmn).symm

/-- The `p`-series. Let `p` be a rational number. The series `∑_{n=1}^∞ 1/n^p` converges if
`p > 1` and diverges if `p ≤ 1`.

In Lean: the term with index `n` is `1/(n + 1)^p`, with the real power `Real.rpow`. -/
@[book "prop:p-series"]
theorem series_p_series (p : ℚ) :
    SeriesConverges (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (p : ℝ)) ↔ 1 < p := by
  rw [seriesConverges_iff_summable_of_nonneg fun n => by positivity]
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (p : ℝ)) 1).trans
    Real.summable_one_div_nat_rpow
  push_cast at h
  rw [h]
  exact_mod_cast Iff.rfl

/-! ### The ratio test and the root test -/

/-- Examples for the case `q = 1` of the ratio test: `∑ 1/(n + 1)²` converges, `∑ 1` diverges,
and in both the ratio `a_{n+1}/aₙ` of the positive terms tends to 1. -/
theorem series_ratio_test_inconclusive :
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) ∧
      SeriesConverges b) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) ∧
      ¬SeriesConverges b) := by
  refine ⟨⟨fun n => 1 / ((n : ℝ) + 1) ^ 2, fun n => by positivity, ?_, ?_⟩,
    ⟨fun _ => 1, fun _ => one_pos, by simp, series_const_one_not_converges⟩⟩
  · have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 1) :=
      (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.pow 2
    rw [one_pow] at h2
    refine h2.congr fun n => ?_
    push_cast
    field_simp
  · apply seriesConverges_of_summable
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
    push_cast at this
    exact this

/-- Ratio test. Let `aₙ > 0` for all `n`, and let `a_{n+1}/aₙ → q`, where `q` is a real number
or `∞`.

1. If `q < 1`, the series `∑ aₙ` converges.
2. If `q > 1` or `q = ∞`, the series `∑ aₙ` diverges.
3. If `q = 1`, the test does not decide.

In Lean: part 3 says that there is a convergent series and a divergent series with positive
terms whose ratios tend to 1. -/
@[book "thm:ratio-test"]
theorem series_ratio_test {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    (∀ q : ℝ, Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 q) → q < 1 → SeriesConverges a) ∧
    (∀ q : ℝ, Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 q) → 1 < q →
      ¬SeriesConverges a) ∧
    (Tendsto (fun n => a (n + 1) / a n) atTop atTop → ¬SeriesConverges a) ∧
    ((∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) ∧
      SeriesConverges b) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) ∧
      ¬SeriesConverges b)) := by
  have hnorm : (fun n => ‖a (n + 1)‖ / ‖a n‖) = fun n => a (n + 1) / a n := by
    funext n
    rw [Real.norm_of_nonneg (ha _).le, Real.norm_of_nonneg (ha n).le]
  have hconv := seriesConverges_iff_summable_of_nonneg fun n => (ha n).le
  refine ⟨fun q hq hq1 => hconv.mpr ?_, fun q hq hq1 => ?_, fun h => ?_,
    series_ratio_test_inconclusive⟩
  · rw [← hnorm] at hq
    exact summable_of_ratio_test_tendsto_lt_one hq1 (Eventually.of_forall fun n => (ha n).ne') hq
  · rw [← hnorm] at hq
    rw [hconv]
    exact not_summable_of_ratio_test_tendsto_gt_one hq1 hq
  · rw [hconv]
    refine not_summable_of_ratio_norm_eventually_ge (r := 2) one_lt_two
      (Frequently.of_forall fun n => (norm_pos_iff.mpr (ha n).ne').ne') ?_
    filter_upwards [h.eventually_ge_atTop 2] with n hn
    rw [Real.norm_of_nonneg (ha (n + 1)).le, Real.norm_of_nonneg (ha n).le]
    rwa [le_div_iff₀ (ha n)] at hn

/-- Examples for the case `q = 1` of the root test: `∑ n^(-2)` converges, `∑ 1` diverges, and in
both the `n`-th root of the `n`-th term tends to 1. -/
theorem series_root_test_inconclusive :
    (∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
      Tendsto (fun n : ℕ => b n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧ SeriesConverges b) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
      Tendsto (fun n : ℕ => b n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧ ¬SeriesConverges b) := by
  refine ⟨⟨fun n => (n : ℝ) ^ (-2 : ℝ), fun n => Real.rpow_nonneg n.cast_nonneg _, ?_,
    seriesConverges_of_summable (Real.summable_nat_rpow.mpr (by norm_num))⟩,
    ⟨fun _ => 1, fun _ => zero_le_one, by simp, series_const_one_not_converges⟩⟩
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_div] using this
  have h2 := h1.rpow_const (p := -2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr fun n => ?_
  rw [← Real.rpow_mul n.cast_nonneg, ← Real.rpow_mul n.cast_nonneg, mul_comm]

/-- Root test. Let `aₙ ≥ 0` for all `n`, and let `ⁿ√aₙ → q`. If `q < 1`, the series `∑ aₙ`
converges. If `q > 1`, it diverges. If `q = 1`, the test does not decide.

In Lean: the `n`-th root is `a n ^ (1/n)`, with the real power `Real.rpow`. The term `a 0` does
not change the convergence. The last part says that there is a convergent series and a
divergent series with terms `≥ 0` whose roots tend to 1. -/
@[book "prop:ser-root-test"]
theorem series_root_test {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {q : ℝ}
    (hq : Tendsto (fun n : ℕ => a n ^ ((n : ℝ)⁻¹)) atTop (𝓝 q)) :
    (q < 1 → SeriesConverges a) ∧ (1 < q → ¬SeriesConverges a) ∧
    ((∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
      Tendsto (fun n : ℕ => b n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧ SeriesConverges b) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
      Tendsto (fun n : ℕ => b n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧ ¬SeriesConverges b)) := by
  have hroot : ∀ n : ℕ, n ≠ 0 → (a n ^ ((n : ℝ)⁻¹)) ^ n = a n :=
    fun n hn => Real.rpow_inv_natCast_pow (ha n) hn
  refine ⟨fun hq1 => ?_, fun hq1 hc => ?_, series_root_test_inconclusive⟩
  · obtain ⟨r, hqr, hr1⟩ := exists_between hq1
    have hq0 : 0 ≤ q := ge_of_tendsto' hq fun n => Real.rpow_nonneg (ha n) _
    apply seriesConverges_of_summable
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (hq0.trans hqr.le) hr1) ?_
    filter_upwards [hq.eventually (gt_mem_nhds hqr), eventually_ne_atTop 0] with n hn hn0
    rw [Real.norm_of_nonneg (ha n), ← hroot n hn0]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (ha n) _) hn.le n
  · have h0 := series_tendsto_zero_of_converges hc
    have hev : ∀ᶠ n in atTop, 1 ≤ a n := by
      filter_upwards [hq.eventually (lt_mem_nhds hq1), eventually_ne_atTop 0] with n hn hn0
      rw [← hroot n hn0]
      exact one_le_pow₀ hn.le
    obtain ⟨n, h1, h2⟩ := (hev.and (h0.eventually (gt_mem_nhds one_pos))).exists
    linarith

/-! ### Alternating series -/

/-- Alternating series test. Let `(aₙ)` be a decreasing sequence with `aₙ → 0`. Then the
alternating series `∑ (-1)^{n+1} aₙ` converges. Its sum `L` lies between any two consecutive
partial sums, and `|L - sₙ| ≤ a_{n+1}` for every `n ≥ 1`.

In Lean: the terms are numbered from 0, so the series is `∑ (-1)ⁿ aₙ`, and `sₙ` is the sum of
its first `n` terms. The bound reads `|L - sₙ| ≤ aₙ`, and it holds for every `n`. -/
@[book "thm:alternating-series-test"]
theorem series_alternating_test {a : ℕ → ℝ} (hmono : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ∃ L, SeriesHasSum (fun n => (-1) ^ n * a n) L ∧
      (∀ n, min (seriesPartialSum (fun n => (-1) ^ n * a n) n)
          (seriesPartialSum (fun n => (-1) ^ n * a n) (n + 1)) ≤ L ∧
        L ≤ max (seriesPartialSum (fun n => (-1) ^ n * a n) n)
          (seriesPartialSum (fun n => (-1) ^ n * a n) (n + 1))) ∧
      ∀ n, |L - seriesPartialSum (fun n => (-1) ^ n * a n) n| ≤ a n := by
  obtain ⟨L, hL⟩ := hmono.tendsto_alternating_series_of_tendsto_zero h0
  have hlow : ∀ k, seriesPartialSum (fun n => (-1) ^ n * a n) (2 * k) ≤ L :=
    hmono.alternating_series_le_tendsto hL
  have hup : ∀ k, L ≤ seriesPartialSum (fun n => (-1) ^ n * a n) (2 * k + 1) :=
    hmono.tendsto_le_alternating_series hL
  have hstep : ∀ n, seriesPartialSum (fun n => (-1) ^ n * a n) (n + 1) =
      seriesPartialSum (fun n => (-1) ^ n * a n) n + (-1) ^ n * a n :=
    fun n => sum_range_succ _ _
  refine ⟨L, hL, ?_⟩
  generalize seriesPartialSum (fun n => (-1) ^ n * a n) = s at hlow hup hstep ⊢
  have key : ∀ n, (min (s n) (s (n + 1)) ≤ L ∧ L ≤ max (s n) (s (n + 1))) ∧
      |L - s n| ≤ a n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h1 := hlow k
      have h2 := hup k
      have h3 := hstep (2 * k)
      rw [pow_mul, neg_one_sq, one_pow, one_mul] at h3
      exact ⟨⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have h1 := hlow (k + 1)
      have h2 := hup k
      have h3 := hstep (2 * k + 1)
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h3
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h1
      exact ⟨⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨fun n => (key n).1, fun n => (key n).2⟩

/-! ### Absolute and conditional convergence -/

/-- The series `∑ aₙ` is absolutely convergent, or converges absolutely, when the series
`∑ |aₙ|` converges. -/
@[book "def:absolute-convergence"]
def SeriesConvergesAbsolutely (a : ℕ → ℝ) : Prop :=
  SeriesConverges fun n => |a n|

/-- A real series converges absolutely exactly when it is `Summable` in Mathlib. -/
theorem seriesConvergesAbsolutely_iff_summable (a : ℕ → ℝ) :
    SeriesConvergesAbsolutely a ↔ Summable a := by
  rw [SeriesConvergesAbsolutely, seriesConverges_iff_summable_of_nonneg fun n => abs_nonneg _,
    summable_abs_iff]

/-- Absolute convergence implies convergence. If `∑ aₙ` converges absolutely, then it converges,
and `|∑ aₙ| ≤ ∑ |aₙ|`. -/
@[book "prop:absolute-implies-convergent"]
theorem series_absolute_implies_convergent {a : ℕ → ℝ} (h : SeriesConvergesAbsolutely a) :
    SeriesConverges a ∧
      ∀ L M, SeriesHasSum a L → SeriesHasSum (fun n => |a n|) M → |L| ≤ M := by
  refine ⟨seriesConverges_of_summable ((seriesConvergesAbsolutely_iff_summable a).mp h),
    fun L M hL hM => ?_⟩
  exact le_of_tendsto_of_tendsto' hL.abs hM fun n => abs_sum_le_sum_abs _ _

/-- A series that converges but does not converge absolutely is conditionally convergent. -/
@[book "def:conditional-convergence"]
def SeriesConvergesConditionally (a : ℕ → ℝ) : Prop :=
  SeriesConverges a ∧ ¬SeriesConvergesAbsolutely a

/-- Let `σ : {1, 2, 3, …} → {1, 2, 3, …}` be a bijection. The series `∑ a_{σ(n)}` is a
rearrangement of the series `∑ aₙ`.

In Lean: the indices are numbered from 0 and `σ` is a permutation of `ℕ`. The function gives
the terms of the rearrangement. -/
@[book "def:rearrangement"]
def seriesRearrangement (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) : ℕ → ℝ :=
  fun n => a (σ n)

/-- Rearranging an absolutely convergent series. If `∑ aₙ` converges absolutely with the sum
`L`, then every rearrangement `∑ a_{σ(n)}` converges absolutely, with the same sum `L`. -/
@[book "prop:ser-rearrange-absolute"]
theorem series_rearrange_absolute {a : ℕ → ℝ} {L : ℝ} (h : SeriesConvergesAbsolutely a)
    (hL : SeriesHasSum a L) (σ : Equiv.Perm ℕ) :
    SeriesConvergesAbsolutely (seriesRearrangement a σ) ∧
      SeriesHasSum (seriesRearrangement a σ) L := by
  have hs := (seriesConvergesAbsolutely_iff_summable a).mp h
  have hL' : HasSum a L := by
    rw [seriesHasSum_unique hL hs.hasSum.tendsto_sum_nat]
    exact hs.hasSum
  have hσ : HasSum (a ∘ σ) L := (Equiv.hasSum_iff σ).mpr hL'
  exact ⟨(seriesConvergesAbsolutely_iff_summable _).mpr hσ.summable, seriesHasSum_of_hasSum hσ⟩

/-! ### Riemann's rearrangement theorem -/

section Riemann

variable (a : ℕ → ℝ) (c : ℝ) (eP eN : ℕ → ℕ)

/-- The state of the greedy rearrangement after `t` steps: the number of terms taken from the
list `eP`, the number of terms taken from the list `eN`, and the sum so far. At each step it
takes the next term of `eP` if the sum is at most `c`, and the next term of `eN` otherwise. -/
noncomputable def seriesRiemannState : ℕ → ℕ × ℕ × ℝ
  | 0 => (0, 0, 0)
  | t + 1 =>
    let s := seriesRiemannState t
    if s.2.2 ≤ c then (s.1 + 1, s.2.1, s.2.2 + a (eP s.1))
    else (s.1, s.2.1 + 1, s.2.2 + a (eN s.2.1))

/-- The greedy construction. Let `eP` list the indices of a set of terms `≥ 0` and `eN` the
indices of the other terms, which are `≤ 0`, both without repetition. If both lists have terms
that tend to 0 and sums that tend to `∞` and to `-∞`, there is a rearrangement with the sum
`c`. -/
theorem series_riemann_greedy (hPinj : Function.Injective eP) (hNinj : Function.Injective eN)
    (hcover : ∀ n, (∃ k, eP k = n) ∨ ∃ k, eN k = n) (hdisj : ∀ k l, eP k ≠ eN l)
    (hP : ∀ k, 0 ≤ a (eP k)) (hN : ∀ k, a (eN k) ≤ 0)
    (hPdiv : Tendsto (fun K => ∑ k ∈ range K, a (eP k)) atTop atTop)
    (hNdiv : Tendsto (fun K => ∑ k ∈ range K, a (eN k)) atTop atBot)
    (hP0 : Tendsto (fun k => a (eP k)) atTop (𝓝 0))
    (hN0 : Tendsto (fun k => a (eN k)) atTop (𝓝 0)) :
    ∃ σ : Equiv.Perm ℕ, SeriesHasSum (seriesRearrangement a σ) c := by
  classical
  obtain ⟨st, hst⟩ : ∃ st, st = seriesRiemannState a c eP eN := ⟨_, rfl⟩
  have h0 : st 0 = (0, 0, 0) := by subst hst; rfl
  have hPs : ∀ t, (st t).2.2 ≤ c →
      (st (t + 1)).1 = (st t).1 + 1 ∧ (st (t + 1)).2.1 = (st t).2.1 ∧
        (st (t + 1)).2.2 = (st t).2.2 + a (eP (st t).1) := by
    intro t h
    subst hst
    simp [seriesRiemannState, h]
  have hNs : ∀ t, c < (st t).2.2 →
      (st (t + 1)).1 = (st t).1 ∧ (st (t + 1)).2.1 = (st t).2.1 + 1 ∧
        (st (t + 1)).2.2 = (st t).2.2 + a (eN (st t).2.1) := by
    intro t h
    subst hst
    simp [seriesRiemannState, not_le.mpr h]
  have hImono : Monotone fun t => (st t).1 := monotone_nat_of_le_succ fun t => by
    rcases le_or_gt (st t).2.2 c with h | h
    · rw [(hPs t h).1]
      omega
    · rw [(hNs t h).1]
  have hJmono : Monotone fun t => (st t).2.1 := monotone_nat_of_le_succ fun t => by
    rcases le_or_gt (st t).2.2 c with h | h
    · rw [(hPs t h).2.1]
    · rw [(hNs t h).2.1]
      omega
  -- The sum does not stay above `c` for ever.
  have hA : ∀ t, ∃ k, (st (t + k)).2.2 ≤ c := by
    intro t
    by_contra hcon
    push Not at hcon
    have hform : ∀ k, (st (t + k)).2.1 = (st t).2.1 + k ∧
        (st (t + k)).2.2 = (st t).2.2 + ∑ l ∈ range k, a (eN ((st t).2.1 + l)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨-, h2, h3⟩ := hNs (t + k) (hcon k)
        rw [← add_assoc, h2, h3, ih.1, ih.2, sum_range_succ]
        constructor <;> ring
    have h1 : Tendsto (fun k => ∑ l ∈ range (k + (st t).2.1), a (eN l)) atTop atBot :=
      (tendsto_add_atTop_iff_nat (f := fun K => ∑ l ∈ range K, a (eN l)) _).mpr hNdiv
    have h2 : Tendsto (fun k => (st t).2.2 - ∑ l ∈ range (st t).2.1, a (eN l) +
        ∑ l ∈ range (k + (st t).2.1), a (eN l)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ h1
    obtain ⟨k, hk⟩ := (h2.eventually (eventually_le_atBot c)).exists
    have hk' := hcon k
    rw [(hform k).2] at hk'
    rw [add_comm k, sum_range_add] at hk
    linarith
  -- The sum does not stay at most `c` for ever.
  have hB : ∀ t, ∃ k, c < (st (t + k)).2.2 := by
    intro t
    by_contra hcon
    push Not at hcon
    have hform : ∀ k, (st (t + k)).1 = (st t).1 + k ∧
        (st (t + k)).2.2 = (st t).2.2 + ∑ l ∈ range k, a (eP ((st t).1 + l)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨h1, -, h3⟩ := hPs (t + k) (hcon k)
        rw [← add_assoc, h1, h3, ih.1, ih.2, sum_range_succ]
        constructor <;> ring
    have h1 : Tendsto (fun k => ∑ l ∈ range (k + (st t).1), a (eP l)) atTop atTop :=
      (tendsto_add_atTop_iff_nat (f := fun K => ∑ l ∈ range K, a (eP l)) _).mpr hPdiv
    have h2 : Tendsto (fun k => (st t).2.2 - ∑ l ∈ range (st t).1, a (eP l) +
        ∑ l ∈ range (k + (st t).1), a (eP l)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ h1
    obtain ⟨k, hk⟩ := (h2.eventually (eventually_gt_atTop c)).exists
    have hk' := hcon k
    rw [(hform k).2] at hk'
    rw [add_comm k, sum_range_add] at hk
    linarith
  -- Each list is used up to each place.
  have hA' : ∀ t, ∃ t', (st t').1 = (st t).1 ∧ (st t').2.2 ≤ c := by
    intro t
    obtain ⟨k, hk, hmin⟩ : ∃ k, (st (t + k)).2.2 ≤ c ∧ ∀ l < k, c < (st (t + l)).2.2 :=
      ⟨Nat.find (hA t), Nat.find_spec (hA t), fun l hl => not_le.mp (Nat.find_min (hA t) hl)⟩
    have hI : ∀ l ≤ k, (st (t + l)).1 = (st t).1 := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        intro hl
        rw [← add_assoc, (hNs _ (hmin l (by omega))).1, ih (by omega)]
    exact ⟨t + k, hI k le_rfl, hk⟩
  have hB' : ∀ t, ∃ t', (st t').2.1 = (st t).2.1 ∧ c < (st t').2.2 := by
    intro t
    obtain ⟨k, hk, hmin⟩ : ∃ k, c < (st (t + k)).2.2 ∧ ∀ l < k, (st (t + l)).2.2 ≤ c :=
      ⟨Nat.find (hB t), Nat.find_spec (hB t), fun l hl => not_lt.mp (Nat.find_min (hB t) hl)⟩
    have hJ : ∀ l ≤ k, (st (t + l)).2.1 = (st t).2.1 := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        intro hl
        rw [← add_assoc, (hPs _ (hmin l (by omega))).2.1, ih (by omega)]
    exact ⟨t + k, hJ k le_rfl, hk⟩
  have hIall : ∀ m, ∃ t, (st t).1 = m ∧ (st t).2.2 ≤ c := by
    intro m
    induction m with
    | zero =>
      obtain ⟨t', h1, h2⟩ := hA' 0
      exact ⟨t', by simp [h1, h0], h2⟩
    | succ m ih =>
      obtain ⟨t, h1, h2⟩ := ih
      obtain ⟨t', h3, h4⟩ := hA' (t + 1)
      exact ⟨t', by rw [h3, (hPs t h2).1, h1], h4⟩
  have hJall : ∀ m, ∃ t, (st t).2.1 = m ∧ c < (st t).2.2 := by
    intro m
    induction m with
    | zero =>
      obtain ⟨t', h1, h2⟩ := hB' 0
      exact ⟨t', by simp [h1, h0], h2⟩
    | succ m ih =>
      obtain ⟨t, h1, h2⟩ := ih
      obtain ⟨t', h3, h4⟩ := hB' (t + 1)
      exact ⟨t', by rw [h3, (hNs t h2).2.1, h1], h4⟩
  -- The rearrangement.
  obtain ⟨σf, hσf⟩ : ∃ f : ℕ → ℕ, ∀ t, f t = if (st t).2.2 ≤ c then eP (st t).1
      else eN (st t).2.1 := ⟨_, fun _ => rfl⟩
  have hsum : ∀ t, ∑ k ∈ range t, a (σf k) = (st t).2.2 := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      rw [sum_range_succ, ih, hσf]
      rcases le_or_gt (st t).2.2 c with h | h
      · simp only [h, ↓reduceIte, (hPs t h).2.2]
      · simp only [not_le.mpr h, ↓reduceIte, (hNs t h).2.2]
  have aux : ∀ t t', t < t' → σf t ≠ σf t' := by
    intro t t' htt'
    have hI : (st (t + 1)).1 ≤ (st t').1 := hImono (Nat.succ_le_of_lt htt')
    have hJ : (st (t + 1)).2.1 ≤ (st t').2.1 := hJmono (Nat.succ_le_of_lt htt')
    rw [hσf t, hσf t']
    rcases le_or_gt (st t).2.2 c with h | h <;> rcases le_or_gt (st t').2.2 c with h' | h'
    · simp only [h, h', ↓reduceIte]
      intro heq
      have := hPinj heq
      rw [(hPs t h).1] at hI
      omega
    · simp only [h, not_le.mpr h', ↓reduceIte]
      exact hdisj _ _
    · simp only [not_le.mpr h, h', ↓reduceIte]
      exact fun heq => hdisj _ _ heq.symm
    · simp only [not_le.mpr h, not_le.mpr h', ↓reduceIte]
      intro heq
      have := hNinj heq
      rw [(hNs t h).2.1] at hJ
      omega
  have hinj : Function.Injective σf := by
    intro t t' heq
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd heq (aux t t' h)
    · exact h
    · exact absurd heq.symm (aux t' t h)
  have hsurj : Function.Surjective σf := by
    intro n
    rcases hcover n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨t, h1, h2⟩ := hIall m
      exact ⟨t, by simp only [hσf, h2, ↓reduceIte, h1]⟩
    · obtain ⟨t, h1, h2⟩ := hJall m
      exact ⟨t, by simp only [hσf, not_le.mpr h2, ↓reduceIte, h1]⟩
  refine ⟨Equiv.ofBijective σf ⟨hinj, hsurj⟩, ?_⟩
  have hpart : seriesPartialSum (seriesRearrangement a (Equiv.ofBijective σf ⟨hinj, hsurj⟩)) =
      fun t => (st t).2.2 := funext fun t => hsum t
  unfold SeriesHasSum
  rw [hpart, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I0, hI0⟩ := Metric.tendsto_atTop.mp hP0 ε hε
  obtain ⟨J0, hJ0⟩ := Metric.tendsto_atTop.mp hN0 ε hε
  obtain ⟨T1, hT1, -⟩ := hIall I0
  obtain ⟨T2, hT2, -⟩ := hJall J0
  obtain ⟨T, hT1', hT2'⟩ : ∃ T, T1 ≤ T ∧ T2 ≤ T := ⟨max T1 T2, le_max_left _ _, le_max_right _ _⟩
  have hIT : ∀ t, T ≤ t → I0 ≤ (st t).1 := fun t ht => by
    have := hImono (hT1'.trans ht)
    simp only at this
    omega
  have hJT : ∀ t, T ≤ t → J0 ≤ (st t).2.1 := fun t ht => by
    have := hJmono (hT2'.trans ht)
    simp only at this
    omega
  -- After `T` the sum stays below `c + ε` once it is below, and above `c - ε` once it is above.
  have hup : ∀ t, T ≤ t → (st t).2.2 < c + ε → (st (t + 1)).2.2 < c + ε := by
    intro t ht h
    rcases le_or_gt (st t).2.2 c with h' | h'
    · rw [(hPs t h').2.2]
      have := hI0 _ (hIT t ht)
      rw [Real.dist_eq, sub_zero] at this
      linarith [le_abs_self (a (eP (st t).1))]
    · rw [(hNs t h').2.2]
      linarith [hN (st t).2.1]
  have hlow : ∀ t, T ≤ t → c - ε < (st t).2.2 → c - ε < (st (t + 1)).2.2 := by
    intro t ht h
    rcases le_or_gt (st t).2.2 c with h' | h'
    · rw [(hPs t h').2.2]
      linarith [hP (st t).1]
    · rw [(hNs t h').2.2]
      have := hJ0 _ (hJT t ht)
      rw [Real.dist_eq, sub_zero] at this
      linarith [neg_abs_le (a (eN (st t).2.1))]
  obtain ⟨k1, hk1⟩ := hA T
  obtain ⟨k2, hk2⟩ := hB T
  have hu : ∀ t, T + k1 ≤ t → (st t).2.2 < c + ε := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => linarith
    | succ t ht ih => exact hup t (by omega) ih
  have hl : ∀ t, T + k2 ≤ t → c - ε < (st t).2.2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => linarith
    | succ t ht ih => exact hlow t (by omega) ih
  refine ⟨T + k1 + k2, fun t ht => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hu t (by omega), hl t (by omega)]

end Riemann

theorem series_max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- Riemann's rearrangement theorem. Let `∑ aₙ` be conditionally convergent, and let `c` be a
real number. Then there is a rearrangement of `∑ aₙ` that converges to `c`.

In Lean: the rearrangement is given by a permutation `σ` of `ℕ`. The proof is the greedy
construction of the book: take terms `≥ 0` while the sum is at most `c`, and negative terms
while it is above `c`. -/
@[book "thm:riemann-rearrangement"]
theorem series_riemann_rearrangement {a : ℕ → ℝ} (ha : SeriesConvergesConditionally a) (c : ℝ) :
    ∃ σ : Equiv.Perm ℕ, SeriesHasSum (seriesRearrangement a σ) c := by
  classical
  obtain ⟨⟨L, hL⟩, habs⟩ := ha
  have h0 : Tendsto a atTop (𝓝 0) := series_tendsto_zero_of_converges ⟨L, hL⟩
  have hns : ¬Summable a := fun h => habs ((seriesConvergesAbsolutely_iff_summable a).mpr h)
  -- The positive part and the negative part both have divergent series.
  have hpos : ¬Summable fun n => max (a n) 0 := by
    intro hp
    have ht : Tendsto (fun n => ∑ k ∈ range n, max (-a k) 0) atTop
        (𝓝 ((∑' n, max (a n) 0) - L)) := by
      refine (hp.hasSum.tendsto_sum_nat.sub hL).congr fun n => ?_
      simp only [seriesPartialSum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by linarith [series_max_sub_max_neg (a k)]
    have hq : Summable fun n => max (-a n) 0 :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun n => le_max_right _ _) _).mpr ht).summable
    exact hns ((hp.sub hq).congr fun n => series_max_sub_max_neg (a n))
  have hneg : ¬Summable fun n => max (-a n) 0 := by
    intro hq
    have ht : Tendsto (fun n => ∑ k ∈ range n, max (a k) 0) atTop
        (𝓝 (L + ∑' n, max (-a n) 0)) := by
      refine (hL.add hq.hasSum.tendsto_sum_nat).congr fun n => ?_
      simp only [seriesPartialSum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by linarith [series_max_sub_max_neg (a k)]
    have hp : Summable fun n => max (a n) 0 :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun n => le_max_right _ _) _).mpr ht).summable
    exact hns ((hp.sub hq).congr fun n => series_max_sub_max_neg (a n))
  -- The set of terms `≥ 0` and the set of negative terms.
  let P : Set ℕ := {n | 0 ≤ a n}
  let Q : Set ℕ := {n | a n < 0}
  have hPind : P.indicator a = fun n => max (a n) 0 := by
    funext n
    by_cases h : 0 ≤ a n
    · rw [Set.indicator_of_mem (show n ∈ P from h), max_eq_left h]
    · rw [Set.indicator_of_notMem (show n ∉ P from h), max_eq_right (by linarith [not_le.mp h])]
  have hQind : Q.indicator a = fun n => -max (-a n) 0 := by
    funext n
    by_cases h : a n < 0
    · rw [Set.indicator_of_mem (show n ∈ Q from h), max_eq_left (by linarith), neg_neg]
    · rw [Set.indicator_of_notMem (show n ∉ Q from h), max_eq_right (by linarith [not_lt.mp h]),
        neg_zero]
  have hPns : ¬Summable fun x : P => a x := by
    rw [show (fun x : P => a x) = a ∘ Subtype.val from rfl, summable_subtype_iff_indicator, hPind]
    exact hpos
  have hQns : ¬Summable fun x : Q => a x := by
    rw [show (fun x : Q => a x) = a ∘ Subtype.val from rfl, summable_subtype_iff_indicator, hQind,
      summable_neg_iff]
    exact hneg
  have : Infinite P := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hPns Summable.of_finite
  have : Infinite Q := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hQns Summable.of_finite
  let eP := Nat.Subtype.orderIsoOfNat P
  let eQ := Nat.Subtype.orderIsoOfNat Q
  have hPinj : Function.Injective fun k => (eP k : ℕ) :=
    Subtype.val_injective.comp eP.injective
  have hQinj : Function.Injective fun k => (eQ k : ℕ) :=
    Subtype.val_injective.comp eQ.injective
  have hPnn : ∀ k, 0 ≤ a (eP k) := fun k => (eP k).2
  have hQneg : ∀ k, a (eQ k) < 0 := fun k => (eQ k).2
  apply series_riemann_greedy a c (fun k => (eP k : ℕ)) (fun k => (eQ k : ℕ)) hPinj hQinj
  · intro n
    by_cases h : 0 ≤ a n
    · exact Or.inl ⟨eP.symm ⟨n, h⟩, by simp⟩
    · exact Or.inr ⟨eQ.symm ⟨n, not_le.mp h⟩, by simp⟩
  · intro k l heq
    have h1 := hPnn k
    have h2 := hQneg l
    rw [heq] at h1
    linarith
  · exact hPnn
  · exact fun k => (hQneg k).le
  · refine (not_summable_iff_tendsto_nat_atTop_of_nonneg hPnn).mp fun hs => hPns ?_
    exact (eP.toEquiv.summable_iff (f := fun x : P => a x)).mp hs
  · have hnn : ∀ k, 0 ≤ -a (eQ k) := fun k => by linarith [hQneg k]
    have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp fun hs => hQns
      ((eQ.toEquiv.summable_iff (f := fun x : Q => a x)).mp (by
        have := hs.neg
        simp only [neg_neg] at this
        exact this))
    refine (tendsto_neg_atTop_atBot.comp h1).congr fun K => ?_
    simp [sum_neg_distrib]
  · exact h0.comp hPinj.nat_tendsto_atTop
  · exact h0.comp hQinj.nat_tendsto_atTop

/-! ### The Cauchy product -/

/-- The Cauchy product of the series `∑_{n=0}^∞ aₙ` and `∑_{n=0}^∞ bₙ` is the series
`∑_{n=0}^∞ cₙ` with `cₙ = ∑_{k=0}^{n} a_k b_{n-k} = a₀ bₙ + a₁ b_{n-1} + ⋯ + aₙ b₀`. -/
@[book "def:cauchy-product"]
def seriesCauchyProduct (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), a k * b (n - k)

/-- Cauchy product of absolutely convergent series. Let `∑ aₙ = A` and `∑ bₙ = B` converge
absolutely. Then their Cauchy product `∑ cₙ` converges absolutely, and `∑ cₙ = A B`. -/
@[book "thm:cauchy-product"]
theorem series_cauchy_product {a b : ℕ → ℝ} {A B : ℝ} (ha : SeriesConvergesAbsolutely a)
    (hA : SeriesHasSum a A) (hb : SeriesConvergesAbsolutely b) (hB : SeriesHasSum b B) :
    SeriesConvergesAbsolutely (seriesCauchyProduct a b) ∧
      SeriesHasSum (seriesCauchyProduct a b) (A * B) := by
  have has := (seriesConvergesAbsolutely_iff_summable a).mp ha
  have hbs := (seriesConvergesAbsolutely_iff_summable b).mp hb
  have hA' : A = ∑' n, a n := seriesHasSum_unique hA has.hasSum.tendsto_sum_nat
  have hB' : B = ∑' n, b n := seriesHasSum_unique hB hbs.hasSum.tendsto_sum_nat
  have hc : Summable fun n => ‖seriesCauchyProduct a b n‖ :=
    summable_norm_sum_mul_range_of_summable_norm has.norm hbs.norm
  have hcs : Summable (seriesCauchyProduct a b) := hc.of_norm
  refine ⟨(seriesConvergesAbsolutely_iff_summable _).mpr hcs, ?_⟩
  rw [hA', hB', tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm has.norm hbs.norm]
  exact hcs.hasSum.tendsto_sum_nat

end Math3.N1
