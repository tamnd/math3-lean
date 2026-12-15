/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded
import Math3.N1.Ch01RealNumbers

/-!
# N1 Chapter 2: Sequences and limits

This module states and proves the results of Chapter 2 of the volume N1.

* A sequence of real numbers is a function `ℕ → ℝ`. The limit of a sequence, convergent and
  divergent sequences, and bounded sequences are defined as in the book and agree with Mathlib's
  `Filter.Tendsto` to `𝓝 L`, and with `BddAbove` and `BddBelow` of the set of values.
* A limit is unique, and a convergent sequence is bounded.
* The algebra of limits, limits and weak inequalities, and the squeeze theorem.
* The standard limits: `rⁿ`, the `n`-th root of a constant and of `n`, and `nᵏ / rⁿ`.
* Sequences that tend to infinity, with the rules for reciprocals, sums and products.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology

/-! ### The limit of a sequence -/

/-- Let `(aₙ)` be a sequence of real numbers and let `L ∈ ℝ`. The sequence tends to `L`, and `L`
is the limit of `(aₙ)`, if for every `ε > 0` there is an index `N` such that `|aₙ - L| < ε` for
all `n ≥ N`. We write `aₙ → L`.

In Lean: a sequence is a function `ℕ → ℝ`, so the index starts at 0. -/
@[book "def:sequence-limit"]
def SeqTendsTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

theorem seqTendsTo_iff_tendsto {a : ℕ → ℝ} {L : ℝ} : SeqTendsTo a L ↔ Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  simp only [Real.dist_eq, SeqTendsTo]

/-- A sequence converges, or is convergent, if it has a limit `L ∈ ℝ`. -/
@[book "def:convergent-sequence"]
def SeqConverges (a : ℕ → ℝ) : Prop :=
  ∃ L, SeqTendsTo a L

/-- A sequence that has no limit diverges, or is divergent. -/
@[book "def:convergent-sequence"]
def SeqDiverges (a : ℕ → ℝ) : Prop :=
  ¬SeqConverges a

theorem seqConverges_iff {a : ℕ → ℝ} : SeqConverges a ↔ ∃ L, Tendsto a atTop (𝓝 L) := by
  simp only [SeqConverges, seqTendsTo_iff_tendsto]

/-! ### Uniqueness and boundedness -/

/-- A limit is unique: if `aₙ → L` and `aₙ → M`, then `L = M`. -/
@[book "thm:limit-unique"]
theorem seqLimit_unique {a : ℕ → ℝ} {L M : ℝ} (hL : SeqTendsTo a L) (hM : SeqTendsTo a M) :
    L = M :=
  tendsto_nhds_unique (seqTendsTo_iff_tendsto.mp hL) (seqTendsTo_iff_tendsto.mp hM)

/-- A sequence `(aₙ)` is a bounded sequence if there is a number `M` with `|aₙ| ≤ M` for all
`n`. -/
@[book "def:bounded-sequence"]
def SeqBounded (a : ℕ → ℝ) : Prop :=
  ∃ M, ∀ n, |a n| ≤ M

/-- A sequence `(aₙ)` is bounded above if some `B` has `aₙ ≤ B` for all `n`. -/
@[book "def:bounded-sequence"]
def SeqBoundedAbove (a : ℕ → ℝ) : Prop :=
  ∃ B, ∀ n, a n ≤ B

/-- A sequence `(aₙ)` is bounded below if some `b` has `aₙ ≥ b` for all `n`. -/
@[book "def:bounded-sequence"]
def SeqBoundedBelow (a : ℕ → ℝ) : Prop :=
  ∃ b, ∀ n, b ≤ a n

/-- A sequence is bounded if and only if the set of its values is bounded in the sense of
Chapter 1. -/
theorem seqBounded_iff_isBounded (a : ℕ → ℝ) : SeqBounded a ↔ IsBounded (Set.range a) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hM n)).2⟩,
      ⟨-M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hM n)).1⟩⟩
  · rintro ⟨⟨B, hB⟩, ⟨b, hb⟩⟩
    refine ⟨max B (-b), fun n => abs_le.mpr ⟨?_, ?_⟩⟩
    · have h1 := hb (a n) ⟨n, rfl⟩
      have h2 := le_max_right B (-b)
      linarith
    · exact (hB (a n) ⟨n, rfl⟩).trans (le_max_left B (-b))

theorem seqBoundedAbove_iff (a : ℕ → ℝ) : SeqBoundedAbove a ↔ BddAbove (Set.range a) := by
  simp [SeqBoundedAbove, bddAbove_def]

theorem seqBoundedBelow_iff (a : ℕ → ℝ) : SeqBoundedBelow a ↔ BddBelow (Set.range a) := by
  simp [SeqBoundedBelow, bddBelow_def]

/-- Convergent sequences are bounded: every convergent sequence is bounded. -/
@[book "prop:convergent-bounded"]
theorem seq_convergent_bounded {a : ℕ → ℝ} (h : SeqConverges a) : SeqBounded a := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto a (seqTendsTo_iff_tendsto.mp hL))
  exact ⟨M, fun n => by simpa [Real.norm_eq_abs] using hM _ ⟨n, rfl⟩⟩

/-! ### The algebra of limits -/

/-- The algebra of limits: let `aₙ → a` and `bₙ → b`, and let `c ∈ ℝ`. Then

1. `aₙ + bₙ → a + b`;
2. `c aₙ → c a`;
3. `aₙ bₙ → a b`;
4. if `b ≠ 0` and `bₙ ≠ 0` for all `n`, then `aₙ / bₙ → a / b`.

In Lean: the limits are called `A` and `B`. -/
@[book "thm:limit-algebra"]
theorem seq_limit_algebra {a b : ℕ → ℝ} {A B : ℝ} (ha : SeqTendsTo a A) (hb : SeqTendsTo b B)
    (c : ℝ) :
    SeqTendsTo (fun n => a n + b n) (A + B) ∧ SeqTendsTo (fun n => c * a n) (c * A) ∧
    SeqTendsTo (fun n => a n * b n) (A * B) ∧
    (B ≠ 0 → (∀ n, b n ≠ 0) → SeqTendsTo (fun n => a n / b n) (A / B)) := by
  rw [seqTendsTo_iff_tendsto] at ha hb
  simp only [seqTendsTo_iff_tendsto]
  exact ⟨ha.add hb, ha.const_mul c, ha.mul hb, fun hB _ => ha.div hb hB⟩

/-! ### Limits and order -/

/-- Limits preserve weak inequalities: let `aₙ → a` and `bₙ → b`, and suppose that `aₙ ≤ bₙ` for
all `n` from some index `K` on. Then `a ≤ b`. -/
@[book "prop:limit-preserves-le"]
theorem seq_limit_le {a b : ℕ → ℝ} {A B : ℝ} (ha : SeqTendsTo a A) (hb : SeqTendsTo b B)
    (hab : ∃ K, ∀ n ≥ K, a n ≤ b n) : A ≤ B :=
  le_of_tendsto_of_tendsto (seqTendsTo_iff_tendsto.mp ha) (seqTendsTo_iff_tendsto.mp hb)
    (eventually_atTop.mpr hab)

/-- Squeeze theorem: suppose that `aₙ ≤ bₙ ≤ cₙ` for all `n` from some index `K` on, and that
`aₙ → L` and `cₙ → L`. Then `bₙ → L`. -/
@[book "thm:squeeze"]
theorem seq_squeeze {a b c : ℕ → ℝ} {L : ℝ} (habc : ∃ K, ∀ n ≥ K, a n ≤ b n ∧ b n ≤ c n)
    (ha : SeqTendsTo a L) (hc : SeqTendsTo c L) : SeqTendsTo b L := by
  obtain ⟨K, hK⟩ := habc
  rw [seqTendsTo_iff_tendsto] at ha hc ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hc
    (eventually_atTop.mpr ⟨K, fun n hn => (hK n hn).1⟩)
    (eventually_atTop.mpr ⟨K, fun n hn => (hK n hn).2⟩)

/-! ### Standard limits -/

/-- Geometric sequences: let `r ∈ ℝ`.

1. If `|r| < 1`, then `rⁿ → 0`.
2. If `r = 1`, then `rⁿ → 1`.
3. If `r = -1` or `|r| > 1`, then `(rⁿ)` diverges. -/
@[book "prop:geometric-sequence-limit"]
theorem seq_geometric (r : ℝ) :
    (|r| < 1 → SeqTendsTo (fun n => r ^ n) 0) ∧ (r = 1 → SeqTendsTo (fun n => r ^ n) 1) ∧
    (r = -1 ∨ 1 < |r| → SeqDiverges (fun n => r ^ n)) := by
  refine ⟨fun hr => seqTendsTo_iff_tendsto.mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr),
    ?_, ?_⟩
  · rintro rfl
    simp [seqTendsTo_iff_tendsto]
  · rintro (rfl | hr) ⟨L, hL⟩
    · rw [seqTendsTo_iff_tendsto] at hL
      have h1 : Tendsto (fun n : ℕ => -(-1 : ℝ) ^ n) atTop (𝓝 L) := by
        refine (hL.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        simp [pow_succ]
      have hL0 : L = 0 := by
        have := tendsto_nhds_unique h1 hL.neg
        linarith
      have h2 : Tendsto (fun n : ℕ => |(-1 : ℝ) ^ n|) atTop (𝓝 |L|) := hL.abs
      simp only [abs_pow, abs_neg, abs_one, one_pow, hL0, abs_zero] at h2
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
    · rw [seqTendsTo_iff_tendsto] at hL
      have h2 := hL.abs
      simp only [abs_pow] at h2
      exact not_tendsto_atTop_of_tendsto_nhds h2 (tendsto_pow_atTop_atTop_of_one_lt hr)

/-- Roots of a constant: if `c > 0`, then `ⁿ√c → 1`.

In Lean: the `n`-th root is the power `c ^ (1/n)`, as in `nth_root` of Chapter 1. -/
@[book "prop:seq-root-of-constant"]
theorem seq_root_of_constant {c : ℝ} (hc : 0 < c) :
    SeqTendsTo (fun n => c ^ ((n : ℝ)⁻¹)) 1 := by
  rw [seqTendsTo_iff_tendsto]
  simpa using Tendsto.rpow (tendsto_const_nhds (x := c)) tendsto_inv_atTop_nhds_zero_nat
    (Or.inl hc.ne')

/-- The `n`-th root of `n`: `ⁿ√n → 1`.

In Lean: the `n`-th root is the power `n ^ (1/n)`. -/
@[book "prop:seq-nth-root-n"]
theorem seq_nth_root_n : SeqTendsTo (fun n => (n : ℝ) ^ ((n : ℝ)⁻¹)) 1 := by
  rw [seqTendsTo_iff_tendsto]
  simpa [Function.comp_def, one_div] using tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

/-- Powers against exponentials: let `k` be a natural number and `r > 1`. Then `nᵏ / rⁿ → 0`. -/
@[book "prop:seq-power-over-exp"]
theorem seq_power_over_exp (k : ℕ) {r : ℝ} (hr : 1 < r) :
    SeqTendsTo (fun n => (n : ℝ) ^ k / r ^ n) 0 :=
  seqTendsTo_iff_tendsto.mpr (tendsto_pow_const_div_const_pow_of_one_lt k hr)

/-! ### Tending to infinity -/

/-- A sequence `(aₙ)` tends to infinity if for every `M ∈ ℝ` there is an `N` such that `aₙ > M`
for all `n ≥ N`. We write `aₙ → ∞`. -/
@[book "def:tends-to-infinity"]
def SeqTendsToInfinity (a : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N, ∀ n ≥ N, M < a n

/-- A sequence `(aₙ)` tends to `-∞` if `-aₙ → ∞`. -/
@[book "def:tends-to-infinity"]
def SeqTendsToNegInfinity (a : ℕ → ℝ) : Prop :=
  SeqTendsToInfinity fun n => -a n

theorem seqTendsToInfinity_iff_tendsto {a : ℕ → ℝ} :
    SeqTendsToInfinity a ↔ Tendsto a atTop atTop := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h M
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun n hn => (hN n hn).le⟩
  · intro h M
    obtain ⟨N, hN⟩ := h (M + 1)
    exact ⟨N, fun n hn => by linarith [hN n hn]⟩

theorem seqTendsToNegInfinity_iff_tendsto {a : ℕ → ℝ} :
    SeqTendsToNegInfinity a ↔ Tendsto a atTop atBot := by
  rw [SeqTendsToNegInfinity, seqTendsToInfinity_iff_tendsto, tendsto_neg_atTop_iff]

/-- Reciprocals:

1. If `aₙ → ∞`, then `1/aₙ → 0`.
2. If `aₙ → 0` and `aₙ > 0` for all `n`, then `1/aₙ → ∞`. -/
@[book "prop:seq-reciprocal-infinity"]
theorem seq_reciprocal_infinity (a : ℕ → ℝ) :
    (SeqTendsToInfinity a → SeqTendsTo (fun n => 1 / a n) 0) ∧
    (SeqTendsTo a 0 → (∀ n, 0 < a n) → SeqTendsToInfinity fun n => 1 / a n) := by
  simp only [seqTendsTo_iff_tendsto, seqTendsToInfinity_iff_tendsto, one_div]
  refine ⟨fun h => h.inv_tendsto_atTop, fun h hpos => ?_⟩
  exact Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hpos⟩)

/-- If `aₙ → ∞` and `bₙ ≥ β` from some index on, then `aₙ + bₙ → ∞`. -/
theorem seqTendsToInfinity_add_of_ge {a b : ℕ → ℝ} (ha : SeqTendsToInfinity a)
    (hb : ∃ β N₀, ∀ n ≥ N₀, β ≤ b n) : SeqTendsToInfinity fun n => a n + b n := by
  obtain ⟨β, N₀, hb⟩ := hb
  intro M
  obtain ⟨N, hN⟩ := ha (M - β)
  refine ⟨max N N₀, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hb n (le_of_max_le_right hn)
  linarith

/-- If `aₙ → ∞` and `bₙ ≥ c > 0` from some index on, then `aₙ bₙ → ∞`. -/
theorem seqTendsToInfinity_mul_of_ge {a b : ℕ → ℝ} (ha : SeqTendsToInfinity a)
    (hb : ∃ c > 0, ∃ N₀, ∀ n ≥ N₀, c ≤ b n) : SeqTendsToInfinity fun n => a n * b n := by
  obtain ⟨c, hc, N₀, hb⟩ := hb
  intro M
  obtain ⟨N, hN⟩ := ha (|M| / c)
  refine ⟨max N N₀, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hb n (le_of_max_le_right hn)
  have h3 : |M| < a n * c := (div_lt_iff₀ hc).mp h1
  have h4 : 0 < a n := lt_of_le_of_lt (div_nonneg (abs_nonneg M) hc.le) h1
  have h5 : a n * c ≤ a n * b n := mul_le_mul_of_nonneg_left h2 h4.le
  linarith [le_abs_self M]

/-- Rules for infinite limits: let `aₙ → ∞`.

1. If `(bₙ)` is bounded below, then `aₙ + bₙ → ∞`. In particular this holds if `bₙ → ∞` or
   `(bₙ)` converges.
2. If there are `c > 0` and `N₀` with `bₙ ≥ c` for `n ≥ N₀`, then `aₙ bₙ → ∞`. In particular this
   holds if `bₙ → b > 0` or `bₙ → ∞`.
3. If `bₙ ≥ aₙ` for all `n`, then `bₙ → ∞`. -/
@[book "prop:seq-infinity-rules"]
theorem seq_infinity_rules {a : ℕ → ℝ} (ha : SeqTendsToInfinity a) :
    (∀ b : ℕ → ℝ, SeqBoundedBelow b ∨ SeqTendsToInfinity b ∨ SeqConverges b →
      SeqTendsToInfinity fun n => a n + b n) ∧
    (∀ b : ℕ → ℝ, (∃ c > 0, ∃ N₀, ∀ n ≥ N₀, c ≤ b n) ∨ (∃ B > 0, SeqTendsTo b B) ∨
      SeqTendsToInfinity b → SeqTendsToInfinity fun n => a n * b n) ∧
    ∀ b : ℕ → ℝ, (∀ n, a n ≤ b n) → SeqTendsToInfinity b := by
  refine ⟨fun b hb => seqTendsToInfinity_add_of_ge ha ?_,
    fun b hb => seqTendsToInfinity_mul_of_ge ha ?_, fun b hab M => ?_⟩
  · rcases hb with ⟨β, hβ⟩ | hb | ⟨L, hL⟩
    · exact ⟨β, 0, fun n _ => hβ n⟩
    · obtain ⟨N, hN⟩ := hb 0
      exact ⟨0, N, fun n hn => (hN n hn).le⟩
    · obtain ⟨N, hN⟩ := hL 1 one_pos
      exact ⟨L - 1, N, fun n hn => by linarith [(abs_lt.mp (hN n hn)).1]⟩
  · rcases hb with hb | ⟨B, hB, hL⟩ | hb
    · exact hb
    · obtain ⟨N, hN⟩ := hL (B / 2) (half_pos hB)
      exact ⟨B / 2, half_pos hB, N, fun n hn => by linarith [(abs_lt.mp (hN n hn)).1]⟩
    · obtain ⟨N, hN⟩ := hb 1
      exact ⟨1, one_pos, N, fun n hn => (hN n hn).le⟩
  · obtain ⟨N, hN⟩ := ha M
    exact ⟨N, fun n hn => (hN n hn).trans_le (hab n)⟩

end Math3.N1
