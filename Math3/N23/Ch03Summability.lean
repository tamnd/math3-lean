/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Math3.Core

/-!
# N23 Chapter 3: Summability

The statements of Chapter 3 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: summability methods and regular matrices, the theorem of Silverman and Toeplitz, the
limits between `lim inf` and `lim sup`, the means of Cesàro, Euler and Nörlund, the method of
Borel, and the proposition that `1 + 2 + 3 + ⋯` has no sum by a linear and stable method.

A method works on the sequence `(s_n)`. It sums a series `∑ a_n` if it sums the partial sums
`s_n = a_0 + ⋯ + a_n`, which are `partialSum a n`.

The other statements of the chapter are in the modules `Ch03Methods`, `Ch03Inclusion`, `Ch03Eta`
and `Ch03SmoothCutoff` of this folder.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Nat ZeroAtInfty

/-! ## Methods and matrices -/

/-- A *summability method* is a rule that gives a number to each sequence of a certain set of
complex sequences. Here the rule is the relation `Sums s l`, "the method sums `(s_n)` to `l`", and
a sequence has at most one value. The domain is the set of the sequences with a value.

Partial: This is the notion of a summability method. Two parts are left out here: a regular method
is `SummabilityMethod.IsRegular`, and the method of an infinite matrix is `matrixMethod`. -/
@[book "def:smby-method"]
structure SummabilityMethod where
  /-- The relation "the method sums the sequence to the number". -/
  Sums : (ℕ → ℂ) → ℂ → Prop
  /-- A sequence has at most one value. -/
  unique : ∀ {s : ℕ → ℂ} {l l' : ℂ}, Sums s l → Sums s l' → l = l'

/-- A *regular summability method* gives each convergent sequence its limit.

Partial: This is the notion of a regular method. Two parts are left out here: a summability method
is `SummabilityMethod`, and the method of an infinite matrix is `matrixMethod`. -/
@[book "def:smby-method"]
def SummabilityMethod.IsRegular (M : SummabilityMethod) : Prop :=
  ∀ (s : ℕ → ℂ) (l : ℂ), Tendsto s atTop (𝓝 l) → M.Sums s l

/-- The method of the infinite matrix `A = (a_{nk})` sums `(s_k)` to `l` if each series
`t_n = ∑_k a_{nk} s_k` converges, as the limit of its partial sums, and `t_n → l`. The matrix `A` is
regular if this method is regular.

Partial: This is the method of an infinite matrix. Two parts are left out here: a summability method
is `SummabilityMethod`, and a regular method is `SummabilityMethod.IsRegular`. -/
@[book "def:smby-method"]
def matrixMethod (A : ℕ → ℕ → ℂ) : SummabilityMethod where
  Sums s l := ∃ t : ℕ → ℂ,
    (∀ n, Tendsto (fun N => ∑ k ∈ Finset.range N, A n k * s k) atTop (𝓝 (t n))) ∧
      Tendsto t atTop (𝓝 l)
  unique := by
    rintro s l l' ⟨t, ht, hl⟩ ⟨t', ht', hl'⟩
    obtain rfl : t = t' := funext fun n => tendsto_nhds_unique (ht n) (ht' n)
    exact tendsto_nhds_unique hl hl'

/-- The partial sum `s_n = a_0 + ⋯ + a_n` of a series. -/
def partialSum (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), a k

/-- The sufficient conditions of Silverman and Toeplitz, for rows with any index: if the rows have
bounded sums of absolute values, each column tends to `0` and the row sums tend to `1`, then the
means of a convergent sequence tend to its limit. -/
theorem tendsto_tsum_mul_of_rows {ι : Type*} {L : Filter ι} {a : ι → ℕ → ℂ} {C : ℝ}
    (h1 : ∀ i, Summable fun k => ‖a i k‖) (h1' : ∀ i, ∑' k, ‖a i k‖ ≤ C)
    (h2 : ∀ k, Tendsto (fun i => a i k) L (𝓝 0)) (h3 : Tendsto (fun i => ∑' k, a i k) L (𝓝 1))
    {s : ℕ → ℂ} {l : ℂ} (hs : Tendsto s atTop (𝓝 l)) :
    Tendsto (fun i => ∑' k, a i k * s k) L (𝓝 l) := by
  have hd : Tendsto (fun k => ‖s k - l‖) atTop (𝓝 0) := by
    simpa using (hs.sub_const l).norm
  obtain ⟨B, hB⟩ := hd.bddAbove_range
  have hB' (k : ℕ) : ‖s k - l‖ ≤ B := hB ⟨k, rfl⟩
  have hb0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  have hsd (i : ι) : Summable fun k => ‖a i k‖ * ‖s k - l‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (hB' k) (norm_nonneg _)) ((h1 i).mul_right B)
  have hsd' (i : ι) : Summable fun k => a i k * (s k - l) :=
    Summable.of_norm (by simpa only [norm_mul] using hsd i)
  have key : Tendsto (fun i => ∑' k, a i k * (s k - l)) L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun i => ∑' k, ‖a i k‖ * ‖s k - l‖)
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun i => ?_) ?_
    · have h := norm_tsum_le_tsum_norm (f := fun k => a i k * (s k - l))
        (by simpa only [norm_mul] using hsd i)
      simpa only [norm_mul] using h
    · rw [Metric.tendsto_nhds]
      intro e he
      have hC : 0 < |C| + 1 := by positivity
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hd) (e / 2 / (|C| + 1)) (by positivity)
      have hfin : Tendsto (fun i => ∑ k ∈ Finset.range K, ‖a i k‖ * B) L (𝓝 0) := by
        have : Tendsto (fun i => ∑ k ∈ Finset.range K, ‖a i k‖ * B) L
            (𝓝 (∑ k ∈ Finset.range K, ‖(0 : ℂ)‖ * B)) :=
          tendsto_finsetSum _ fun k _ => (h2 k).norm.mul_const B
        simpa using this
      filter_upwards [(Metric.tendsto_nhds.1 hfin) (e / 2) (by positivity)] with i hi
      rw [Real.dist_eq, sub_zero] at hi ⊢
      have hi' := (le_abs_self _).trans_lt hi
      rw [abs_of_nonneg (tsum_nonneg fun _ => by positivity),
        ← (hsd i).sum_add_tsum_nat_add K]
      have t1 : ∑ k ∈ Finset.range K, ‖a i k‖ * ‖s k - l‖ ≤
          ∑ k ∈ Finset.range K, ‖a i k‖ * B :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB' k) (norm_nonneg _)
      have hsh := (summable_nat_add_iff K).2 (h1 i)
      have t2 : ∑' k, ‖a i (k + K)‖ * ‖s (k + K) - l‖ ≤ e / 2 := by
        calc _ ≤ ∑' k, ‖a i (k + K)‖ * (e / 2 / (|C| + 1)) := by
              refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff K).2 (hsd i))
                (hsh.mul_right _)
              have h := hK (k + K) (Nat.le_add_left _ _)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
              exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
          _ = (∑' k, ‖a i (k + K)‖) * (e / 2 / (|C| + 1)) := tsum_mul_right
          _ ≤ (|C| + 1) * (e / 2 / (|C| + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h4 := (h1 i).sum_add_tsum_nat_add K
              have h5 : 0 ≤ ∑ k ∈ Finset.range K, ‖a i k‖ :=
                Finset.sum_nonneg fun _ _ => norm_nonneg _
              linarith [h1' i, le_abs_self C]
          _ = e / 2 := by field_simp
      linarith
  have h5 := key.add (h3.mul_const l)
  rw [zero_add, one_mul] at h5
  refine h5.congr fun i => ?_
  rw [← tsum_mul_right, ← (hsd' i).tsum_add ((h1 i).of_norm.mul_right l)]
  exact tsum_congr fun k => by ring

/-- A sequence with the limit `0`, as an element of the Banach space `C₀(ℕ, ℂ)`. -/
def nullSeq (s : ℕ → ℂ) (hs : Tendsto s atTop (𝓝 0)) : C₀(ℕ, ℂ) where
  toFun := s
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

/-- The elements of `C₀(ℕ, ℂ)` tend to `0`. -/
theorem tendsto_of_nullSeq (f : C₀(ℕ, ℂ)) : Tendsto f atTop (𝓝 0) := by
  have h := f.zero_at_infty'
  rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

/-- The norm of a null sequence bounds its terms. -/
theorem norm_apply_le_nullSeq (f : C₀(ℕ, ℂ)) (k : ℕ) : ‖f k‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm k

/-- The functional `f ↦ ∑_k a_k f_k` on null sequences, for an absolutely summable `a`. -/
noncomputable def rowFunctional (a : ℕ → ℂ) (ha : Summable fun k => ‖a k‖) : C₀(ℕ, ℂ) →L[ℂ] ℂ :=
  have hs (f : C₀(ℕ, ℂ)) : Summable fun k => ‖a k * f k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_nullSeq f k) (norm_nonneg _))
      (ha.mul_right ‖f‖)
  LinearMap.mkContinuous
    { toFun := fun f => ∑' k, a k * f k
      map_add' := fun f g => by
        rw [← (hs f).of_norm.tsum_add (hs g).of_norm]
        exact tsum_congr fun k => by rw [add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun k => by
          rw [smul_apply, smul_eq_mul]
          ring }
    (∑' k, ‖a k‖) fun f => by
      refine (norm_tsum_le_tsum_norm (hs f)).trans ?_
      rw [← tsum_mul_right]
      refine (hs f).tsum_le_tsum (fun k => ?_) (ha.mul_right _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_nullSeq f k) (norm_nonneg _)

/-- The value of the functional. -/
theorem rowFunctional_apply (a : ℕ → ℂ) (ha : Summable fun k => ‖a k‖) (f : C₀(ℕ, ℂ)) :
    rowFunctional a ha f = ∑' k, a k * f k := rfl

/-- The finite sums of the absolute values of the coefficients are at most the norm of the
functional. -/
theorem sum_norm_le_rowFunctional (a : ℕ → ℂ) (ha : Summable fun k => ‖a k‖) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖a k‖ ≤ ‖rowFunctional a ha‖ := by
  classical
  set u : ℕ → ℂ := fun k => if k < N then (starRingEnd ℂ) (a k) / ‖a k‖ else 0 with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    simp [hu, not_lt.2 hk]
  have hun (k : ℕ) : ‖u k‖ ≤ 1 := by
    by_cases hk : k < N
    · simp only [hu, hk, ite_true, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    · simp [hu, hk]
  have hnorm : ‖nullSeq u hu0‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le zero_le_one).2 hun
  have hval : rowFunctional a ha (nullSeq u hu0) = ((∑ k ∈ Finset.range N, ‖a k‖ : ℝ) : ℂ) := by
    rw [rowFunctional_apply, tsum_eq_sum (s := Finset.range N) fun k hk => ?_]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : (nullSeq u hu0) k = (starRingEnd ℂ) (a k) / ‖a k‖ :=
        ite_eq_left (Finset.mem_range.1 hk)
      rw [h1, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      by_cases h0 : ‖a k‖ = 0
      · simp [h0]
      · have : ((‖a k‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
        push_cast
        field_simp
    · have h1 : (nullSeq u hu0) k = 0 := ite_eq_right (by simpa using hk)
      rw [h1, mul_zero]
  have h2 := (rowFunctional a ha).le_opNorm (nullSeq u hu0)
  rw [hval, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

/-- A row of a matrix that sums all null sequences is absolutely summable. -/
theorem summable_row {a : ℕ → ℂ}
    (h : ∀ f : C₀(ℕ, ℂ), ∃ t, Tendsto (fun N => ∑ k ∈ Finset.range N, a k * f k) atTop (𝓝 t)) :
    Summable fun k => ‖a k‖ := by
  classical
  set b : ℕ → ℕ → ℂ := fun N k => if k < N then a k else 0 with hb
  have hb0 (N k : ℕ) (hk : k ∉ Finset.range N) : b N k = 0 := ite_eq_right (by simpa using hk)
  have hbs (N : ℕ) : Summable fun k => ‖b N k‖ :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by rw [hb0 N k hk, norm_zero]
  have hv (N : ℕ) (f : C₀(ℕ, ℂ)) :
      rowFunctional (b N) (hbs N) f = ∑ k ∈ Finset.range N, a k * f k := by
    rw [rowFunctional_apply, tsum_eq_sum (s := Finset.range N) fun k hk => by
      rw [hb0 N k hk, zero_mul]]
    exact Finset.sum_congr rfl fun k hk => by
      rw [show b N k = a k from ite_eq_left (Finset.mem_range.1 hk)]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun N => rowFunctional (b N) (hbs N)) fun f => by
    obtain ⟨t, ht⟩ := h f
    obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
    exact ⟨C, fun N => by rw [hv]; exact hC ⟨N, rfl⟩⟩
  refine summable_of_sum_range_le (c := C) (fun _ => norm_nonneg _) fun N => ?_
  refine le_trans (le_of_eq ?_) ((sum_norm_le_rowFunctional (b N) (hbs N) N).trans (hC N))
  exact Finset.sum_congr rfl fun k hk => by
    rw [show b N k = a k from ite_eq_left (Finset.mem_range.1 hk)]

/-- *Silverman-Toeplitz theorem.* The complex matrix `A = (a_{nk})` is regular if and only if
1. there is a number `C` with `∑_k |a_{nk}| ≤ C` for every `n`;
2. for each `k`, `a_{nk} → 0` as `n → ∞`;
3. `∑_k a_{nk} → 1` as `n → ∞`. -/
@[book "thm:smby-silverman-toeplitz"]
theorem smby_silverman_toeplitz (A : ℕ → ℕ → ℂ) :
    (matrixMethod A).IsRegular ↔
      (∃ C : ℝ, ∀ n, (Summable fun k => ‖A n k‖) ∧ ∑' k, ‖A n k‖ ≤ C) ∧
      (∀ k, Tendsto (fun n => A n k) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∑' k, A n k) atTop (𝓝 1) := by
  constructor
  · intro h
    have hrow (n : ℕ) : Summable fun k => ‖A n k‖ := summable_row fun f => by
      obtain ⟨t, ht, -⟩ := h f 0 (tendsto_of_nullSeq f)
      exact ⟨t n, ht n⟩
    refine ⟨?_, fun k => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => rowFunctional (A n) (hrow n)) fun f => by
        obtain ⟨t, ht, hl⟩ := h f 0 (tendsto_of_nullSeq f)
        obtain ⟨C, hC⟩ := hl.norm.bddAbove_range
        refine ⟨C, fun n => ?_⟩
        have hs : Summable fun k => A n k * f k := by
          refine Summable.of_norm_bounded ((hrow n).mul_right ‖f‖) fun k => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_apply_le_nullSeq f k) (norm_nonneg _)
        rw [rowFunctional_apply, tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (ht n)]
        exact hC ⟨n, rfl⟩
      exact ⟨C, fun n => ⟨hrow n, (hrow n).tsum_le_of_sum_range_le fun N =>
        (sum_norm_le_rowFunctional (A n) (hrow n) N).trans (hC n)⟩⟩
    · have h0 : Tendsto (Pi.single k (1 : ℂ) : ℕ → ℂ) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop k] with j hj
        rw [Pi.single_eq_of_ne hj.ne']
      obtain ⟨t, ht, hl⟩ := h _ 0 h0
      refine hl.congr fun n => tendsto_nhds_unique (ht n) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop k] with N hN
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun hk => absurd (Finset.mem_range.2 hN) hk), Pi.single_eq_same, mul_one]
    · obtain ⟨t, ht, hl⟩ := h (fun _ => 1) 1 tendsto_const_nhds
      refine hl.congr fun n => tendsto_nhds_unique (ht n) ?_
      simpa using (hrow n).of_norm.hasSum.tendsto_sum_nat
  · rintro ⟨⟨C, hC⟩, h2, h3⟩ s l hs
    refine ⟨fun n => ∑' k, A n k * s k, fun n => ?_,
      tendsto_tsum_mul_of_rows (fun n => (hC n).1) (fun n => (hC n).2) h2 h3 hs⟩
    obtain ⟨B, hB⟩ := hs.norm.bddAbove_range
    refine (Summable.of_norm_bounded ((hC n).1.mul_right B) fun k => ?_).hasSum.tendsto_sum_nat
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨k, rfl⟩) (norm_nonneg _)

/-- One half of `smby_core`. -/
theorem limsup_mean_le {A : ℕ → ℕ → ℝ} (hA : ∀ n k, 0 ≤ A n k)
    (h : (matrixMethod fun n k => (A n k : ℂ)).IsRegular) {s : ℕ → ℝ} {B : ℝ}
    (hB : ∀ k, |s k| ≤ B) :
    (∀ n, Summable fun k => A n k * s k) ∧
      (∃ D : ℝ, ∀ n, |∑' k, A n k * s k| ≤ D) ∧
      limsup (fun n => ∑' k, A n k * s k) atTop ≤ limsup s atTop := by
  obtain ⟨⟨C, hC⟩, h2, h3⟩ := (smby_silverman_toeplitz _).1 h
  have hrow (n : ℕ) : Summable fun k => A n k := by
    simpa [abs_of_nonneg (hA n _)] using (hC n).1
  have hle (n : ℕ) : ∑' k, A n k ≤ C := by simpa [abs_of_nonneg (hA n _)] using (hC n).2
  have hsum {u : ℕ → ℝ} {D : ℝ} (hu : ∀ k, |u k| ≤ D) (n : ℕ) :
      Summable fun k => A n k * u k := by
    refine Summable.of_norm_bounded ((hrow n).mul_right D) fun k => ?_
    rw [norm_mul, Real.norm_of_nonneg (hA n k)]
    exact mul_le_mul_of_nonneg_left (hu k) (hA n k)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hbd (n : ℕ) : |∑' k, A n k * s k| ≤ C * B := by
    have h1 : ‖∑' k, A n k * s k‖ ≤ ∑' k, A n k * B := by
      refine tsum_of_norm_bounded ((hrow n).mul_right B).hasSum fun k => ?_
      rw [norm_mul, Real.norm_of_nonneg (hA n k)]
      exact mul_le_mul_of_nonneg_left (hB k) (hA n k)
    rw [tsum_mul_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hle n) hB0)
  refine ⟨hsum hB, ⟨C * B, hbd⟩, ?_⟩
  have hsb : IsBoundedUnder (· ≤ ·) atTop s :=
    isBoundedUnder_of ⟨B, fun k => (abs_le.1 (hB k)).2⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hev := eventually_lt_of_limsup_lt hc hsb
  -- The sequence `max (s_k) c` is `c` from some index on, so its means tend to `c`.
  have hu : Tendsto (fun k => ((max (s k) c : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    rw [max_eq_right hk.le]
  have hub (k : ℕ) : |max (s k) c| ≤ max B |c| := by
    rcases max_choice (s k) c with h4 | h4 <;> rw [h4]
    · exact (hB k).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hmean := tendsto_tsum_mul_of_rows (fun n => (hC n).1) (fun n => (hC n).2) h2 h3 hu
  have hmean' : Tendsto (fun n => ∑' k, A n k * max (s k) c) atTop (𝓝 c) := by
    have h5 := (Complex.continuous_re.tendsto _).comp hmean
    refine h5.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_re (∑' k, A n k * max (s k) c), Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
  rw [← hmean'.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_) ?_ hmean'.isBoundedUnder_le
  · exact (hsum hB n).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (le_max_left _ _) (hA n k)) (hsum hub n)
  · exact (isBoundedUnder_of ⟨-(C * B), fun n => (abs_le.1 (hbd n)).1⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

/-- *The limits stay between lim inf and lim sup.* Let `A` be a regular matrix with `a_{nk} ≥ 0`.
For each bounded real sequence `(s_k)`, the means `t_n = ∑_k a_{nk} s_k` satisfy
`lim inf s_k ≤ lim inf t_n ≤ lim sup t_n ≤ lim sup s_k`. -/
@[book "prop:smby-core"]
theorem smby_core {A : ℕ → ℕ → ℝ} (hA : ∀ n k, 0 ≤ A n k)
    (h : (matrixMethod fun n k => (A n k : ℂ)).IsRegular) {s : ℕ → ℝ} {B : ℝ}
    (hB : ∀ k, |s k| ≤ B) :
    (∀ n, Summable fun k => A n k * s k) ∧
      liminf s atTop ≤ liminf (fun n => ∑' k, A n k * s k) atTop ∧
      liminf (fun n => ∑' k, A n k * s k) atTop ≤ limsup (fun n => ∑' k, A n k * s k) atTop ∧
      limsup (fun n => ∑' k, A n k * s k) atTop ≤ limsup s atTop := by
  obtain ⟨h1, ⟨D, hD⟩, h2⟩ := limsup_mean_le hA h hB
  obtain ⟨-, -, h3⟩ := limsup_mean_le hA h (s := fun k => -s k) (B := B)
    (fun k => by rw [abs_neg]; exact hB k)
  have hbl {u : ℕ → ℝ} {E : ℝ} (hu : ∀ k, |u k| ≤ E) :
      IsBoundedUnder (· ≤ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨isBoundedUnder_of ⟨E, fun k => (abs_le.1 (hu k)).2⟩,
      isBoundedUnder_of ⟨-E, fun k => (abs_le.1 (hu k)).1⟩⟩
  have hneg {u : ℕ → ℝ} {E : ℝ} (hu : ∀ k, |u k| ≤ E) :
      limsup (fun k => -u k) atTop = -liminf u atTop := by
    simpa using limsup_const_sub atTop u 0 (hbl hu).1.isCoboundedUnder_ge (hbl hu).2
  refine ⟨h1, ?_, liminf_le_limsup (hbl hD).1 (hbl hD).2, h2⟩
  simp only [mul_neg, tsum_neg] at h3
  rw [hneg hB, hneg hD] at h3
  linarith

/-! ## The means of Cesàro, Euler and Nörlund -/

/-- The number `A_n^k = (k + 1)(k + 2) ⋯ (k + n) / n!`, for a real `k`. -/
noncomputable def cesaroNumber (k : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (k + (i + 1))) / n !

/-- Let `k > -1` be a real number. The *Cesàro mean of order `k`* of the series `∑ a_n` is
`σ_n^k = 1 / A_n^k ∑_{j = 0}^n A_{n - j}^k a_j`.

Partial: These are the means. Summability `(C, k)` is left out here, it is `IsCesaroSummable`. -/
@[book "def:smby-cesaro-order"]
noncomputable def cesaroMean (k : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  1 / (cesaroNumber k n : ℂ) * ∑ j ∈ Finset.range (n + 1), (cesaroNumber k (n - j) : ℂ) * a j

/-- The series `∑ a_n` is *summable `(C, k)`* to `s` if `σ_n^k → s`.

Partial: This is the summability `(C, k)`. The means are left out here, they are `cesaroMean`. -/
@[book "def:smby-cesaro-order"]
def IsCesaroSummable (k : ℝ) (a : ℕ → ℂ) (s : ℂ) : Prop :=
  Tendsto (cesaroMean k a) atTop (𝓝 s)

/-- The means of order `0` are the partial sums. -/
theorem cesaroMean_zero (a : ℕ → ℂ) (n : ℕ) : cesaroMean 0 a n = partialSum a n := by
  have h (n : ℕ) : cesaroNumber 0 n = 1 := by
    have h1 : ∏ i ∈ Finset.range n, ((0 : ℝ) + (i + 1)) = n ! := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      exact Finset.prod_congr rfl fun _ _ => by ring
    rw [cesaroNumber, h1, div_self (by exact_mod_cast n.factorial_ne_zero)]
  simp [cesaroMean, partialSum, h]

/-- Let `q > 0`. The `(E, q)` means of a series with the partial sums `s_n` are
`t_n = (1 + q) ^ (-n) ∑_{k = 0}^n binom(n, k) q ^ (n - k) s_k`.

Partial: These are the means. The summability `(E, q)` with the Euler sum is left out here, it is
`IsEulerSummable`. -/
@[book "def:smby-euler"]
noncomputable def eulerMean (q : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  1 / (1 + q : ℂ) ^ n *
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (q : ℂ) ^ (n - k) * partialSum a k

/-- If the means `t_n` tend to `s`, the series is *summable `(E, q)`*, and `s` is its *Euler
sum*.

Partial: This is the summability `(E, q)` with the Euler sum. The means are left out here, they are
`eulerMean`. -/
@[book "def:smby-euler"]
def IsEulerSummable (q : ℝ) (a : ℕ → ℂ) (s : ℂ) : Prop :=
  Tendsto (eulerMean q a) atTop (𝓝 s)

/-- If `|w| ≥ 1` and the powers `w ^ n` converge, then `w = 1`. -/
theorem eq_one_of_tendsto_pow {w l : ℂ} (hw : 1 ≤ ‖w‖)
    (h : Tendsto (fun n : ℕ => w ^ n) atTop (𝓝 l)) : w = 1 := by
  have h1 : Tendsto (fun n : ℕ => w ^ (n + 1)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).2 h
  have h2 : Tendsto (fun n : ℕ => w ^ (n + 1)) atTop (𝓝 (l * w)) := by
    simpa only [pow_succ] using h.mul_const w
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : 1 ≤ ‖l‖ := by
    refine ge_of_tendsto h.norm (Eventually.of_forall fun n => ?_)
    rw [norm_pow]
    exact one_le_pow₀ hw
  have h5 : l ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h4)
  exact (mul_left_cancel₀ h5 (by rw [mul_one]; exact h3)).symm

/-- The partial sums of the geometric series, for `z ≠ 1`. -/
theorem partialSum_geometric {z : ℂ} (hz : z ≠ 1) (n : ℕ) :
    partialSum (fun k => z ^ k) n = (1 - z * z ^ n) / (1 - z) := by
  rw [partialSum, geom_sum_eq hz, ← neg_div_neg_eq, pow_succ]
  ring_nf

/-- *Euler's means of the geometric series.* Let `q > 0`. The series `∑ z ^ n` is summable `(E, q)`
exactly if `|z + q| < 1 + q`, and then its sum is `1 / (1 - z)`. -/
@[book "prop:smby-euler-geometric"]
theorem smby_euler_geometric {q : ℝ} (hq : 0 < q) (z : ℂ) :
    ((∃ s, IsEulerSummable q (fun n => z ^ n) s) ↔ ‖z + q‖ < 1 + q) ∧
      (‖z + q‖ < 1 + q → IsEulerSummable q (fun n => z ^ n) (1 / (1 - z))) := by
  have hq1 : (0 : ℝ) < 1 + q := by linarith
  have hqc : (1 + q : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
  have hnq : ‖(1 + q : ℂ)‖ = 1 + q := by
    rw [show (1 + q : ℂ) = ((1 + q : ℝ) : ℂ) by push_cast; ring, Complex.norm_of_nonneg hq1.le]
  have hbin (w : ℂ) (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (q : ℂ) ^ (n - k) * w ^ k = (w + q) ^ n := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmean (hz : z ≠ 1) (n : ℕ) : eulerMean q (fun n => z ^ n) n =
      (1 - z * ((z + q) / (1 + q)) ^ n) / (1 - z) := by
    have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (q : ℂ) ^ (n - k) *
        partialSum (fun n => z ^ n) k = ((1 + q) ^ n - z * (z + q) ^ n) / (1 - z) := by
      rw [← hbin z n, ← hbin 1 n, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialSum_geometric hz, one_pow]
      ring
    have h2 : (1 + q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hqc
    rw [eulerMean, h1, div_pow]
    field_simp
  have hsuf (h : ‖z + q‖ < 1 + q) : IsEulerSummable q (fun n => z ^ n) (1 / (1 - z)) := by
    have hz : z ≠ 1 := by
      rintro rfl
      rw [hnq] at h
      exact lt_irrefl _ h
    have hw : ‖(z + q) / (1 + q)‖ < 1 := by rwa [norm_div, hnq, div_lt_one hq1]
    have h1 := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).const_mul z).const_sub 1).div_const
      (1 - z)
    rw [mul_zero, sub_zero] at h1
    exact h1.congr fun n => (hmean hz n).symm
  refine ⟨⟨?_, fun h => ⟨_, hsuf h⟩⟩, hsuf⟩
  rintro ⟨s, hs⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hs1 : Tendsto (eulerMean q fun n => z ^ n) atTop (𝓝 s) := hs
  by_cases hz : z = 1
  · -- The partial sums are `k + 1`, and the means are `1 + n / (1 + q)`.
    subst hz
    have h1 (n : ℕ) : eulerMean q (fun n => (1 : ℂ) ^ n) n = 1 + (n / (1 + q) : ℝ) := by
      have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (q : ℂ) ^ (n - k) *
          partialSum (fun n => (1 : ℂ) ^ n) k = (1 + q) ^ n + n * (1 + q) ^ (n - 1) := by
        have h3 (k : ℕ) : partialSum (fun n => (1 : ℂ) ^ n) k = k + 1 := by simp [partialSum]
        simp only [h3]
        cases n with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ']
          have h4 : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℂ) *
              (q : ℂ) ^ (n + 1 - (k + 1)) * ((k + 1 : ℕ) + 1) =
              (n + 1 : ℕ) * (1 + q) ^ n + ∑ k ∈ Finset.range (n + 1),
                ((n + 1).choose (k + 1) : ℂ) * (q : ℂ) ^ (n + 1 - (k + 1)) * 1 ^ (k + 1) := by
            rw [← hbin 1 n, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h5 : ((n + 1).choose (k + 1) : ℂ) * (k + 1) = (n + 1) * n.choose k := by
              exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
            rw [Nat.add_sub_add_right, one_pow, one_pow]
            push_cast
            linear_combination (q : ℂ) ^ (n - k) * h5
          rw [h4]
          have h6 := hbin 1 (n + 1)
          rw [Finset.sum_range_succ'] at h6
          simp only [Nat.add_sub_cancel]
          rw [← h6]
          push_cast
          ring
      rw [eulerMean, h2]
      cases n with
      | zero => simp
      | succ n =>
        have h7 : (1 + q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hqc
        rw [Nat.add_sub_cancel, pow_succ]
        push_cast
        field_simp
    have h2 := (Complex.continuous_re.tendsto _).comp hs1
    have h3 : Tendsto (fun n : ℕ => 1 + (n : ℝ) / (1 + q)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const hq1)
    refine not_tendsto_nhds_of_tendsto_atTop h3 _ (h2.congr fun n => ?_)
    rw [Function.comp_apply, h1, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  · have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_add, Complex.norm_of_nonneg hq.le] at hlt
      linarith
    have hw : 1 ≤ ‖(z + q) / (1 + q)‖ := by rwa [norm_div, hnq, le_div_iff₀ hq1, one_mul]
    have h1 : Tendsto (fun n : ℕ => ((z + q) / (1 + q)) ^ n) atTop (𝓝 ((1 - s * (1 - z)) / z)) := by
      refine (((hs1.mul_const (1 - z)).const_sub 1).div_const z).congr fun n => ?_
      rw [hmean hz]
      field_simp
      ring
    have h2 := eq_one_of_tendsto_pow hw h1
    rw [div_eq_one_iff_eq hqc] at h2
    exact hz (add_right_cancel h2)

/-- The conditions on the weights of a Nörlund mean: `p_0 > 0` and `p_n ≥ 0`. -/
structure IsNorlundWeight (p : ℕ → ℝ) : Prop where
  /-- The first weight is positive. -/
  pos : 0 < p 0
  /-- The weights are not negative. -/
  nonneg : ∀ n, 0 ≤ p n

/-- The sum `P_n = p_0 + ⋯ + p_n` of the weights. -/
def weightSum (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), p k

/-- Let `p_0 > 0` and `p_n ≥ 0`, and `P_n = p_0 + ⋯ + p_n`. The *Nörlund mean* of `(s_n)` with the
weights `p` is `t_n = 1 / P_n ∑_{k = 0}^n p_{n - k} s_k`. -/
@[book "def:smby-norlund"]
noncomputable def norlundMean (p : ℕ → ℝ) (s : ℕ → ℂ) (n : ℕ) : ℂ :=
  1 / (weightSum p n : ℂ) * ∑ k ∈ Finset.range (n + 1), (p (n - k) : ℂ) * s k

/-- The method of the Nörlund means with the weights `p`. -/
def norlundMethod (p : ℕ → ℝ) : SummabilityMethod where
  Sums s l := Tendsto (norlundMean p s) atTop (𝓝 l)
  unique := tendsto_nhds_unique

/-- The sums of the weights are positive. -/
theorem IsNorlundWeight.weightSum_pos {p : ℕ → ℝ} (hp : IsNorlundWeight p) (n : ℕ) :
    0 < weightSum p n := by
  rw [weightSum, Finset.sum_range_succ']
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => hp.nonneg _) hp.pos

/-- *Regular Nörlund means.* The Nörlund method with the weights `p` is regular if and only if
`p_n / P_n → 0`. -/
@[book "thm:smby-norlund-regular"]
theorem smby_norlund_regular {p : ℕ → ℝ} (hp : IsNorlundWeight p) :
    (norlundMethod p).IsRegular ↔ Tendsto (fun n => p n / weightSum p n) atTop (𝓝 0) := by
  constructor
  · intro h
    have h0 : Tendsto (Pi.single 0 (1 : ℂ) : ℕ → ℂ) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      rw [Pi.single_eq_of_ne hj.ne']
    have h1 : Tendsto (norlundMean p (Pi.single 0 1)) atTop (𝓝 0) := h _ 0 h0
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, norlundMean, Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ => by rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero]]
    rw [Pi.single_eq_same, zero_add, mul_one, Nat.sub_zero, one_div, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro h s l hs
    classical
    set a : ℕ → ℕ → ℂ := fun n k =>
      if k ∈ Finset.range (n + 1) then ((p (n - k) / weightSum p n : ℝ) : ℂ) else 0 with ha
    have ha0 (n k : ℕ) (hk : k ∉ Finset.range (n + 1)) : a n k = 0 := ite_eq_right hk
    have ha1 (n k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        a n k = ((p (n - k) / weightSum p n : ℝ) : ℂ) := ite_eq_left hk
    have hP := hp.weightSum_pos
    have hsum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), p (n - k) / weightSum p n = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq (hP n).ne', weightSum]
      have := Finset.sum_range_reflect p (n + 1)
      simpa using this
    have hn1 (n : ℕ) : ∑' k, ‖a n k‖ = 1 := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by rw [ha0 n k hk, norm_zero],
        ← hsum n]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ha1 n k hk, Complex.norm_of_nonneg (div_nonneg (hp.nonneg _) (hP n).le)]
    have hs1 (n : ℕ) : ∑' k, a n k = 1 := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => ha0 n k hk,
        Finset.sum_congr rfl (ha1 n), ← Complex.ofReal_sum, hsum n, Complex.ofReal_one]
    have hmono {m n : ℕ} (hmn : m ≤ n) : weightSum p m ≤ weightSum p n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)) fun _ _ _ => hp.nonneg _
    have h2 (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (h.comp (tendsto_sub_atTop_nat k))
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [ha1 n k (Finset.mem_range.2 (Nat.lt_succ_of_le hn)),
        Complex.norm_of_nonneg (div_nonneg (hp.nonneg _) (hP n).le), Function.comp_apply]
      exact div_le_div_of_nonneg_left (hp.nonneg _) (hP _) (hmono (Nat.sub_le n k))
    have h3 := tendsto_tsum_mul_of_rows (C := 1) (a := a) (L := atTop)
      (fun n => summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => by
        rw [ha0 n k hk, norm_zero])
      (fun n => (hn1 n).le) h2 (tendsto_const_nhds.congr fun n => (hs1 n).symm) hs
    refine Tendsto.congr (fun n => ?_) h3
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by rw [ha0 n k hk, zero_mul],
      norlundMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ha1 n k hk]
    push_cast
    ring

/-! ## Borel's method -/

/-- The function `a(t) = ∑_n a_n t ^ n / n!` of a series. -/
noncomputable def borelFun (a : ℕ → ℂ) (t : ℝ) : ℂ := ∑' n, a n * ((t : ℂ) ^ n / n !)

/-- Let `a(t) = ∑ a_n t ^ n / n!` converge for all `t ≥ 0`. A power series that converges for all
`t ≥ 0` converges absolutely, so the condition is `Summable`. The series `∑ a_n` is *Borel summable*
with the *Borel sum* `s` if `∫_0^T e ^ (-t) a(t) dt → s` as `T → ∞`. -/
@[book "def:smby-borel"]
def HasBorelSum (a : ℕ → ℂ) (s : ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Summable fun n => a n * ((t : ℂ) ^ n / n !)) ∧
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (Real.exp (-t) : ℂ) * borelFun a t) atTop (𝓝 s)

/-- The series of `borelFun` converges for bounded coefficients. -/
theorem summable_borel {c : ℕ → ℂ} {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (t : ℝ) :
    Summable fun n => c n * ((t : ℂ) ^ n / n !) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |t|).mul_left B) fun n => ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

/-- The derivative of `∑ c_n t ^ n / n!` has the coefficients `c_{n + 1}`. -/
theorem hasDerivAt_borelFun {c : ℕ → ℂ} {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (t : ℝ) :
    HasDerivAt (borelFun c) (borelFun (fun n => c (n + 1)) t) t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hc 0)
  set R : ℝ := |t| + 1 with hR
  have hR0 : 0 < R := by positivity
  set u : ℕ → ℝ := fun n => B * (n * R ^ (n - 1) / n !) with hu
  have hstep (n : ℕ) (y : ℂ) : ((n + 1 : ℕ) : ℂ) * y ^ n / (n + 1)! = y ^ n / n ! := by
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have hus : Summable u := by
    refine Summable.mul_left B ((summable_nat_add_iff 1).1 ?_)
    refine (Real.summable_pow_div_factorial R).congr fun n => ?_
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h2 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (u := u) (t := Metric.ball (0 : ℝ) R)
    (g := fun n (y : ℝ) => c n * ((y : ℂ) ^ n / n !))
    (g' := fun n (y : ℝ) => c n * ((n : ℂ) * (y : ℂ) ^ (n - 1) / n !)) (y₀ := 0) (y := t) hus
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => by
      have h1 := ((hasDerivAt_pow n (y : ℂ)).comp_ofReal.div_const (n ! : ℂ)).const_mul (c n)
      simpa using h1)
    (fun n y hy => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_natCast]
      refine mul_le_mul (hc n) ?_ (by positivity) hB
      gcongr)
    (Metric.mem_ball_self hR0) (summable_borel hc 0)
    (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
  refine key.congr_deriv ?_
  have hs : Summable fun n => c n * ((n : ℂ) * (t : ℂ) ^ (n - 1) / n !) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine (summable_borel (c := fun n => c (n + 1)) (fun n => hc (n + 1)) t).congr fun n => ?_
    rw [Nat.add_sub_cancel, hstep]
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, Nat.add_sub_cancel, hstep]
  rfl

/-- The two forms of Borel's method: `∫_0^T e ^ (-t) a(t) dt = e ^ (-T) S(T) - e ^ (-T) a(T)`, for a
series with bounded terms and bounded partial sums. -/
theorem integral_borel_eq {a : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    (hS : ∀ n, ‖partialSum a n‖ ≤ B) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (Real.exp (-t) : ℂ) * borelFun a t =
      (Real.exp (-T) : ℂ) * borelFun (partialSum a) T - (Real.exp (-T) : ℂ) * borelFun a T := by
  have he (t : ℝ) : HasDerivAt (fun y : ℝ => (Real.exp (-y) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa using h1.ofReal_comp
  have hrel (t : ℝ) : borelFun (fun n => partialSum a (n + 1)) t =
      borelFun (partialSum a) t + borelFun (fun n => a (n + 1)) t := by
    rw [borelFun, borelFun, borelFun, ← (summable_borel hS t).tsum_add
      (summable_borel (c := fun n => a (n + 1)) (fun n => ha (n + 1)) t)]
    refine tsum_congr fun n => ?_
    rw [partialSum, Finset.sum_range_succ, ← partialSum]
    ring
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => (Real.exp (-y) : ℂ) * borelFun (partialSum a) y -
      (Real.exp (-y) : ℂ) * borelFun a y) ((Real.exp (-t) : ℂ) * borelFun a t) t := by
    convert ((he t).mul (hasDerivAt_borelFun hS t)).sub ((he t).mul (hasDerivAt_borelFun ha t))
      using 1
    rw [hrel]
    ring
  have hcont : Continuous (borelFun a) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_borelFun ha t).continuousAt
  have hcont' : Continuous fun t : ℝ => (Real.exp (-t) : ℂ) * borelFun a t :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul hcont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont'.intervalIntegrable _ _)]
  have h0 (c : ℕ → ℂ) : borelFun c 0 = c 0 := by
    rw [borelFun, tsum_eq_single 0 fun n hn => by simp [hn]]
    simp
  have h1 : partialSum a 0 = a 0 := by simp [partialSum]
  simp only [h0, h1, sub_self, sub_zero]

/-- The means with the weights of Poisson: if `c_n → l`, then `e ^ (-T) ∑ c_n T ^ n / n! → l` as
`T → ∞`. -/
theorem tendsto_poisson_mean {c : ℕ → ℂ} {l : ℂ} (hc : Tendsto c atTop (𝓝 l)) :
    Tendsto (fun T : ℝ => (Real.exp (-T) : ℂ) * borelFun c T) atTop (𝓝 l) := by
  set w : ℝ → ℕ → ℝ := fun T n => Real.exp (-|T|) * (|T| ^ n / n !) with hw
  have hw0 (T : ℝ) (n : ℕ) : 0 ≤ w T n := by positivity
  have hwn (T : ℝ) (n : ℕ) : ‖(w T n : ℂ)‖ = w T n := Complex.norm_of_nonneg (hw0 T n)
  have hexp (x : ℝ) : ∑' n : ℕ, x ^ n / n ! = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hws (T : ℝ) : Summable (w T) := (Real.summable_pow_div_factorial |T|).mul_left _
  have hw1 (T : ℝ) : ∑' n, w T n = 1 := by
    rw [tsum_mul_left, hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 (n : ℕ) : Tendsto (fun T => (w T n : ℂ)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun T : ℝ => T ^ n * Real.exp (-T) / n !) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const (n ! : ℝ)
    have h4 : Tendsto (fun T => w T n) atTop (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with T hT
      simp only [hw, abs_of_nonneg hT]
      ring
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h4
  have h3 (T : ℝ) : ∑' n, (w T n : ℂ) = 1 := by
    rw [← Complex.ofReal_tsum, hw1, Complex.ofReal_one]
  have key := tendsto_tsum_mul_of_rows (L := atTop) (a := fun T n => (w T n : ℂ)) (C := 1)
    (fun T => by simpa only [hwn] using hws T) (fun T => by simp only [hwn, hw1, le_refl]) h2
    (tendsto_const_nhds.congr fun T => (h3 T).symm) hc
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [borelFun, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [hw, abs_of_nonneg hT]
  push_cast
  ring

/-- *Borel's method is regular.* Let `∑ a_n` converge with the sum `s`. Then `a(t)` converges for
all `t`, `e ^ (-T) S(T) → s` as `T → ∞`, where `S(t) = ∑ s_n t ^ n / n!` with the partial sums
`s_n`, and the series is Borel summable to `s`. -/
@[book "thm:smby-borel-regular"]
theorem smby_borel_regular {a : ℕ → ℂ} {s : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    (∀ t : ℝ, Summable fun n => a n * ((t : ℂ) ^ n / n !)) ∧
      Tendsto (fun T : ℝ => (Real.exp (-T) : ℂ) * borelFun (partialSum a) T) atTop (𝓝 s) ∧
      HasBorelSum a s := by
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have h1 := ((tendsto_add_atTop_iff_nat 1).2 h).sub h
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    rw [partialSum, partialSum, Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]
  obtain ⟨B₁, hB₁⟩ := ha0.norm.bddAbove_range
  obtain ⟨B₂, hB₂⟩ := h.norm.bddAbove_range
  have hb1 (n : ℕ) : ‖a n‖ ≤ max B₁ B₂ := (hB₁ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hb2 (n : ℕ) : ‖partialSum a n‖ ≤ max B₁ B₂ := (hB₂ ⟨n, rfl⟩).trans (le_max_right _ _)
  have hE := tendsto_poisson_mean h
  refine ⟨summable_borel hb1, hE, fun t _ => summable_borel hb1 t, ?_⟩
  have h2 := hE.sub (tendsto_poisson_mean ha0)
  rw [sub_zero] at h2
  exact h2.congr fun T => (integral_borel_eq hb1 hb2 T).symm

/-! ## No sum for 1 + 2 + 3 + ⋯ -/

/-- A method is *linear* if the series that it sums form a vector space and its sum is a linear
function on this space. -/
structure SummabilityMethod.IsLinear (M : SummabilityMethod) : Prop where
  /-- The zero series has the sum `0`. -/
  zero : M.Sums (partialSum fun _ => 0) 0
  /-- Linear combinations. -/
  add_smul : ∀ (a b : ℕ → ℂ) (s t α β : ℂ), M.Sums (partialSum a) s → M.Sums (partialSum b) t →
    M.Sums (partialSum fun n => α * a n + β * b n) (α * s + β * t)

/-- A method is *stable* if, for each series, it sums `a_0 + a_1 + a_2 + ⋯` to `s` exactly if it
sums `a_1 + a_2 + a_3 + ⋯` to `s - a_0`. -/
def SummabilityMethod.IsStable (M : SummabilityMethod) : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ),
    M.Sums (partialSum a) s ↔ M.Sums (partialSum fun n => a (n + 1)) (s - a 0)

/-- *No sum for `1 + 2 + 3 + ⋯`.* Let `M` be a linear and stable summability method. Then `M` gives
no sum to `1 + 1 + 1 + ⋯` and no sum to `1 + 2 + 3 + ⋯`. -/
@[book "prop:smby-no-sum"]
theorem smby_no_sum {M : SummabilityMethod} (hl : M.IsLinear) (hs : M.IsStable) :
    (¬∃ s, M.Sums (partialSum fun _ => 1) s) ∧
      ¬∃ s, M.Sums (partialSum fun n => (n : ℂ) + 1) s := by
  have h1 : ¬∃ s, M.Sums (partialSum fun _ => 1) s := by
    rintro ⟨s, h⟩
    have h2 := M.unique h ((hs _ s).1 h)
    exact one_ne_zero (sub_eq_self.1 h2.symm)
  refine ⟨h1, ?_⟩
  rintro ⟨s, h⟩
  have h2 := hl.add_smul _ _ _ _ 1 (-1) ((hs _ s).1 h) h
  refine h1 ⟨1 * (s - (((0 : ℕ) : ℂ) + 1)) + -1 * s, ?_⟩
  convert h2 using 2
  ext n
  push_cast
  ring

end Math3.N23
