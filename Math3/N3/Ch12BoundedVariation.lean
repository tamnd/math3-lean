/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.IsometricSMul
import Math3.Core

/-!
# N3 Chapter 12: Bounded Variation and the Stieltjes Integral

The statements of Chapter 12 of N3 Real Analysis. Mathlib writes `eVariationOn f s` for the total
variation of `f` on a set `s`, with values in `[0, ∞]`, and `BoundedVariationOn f s` for a function
of bounded variation on `s`. A function on `[a, b]` is here a function on `ℝ`: the statements only
use its values on `[a, b]`.

These statements are not stated here: `prop:bv-mesh-limit`, `prop:bv-variation-continuous`, the
jump function and its properties (`lem:bv-jump-sum`, `def:bv-jump-function`, `thm:bv-jumps`), the
Cantor function `prop:bv-cantor-function`, the properties of the Riemann-Stieltjes integral
(`prop:bv-step-integrator`, `prop:bv-smooth-integrator`, `lem:bv-darboux`,
`prop:bv-darboux-criterion`, `thm:bv-rs-exists`, `prop:bv-rs-bound`, `prop:bv-rs-additive`,
`thm:bv-parts`, `prop:bv-change-variables`), `prop:bv-second-mean-value`, and the theorem of Riesz
(`prop:bv-riesz-positive`, `thm:bv-riesz`).
-/

namespace Math3.N3

open Set
open scoped ENNReal

/-! ### The total variation -/

/-- The total variation of `f : [a, b] → ℝ` is `V_a^b(f) = sup_P V(f, P)`, the supremum over all
partitions `P` of `[a, b]`. It is a number in `[0, ∞]`.

In Lean: this is `eVariationOn f (Icc a b)`. Mathlib takes the supremum of the sums
`∑ i < n, edist (f (u (i + 1))) (f (u i))` over the increasing sequences `u` in `[a, b]`. -/
@[book "def:bv-variation"]
noncomputable def variationBook (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn f (Icc a b)

/-- The sum `V(f, P)` of a partition `P` of `[a, b]` is at most the total variation. -/
theorem sum_le_variationBook (f : ℝ → ℝ) {a b : ℝ} {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u)
    (us : ∀ i, u i ∈ Icc a b) :
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ variationBook f a b :=
  eVariationOn.sum_le hu us

/-- A function `f : [a, b] → ℝ` has bounded variation when `V_a^b(f) < ∞`. -/
@[book "def:bv-bounded-variation"]
def HasBoundedVariationBook (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  variationBook f a b < ∞

/-- Bounded variation in the sense of the book is `BoundedVariationOn` of Mathlib. -/
theorem hasBoundedVariationBook_iff (f : ℝ → ℝ) (a b : ℝ) :
    HasBoundedVariationBook f a b ↔ BoundedVariationOn f (Icc a b) :=
  lt_top_iff_ne_top

/-- If `|f(x) - f(y)| ≤ L |x - y|` for all `x, y ∈ [a, b]`, then `V_a^b(f) ≤ L (b - a)`. -/
theorem variation_le_of_lipschitz {f : ℝ → ℝ} {a b : ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f (Icc a b)) : variationBook f a b ≤ L * ENNReal.ofReal (b - a) := by
  have h := hf.comp_eVariationOn_le (g := id) (s := Icc a b) (mapsTo_id _)
  rwa [Function.comp_id, eVariationOn_id_Icc] at h

/-- If `f` has the derivative `f'` on `[a, b]` and `f'` is continuous, then
`|f(y) - f(x)| ≤ ∫_x^y |f'|` for `a ≤ x ≤ y ≤ b`. -/
theorem abs_sub_le_integral_abs_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hf' : ContinuousOn f' (Icc a b))
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    |f y - f x| ≤ ∫ t in x..y, |f' t| := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have hint : IntervalIntegrable f' MeasureTheory.volume x y :=
    (hf'.mono (by rw [uIcc_of_le hxy]; exact hsub)).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    (fun t ht => (hf t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht => ((hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))).hasDerivWithinAt) hint]
  exact intervalIntegral.abs_integral_le_integral_abs hxy

/-- If `f` has a continuous derivative `f'` on `[a, b]`, then `V_a^b(f) = ∫_a^b |f'(x)| dx`. -/
theorem variation_eq_integral {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    variationBook f a b = ENNReal.ofReal (∫ x in a..b, |f' x|) := by
  rcases lt_or_ge b a with hba | hab
  · have h0 : ∫ x in a..b, |f' x| = -∫ x in b..a, |f' x| := intervalIntegral.integral_symm _ _
    rw [variationBook, Icc_eq_empty (not_le.mpr hba),
      eVariationOn.subsingleton _ subsingleton_empty, h0, ENNReal.ofReal_of_nonpos
        (neg_nonpos.mpr (intervalIntegral.integral_nonneg hba.le fun t _ => abs_nonneg _))]
  have gint : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun t => |f' t|) MeasureTheory.volume x y :=
    fun x hx y hy => (hf'.abs.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  apply le_antisymm
  · -- The variation of `f` is at most the variation of `F(x) = ∫_a^x |f'|`, which is increasing.
    set F : ℝ → ℝ := fun x => ∫ t in a..x, |f' t| with hF
    have hFsub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x = ∫ t in x..y, |f' t| :=
      fun x hx y hy => intervalIntegral.integral_interval_sub_left (gint a ha y hy) (gint a ha x hx)
    have hmono : MonotoneOn F (Icc a b) := fun x hx y hy hxy => by
      have h1 := hFsub x hx y hy
      have h2 : 0 ≤ ∫ t in x..y, |f' t| :=
        intervalIntegral.integral_nonneg hxy fun t _ => abs_nonneg _
      linarith
    have hle : variationBook f a b ≤ eVariationOn F (Icc a b) := by
      refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (eVariationOn.sum_le hu us)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := abs_sub_le_integral_abs_deriv hf hf' (us i).1 (hu (Nat.le_succ i)) (us (i + 1)).2
      rw [← hFsub _ (us i) _ (us (i + 1))] at h1
      exact h1.trans (le_abs_self _)
    have h3 := (hmono.eVariationOn_eq ha (right_mem_Icc.mpr hab)).le
    rw [inter_self] at h3
    refine hle.trans (h3.trans (le_of_eq ?_))
    simp [F]
  · -- A fine partition, and the mean value theorem on each of its intervals.
    rcases hab.eq_or_lt with rfl | hab'
    · simp
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set e : ℝ := (ε : ℝ) with he
    have hepos : 0 < e := by rw [he]; exact_mod_cast hε
    have hba : 0 < b - a := by linarith
    set g : ℝ → ℝ := fun t => |f' t| with hg
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf'.abs
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδg⟩ := huc (e / (b - a)) (div_pos hepos hba)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hNpos : (0 : ℝ) < N := lt_trans (div_pos hba hδ) hN
    set h := (b - a) / N with hh
    have hhpos : 0 < h := div_pos hba hNpos
    have hNh : (N : ℝ) * h = b - a := by rw [hh]; field_simp
    have hhδ : h < δ := by
      rw [div_lt_iff₀ hδ] at hN
      rw [hh, div_lt_iff₀ hNpos]
      linarith
    let u : ℕ → ℝ := fun i => a + ((min i N : ℕ) : ℝ) * h
    have hu : Monotone u := fun i j hij => by
      have h1 : ((min i N : ℕ) : ℝ) ≤ ((min j N : ℕ) : ℝ) := by
        exact_mod_cast (show min i N ≤ min j N by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hhpos.le
      simp only [u]
      linarith
    have us : ∀ i, u i ∈ Icc a b := fun i => by
      have h1 : ((min i N : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_right i N
      have h2 := mul_le_mul_of_nonneg_right h1 hhpos.le
      have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (min i N)) hhpos.le
      simp only [u]
      constructor <;> linarith
    have hu0 : u 0 = a := by simp [u]
    have huN : u N = b := by
      simp only [u, min_self]
      linarith
    have hsucc : ∀ i < N, u (i + 1) = u i + h := fun i hi => by
      simp only [u, min_eq_left hi.le, min_eq_left (show i + 1 ≤ N by omega)]
      push_cast
      ring
    have piece : ∀ i < N,
        ∫ t in u i..u (i + 1), g t ≤ |f (u (i + 1)) - f (u i)| + e / (b - a) * h := by
      intro i hi
      have hdiff : u (i + 1) - u i = h := by rw [hsucc i hi]; ring
      have hlt : u i < u (i + 1) := by linarith
      have hsub : Icc (u i) (u (i + 1)) ⊆ Icc a b := Icc_subset_Icc (us i).1 (us (i + 1)).2
      obtain ⟨s, hs, hseq⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht => (hf t (hsub ht)).continuousWithinAt.mono hsub)
        (fun t ht => (hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (by linarith [ht.1, (us i).1]) (by linarith [ht.2, (us (i + 1)).2])))
      have hpt : ∀ t ∈ Icc (u i) (u (i + 1)), g t ≤ g s + e / (b - a) := fun t ht => by
        have hd := hδg s (hsub (Ioo_subset_Icc_self hs)) t (hsub ht) (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
        rw [Real.dist_eq, abs_lt] at hd
        linarith [hd.1]
      have hmono := intervalIntegral.integral_mono_on hlt.le (gint _ (us i) _ (us (i + 1)))
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff] at hmono
      have hgs : g s * h = |f (u (i + 1)) - f (u i)| := by
        simp only [g]
        rw [hseq, hdiff, abs_div, abs_of_pos hhpos, div_mul_cancel₀ _ hhpos.ne']
      linarith
    have hsum : ∫ t in a..b, g t = ∑ i ∈ Finset.range N, ∫ t in u i..u (i + 1), g t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => gint _ (us k) _ (us (k + 1)),
        hu0, huN]
    have hreal : ∫ t in a..b, g t ≤ ∑ i ∈ Finset.range N, |f (u (i + 1)) - f (u i)| + e := by
      rw [hsum]
      calc _ ≤ ∑ i ∈ Finset.range N, (|f (u (i + 1)) - f (u i)| + e / (b - a) * h) :=
            Finset.sum_le_sum fun i hi => piece i (Finset.mem_range.mp hi)
        _ = ∑ i ∈ Finset.range N, |f (u (i + 1)) - f (u i)| + e := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 1
            rw [mul_comm (e / (b - a)) h, ← mul_assoc, hNh]
            field_simp
    calc ENNReal.ofReal (∫ t in a..b, g t)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, |f (u (i + 1)) - f (u i)| + e) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ∑ i ∈ Finset.range N, edist (f (u (i + 1))) (f (u i)) + ε := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _) hepos.le,
            ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _, he, ENNReal.ofReal_coe_nnreal]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [edist_dist, Real.dist_eq]
      _ ≤ variationBook f a b + ε := by
          gcongr
          exact eVariationOn.sum_le hu us

/-- 1. If `|f(x) - f(y)| ≤ L |x - y|` for all `x, y ∈ [a, b]`, then `V_a^b(f) ≤ L (b - a)`.
2. If `f` has a continuous derivative on `[a, b]`, then `V_a^b(f) = ∫_a^b |f'(x)| dx`.

In Lean: in part 2, `f'` is the derivative of `f` within `[a, b]` at each point of `[a, b]`, one
sided at the ends, and `f'` is continuous on `[a, b]`. -/
@[book "prop:bv-lipschitz"]
theorem variation_lipschitz_smooth {f : ℝ → ℝ} {a b : ℝ} :
    (∀ L : NNReal, LipschitzOnWith L f (Icc a b) →
      variationBook f a b ≤ L * ENNReal.ofReal (b - a)) ∧
    ∀ f' : ℝ → ℝ, (∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) →
      ContinuousOn f' (Icc a b) → variationBook f a b = ENNReal.ofReal (∫ x in a..b, |f' x|) :=
  ⟨fun _ hf => variation_le_of_lipschitz hf, fun _ hf hf' => variation_eq_integral hf hf'⟩

/-- Let `a ≤ c ≤ b`. Then `V_a^b(f) = V_a^c(f) + V_c^b(f)`. So `f` has bounded variation on
`[a, b]` exactly when it has bounded variation on `[a, c]` and on `[c, b]`. -/
@[book "prop:bv-additive"]
theorem variation_additive (f : ℝ → ℝ) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    variationBook f a b = variationBook f a c + variationBook f c b ∧
      (HasBoundedVariationBook f a b ↔
        HasBoundedVariationBook f a c ∧ HasBoundedVariationBook f c b) := by
  have h : variationBook f a b = variationBook f a c + variationBook f c b := by
    have := eVariationOn.Icc_add_Icc f (s := univ) hac hcb (mem_univ c)
    simp only [univ_inter] at this
    exact this.symm
  refine ⟨h, ?_⟩
  rw [HasBoundedVariationBook, h, ENNReal.add_lt_top]
  rfl

/-- Let `f ∈ BV[a, b]`. Its variation function is `v(x) = V_a^x(f)`, with `v(a) = 0`. -/
@[book "def:bv-variation-function"]
noncomputable def variationFunBook (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (variationBook f a x).toReal

/-- The variation function vanishes at `a`. -/
theorem variationFunBook_self (f : ℝ → ℝ) (a : ℝ) : variationFunBook f a a = 0 := by
  simp [variationFunBook, variationBook, Icc_self]

/-! ### The theorem of Jordan -/

/-- The variation of a difference is at most the sum of the variations. -/
theorem eVariationOn_sub_le (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (g - h) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist ((g - h) (u (i + 1))) ((g - h) (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (g (u (i + 1))) (g (u i)) + edist (h (u (i + 1))) (h (u i))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.sub_apply]
        calc edist (g (u (i + 1)) - h (u (i + 1))) (g (u i) - h (u i))
            ≤ edist (g (u (i + 1)) - h (u (i + 1))) (g (u i) - h (u (i + 1))) +
                edist (g (u i) - h (u (i + 1))) (g (u i) - h (u i)) := edist_triangle _ _ _
          _ = _ := by rw [edist_sub_right, edist_sub_left]
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

/-- A function `f : [a, b] → ℝ` has bounded variation exactly when it is the difference of two
increasing functions.

In Lean: "increasing" is `MonotoneOn`.

Partial: The formulas for `p` and `n` by the variation function `v`, with their properties, are left
out. -/
@[book "thm:bv-jordan"]
theorem jordan {f : ℝ → ℝ} {a b : ℝ} :
    BoundedVariationOn f (Icc a b) ↔
      ∃ p n : ℝ → ℝ, MonotoneOn p (Icc a b) ∧ MonotoneOn n (Icc a b) ∧
        EqOn f (p - n) (Icc a b) := by
  constructor
  · intro h
    obtain ⟨p, n, hp, hn, hf⟩ := h.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    exact ⟨p, n, hp, hn, fun x _ => by rw [hf]⟩
  · rintro ⟨p, n, hp, hn, hf⟩
    rcases le_or_gt a b with hab | hab
    · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
      have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
      have bp := hp.locallyBoundedVariationOn a b ha hb
      have bn := hn.locallyBoundedVariationOn a b ha hb
      rw [inter_self] at bp bn
      rw [BoundedVariationOn, eVariationOn.eq_of_eqOn hf]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨bp, bn⟩) (eVariationOn_sub_le p n _)
    · rw [Icc_eq_empty hab.not_ge]
      exact BoundedVariationOn.of_subsingleton subsingleton_empty

/-! ### The Riemann-Stieltjes integral -/

/-- Let `f, α : [a, b] → ℝ`, and let `P = {x_0, ..., x_m}` be a partition of `[a, b]` with tags
`t_i ∈ [x_{i-1}, x_i]`. The Riemann-Stieltjes sum is
`S(f, α, P, t) = ∑ f(t_i) (α(x_i) - α(x_{i-1}))`.

In Lean: the indices of the tags start at `0`, so the tag `t i` lies in `[x i, x (i + 1)]`. -/
@[book "def:bv-rs-sum"]
noncomputable def rsSumBook (f α : ℝ → ℝ) (m : ℕ) (x t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, f (t i) * (α (x (i + 1)) - α (x i))

/-- The points `a = x 0 < x 1 < ... < x m = b` with the tags `t i ∈ [x i, x (i + 1)]` form a tagged
partition of `[a, b]`. -/
def IsTaggedPartitionBook (a b : ℝ) (m : ℕ) (x t : ℕ → ℝ) : Prop :=
  x 0 = a ∧ x m = b ∧ ∀ i < m, x i < x (i + 1) ∧ t i ∈ Icc (x i) (x (i + 1))

/-- The function `f` is Riemann-Stieltjes integrable with respect to `α` on `[a, b]`, with the
integral `I`, when for each `ε > 0` there is `δ > 0` such that `|S(f, α, P, t) - I| < ε` for each
tagged partition `P` with mesh less than `δ`. -/
@[book "def:bv-rs-integral"]
def HasRSIntegralBook (f α : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (m : ℕ) (x t : ℕ → ℝ), IsTaggedPartitionBook a b m x t →
    (∀ i < m, x (i + 1) - x i < δ) → |rsSumBook f α m x t - I| < ε

/-- Let `a_1, a_2, ...` be real numbers, let `A(x) = ∑_{n ≤ x} a_n`, and let `f` have a continuous
derivative on `[1, N]`. Then `∑_{n = 1}^N a_n f(n) = A(N) f(N) - ∫_1^N A(x) f'(x) dx`.

In Lean: the sums start at `n = 0` with `a 0 = 0`, `A(x)` is the sum over `n ≤ ⌊x⌋`, the map `f`
is differentiable at each point of `[1, N]` with an integrable derivative, and the integral is
over `(1, N]`. -/
@[book "prop:bv-abel-summation"]
theorem abel_summation {a : ℕ → ℝ} (ha : a 0 = 0) {f : ℝ → ℝ} (N : ℕ)
    (hf : ∀ t ∈ Icc (1 : ℝ) N, DifferentiableAt ℝ f t)
    (hf' : MeasureTheory.IntegrableOn (deriv f) (Icc (1 : ℝ) N)) :
    ∑ n ∈ Finset.Icc 0 N, f n * a n =
      f N * (∑ n ∈ Finset.Icc 0 N, a n) -
        ∫ x in Ioc (1 : ℝ) N, deriv f x * ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, a n :=
  sum_mul_eq_sub_integral_mul₀' a ha N hf hf'

end Math3.N3
