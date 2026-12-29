/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Order.Prod.Lex.Basic
import Math3.N23.Ch11Mellin
import Math3.Core

/-!
# N23 Chapter 11: Poles of the Mellin transform from an expansion at 0

The direct mapping theorem of Chapter 11 of N23 Special Functions, Asymptotics and Approximation:
an expansion of the function at `0` in powers and logarithms gives the continuation of the transform
to the left, with one pole for each term.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Asymptotics
open scoped Nat

/-! ## The terms of the expansion -/

/-- The term `x^l (log x)^k` of an expansion at `0`. -/
noncomputable def powLog (l : ℝ) (k : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ (l : ℂ) * (Real.log x : ℂ) ^ k

theorem norm_powLog {x : ℝ} (hx : 0 < x) (l : ℝ) (k : ℕ) :
    ‖powLog l k x‖ = x ^ l * |Real.log x| ^ k := by
  rw [powLog, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_re]

theorem measurable_powLog (l : ℝ) (k : ℕ) : Measurable (powLog l k) := by
  unfold powLog
  fun_prop

theorem continuousOn_powLog (l : ℝ) (k : ℕ) : ContinuousOn (powLog l k) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (l : ℂ)) x :=
    Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx0)
  have h2 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ) ^ k) x :=
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0)).pow k
  exact h1.mul h2

/-- A quotient of two powers. -/
theorem isLittleO_rpow_rpow_zero {l m : ℝ} (h : l < m) :
    (fun x : ℝ => x ^ m) =o[𝓝[>] 0] fun x : ℝ => x ^ l := by
  have h0 : Tendsto (fun x : ℝ => x ^ (m - l)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℝ => x ^ (m - l)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (sub_pos.2 h).le)
    have h2 := h1.tendsto
    rw [Real.zero_rpow (sub_pos.2 h).ne'] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h1 := (isBigO_refl (fun x : ℝ => x ^ l) (𝓝[>] 0)).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 h0)
  refine h1.congr' ?_ (Eventually.of_forall fun x => mul_one _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← Real.rpow_add hx, add_sub_cancel]

/-- A term is small against each smaller power. -/
theorem isBigO_powLog {l m : ℝ} (h : m < l) (k : ℕ) :
    powLog l k =O[𝓝[>] 0] fun x : ℝ => x ^ m := by
  have h1 := (isBigO_refl (fun x : ℝ => x ^ l) (𝓝[>] 0)).mul
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ) (sub_neg.2 h)).isBigO
  refine IsBigO.of_norm_left (h1.congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_powLog hx, Real.rpow_natCast]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← Real.rpow_add hx, add_sub_cancel]

/-- The logarithm is at least `1` in absolute value near `0`. -/
theorem eventually_one_le_abs_log : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ 1 ≤ |Real.log x| := by
  have h := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, h.eventually_ge_atTop 1] with x hx h1
  exact ⟨hx, h1⟩

/-- A larger power is small against a term. -/
theorem isLittleO_rpow_powLog {l m : ℝ} (h : l < m) (k : ℕ) :
    (fun x : ℝ => x ^ m) =o[𝓝[>] 0] powLog l k := by
  refine (isLittleO_rpow_rpow_zero h).trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_one_le_abs_log] with x hx
  rw [norm_powLog hx.1, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  exact le_mul_of_one_le_right (Real.rpow_nonneg hx.1.le _) (one_le_pow₀ hx.2)

/-- Two terms with different exponents. -/
theorem isLittleO_powLog_of_lt {l m : ℝ} (h : l < m) (k n : ℕ) :
    powLog m n =o[𝓝[>] 0] powLog l k := by
  obtain ⟨r, h1, h2⟩ := exists_between h
  exact (isBigO_powLog h2 n).trans_isLittleO (isLittleO_rpow_powLog h1 k)

/-- Two terms with the same exponent and different powers of the logarithm. -/
theorem isLittleO_powLog_of_lt_right (l : ℝ) {k n : ℕ} (h : n < k) :
    powLog l n =o[𝓝[>] 0] powLog l k := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x : ℂ)) (𝓝[>] 0) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : (fun x : ℝ => (Real.log x : ℂ) ^ n) =o[𝓝[>] 0] fun x : ℝ => (Real.log x : ℂ) ^ k :=
    (isLittleO_pow_pow_cobounded_of_lt (R := ℂ) h).comp_tendsto h1
  exact (isBigO_refl (fun x : ℝ => (x : ℂ) ^ (l : ℂ)) (𝓝[>] 0)).mul_isLittleO h2

theorem eventually_powLog_ne_zero (l : ℝ) (k : ℕ) : ∀ᶠ x : ℝ in 𝓝[>] 0, powLog l k x ≠ 0 := by
  filter_upwards [eventually_one_le_abs_log] with x hx
  have h : 0 < ‖powLog l k x‖ := by
    rw [norm_powLog hx.1]
    exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (pow_pos (one_pos.trans_le hx.2) _)
  exact norm_pos_iff.1 h

/-- If a combination of different terms is `O(x^m)`, then all exponents are at least `m`. -/
theorem le_of_isBigO_sum_powLog {ι : Type*} {J : Finset ι} {c : ι → ℂ} {l : ι → ℝ} {k : ι → ℕ}
    (hc : ∀ j ∈ J, c j ≠ 0) (hinj : ∀ i ∈ J, ∀ j ∈ J, l i = l j → k i = k j → i = j) {m : ℝ}
    (h : (fun x : ℝ => ∑ j ∈ J, c j * powLog (l j) (k j) x) =O[𝓝[>] 0] fun x : ℝ => x ^ m) :
    ∀ j ∈ J, m ≤ l j := by
  classical
  intro i hi
  obtain ⟨j₀, hj₀, hmin⟩ := J.exists_min_image
    (fun j => toLex (l j, OrderDual.toDual (k j))) ⟨i, hi⟩
  have hle (j : ι) (hj : j ∈ J) : l j₀ < l j ∨ l j₀ = l j ∧ k j ≤ k j₀ := by
    have h1 := hmin j hj
    rwa [Prod.Lex.toLex_le_toLex] at h1
  have hmain : m ≤ l j₀ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (fun x : ℝ => ∑ j ∈ J.erase j₀, c j * powLog (l j) (k j) x)
        =o[𝓝[>] 0] powLog (l j₀) (k j₀) := by
      refine IsLittleO.fun_sum fun j hj => ?_
      obtain ⟨hne, hjJ⟩ := Finset.mem_erase.1 hj
      refine IsLittleO.const_mul_left ?_ _
      rcases hle j hjJ with h2 | ⟨h2, h3⟩
      · exact isLittleO_powLog_of_lt h2 _ _
      · have h4 : k j < k j₀ :=
          lt_of_le_of_ne h3 fun h5 => hne (hinj j hjJ j₀ hj₀ h2.symm h5)
        rw [← h2]
        exact isLittleO_powLog_of_lt_right _ h4
    have h2 := (h.trans_isLittleO (isLittleO_rpow_powLog hlt (k j₀))).sub h1
    have h3 : (fun x : ℝ => c j₀ * powLog (l j₀) (k j₀) x) =o[𝓝[>] 0] powLog (l j₀) (k j₀) := by
      refine h2.congr_left fun x => ?_
      rw [← Finset.add_sum_erase J _ hj₀, add_sub_cancel_right]
    have h4 := (isLittleO_const_mul_left_iff (hc j₀ hj₀)).1 h3
    exact isLittleO_irrefl (eventually_powLog_ne_zero (l j₀) (k j₀)).frequently h4
  rcases hle i hi with h1 | h1
  · exact hmain.trans h1.le
  · exact hmain.trans h1.1.le

/-! ## The transform of a term on `(0, 1]` -/

/-- The term `x^l (log x)^k` on `(0, 1]`, and `0` for `x > 1`. -/
noncomputable def cutPowLog (l : ℝ) (k : ℕ) : ℝ → ℂ := (Ioc 0 1).indicator (powLog l k)

theorem cutPowLog_eventuallyEq_zero (l : ℝ) (k : ℕ) : cutPowLog l k =ᶠ[𝓝[>] 0] powLog l k := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  exact indicator_of_mem (Ioo_subset_Ioc_self hx) _

theorem cutPowLog_eventuallyEq_atTop (l : ℝ) (k : ℕ) :
    cutPowLog l k =ᶠ[atTop] fun _ => (0 : ℂ) := by
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) 1 => absurd h.2 (not_le.2 hx)) _

theorem locallyIntegrableOn_cutPowLog (l : ℝ) (k : ℕ) :
    LocallyIntegrableOn (cutPowLog l k) (Ioi 0) := by
  refine ((continuousOn_powLog l k).locallyIntegrableOn measurableSet_Ioi).mono
    ((measurable_powLog l k).indicator measurableSet_Ioc).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)

theorem isBigO_cutPowLog_zero {l m : ℝ} (h : -l < m) (k : ℕ) :
    cutPowLog l k =O[𝓝[>] 0] fun x : ℝ => x ^ (-m) :=
  (cutPowLog_eventuallyEq_zero l k).trans_isBigO (isBigO_powLog (by linarith) k)

theorem isBigO_cutPowLog_atTop (l m : ℝ) (k : ℕ) :
    cutPowLog l k =O[atTop] fun x : ℝ => x ^ (-m) :=
  (cutPowLog_eventuallyEq_atTop l k).trans_isBigO (isBigO_zero _ _)

/-- The transform of `x^l (log x)^k` on `(0, 1]` is `(-1)^k k!/(s + l)^(k+1)` for `Re s > -l`. -/
theorem hasMellin_cutPowLog (l : ℝ) (k : ℕ) {s : ℂ} (hs : -l < s.re) :
    HasMellin (cutPowLog l k) s ((-1) ^ k * (k ! : ℂ) / (s + l) ^ (k + 1)) := by
  induction k generalizing s with
  | zero =>
    have h := hasMellin_cpow_Ioc (l : ℂ) (s := s) (by rw [Complex.ofReal_re]; linarith)
    have h1 : cutPowLog l 0 = (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (l : ℂ)) := by
      unfold cutPowLog
      congr 1
      ext t
      rw [powLog, pow_zero, mul_one]
    rw [h1]
    simpa using h
  | succ k ih =>
    obtain ⟨m, hm1, hm2⟩ := exists_between hs
    have h := mellin_hasDerivAt_of_isBigO_rpow (locallyIntegrableOn_cutPowLog l k)
      (isBigO_cutPowLog_atTop l (s.re + 1) k) (lt_add_one s.re) (isBigO_cutPowLog_zero hm1 k) hm2
    have h1 : (fun t : ℝ => Real.log t • cutPowLog l k t) = cutPowLog l (k + 1) := by
      ext t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · rw [cutPowLog, cutPowLog, indicator_of_mem ht, indicator_of_mem ht, powLog, powLog,
          Complex.real_smul]
        ring
      · rw [cutPowLog, cutPowLog, indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
    rw [h1] at h
    refine ⟨h.1, ?_⟩
    have hne : s + l ≠ 0 := by
      intro h0
      have h2 := congrArg Complex.re h0
      rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
      linarith
    have hev : mellin (cutPowLog l k) =ᶠ[𝓝 s]
        fun z : ℂ => (-1) ^ k * (k ! : ℂ) / (z + l) ^ (k + 1) := by
      have ho : ∀ᶠ z : ℂ in 𝓝 s, -l < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs
      filter_upwards [ho] with z hz
      exact (ih hz).2
    have hd : HasDerivAt (fun z : ℂ => (-1) ^ k * (k ! : ℂ) / (z + l) ^ (k + 1))
        ((-1) ^ (k + 1) * ((k + 1)! : ℂ) / (s + l) ^ (k + 1 + 1)) s := by
      have h2 : HasDerivAt (fun z : ℂ => (z + l) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (s + l) ^ k * 1) s := by
        simpa using ((hasDerivAt_id' s).add_const (l : ℂ)).fun_pow (k + 1)
      have h3 := (h2.fun_inv (pow_ne_zero _ hne)).const_mul ((-1) ^ k * (k ! : ℂ))
      simp only [← div_eq_mul_inv] at h3
      refine h3.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    exact h.2.unique (hd.congr_of_eventuallyEq hev)

/-- The transform of a finite sum. -/
theorem hasMellin_sum {ι : Type*} (J : Finset ι) {g : ι → ℝ → ℂ} {m : ι → ℂ} {s : ℂ}
    (h : ∀ j ∈ J, HasMellin (g j) s (m j)) :
    HasMellin (fun t => ∑ j ∈ J, g j t) s (∑ j ∈ J, m j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert i J hi ih =>
    have h1 := h i (Finset.mem_insert_self i J)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := hasMellin_add h1.1 h2.1
    rw [h1.2, h2.2] at h3
    simpa only [Finset.sum_insert hi] using h3

/-- A finite sum of locally integrable functions on `(0, ∞)`. -/
theorem locallyIntegrableOn_sum {ι : Type*} (J : Finset ι) {g : ι → ℝ → ℂ}
    (h : ∀ j ∈ J, LocallyIntegrableOn (g j) (Ioi 0)) :
    LocallyIntegrableOn (fun t => ∑ j ∈ J, g j t) (Ioi 0) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (locallyIntegrable_const (0 : ℂ)).locallyIntegrableOn _
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i J)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## The theorem -/

/-- Let `f` be locally integrable on `(0, ∞)` with `f(x) = O(x^(-a))` at `0` and
`f(x) = O(x^(-b))` at `∞`. Let `M > -a`, and suppose that
`f(x) = ∑ c_j x^(l_j) (log x)^(k_j) + O(x^M)` at `0`, with a finite sum, `c_j ≠ 0`, and different
pairs `(l_j, k_j)`. (The handbook also has `a < b` and `l_j < M`, which are not needed here.)
Then the Mellin transform of `f` has a meromorphic continuation `F` to the strip
`-M < Re s < b`, and the difference of `F` and
`∑ c_j (-1)^(k_j) k_j!/(s + l_j)^(k_j+1)` is holomorphic there. -/
@[book "thm:melh-direct"]
theorem melh_direct {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0)) {a b M : ℝ}
    (h0 : f =O[𝓝[>] 0] fun x : ℝ => x ^ (-a)) (htop : f =O[atTop] fun x : ℝ => x ^ (-b))
    (hM : -a < M) {ι : Type*} {J : Finset ι} {c : ι → ℂ} {l : ι → ℝ} {k : ι → ℕ}
    (hc : ∀ j ∈ J, c j ≠ 0)
    (hinj : ∀ i ∈ J, ∀ j ∈ J, l i = l j → k i = k j → i = j)
    (hexp : (fun x : ℝ => f x - ∑ j ∈ J, c j * ((x : ℂ) ^ (l j : ℂ) * (Real.log x : ℂ) ^ k j))
      =O[𝓝[>] 0] fun x : ℝ => x ^ M) :
    ∃ F : ℂ → ℂ, MeromorphicOn F {s : ℂ | -M < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, a < s.re → s.re < b → MellinConvergent f s ∧ F s = mellinTransform f s) ∧
      DifferentiableOn ℂ (fun s : ℂ => F s -
        ∑ j ∈ J, c j * ((-1) ^ k j * ((k j)! : ℂ) / (s + l j) ^ (k j + 1)))
        {s : ℂ | -M < s.re ∧ s.re < b} := by
  have hexp' : (fun x : ℝ => f x - ∑ j ∈ J, c j * powLog (l j) (k j) x)
      =O[𝓝[>] 0] fun x : ℝ => x ^ M := hexp
  have hge : ∀ j ∈ J, -a ≤ l j := by
    refine le_of_isBigO_sum_powLog hc hinj ?_
    have h1 := h0.sub (hexp'.trans (isLittleO_rpow_rpow_zero hM).isBigO)
    exact h1.congr_left fun x => sub_sub_cancel _ _
  set r : ℝ → ℂ := fun x => f x - ∑ j ∈ J, c j * cutPowLog (l j) (k j) x with hr
  have hr0 : r =O[𝓝[>] 0] fun x : ℝ => x ^ (-(-M)) := by
    rw [neg_neg]
    refine EventuallyEq.trans_isBigO ?_ hexp'
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ j ∈ J, cutPowLog (l j) (k j) x = powLog (l j) (k j) x :=
      (eventually_all_finset J).2 fun j _ => cutPowLog_eventuallyEq_zero (l j) (k j)
    filter_upwards [h1] with x hx
    rw [hr]
    exact congrArg (f x - ·) (Finset.sum_congr rfl fun j hj => by rw [hx j hj])
  have hrtop : r =O[atTop] fun x : ℝ => x ^ (-b) := by
    refine EventuallyEq.trans_isBigO ?_ htop
    have h1 : ∀ᶠ x : ℝ in atTop, ∀ j ∈ J, cutPowLog (l j) (k j) x = 0 :=
      (eventually_all_finset J).2 fun j _ => cutPowLog_eventuallyEq_atTop (l j) (k j)
    filter_upwards [h1] with x hx
    have h2 : ∑ j ∈ J, c j * cutPowLog (l j) (k j) x = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hx j hj, mul_zero]
    rw [hr]
    exact (congrArg (f x - ·) h2).trans (sub_zero _)
  have hrloc : LocallyIntegrableOn r (Ioi 0) := by
    exact hf.sub (locallyIntegrableOn_sum J fun j _ =>
      (locallyIntegrableOn_cutPowLog (l j) (k j)).smul (c j))
  have hdiff (s : ℂ) (h1 : -M < s.re) (h2 : s.re < b) : DifferentiableAt ℂ (mellin r) s :=
    mellin_differentiableAt_of_isBigO_rpow hrloc hrtop h2 hr0 h1
  have hopen : IsOpen {s : ℂ | -M < s.re ∧ s.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdon : DifferentiableOn ℂ (mellin r) {s : ℂ | -M < s.re ∧ s.re < b} := fun s hs =>
    (hdiff s hs.1 hs.2).differentiableWithinAt
  refine ⟨fun s => mellin r s +
    ∑ j ∈ J, c j * ((-1) ^ k j * ((k j)! : ℂ) / (s + l j) ^ (k j + 1)), ?_, ?_, ?_⟩
  · intro s hs
    refine (hdon.analyticAt (hopen.mem_nhds hs)).meromorphicAt.fun_add
      (MeromorphicAt.fun_sum fun j _ => ?_)
    fun_prop
  · intro s h1 h2
    have hconv := melh_strip_convergent hf h0 htop h1 h2
    refine ⟨hconv, ?_⟩
    have h3 : HasMellin (fun x : ℝ => ∑ j ∈ J, c j * cutPowLog (l j) (k j) x) s
        (∑ j ∈ J, c j * ((-1) ^ k j * ((k j)! : ℂ) / (s + l j) ^ (k j + 1))) := by
      refine hasMellin_sum J fun j hj => ?_
      have h4 := hasMellin_cutPowLog (l j) (k j) (s := s) (by linarith [hge j hj])
      have h5 := hasMellin_const_smul h4.1 (c j)
      rw [h4.2] at h5
      exact h5
    have h4 := (hasMellin_sub hconv h3.1).2
    rw [h3.2] at h4
    exact (congrArg (· + _) h4).trans (sub_add_cancel _ _)
  · refine hdon.congr fun s _ => ?_
    exact add_sub_cancel_right _ _

end Math3.N23
