/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.WeakPNT
import Math3.N23.Ch03Summability

/-!
# N23 Chapter 4: Tauberian theorems

The statements of Chapter 4 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: the two theorems of Tauber, slowly decreasing functions, the Fejér kernel on the line,
the kernel of Abel's method and its transform, Chebyshev's bound for `ψ` and the prime number
theorem.

The prime number theorem is a theorem of Mathlib, which deduces it from a theorem of Wiener and
Ikehara. The handbook has a different proof, by Wiener's theorem and the transform of a kernel.

The theorem of Karamata and its consequences are in `Math3.N23.Ch04Karamata`, the theorem of Wiener
and Ikehara in `Math3.N23.Ch04Ikehara`, and the kernel for the prime numbers in
`Math3.N23.Ch04Prime`. The two lemmas on the division of transforms are in `Math3.N23.Ch04Division`,
and the theorems of Wiener and of Pitt in `Math3.N23.Ch04Wiener`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped FourierTransform

/-! ## Tauber's theorems -/

/-- The series `∑ a_n x ^ n` converges for `0 ≤ x < 1`, and its sum tends to `s` as `x → 1-`. A
power series that converges for `0 ≤ x < 1` converges absolutely there, so the condition is
`Summable`. -/
def HasAbelSum (a : ℕ → ℂ) (s : ℂ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * (x : ℂ) ^ n) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 s)

/-- The comparison of the sum of the first `N` terms with the value of the power series at
`1 - 1 / N`. -/
theorem tauber_difference (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {S : ℝ}
    (hS : ∀ n, N ≤ n → (n : ℝ) * ‖a n‖ ≤ S)
    (hs : Summable fun n => a n * ((1 - (N : ℝ)⁻¹ : ℝ) : ℂ) ^ n) :
    ‖∑ n ∈ Finset.range N, a n - ∑' n, a n * ((1 - (N : ℝ)⁻¹ : ℝ) : ℂ) ^ n‖ ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ + S := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hpos
  have hi1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN'
  set x : ℝ := 1 - (N : ℝ)⁻¹ with hx
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x < 1 := by linarith
  have head : ‖∑ n ∈ Finset.range N, a n * (1 - (x : ℂ) ^ n)‖ ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun n _ => ?_
    have hb := one_add_mul_le_pow (a := -(N : ℝ)⁻¹) (by linarith) n
    have hp : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1.le
    have hb' : 1 - x ^ n ≤ n * (N : ℝ)⁻¹ := by
      rw [← sub_eq_add_neg, ← hx] at hb
      linarith
    have hn : ‖(1 - (x : ℂ) ^ n)‖ = 1 - x ^ n := by
      rw [show 1 - (x : ℂ) ^ n = ((1 - x ^ n : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by linarith)]
    rw [norm_mul, hn]
    calc ‖a n‖ * (1 - x ^ n) ≤ ‖a n‖ * (n * (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
      _ = (N : ℝ)⁻¹ * (n * ‖a n‖) := by ring
  have tail : ‖∑' n, a (n + N) * (x : ℂ) ^ (n + N)‖ ≤ S := by
    have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (S * (N : ℝ)⁻¹)
    have he : S * (N : ℝ)⁻¹ * (1 - x)⁻¹ = S := by
      rw [hx, sub_sub_cancel, inv_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [he] at hg
    refine tsum_of_norm_bounded hg fun n => ?_
    have h1 : (N : ℝ) * ‖a (n + N)‖ ≤ S := by
      refine le_trans ?_ (hS (n + N) (Nat.le_add_left N n))
      have : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h2 : ‖a (n + N)‖ ≤ S * (N : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith
    have h3 : x ^ (n + N) ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1.le (Nat.le_add_right n N)
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx0]
    exact mul_le_mul h2 h3 (pow_nonneg hx0 _) ((norm_nonneg _).trans h2)
  have heq : ∑ n ∈ Finset.range N, a n - ∑' n, a n * (x : ℂ) ^ n =
      ∑ n ∈ Finset.range N, a n * (1 - (x : ℂ) ^ n) - ∑' n, a (n + N) * (x : ℂ) ^ (n + N) := by
    rw [← hs.sum_add_tsum_nat_add N]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add head tail)

/-- *Tauber's first theorem.* Let `a_0, a_1, …` be complex numbers such that `f(x) = ∑ a_n x ^ n`
converges for `0 ≤ x < 1` and `f(x) → s` as `x → 1-`. If `n a_n → 0` as `n → ∞`, then `∑ a_n`
converges and its sum is `s`. -/
@[book "thm:taub-tauber-first"]
theorem taub_tauber_first {a : ℕ → ℂ} {s : ℂ} (h : HasAbelSum a s)
    (ha : Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0)) :
    Tendsto (partialSum a) atTop (𝓝 s) := by
  obtain ⟨hs, hf⟩ := h
  have hb : Tendsto (fun n : ℕ => (n : ℝ) * ‖a n‖) atTop (𝓝 0) := by
    simpa using ha.norm
  have hx : Tendsto (fun N : ℕ => 1 - (N : ℝ)⁻¹) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
      simpa using this
  have hF := hf.comp hx
  have hc := hb.cesaro
  refine (tendsto_add_atTop_iff_nat (f := fun N => ∑ n ∈ Finset.range N, a n) 1).2 ?_
  rw [Metric.tendsto_atTop] at hF hb hc ⊢
  intro e he
  obtain ⟨N₁, h₁⟩ := hF (e / 3) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (e / 3) (by linarith)
  obtain ⟨N₃, h₃⟩ := hc (e / 3) (by linarith)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN0, hN1, hN2, hN3⟩ := hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hi1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN'
  have key := tauber_difference a hN0 (S := e / 3)
    (fun n hn => by
      have h := h₂ n (hN2.trans hn)
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans h.le)
    (hs _ (by linarith) (by linarith))
  have e1 := h₁ N hN1
  have e3 := h₃ N hN3
  rw [Real.dist_eq, sub_zero] at e3
  have e3' := (le_abs_self _).trans_lt e3
  rw [dist_eq_norm] at e1 ⊢
  simp only [Function.comp] at e1
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑' n, a n * ((1 - (N : ℝ)⁻¹ : ℝ) : ℂ) ^ n) _).trans_lt ?_
  linarith

/-- If `c_k → 0`, then `(1 - x) ∑ c_k x ^ k → 0` as `x → 1-`. -/
theorem tendsto_one_sub_mul_tsum {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (1 - (x : ℂ)) * ∑' k, c k * (x : ℂ) ^ k) (𝓝[<] 1) (𝓝 0) := by
  rw [← tendsto_comp_coe_Ioo_atTop (zero_lt_one' ℝ)]
  have hsum (x : Ioo (0 : ℝ) 1) : HasSum (fun k : ℕ => (1 - (x : ℝ)) * (x : ℝ) ^ k) 1 := by
    have h := (hasSum_geometric_of_lt_one x.2.1.le x.2.2).mul_left (1 - (x : ℝ))
    rwa [mul_inv_cancel₀ (sub_pos.2 x.2.2).ne'] at h
  have hn (x : Ioo (0 : ℝ) 1) (k : ℕ) :
      ‖(1 - ((x : ℝ) : ℂ)) * ((x : ℝ) : ℂ) ^ k‖ = (1 - (x : ℝ)) * (x : ℝ) ^ k := by
    rw [show (1 - ((x : ℝ) : ℂ)) * ((x : ℝ) : ℂ) ^ k = ((1 - (x : ℝ)) * (x : ℝ) ^ k : ℝ) by
      push_cast; ring, Complex.norm_of_nonneg
        (mul_nonneg (sub_pos.2 x.2.2).le (pow_nonneg x.2.1.le _))]
  have hid : Tendsto (fun x : Ioo (0 : ℝ) 1 => (x : ℝ)) atTop (𝓝[<] 1) :=
    (tendsto_comp_coe_Ioo_atTop (f := fun x : ℝ => x) (zero_lt_one' ℝ)).2 tendsto_id
  have hid' : Tendsto (fun x : Ioo (0 : ℝ) 1 => ((x : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp (hid.mono_right nhdsWithin_le_nhds)
    rwa [Complex.ofReal_one] at this
  have key := tendsto_tsum_mul_of_rows (L := atTop) (C := 1)
    (a := fun (x : Ioo (0 : ℝ) 1) k => (1 - ((x : ℝ) : ℂ)) * ((x : ℝ) : ℂ) ^ k)
    (fun x => by simpa only [hn] using (hsum x).summable)
    (fun x => by simp only [hn, (hsum x).tsum_eq, le_refl])
    (fun k => by simpa using (hid'.const_sub 1).mul (hid'.pow k))
    (tendsto_const_nhds.congr fun x => by
      have h := (Complex.hasSum_ofReal.2 (hsum x)).tsum_eq
      push_cast at h
      exact h.symm) hc
  refine key.congr fun x => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- *Tauber's second theorem.* Let `a_0, a_1, …` be complex numbers such that `f(x) = ∑ a_n x ^ n`
converges for `0 ≤ x < 1` and `f(x) → s` as `x → 1-`. Then `∑ a_n = s` if and only if
`1 / n ∑_{k = 1}^n k a_k → 0` as `n → ∞`. -/
@[book "thm:taub-tauber-second"]
theorem taub_tauber_second {a : ℕ → ℂ} {s : ℂ} (h : HasAbelSum a s) :
    Tendsto (partialSum a) atTop (𝓝 s) ↔
      Tendsto (fun n : ℕ => 1 / (n : ℂ) * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * a k) atTop (𝓝 0) := by
  set w : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * a k with hw
  have hw0 : w 0 = 0 := by simp [hw]
  have hw1 (n : ℕ) : w (n + 1) = w n + (n + 1) * a (n + 1) := by
    simp only [hw]
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    push_cast
    rfl
  have hp1 (n : ℕ) : partialSum a (n + 1) = partialSum a n + a (n + 1) :=
    Finset.sum_range_succ _ _
  have hc1 (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hc2 (k : ℕ) : (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  constructor
  · -- The condition is necessary.
    intro hs
    have hid (n : ℕ) : w n = n * partialSum a n - ∑ k ∈ Finset.range n, partialSum a k := by
      induction n with
      | zero => simp [hw0]
      | succ n ih =>
        rw [hw1, ih, Finset.sum_range_succ, hp1]
        push_cast
        ring
    have h1 := hs.sub hs.cesaro_smul
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    change _ = 1 / (n : ℂ) * w n
    rw [hid, Complex.real_smul]
    push_cast
    field_simp
  · -- The condition is sufficient.
    intro hm
    obtain ⟨hs, hf⟩ := h
    set b : ℕ → ℂ := fun k => w k / (k * (k + 1)) with hb
    set e : ℕ → ℂ := fun k => w k / (k + 1) with he
    have he0 : Tendsto e atTop (𝓝 0) := by
      have h1 := hm.mul (tendsto_natCast_div_add_atTop (𝕜 := ℂ) 1)
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_
      change 1 / (n : ℂ) * w n * _ = w n / (n + 1)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hw0]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        have := hc1 n
        field_simp
    have hkb (k : ℕ) : (k : ℂ) * b k = e k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [he, hw0]
      · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
        have := hc1 k
        simp only [hb, he]
        field_simp
    obtain ⟨C, hC⟩ := he0.norm.bddAbove_range
    have hC' (k : ℕ) : ‖e k‖ ≤ C := hC ⟨k, rfl⟩
    have hbC (k : ℕ) : ‖b k‖ ≤ C := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : b 0 = 0 := by simp [hb]
        rw [this, norm_zero]
        exact (norm_nonneg _).trans (hC' 0)
      · refine le_trans ?_ (hC' k)
        rw [← hkb, norm_mul, Complex.norm_natCast]
        exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hk)
    have hgeo {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ C) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
        Summable fun k => c k * (x : ℂ) ^ k := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left C) fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg h0 _)
    -- Summation by parts, for one term.
    have hterm (y : ℂ) (k : ℕ) : a (k + 1) * y ^ (k + 1) + e k * y ^ k * y =
        b (k + 1) * y ^ (k + 1) + (1 - y) * (e (k + 1) * y ^ (k + 1)) +
          e (k + 1) * y ^ (k + 1) * y := by
      have h1 := hc1 k
      have h2 := hc2 k
      simp only [hb, he, hw1]
      push_cast
      field_simp
      ring
    have hbs : HasAbelSum b (s - a 0) := by
      refine ⟨fun x h0 h1 => hgeo hbC h0 h1, ?_⟩
      have h1 := (hf.sub_const (a 0)).sub (tendsto_one_sub_mul_tsum he0)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have sA := hs x hx.1.le hx.2
      have sB := hgeo hbC hx.1.le hx.2
      have sE := hgeo hC' hx.1.le hx.2
      have sA' := (summable_nat_add_iff 1).2 sA
      have sB' := (summable_nat_add_iff 1).2 sB
      have sE' := (summable_nat_add_iff 1).2 sE
      have tA := sA.tsum_eq_zero_add
      have tB := sB.tsum_eq_zero_add
      have tE := sE.tsum_eq_zero_add
      have zB : b 0 = 0 := by simp [hb]
      have zE : e 0 = 0 := by simp [he, hw0]
      rw [zB, zero_mul, zero_add] at tB
      rw [zE, zero_mul, zero_add] at tE
      rw [pow_zero, mul_one] at tA
      have key := tsum_congr (L := SummationFilter.unconditional ℕ) (hterm (x : ℂ))
      rw [sA'.tsum_add (sE.mul_right _), (sB'.add (sE'.mul_left _)).tsum_add (sE'.mul_right _),
        sB'.tsum_add (sE'.mul_left _), tsum_mul_right, tsum_mul_right, tsum_mul_left, ← tB,
        ← tE] at key
      rw [tA]
      linear_combination key
    have h1 := taub_tauber_first hbs (he0.congr fun k => (hkb k).symm)
    have hid (n : ℕ) : partialSum a n = a 0 + e n + partialSum b n := by
      induction n with
      | zero => simp [partialSum, hb, he, hw0]
      | succ n ih =>
        have h2 := hterm 1 n
        simp only [one_pow, mul_one, sub_self, zero_mul, add_zero] at h2
        rw [hp1, ih, partialSum, partialSum, Finset.sum_range_succ _ (n + 1)]
        linear_combination h2
    have h2 := (he0.const_add (a 0)).add h1
    rw [add_zero, add_sub_cancel] at h2
    exact h2.congr fun n => (hid n).symm

/-! ## Slowly decreasing functions and kernels -/

/-- A function `h : ℝ → ℝ` is a *slowly decreasing function* at `+∞` if for each `ε > 0` there are
`δ > 0` and `X` such that `h(y) - h(x) ≥ -ε` whenever `X ≤ x ≤ y ≤ x + δ`. -/
@[book "def:taub-slowly-decreasing"]
def IsSlowlyDecreasing (h : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ X : ℝ, ∀ x y, X ≤ x → x ≤ y → y ≤ x + δ → -ε ≤ h y - h x

/-- Each nondecreasing function is slowly decreasing. -/
theorem _root_.Monotone.isSlowlyDecreasing {h : ℝ → ℝ} (hh : Monotone h) :
    IsSlowlyDecreasing h := fun ε hε => ⟨1, one_pos, 0, fun x y _ hxy _ => by
  have := hh hxy
  linarith⟩

/-- The *Fejér kernel on the line*: for `λ > 0` let `F_λ(x) = λ (sin(π λ x) / (π λ x)) ^ 2` for
`x ≠ 0`, and `F_λ(0) = λ`. The function `Real.sinc` of Mathlib is `sin x / x` with the value `1`
at `0`. -/
@[book "def:taub-fejer-kernel"]
noncomputable def lineFejerKernel (l x : ℝ) : ℝ := l * Real.sinc (Real.pi * l * x) ^ 2

/-- The Fejér kernel at `x ≠ 0`. -/
theorem lineFejerKernel_of_ne_zero {l x : ℝ} (hl : 0 < l) (hx : x ≠ 0) :
    lineFejerKernel l x = l * (Real.sin (Real.pi * l * x) / (Real.pi * l * x)) ^ 2 := by
  rw [lineFejerKernel, Real.sinc_of_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hl.ne') hx)]

/-- The Fejér kernel at `0`. -/
theorem lineFejerKernel_zero (l : ℝ) : lineFejerKernel l 0 = l := by
  simp [lineFejerKernel]

/-- The kernel `k(v) = e ^ (-v) exp(-e ^ (-v))` of Abel's method. -/
noncomputable def abelKernel (v : ℝ) : ℝ := Real.exp (-v) * Real.exp (-Real.exp (-v))

/-- *The kernel of Abel's method.* Let `k(v) = e ^ (-v) exp(-e ^ (-v))` for real `v`. Then `k > 0`,
the integral of `k` is `1`, and the transform is `Γ(1 + 2 π i ξ) ≠ 0` for each real `ξ`. -/
@[book "prop:taub-abel-kernel"]
theorem taub_abel_kernel :
    (∀ v, 0 < abelKernel v) ∧ ∫ v, abelKernel v = 1 ∧
      ∀ ξ : ℝ, 𝓕 (fun v => (abelKernel v : ℂ)) ξ = Complex.Gamma (1 + 2 * Real.pi * Complex.I * ξ) ∧
        Complex.Gamma (1 + 2 * Real.pi * Complex.I * ξ) ≠ 0 := by
  have key (ξ : ℝ) : 𝓕 (fun v => (abelKernel v : ℂ)) ξ =
      Complex.Gamma (1 + 2 * Real.pi * Complex.I * ξ) := by
    have hre : (1 + 2 * Real.pi * Complex.I * ξ : ℂ).re = 1 := by simp
    have him : (1 + 2 * Real.pi * Complex.I * ξ : ℂ).im = 2 * Real.pi * ξ := by simp
    rw [Complex.Gamma_eq_integral (by rw [hre]; exact one_pos), Complex.GammaIntegral_eq_mellin,
      mellin_eq_fourier, hre, him, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    refine congrArg (fun F : ℝ → ℂ => 𝓕 F ξ) (funext fun v => ?_)
    rw [abelKernel, Complex.real_smul, neg_one_mul, Complex.ofReal_mul,
      Complex.ofReal_exp (-Real.exp (-v)), Complex.ofReal_neg]
  refine ⟨fun v => by unfold abelKernel; positivity, ?_, fun ξ => ⟨key ξ, ?_⟩⟩
  · have h := key 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, add_zero,
      Complex.Gamma_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  · exact Complex.Gamma_ne_zero_of_re_pos (by simp)

/-! ## The prime number theorem -/

/-- *Chebyshev's bound.* For all `x > 0` we have `ψ(x) ≤ 3 x`. -/
@[book "lem:taub-chebyshev"]
theorem taub_chebyshev {x : ℝ} (hx : 0 < x) : Chebyshev.psi x ≤ 3 * x := by
  rcases lt_or_ge x 1 with h1 | h1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
    linarith
  have hr : 0 < √x := Real.sqrt_pos.2 hx
  have hrr : √x * √x = x := Real.mul_self_sqrt hx.le
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  -- `log y ≤ y / e`, for the square root of `x`.
  have hlog : Real.log x ≤ 0.74 * √x := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hr (Real.exp_pos 1))
    rw [Real.log_div hr.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_sqrt hx.le] at h2
    have h3 : √x / Real.exp 1 ≤ 0.37 * √x := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    linarith
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h5 := Chebyshev.psi_le h1
  have h6 : 2 * √x * Real.log x ≤ 2 * √x * (0.74 * √x) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h7 : Real.log 4 * x ≤ 1.4 * x := mul_le_mul_of_nonneg_right h4 hx.le
  nlinarith

/-- *Prime number theorem.* As `x → ∞`, `ψ(x) / x → 1` and `π(x) ln x / x → 1`. -/
@[book "thm:taub-prime-number"]
theorem taub_prime_number :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  refine ⟨Chebyshev.tendsto_psi_div_atTop, ?_⟩
  have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne')).1 Nat.isEquivalent_primeCounting
  refine h.congr fun x => ?_
  rw [Pi.div_apply, div_div_eq_mul_div]

end Math3.N23
