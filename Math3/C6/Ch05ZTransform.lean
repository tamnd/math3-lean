/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Math3.C6.Ch01LtiSystems

/-!
# C6 Chapter 5: The z-transform

The statements of Chapter 5 of C6 Signal Processing. The z-transform of a signal `x : ℤ → ℂ` is
the sum `∑' n, x n * z ^ (-n)` with the integer powers `zpow`, and the region of convergence is
the interior of the set of the points `z ≠ 0` where it converges absolutely.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate Polynomial

/-- The z-transform `X z = ∑ n, x n z^{-n}` of a signal `x`, at the points `z ≠ 0` where the sum
converges absolutely. The region of convergence is `ztrfRegion x`. -/
@[book "def:ztrf-z-transform"]
noncomputable def ztrfTransform (x : LtisSignal) (z : ℂ) : ℂ :=
  ∑' n : ℤ, x n * z ^ (-n)

/-- The region of convergence of `x`: the largest open subset of `ℂ \ {0}` on which the sum of
the z-transform converges absolutely. -/
noncomputable def ztrfRegion (x : LtisSignal) : Set ℂ :=
  interior {z : ℂ | z ≠ 0 ∧ Summable fun n : ℤ => ‖x n * z ^ (-n)‖}

/-- Rules for the z-transform: the shifted signal `S^k x` has the transform `z^{-k} X z`, and the
signal `c^n x n` has the transform `X (z/c)`.

In Lean: the transforms of parts (a) and (b), for every `z ≠ 0` and every `c`, with the sums `∑'`.
The regions, and parts (c), (d) and (e), are not stated. -/
@[book "prop:ztrf-rules"]
theorem ztrf_rules (x : LtisSignal) {z : ℂ} (hz : z ≠ 0) (c : ℂ) (k : ℤ) :
    ztrfTransform (fun n => x (n - k)) z = z ^ (-k) * ztrfTransform x z ∧
      ztrfTransform (fun n => c ^ n * x n) z = ztrfTransform x (z / c) := by
  refine ⟨?_, ?_⟩
  · rw [ztrfTransform, ztrfTransform, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [neg_add, zpow_add₀ hz]
    ring
  · refine tsum_congr fun n => ?_
    dsimp only
    rw [zpow_neg, zpow_neg, div_zpow, inv_div]
    ring

/-- The transfer function of an LTI system: the z-transform `H z = ∑ n, h n z^{-n}` of its
impulse response `h`, together with its region of convergence `ztrfRegion h`. -/
@[book "def:ztrf-transfer-function"]
noncomputable def LtisLTI.transferFunction {V : Submodule ℂ LtisSignal} (T : LtisLTI V)
    (hδ : ltisDelta ∈ V) : ℂ → ℂ :=
  ztrfTransform (T.impulseResponse hδ)

theorem ztrf_norm_prod_le_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h a (Multiset.mem_cons_self a s))).trans
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))

/-- The test of Schur and Cohn, part (a): a monic polynomial `P` of degree `N ≥ 1` with
`|P 0| ≥ 1` has a root with `|z| ≥ 1`.

In Lean: part (a). Parts (b) and (c), the step to `Q` and the test, are not stated. -/
@[book "thm:ztrf-schur-cohn"]
theorem ztrf_schur_cohn (P : ℂ[X]) (hP : P.Monic) (hN : 1 ≤ P.natDegree)
    (hγ : 1 ≤ ‖P.eval 0‖) : ∃ z, P.IsRoot z ∧ 1 ≤ ‖z‖ := by
  by_contra! H
  have hs : P.Splits := IsAlgClosed.splits P
  have h0 := hs.coeff_zero_eq_prod_roots_of_monic hP
  have hcard : P.roots.card = P.natDegree := hs.natDegree_eq_card_roots.symm
  have hlt : ‖P.roots.prod‖ < 1 := by
    have hne : P.roots ≠ 0 := by
      intro h
      rw [h, Multiset.card_zero] at hcard
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
    have h2 : ‖t.prod‖ ≤ 1 := ztrf_norm_prod_le_one t fun z hz =>
      (H z (isRoot_of_mem_roots (by rw [ht]; exact Multiset.mem_cons_of_mem hz))).le
    rw [ht, Multiset.prod_cons, norm_mul]
    calc ‖a‖ * ‖t.prod‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
      _ < 1 := by rw [mul_one]; exact H a (isRoot_of_mem_roots ha)
  rw [← coeff_zero_eq_eval_zero, h0, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul] at hγ
  linarith

/-- The notch filter at `ω₀` with the radius `r`: the recursion with the transfer function
`H z = (1 - 2 cos ω₀ z⁻¹ + z⁻²) / (1 - 2 r cos ω₀ z⁻¹ + r² z⁻²)`. -/
@[book "def:ztrf-notch"]
noncomputable def ztrfNotch (ω₀ r : ℝ) (z : ℂ) : ℂ :=
  (1 - 2 * Real.cos ω₀ * z⁻¹ + z⁻¹ ^ 2) / (1 - 2 * r * Real.cos ω₀ * z⁻¹ + r ^ 2 * z⁻¹ ^ 2)

/-- An all-pass filter: a stable filter with `|ĥ ω| = 1` for all `ω`. -/
@[book "def:ztrf-all-pass"]
def ZtrfAllPass (h : LtisSignal) : Prop :=
  LtisStable h ∧ ∀ ω, ‖ltisTransform h ω‖ = 1

/-- The factor `H_p z = (z⁻¹ - conj p) / (1 - p z⁻¹)` of an all-pass filter. -/
noncomputable def ztrfAllPassFactor (p z : ℂ) : ℂ :=
  (z⁻¹ - conj p) / (1 - p * z⁻¹)

theorem ztrf_normSq_identity (p w : ℂ) :
    normSq (1 - p * w) - normSq (w - conj p) = (1 - normSq p) * (1 - normSq w) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, conj_re, conj_im]
  ring

/-- All-pass factors: `|H_p z| < 1` for `|z| > 1`, and `|H_p z| > 1` for `|z| < 1` with
`z ≠ 0, p`.

In Lean: part (b). Parts (a) and (c) are not stated. -/
@[book "prop:ztrf-all-pass"]
theorem ztrf_all_pass {p : ℂ} (hp : ‖p‖ < 1) (z : ℂ) :
    (1 < ‖z‖ → ‖ztrfAllPassFactor p z‖ < 1) ∧
      (‖z‖ < 1 → z ≠ 0 → z ≠ p → 1 < ‖ztrfAllPassFactor p z‖) := by
  have hp2 : normSq p < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg p]
  have key := ztrf_normSq_identity p z⁻¹
  refine ⟨fun hz => ?_, fun hz hz0 hzp => ?_⟩
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      linarith
    have hw : normSq z⁻¹ < 1 := by
      rw [map_inv₀, normSq_eq_norm_sq]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hd : 0 < normSq (1 - p * z⁻¹) := by nlinarith [normSq_nonneg (z⁻¹ - conj p)]
    rw [ztrfAllPassFactor, norm_div, div_lt_one (by
      rw [norm_pos_iff]; exact fun h => by simp [h] at hd)]
    have : normSq (z⁻¹ - conj p) < normSq (1 - p * z⁻¹) := by nlinarith
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  · have hw : 1 < normSq z⁻¹ := by
      rw [map_inv₀, normSq_eq_norm_sq]
      exact one_lt_inv₀ (by positivity) |>.2 (by nlinarith [norm_nonneg z])
    have hd : 1 - p * z⁻¹ ≠ 0 := by
      intro h
      apply hzp
      field_simp at h
      linear_combination h
    rw [ztrfAllPassFactor, norm_div, one_lt_div (norm_pos_iff.2 hd)]
    have : normSq (1 - p * z⁻¹) < normSq (z⁻¹ - conj p) := by nlinarith
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

/-- A finite filter `H z = ∑_{k ≤ M} h k z^{-k}` with `h 0 ≠ 0` has minimum phase if all its
zeros lie in the closed unit disc. -/
@[book "def:ztrf-minimum-phase"]
def ZtrfMinimumPhase (M : ℕ) (h : Fin (M + 1) → ℂ) : Prop :=
  h 0 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ∑ k, h k * z ^ (-(k : ℤ)) = 0 → ‖z‖ ≤ 1

/-- The Butterworth filter of order `N` with the cutoff `Ωc`: `G = 1 / Q` for a real polynomial
`Q` of degree `N` with `Q 0 = 1`, all roots in `Re s < 0`, and
`|G (iΩ)|² = 1 / (1 + (Ω/Ωc)^{2N})`. -/
@[book "def:ztrf-butterworth"]
def ZtrfButterworth (N : ℕ) (Ωc : ℝ) (Q : ℝ[X]) : Prop :=
  Q.natDegree = N ∧ Q.eval 0 = 1 ∧ (∀ s ∈ (Q.map (algebraMap ℝ ℂ)).roots, s.re < 0) ∧
    ∀ Ω : ℝ, ‖(1 / (Q.map (algebraMap ℝ ℂ)).eval (I * Ω))‖ ^ 2 = 1 / (1 + (Ω / Ωc) ^ (2 * N))

/-- The bilinear transform `β z = (z - 1) / (z + 1)`. -/
noncomputable def ztrfBilinear (z : ℂ) : ℂ :=
  (z - 1) / (z + 1)

/-- The bilinear transform has the inverse `s ↦ (1 + s) / (1 - s)`, and it takes `|z| < 1` to
`Re s < 0`.

In Lean: from part (a), the inverse on both sides and `Re (β z) < 0 ↔ |z| < 1`. The circle, the
outside of the disc, the limit at `-1`, and parts (b) and (c) are not stated. -/
@[book "prop:ztrf-bilinear"]
theorem ztrf_bilinear (z s : ℂ) (hz : z ≠ -1) (hs : s ≠ 1) :
    (1 + ztrfBilinear z) / (1 - ztrfBilinear z) = z ∧
      ztrfBilinear ((1 + s) / (1 - s)) = s ∧ ((ztrfBilinear z).re < 0 ↔ ‖z‖ < 1) := by
  have hz' : z + 1 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hs' : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  refine ⟨?_, ?_, ?_⟩
  · rw [ztrfBilinear]
    field_simp
    ring
  · rw [ztrfBilinear]
    have : (1 + s) / (1 - s) + 1 ≠ 0 := by
      field_simp
      intro h
      norm_num at h
      exact hs' h
    field_simp
    ring
  · have hn : 0 < normSq (z + 1) := normSq_pos.2 hz'
    have hre : (ztrfBilinear z).re = (normSq z - 1) / normSq (z + 1) := by
      rw [ztrfBilinear, div_re]
      simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, normSq_apply]
      field_simp
      ring
    rw [hre, normSq_eq_norm_sq z, ← sq_lt_one_iff₀ (norm_nonneg z)]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      exact absurd h (not_lt.2 (div_nonneg (by linarith) hn.le))
    · intro h
      exact div_neg_of_neg_of_pos (by linarith) hn

end Math3.C6
