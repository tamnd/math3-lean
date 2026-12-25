/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Int.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# C1 Chapter 1: Floating Point Arithmetic and Rounding Error

The statements of Chapter 1 of C1 Numerical Analysis. A floating point system is the set
`flpSystem β p emin emax` of real numbers. A number of the system is `M * β ^ (e - p + 1)` with
an integer significand `M`, `|M| < β ^ p`, and an exponent `emin ≤ e ≤ emax`. The digits
`d₀ . d₁ … d_{p-1}` of the book are the digits of `|M|` in base `β`. A rounded operation is any
function `fop : ℝ → ℝ → ℝ`, and the standard model `FlpStandardModel u op fop` asks that each
result of `fop` has a relative error at most `u`. Ranges of overflow and underflow are not
modelled for the operations. The constant `γ_n = n u / (1 - n u)` is `flpGamma u n`.

These statements are not stated here: the error of pairwise summation `prop:flp-pairwise`, the
error of a sum in the system `lem:flp-two-sum`, the error of compensated summation
`thm:flp-kahan`, and the bounds `1/(n + 2) < I_n < 1/(n + 1)` of
`prop:flp-recurrence-unstable`. The cancellation `def:flp-cancellation` is given by its factor
`(|x| + |y|) / |x - y|`, and the bound of `prop:flp-quadratic-stable` is given without its term
`O(u² + ε_d²)`, as an explicit bound.
-/

namespace Math3.C1

open Finset Filter Topology

/-! ### Floating point numbers -/

/-- The floating point system `F(β, p, e_min, e_max)`: the real numbers `M β ^ (e - p + 1)` with
an integer `M`, `|M| < β ^ p`, and `e_min ≤ e ≤ e_max`.

In Lean: the significand is the integer `M = ±(d₀ d₁ … d_{p-1})_β`, so the number is
`±(d₀ . d₁ … d_{p-1})_β β ^ e`. The number is normal when `β ^ (p - 1) ≤ |M|`. -/
@[book "def:flp-system"]
def flpSystem (β p : ℕ) (emin emax : ℤ) : Set ℝ :=
  {x | ∃ M : ℤ, |M| < (β : ℤ) ^ p ∧ ∃ e : ℤ, emin ≤ e ∧ e ≤ emax ∧
    x = M * (β : ℝ) ^ (e - p + 1)}

/-- The unit in the last place: `β ^ (e - p + 1)` with `β ^ e ≤ |x| < β ^ (e + 1)`, and
`β ^ (e_min - p + 1)` for `|x| < β ^ e_min`. The exponent `e` is `Int.log β |x|`. -/
@[book "def:flp-ulp"]
noncomputable def flpUlp (β p : ℕ) (emin : ℤ) (x : ℝ) : ℝ :=
  if |x| < (β : ℝ) ^ emin then (β : ℝ) ^ (emin - p + 1) else (β : ℝ) ^ (Int.log β |x| - p + 1)

/-- The unit roundoff `u = β ^ (1 - p) / 2`. -/
@[book "def:flp-unit-roundoff"]
noncomputable def flpUnitRoundoff (β p : ℕ) : ℝ :=
  (β : ℝ) ^ (1 - (p : ℤ)) / 2

/-- The machine epsilon `ulp(1) = β ^ (1 - p)` is `2u`. -/
theorem flp_ulp_one {β p : ℕ} (hβ : 2 ≤ β) {emin : ℤ} (he : emin ≤ 0) :
    flpUlp β p emin 1 = 2 * flpUnitRoundoff β p := by
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast (show 1 ≤ β by omega)
  have h1 : ¬ |(1 : ℝ)| < (β : ℝ) ^ emin := by
    rw [abs_one]; exact not_lt.2 (zpow_le_one_of_nonpos₀ hb he)
  unfold flpUlp flpUnitRoundoff
  rw [ite_eq_right h1, abs_one, Int.log_one_right, show (0 : ℤ) - p + 1 = 1 - p by ring]
  ring

/-- The system is closed under negation. -/
theorem flpSystem_neg {β p : ℕ} {emin emax : ℤ} {x : ℝ} (hx : x ∈ flpSystem β p emin emax) :
    -x ∈ flpSystem β p emin emax := by
  obtain ⟨M, hM, e, he1, he2, rfl⟩ := hx
  exact ⟨-M, by rwa [abs_neg], e, he1, he2, by push_cast; ring⟩

/-- A number `N β ^ (e - p + 1)` of size at most `|M| β ^ (e - p + 1)` with `|M| < β ^ p` is in
the system. -/
theorem flp_mem_of_abs_le {β p : ℕ} (hβ : 2 ≤ β) {emin emax e : ℤ} (he1 : emin ≤ e)
    (he2 : e ≤ emax) {M N : ℤ} (hM : |M| < (β : ℤ) ^ p)
    (hle : |(N : ℝ) * (β : ℝ) ^ (e - p + 1)| ≤ |(M : ℝ) * (β : ℝ) ^ (e - p + 1)|) :
    (N : ℝ) * (β : ℝ) ^ (e - p + 1) ∈ flpSystem β p emin emax := by
  have hpos : (0 : ℝ) < (β : ℝ) ^ (e - p + 1) := zpow_pos (by positivity) _
  rw [abs_mul, abs_mul, abs_of_pos hpos] at hle
  have h2 : |(N : ℝ)| ≤ |(M : ℝ)| := le_of_mul_le_mul_right hle hpos
  have h3 : |N| ≤ |M| := by exact_mod_cast h2
  exact ⟨N, lt_of_le_of_lt h3 hM, e, he1, he2, rfl⟩

/-- For `β ^ e_min ≤ x ≤ x_max` there is a number of the system within half a unit in the last
place of `x`. -/
theorem flp_exists_near {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {emin emax : ℤ} {x : ℝ}
    (hx1 : (β : ℝ) ^ emin ≤ x) (hx2 : x ≤ ((β : ℝ) ^ p - 1) * (β : ℝ) ^ (emax - p + 1)) :
    ∃ z ∈ flpSystem β p emin emax, |z - x| ≤ (β : ℝ) ^ (Int.log β x - p + 1) / 2 := by
  have hb1 : 1 < β := by omega
  have hb : (1 : ℝ) < β := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < β := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (zpow_pos hb0 _) hx1
  set e := Int.log β x
  set h := (β : ℝ) ^ (e - p + 1) with hh
  have hh0 : 0 < h := zpow_pos hb0 _
  have hlo : (β : ℝ) ^ e ≤ x := Int.zpow_log_le_self hb1 hx0
  have hhi : x < (β : ℝ) ^ (e + 1) := Int.lt_zpow_succ_log_self hb1 x
  have he1 : emin ≤ e := (Int.zpow_le_iff_le_log hb1 hx0).1 hx1
  have hpe : (β : ℝ) ^ (e + 1) = (β : ℝ) ^ (p : ℕ) * h := by
    rw [hh, ← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; ring
  have hmax : (β : ℝ) ^ (emax - p + 1) * (β : ℝ) ^ (p : ℕ) = (β : ℝ) ^ (emax + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; ring
  have he2 : e ≤ emax := by
    have hlt : (β : ℝ) ^ e < (β : ℝ) ^ (emax + 1) := by
      calc (β : ℝ) ^ e ≤ x := hlo
        _ ≤ ((β : ℝ) ^ p - 1) * (β : ℝ) ^ (emax - p + 1) := hx2
        _ < (β : ℝ) ^ p * (β : ℝ) ^ (emax - p + 1) := by
          have : (0 : ℝ) < (β : ℝ) ^ (emax - p + 1) := zpow_pos hb0 _
          nlinarith
        _ = (β : ℝ) ^ (emax + 1) := by rw [mul_comm, hmax]
    have := (zpow_lt_zpow_iff_right₀ hb).1 hlt
    omega
  set t := x / h with ht
  have htx : x = t * h := by rw [ht, div_mul_cancel₀ x hh0.ne']
  have htlt : t < (β : ℝ) ^ (p : ℕ) := by
    rw [ht, div_lt_iff₀ hh0, ← hpe]; exact hhi
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = round t := ⟨_, rfl⟩
  have hMt : |t - M| ≤ 1 / 2 := hM ▸ abs_sub_round t
  have hMp : (0 : ℤ) ≤ M := by
    have ht0 : (0 : ℝ) ≤ t := div_nonneg hx0.le hh0.le
    have h2 := hMt
    rw [abs_le] at h2
    have hm1 : ((-1 : ℤ) : ℝ) < M := by push_cast; linarith [h2.2]
    have := Int.cast_lt.1 hm1
    omega
  by_cases hMlt : M < (β : ℤ) ^ p
  · refine ⟨(M : ℝ) * h, ⟨M, by rwa [abs_of_nonneg hMp], e, he1, he2, rfl⟩, ?_⟩
    rw [htx, ← sub_mul, abs_mul, abs_of_pos hh0, abs_sub_comm]
    nlinarith
  · push Not at hMlt
    have hMr : ((β : ℤ) ^ p : ℝ) ≤ M := by exact_mod_cast hMlt
    push_cast at hMr
    have htge : (β : ℝ) ^ p - 1 / 2 ≤ t := by
      rw [abs_le] at hMt; linarith [hMt.1]
    rcases lt_or_eq_of_le he2 with he3 | he3
    · refine ⟨(((β : ℤ) ^ (p - 1) : ℤ) : ℝ) * (β : ℝ) ^ (e + 1 - p + 1),
        ⟨(β : ℤ) ^ (p - 1), ?_, e + 1, by omega, by omega, rfl⟩, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact pow_lt_pow_right₀ (by exact_mod_cast hb1) (by omega)
      · have hz : (((β : ℤ) ^ (p - 1) : ℤ) : ℝ) * (β : ℝ) ^ (e + 1 - p + 1) =
            (β : ℝ) ^ (e + 1) := by
          push_cast
          rw [← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; rw [Nat.cast_sub hp]; ring
        rw [hz, hpe, htx, ← sub_mul, abs_mul, abs_of_pos hh0,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ (β : ℝ) ^ p - t)]
        nlinarith
    · exfalso
      have hxm : t ≤ (β : ℝ) ^ p - 1 := by
        rw [ht, div_le_iff₀ hh0, hh, he3]; exact hx2
      linarith

/-- **The rounding error is relative.** Let `β ^ e_min ≤ |x| ≤ x_max`, and let `y` be a number
of the system nearest to `x`. Then `y = x (1 + δ)` and `y = x / (1 + η)` with `|δ|, |η| ≤ u`.

In Lean: `fl(x)` is any number `y` that is at least as near to `x` as each number of the
system, so the rule for ties does not matter, and `x_max = (β ^ p - 1) β ^ (e_max - p + 1)`. -/
@[book "thm:flp-rounding"]
theorem flp_rounding {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {emin emax : ℤ} {x y : ℝ}
    (hx1 : (β : ℝ) ^ emin ≤ |x|) (hx2 : |x| ≤ ((β : ℝ) ^ p - 1) * (β : ℝ) ^ (emax - p + 1))
    (hnear : ∀ z ∈ flpSystem β p emin emax, |y - x| ≤ |z - x|) :
    (∃ δ, |δ| ≤ flpUnitRoundoff β p ∧ y = x * (1 + δ)) ∧
      ∃ η, |η| ≤ flpUnitRoundoff β p ∧ y = x / (1 + η) := by
  have hb1 : 1 < β := by omega
  have hb0 : (0 : ℝ) < β := by exact_mod_cast (show 0 < β by omega)
  have hax : 0 < |x| := lt_of_lt_of_le (zpow_pos hb0 _) hx1
  have hx0 : x ≠ 0 := abs_pos.1 hax
  set e := Int.log β |x|
  have hlo : (β : ℝ) ^ e ≤ |x| := Int.zpow_log_le_self hb1 hax
  have he1 : emin ≤ e := (Int.zpow_le_iff_le_log hb1 hax).1 hx1
  -- a number of the system within half an ulp
  have hnearz : ∃ z ∈ flpSystem β p emin emax, |z - x| ≤ (β : ℝ) ^ (e - p + 1) / 2 := by
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ flpSystem β p emin emax,
        |z - (|x|)| ≤ (β : ℝ) ^ (e - p + 1) / 2 := flp_exists_near hβ hp hx1 hx2
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hzx
      exact ⟨z, hz, hzx⟩
    · refine ⟨-z, flpSystem_neg hz, ?_⟩
      rw [abs_of_neg h0] at hzx
      rw [show -z - x = -(z - -x) by ring, abs_neg]; exact hzx
  obtain ⟨z, hz, hzx⟩ := hnearz
  have hyx : |y - x| ≤ (β : ℝ) ^ (e - p + 1) / 2 := (hnear z hz).trans hzx
  have hu : (β : ℝ) ^ (e - p + 1) / 2 = flpUnitRoundoff β p * (β : ℝ) ^ e := by
    unfold flpUnitRoundoff
    rw [div_mul_eq_mul_div, ← zpow_add₀ hb0.ne']; congr 2; ring
  have hu0 : 0 ≤ flpUnitRoundoff β p := by unfold flpUnitRoundoff; positivity
  -- the nearest number is at least `β ^ e` in size
  have hw : ∃ w ∈ flpSystem β p emin emax, |w - x| = |x| - (β : ℝ) ^ e := by
    have hm : (β : ℝ) ^ e ∈ flpSystem β p emin emax := by
      have he2 : e ≤ emax := by
        by_contra hc
        push Not at hc
        have h1 : (β : ℝ) ^ (emax + 1) ≤ (β : ℝ) ^ e :=
          zpow_le_zpow_right₀ (by exact_mod_cast hb1.le) (by omega)
        have h2 : ((β : ℝ) ^ p - 1) * (β : ℝ) ^ (emax - p + 1) < (β : ℝ) ^ (emax + 1) := by
          have h3 : (β : ℝ) ^ (emax + 1) = (β : ℝ) ^ p * (β : ℝ) ^ (emax - p + 1) := by
            rw [← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; ring
          have : (0 : ℝ) < (β : ℝ) ^ (emax - p + 1) := zpow_pos hb0 _
          rw [h3]; nlinarith
        linarith
      refine ⟨(β : ℤ) ^ (p - 1), ?_, e, he1, he2, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact pow_lt_pow_right₀ (by exact_mod_cast hb1) (by omega)
      · push_cast
        rw [← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; rw [Nat.cast_sub hp]; ring
    rcases le_or_gt 0 x with h0 | h0
    · refine ⟨(β : ℝ) ^ e, hm, ?_⟩
      rw [abs_of_nonneg h0] at hlo ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    · refine ⟨-(β : ℝ) ^ e, flpSystem_neg hm, ?_⟩
      rw [abs_of_neg h0] at hlo ⊢
      rw [show -(β : ℝ) ^ e - x = -((β : ℝ) ^ e + x) by ring, abs_neg,
        abs_of_nonpos (by linarith)]
      ring
  obtain ⟨w, hwF, hwx⟩ := hw
  have hyge : (β : ℝ) ^ e ≤ |y| := by
    by_contra hc
    push Not at hc
    have h1 := hnear w hwF
    have h2 : |x| - |y| ≤ |y - x| := by
      have := abs_add_le (x - y) y
      rw [sub_add_cancel, abs_sub_comm] at this; linarith
    linarith
  have hy0 : y ≠ 0 := by
    intro h; rw [h, abs_zero] at hyge; linarith [zpow_pos hb0 e]
  refine ⟨⟨(y - x) / x, ?_, by field_simp; ring⟩, ⟨(x - y) / y, ?_, ?_⟩⟩
  · rw [abs_div, div_le_iff₀ hax]
    calc |y - x| ≤ flpUnitRoundoff β p * (β : ℝ) ^ e := hu ▸ hyx
      _ ≤ flpUnitRoundoff β p * |x| := mul_le_mul_of_nonneg_left hlo hu0
  · rw [abs_div, div_le_iff₀ (abs_pos.2 hy0), abs_sub_comm]
    calc |y - x| ≤ flpUnitRoundoff β p * (β : ℝ) ^ e := hu ▸ hyx
      _ ≤ flpUnitRoundoff β p * |y| := mul_le_mul_of_nonneg_left hyge hu0
  · rw [show 1 + (x - y) / y = x / y by field_simp; ring]
    field_simp

/-! ### The standard model and summation -/

/-- The standard model of floating point arithmetic for an operation `op`: the computed result
`fop x y` is `(x op y)(1 + δ)` with `|δ| ≤ u`. The `δ` may depend on `x` and `y`.

In Lean: the ranges of overflow and underflow are not modelled, and the square root is the
case `fop x y = fl(√x)` of a function that does not use `y`. -/
@[book "def:flp-standard-model"]
def FlpStandardModel (u : ℝ) (op fop : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, ∃ δ, |δ| ≤ u ∧ fop x y = op x y * (1 + δ)

/-- **Sterbenz's lemma.** If `x` and `y` are in the system and `y / 2 ≤ x ≤ 2 y`, then `x - y`
is in the system.

In Lean: the proof works for every base `β ≥ 2`, so the base is not fixed to 2. -/
@[book "lem:flp-sterbenz"]
theorem flp_sterbenz {β p : ℕ} (hβ : 2 ≤ β) {emin emax : ℤ} {x y : ℝ}
    (hx : x ∈ flpSystem β p emin emax) (hy : y ∈ flpSystem β p emin emax)
    (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) : x - y ∈ flpSystem β p emin emax := by
  have hb0 : (0 : ℝ) < β := by exact_mod_cast (show 0 < β by omega)
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxy : |x - y| ≤ x := by rw [abs_le]; constructor <;> linarith
  have hyx : |x - y| ≤ y := by rw [abs_le]; constructor <;> linarith
  obtain ⟨Mx, hMx, ex, hex1, hex2, rfl⟩ := hx
  obtain ⟨My, hMy, ey, hey1, hey2, rfl⟩ := hy
  rcases le_total ex ey with hle | hle
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ey = ex + k := ⟨(ey - ex).toNat, by omega⟩
    have hz : (Mx : ℝ) * (β : ℝ) ^ (ex - p + 1) - My * (β : ℝ) ^ (ey - p + 1) =
        ((Mx - My * (β : ℤ) ^ k : ℤ) : ℝ) * (β : ℝ) ^ (ex - p + 1) := by
      rw [hk, show ex + k - p + 1 = (k : ℤ) + (ex - p + 1) by ring,
        zpow_add₀ hb0.ne' (k : ℤ) (ex - p + 1), zpow_natCast]
      push_cast; ring
    rw [hz] at hxy ⊢
    exact flp_mem_of_abs_le hβ hex1 hex2 hMx (hxy.trans (le_abs_self _))
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ex = ey + k := ⟨(ex - ey).toNat, by omega⟩
    have hz : (Mx : ℝ) * (β : ℝ) ^ (ex - p + 1) - My * (β : ℝ) ^ (ey - p + 1) =
        ((Mx * (β : ℤ) ^ k - My : ℤ) : ℝ) * (β : ℝ) ^ (ey - p + 1) := by
      rw [hk, show ey + k - p + 1 = (k : ℤ) + (ey - p + 1) by ring,
        zpow_add₀ hb0.ne' (k : ℤ) (ey - p + 1), zpow_natCast]
      push_cast; ring
    rw [hz] at hyx ⊢
    exact flp_mem_of_abs_le hβ hey1 hey2 hMy (hyx.trans (le_abs_self _))

/-- The constant `γ_n = n u / (1 - n u)`. -/
noncomputable def flpGamma (u : ℝ) (n : ℕ) : ℝ :=
  n * u / (1 - n * u)

/-- One more factor `1 + δ` with `|δ| ≤ u` raises the bound `(1 + u) ^ k - 1` by one power. -/
theorem flp_factor_step {u a d : ℝ} {k : ℕ} (ha : |a| ≤ (1 + u) ^ k - 1)
    (hd : |d| ≤ u) : |(1 + a) * (1 + d) - 1| ≤ (1 + u) ^ (k + 1) - 1 := by
  have hA : 0 ≤ (1 + u) ^ k - 1 := le_trans (abs_nonneg a) ha
  rw [show (1 + a) * (1 + d) - 1 = a + d + a * d by ring]
  have h3 : |a + d + a * d| ≤ |a| + |d| + |a * d| := by
    linarith [abs_add_le (a + d) (a * d), abs_add_le a d]
  calc |a + d + a * d| ≤ |a| + |d| + |a * d| := h3
    _ = |a| + |d| + |a| * |d| := by rw [abs_mul]
    _ ≤ ((1 + u) ^ k - 1) + u + ((1 + u) ^ k - 1) * u := by
      have := mul_le_mul ha hd (abs_nonneg d) hA
      linarith
    _ = (1 + u) ^ (k + 1) - 1 := by ring

/-- `(1 + u) ^ k - 1 ≤ γ_k` when `k u < 1`. -/
theorem flp_pow_le_gamma {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k * u < 1) :
    (1 + u) ^ k - 1 ≤ flpGamma u k := by
  have key : ∀ m : ℕ, (1 + u) ^ m * (1 - m * u) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 0 ≤ (1 + u) ^ m := by positivity
      have : (1 + u) * (1 - (m + 1 : ℕ) * u) ≤ 1 - m * u := by
        push_cast; nlinarith [sq_nonneg u, mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)]
      calc (1 + u) ^ (m + 1) * (1 - ((m + 1 : ℕ) : ℝ) * u)
          = (1 + u) ^ m * ((1 + u) * (1 - (m + 1 : ℕ) * u)) := by ring
        _ ≤ (1 + u) ^ m * (1 - m * u) := mul_le_mul_of_nonneg_left this hp
        _ ≤ 1 := ih
  unfold flpGamma
  rw [le_div_iff₀ (by linarith)]
  have := key k
  calc ((1 + u) ^ k - 1) * (1 - k * u) = (1 + u) ^ k * (1 - k * u) - 1 + k * u := by ring
    _ ≤ k * u := by linarith

/-- The sum `x₀ + x₁ + ⋯ + x_n` computed from left to right with the addition `fadd`. -/
def flpRecSum (fadd : ℝ → ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => fadd (flpRecSum fadd x n) (x (n + 1))

/-- The backward form of recursive summation with the bounds `(1 + u) ^ k - 1`. -/
theorem flp_recSum_aux {u : ℝ} {fadd : ℝ → ℝ → ℝ}
    (hfl : FlpStandardModel u (· + ·) fadd) (x : ℕ → ℝ) (n : ℕ) :
    ∃ θ : ℕ → ℝ, flpRecSum fadd x n = ∑ i ∈ range (n + 1), x i * (1 + θ i) ∧
      ∀ i ≤ n, |θ i| ≤ (1 + u) ^ (n + 1 - max i 1) - 1 := by
  induction n with
  | zero => exact ⟨0, by simp [flpRecSum], fun i hi => by simp [show i = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨θ, hs, hθ⟩ := ih
    obtain ⟨δ, hδ, hfd⟩ := hfl (flpRecSum fadd x n) (x (n + 1))
    refine ⟨fun i => if i = n + 1 then δ else (1 + θ i) * (1 + δ) - 1, ?_, ?_⟩
    · change fadd (flpRecSum fadd x n) (x (n + 1)) = _
      rw [hfd, hs, sum_range_succ _ (n + 1)]
      dsimp only
      rw [ite_eq_left (rfl : n + 1 = n + 1), add_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have : i ≠ n + 1 := by simp at hi; omega
      rw [ite_eq_right this]; ring
    · intro i hi
      dsimp only
      by_cases h : i = n + 1
      · rw [ite_eq_left h, show n + 1 + 1 - max i 1 = 1 by omega]; simpa using hδ
      · rw [ite_eq_right h]
        have := flp_factor_step (hθ i (by omega)) hδ
        rwa [show n + 1 - max i 1 + 1 = n + 1 + 1 - max i 1 by omega] at this

/-- **Error of recursive summation.** The sum `ŝ` of `x₀, …, x_n` computed from left to right
under the standard model is `∑ xᵢ (1 + θᵢ)` with `|θ₀| ≤ γ_n` and `|θᵢ| ≤ γ_{n+1-i}` for
`i ≥ 1`, so `|ŝ - s| ≤ γ_n ∑ |xᵢ|`.

In Lean: the terms are `x 0, …, x n`, so the `n` of the book is `n + 1` here, and the hypothesis
is `n u < 1`, which the book's `(n + 1) u < 1` implies. -/
@[book "thm:flp-recursive-sum"]
theorem flp_recursive_sum {u : ℝ} (hu : 0 ≤ u) {fadd : ℝ → ℝ → ℝ}
    (hfl : FlpStandardModel u (· + ·) fadd) (x : ℕ → ℝ) (n : ℕ) (hn : n * u < 1) :
    (∃ θ : ℕ → ℝ, flpRecSum fadd x n = ∑ i ∈ range (n + 1), x i * (1 + θ i) ∧
      |θ 0| ≤ flpGamma u n ∧ ∀ i ∈ Icc 1 n, |θ i| ≤ flpGamma u (n + 1 - i)) ∧
    |flpRecSum fadd x n - ∑ i ∈ range (n + 1), x i| ≤
      flpGamma u n * ∑ i ∈ range (n + 1), |x i| := by
  obtain ⟨θ, hs, hθ⟩ := flp_recSum_aux hfl x n
  have h1u : 1 ≤ 1 + u := by linarith
  have hall : ∀ i ≤ n, |θ i| ≤ flpGamma u n := fun i hi =>
    (hθ i hi).trans ((sub_le_sub_right (pow_le_pow_right₀ h1u (by omega)) 1).trans
      (flp_pow_le_gamma hu hn))
  refine ⟨⟨θ, hs, hall 0 (Nat.zero_le _), fun i hi => ?_⟩, ?_⟩
  · simp only [mem_Icc] at hi
    have hk : ((n + 1 - i : ℕ) : ℝ) * u < 1 := by
      have : ((n + 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n + 1 - i ≤ n by omega)
      nlinarith
    have := hθ i hi.2
    rw [show max i 1 = i by omega] at this
    exact this.trans (flp_pow_le_gamma hu hk)
  · rw [hs, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [show x i * (1 + θ i) - x i = x i * θ i by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hall i (by simp at hi; omega)) (abs_nonneg _)

/-! ### Cancellation -/

/-- The factor `(|x| + |y|) / |x - y|` of a subtraction. A catastrophic cancellation is a
subtraction of approximate numbers where this factor is large, so that the old relative errors
of the inputs grow by this factor in the result.

In Lean: the book's notion is informal, and the factor that measures it is the definition. -/
@[book "def:flp-cancellation"]
noncomputable def flpCancelFactor (x y : ℝ) : ℝ :=
  (|x| + |y|) / |x - y|

/-- The error of a subtraction of approximate numbers: if `x̂ = x (1 + δ₁)` and
`ŷ = y (1 + δ₂)` with `|δ₁|, |δ₂| ≤ ε`, then the exact difference `x̂ - ŷ` has a relative error
at most `ε (|x| + |y|) / |x - y|`. -/
theorem flp_cancel {x y xh yh δ₁ δ₂ ε : ℝ} (hxy : x ≠ y) (hx : xh = x * (1 + δ₁))
    (hy : yh = y * (1 + δ₂)) (h₁ : |δ₁| ≤ ε) (h₂ : |δ₂| ≤ ε) :
    |(xh - yh) - (x - y)| / |x - y| ≤ ε * flpCancelFactor x y := by
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have he : (xh - yh) - (x - y) = x * δ₁ - y * δ₂ := by rw [hx, hy]; ring
  have hb1 : |x * δ₁| ≤ |x| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)
  have hb2 : |y * δ₂| ≤ |y| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg y)
  have hb : |x * δ₁ - y * δ₂| ≤ ε * (|x| + |y|) := by
    have h1 := abs_le.mp hb1
    have h2 := abs_le.mp hb2
    rw [abs_le]
    constructor <;> linarith
  rw [he, flpCancelFactor, ← mul_div_assoc]
  gcongr

/-- The relative error of a product of two relative errors: `(1 + x) (1 + y) = 1 + z` with
`|z| ≤ (1 + X) (1 + Y) - 1`. -/
theorem flp_mul_err {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |(1 + x) * (1 + y) - 1| ≤ (1 + X) * (1 + Y) - 1 := by
  have hxy : |x * y| ≤ X * Y := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have h3 := abs_le.mp hxy
  rw [abs_le]
  constructor <;> linarith

/-- A square root `r = √(1 + ε)` with `|ε| ≤ ε_d < 1` has `|r - 1| ≤ ε_d / (2 - ε_d)`. -/
theorem flp_sqrt_err {r ε εd : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 = 1 + ε) (hε : |ε| ≤ εd)
    (hεd : εd < 1) : |r - 1| ≤ εd / (2 - εd) := by
  have hεd0 : 0 ≤ εd := (abs_nonneg ε).trans hε
  have hε' := abs_le.mp hε
  have hge : 1 - εd ≤ r := by
    by_contra h
    have h' := not_le.mp h
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1 - εd + r by linarith),
      mul_nonneg hεd0 (show 0 ≤ 1 - εd by linarith)]
  rw [le_div_iff₀ (show (0 : ℝ) < 2 - εd by linarith)]
  have key : |r - 1| * |r + 1| = |ε| := by
    rw [← abs_mul]
    congr 1
    linear_combination hr2
  rw [abs_of_pos (show 0 < r + 1 by linarith)] at key
  have := mul_le_mul_of_nonneg_left (show 2 - εd ≤ r + 1 by linarith) (abs_nonneg (r - 1))
  linarith

/-- The roots of the stable formula: with `q = -(b + sign(b) √d) / 2` and `d = b² - 4 a c > 0`,
the numbers `q / a` and `c / q` are the roots of `a x² + b x + c`. The computed roots are
`x̂₁ = q̂ / a (1 + δ₃)` and `x̂₂ = c / q̂ (1 + δ₄)`, where the computed `q̂` uses the computed
discriminant `d (1 + ε)`, a rounded square root and a rounded sum.

In Lean: the book's bound `ε_d / 2 + 3 u + O(u² + ε_d²)` is given as a bound without the
`O` term. With `P = (1 + ε_d / (2 - ε_d)) (1 + u)² - 1 = ε_d / 2 + 2 u + O(u² + ε_d²)`, the
relative error of `x̂₁` is at most `(1 + P) (1 + u) - 1`, and, if `P < 1`, the relative error of
`x̂₂` is at most `(u + P) / (1 - P)`. Both bounds are `ε_d / 2 + 3 u` to first order.

Partial: The bounds in the form `ε_d / 2 + 3 u + O(u² + ε_d²)` are left out, and so is a bound for
`x̂₂` when `P ≥ 1`. -/
@[book "prop:flp-quadratic-stable"]
theorem flp_quadratic_stable {a b c d q P ε εd u δ₁ δ₂ δ₃ δ₄ qh x₁ x₂ : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hd : d = b ^ 2 - 4 * a * c) (hd0 : 0 < d) (hε : |ε| ≤ εd) (hεd : εd < 1)
    (h₁ : |δ₁| ≤ u) (h₂ : |δ₂| ≤ u) (h₃ : |δ₃| ≤ u) (h₄ : |δ₄| ≤ u)
    (hq : q = -(b + Real.sign b * √d) / 2)
    (hqh : qh = -(b + Real.sign b * (√(d * (1 + ε)) * (1 + δ₁))) * (1 + δ₂) / 2)
    (hx₁ : x₁ = qh / a * (1 + δ₃)) (hx₂ : x₂ = c / qh * (1 + δ₄))
    (hP : P = (1 + εd / (2 - εd)) * (1 + u) ^ 2 - 1) :
    (a * (q / a) ^ 2 + b * (q / a) + c = 0 ∧ a * (c / q) ^ 2 + b * (c / q) + c = 0) ∧
      (∃ ρ₁, x₁ = q / a * (1 + ρ₁) ∧ |ρ₁| ≤ (1 + P) * (1 + u) - 1) ∧
      (P < 1 → ∃ ρ₂, x₂ = c / q * (1 + ρ₂) ∧ |ρ₂| ≤ (u + P) / (1 - P)) := by
  have hσ : Real.sign b * b = |b| ∧ Real.sign b ^ 2 = 1 := by
    rcases hb.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      constructor <;> ring
    · rw [Real.sign_of_pos h, abs_of_pos h]
      constructor <;> ring
  obtain ⟨hσb, hσ2⟩ := hσ
  generalize Real.sign b = σ at hσb hσ2 hq hqh
  have ht0 : 0 < √d := Real.sqrt_pos.mpr hd0
  have ht2 : √d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsqrt : √(d * (1 + ε)) = √d * √(1 + ε) := Real.sqrt_mul hd0.le (1 + ε)
  generalize √d = t at ht0 ht2 hsqrt hq
  have hbt : 0 < |b| + t := by linarith [abs_nonneg b]
  have hσq : σ * q = -(|b| + t) / 2 := by
    rw [hq]
    linear_combination (-1 / 2) * hσb + (-t / 2) * hσ2
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hσq
    linarith
  have hroot : q ^ 2 + b * q + a * c = 0 := by
    rw [hq]
    linear_combination (t ^ 2 / 4) * hσ2 + (1 / 4) * ht2 + (1 / 4) * hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hx : q / a * a = q := div_mul_cancel₀ q ha
    have h0 : a * (a * (q / a) ^ 2 + b * (q / a) + c) = 0 := by
      linear_combination hroot + (a * (q / a) + q + b) * hx
    exact (mul_eq_zero.mp h0).resolve_left ha
  · have hy : c / q * q = c := div_mul_cancel₀ c hq0
    have h0 : q ^ 2 * (a * (c / q) ^ 2 + b * (c / q) + c) = 0 := by
      linear_combination c * hroot + (a * (c / q * q + c) + b * q) * hy
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hq0)
  have h1e : 0 ≤ 1 + ε := by linarith [(abs_le.mp hε).1]
  have hr0 : 0 ≤ √(1 + ε) := Real.sqrt_nonneg _
  have hr2 : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt h1e
  generalize √(1 + ε) = r at hr0 hr2 hsqrt
  have hη := flp_mul_err (flp_sqrt_err hr0 hr2 hε hεd) h₁
  rw [show 1 + (r - 1) = r by ring] at hη
  set θ := t / (|b| + t)
  have hθ : θ * (|b| + t) = t := div_mul_cancel₀ t hbt.ne'
  have hθ0 : 0 ≤ θ := div_nonneg ht0.le hbt.le
  have hθ1 : θ ≤ 1 := (div_le_one hbt).mpr (by linarith [abs_nonneg b])
  have hθη : |θ * (r * (1 + δ₁) - 1)| ≤ (1 + εd / (2 - εd)) * (1 + u) - 1 := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hη
  have hρ := flp_mul_err hθη h₂
  have hqform : q = -σ * (|b| + t) / 2 := by
    linear_combination σ * hσq - q * hσ2
  obtain ⟨ρ, hqρ, hρP⟩ : ∃ ρ, qh = q * (1 + ρ) ∧ |ρ| ≤ P := by
    refine ⟨(1 + θ * (r * (1 + δ₁) - 1)) * (1 + δ₂) - 1, ?_, ?_⟩
    · rw [hqh, hsqrt, hqform]
      linear_combination ((1 + δ₂) / 2 * b) * hσ2 - ((1 + δ₂) / 2 * σ) * hσb +
        (σ * (1 + δ₂) / 2 * (r * (1 + δ₁) - 1)) * hθ
    · rw [hP]
      linarith
  refine ⟨⟨(1 + ρ) * (1 + δ₃) - 1, by rw [hx₁, hqρ]; ring, flp_mul_err hρP h₃⟩, fun hP1 => ?_⟩
  have h1ρ : 1 - P ≤ 1 + ρ := by linarith [(abs_le.mp hρP).1]
  have hpos : 0 < 1 - P := by linarith
  have hne : 1 + ρ ≠ 0 := by linarith
  refine ⟨(1 + δ₄) / (1 + ρ) - 1, ?_, ?_⟩
  · rw [hx₂, hqρ]
    field_simp
    ring
  · rw [div_sub_one hne, show 1 + δ₄ - (1 + ρ) = δ₄ - ρ by ring, abs_div,
      abs_of_pos (show 0 < 1 + ρ by linarith)]
    have hs := abs_le.mp h₄
    have hr := abs_le.mp hρP
    refine div_le_div₀ (by linarith [abs_nonneg ρ]) ?_ hpos h1ρ
    rw [abs_le]
    constructor <;> linarith

/-! ### Conditioning -/

/-- The supremum of the relative change of `f` over the changes `0 < |Δ| ≤ ε |x|`, divided by the
relative change `|Δ| / |x|`. -/
noncomputable def flpCondSup (f : ℝ → ℝ) (x ε : ℝ) : ℝ :=
  ⨆ Δ : {Δ : ℝ // 0 < |Δ| ∧ |Δ| ≤ ε * |x|}, (|f (x + Δ) - f x| / |f x|) / (|(Δ : ℝ)| / |x|)

/-- The relative condition number: `κ` is the limit of `flpCondSup f x ε` as `ε → 0⁺`.

In Lean: the definition is the property that `κ` is this limit, for a real function.

Partial: The definition for data in `ℝ^n` and results in `ℝ^m`, with norms in place of absolute
values, is left out. -/
@[book "def:flp-condition-number"]
def FlpCondNumber (f : ℝ → ℝ) (x κ : ℝ) : Prop :=
  Tendsto (flpCondSup f x) (𝓝[>] 0) (𝓝 κ)

/-- **The condition number of a differentiable function.** If `f` has the derivative `f'` at
`x ≠ 0` and `f x ≠ 0`, then `κ_f(x) = |x f'(x) / f(x)|`. -/
@[book "prop:flp-kappa-derivative"]
theorem flp_kappa_derivative {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : x ≠ 0)
    (hfx : f x ≠ 0) : FlpCondNumber f x |x * f' / f x| := by
  set c := |x| / |f x| with hc
  have hc0 : 0 < c := div_pos (abs_pos.2 hx) (abs_pos.2 hfx)
  have hκ : |x * f' / f x| = |f'| * c := by rw [hc, abs_div, abs_mul]; ring
  have hq : ∀ Δ : ℝ, Δ ≠ 0 → (|f (x + Δ) - f x| / |f x|) / (|Δ| / |x|) =
      |Δ⁻¹ • (f (x + Δ) - f x)| * c := by
    intro Δ hΔ
    rw [hc, smul_eq_mul, abs_mul, abs_inv]
    field_simp
  have hlim : Tendsto (fun t => |t⁻¹ • (f (x + t) - f x)|) (𝓝[≠] 0) (𝓝 |f'|) :=
    (continuous_abs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hf)
  rw [FlpCondNumber, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨d, hd, hdl⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (η / (2 * c)) (by positivity)
  refine ⟨d / |x|, div_pos hd (abs_pos.2 hx), fun {ε} hε hεd => ?_⟩
  simp only [Set.mem_Ioi] at hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε, lt_div_iff₀ (abs_pos.2 hx)] at hεd
  have hbound : ∀ Δ : ℝ, 0 < |Δ| → |Δ| ≤ ε * |x| →
      |(|f (x + Δ) - f x| / |f x|) / (|Δ| / |x|) - (|x * f' / f x|)| ≤ η / 2 := by
    intro Δ h1 h2
    have hΔ : Δ ≠ 0 := abs_pos.1 h1
    have := hdl (x := Δ) hΔ (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq] at this
    rw [hq Δ hΔ, hκ, ← sub_mul, abs_mul, abs_of_pos hc0]
    calc _ ≤ η / (2 * c) * c := mul_le_mul_of_nonneg_right this.le hc0.le
      _ = η / 2 := by field_simp
  have hne : Nonempty {Δ : ℝ // 0 < |Δ| ∧ |Δ| ≤ ε * |x|} :=
    ⟨⟨ε * |x|, by rw [abs_of_pos (by positivity)]; exact ⟨by positivity, le_rfl⟩⟩⟩
  have hbdd : BddAbove (Set.range fun Δ : {Δ : ℝ // 0 < |Δ| ∧ |Δ| ≤ ε * |x|} =>
      (|f (x + Δ) - f x| / |f x|) / (|(Δ : ℝ)| / |x|)) := by
    refine ⟨|x * f' / f x| + η / 2, ?_⟩
    rintro _ ⟨Δ, rfl⟩
    have := hbound Δ Δ.2.1 Δ.2.2
    rw [abs_le] at this; linarith [this.2]
  rw [Real.dist_eq]
  have hup : flpCondSup f x ε ≤ |x * f' / f x| + η / 2 := by
    refine ciSup_le fun Δ => ?_
    have := hbound Δ Δ.2.1 Δ.2.2
    rw [abs_le] at this; linarith [this.2]
  obtain ⟨Δ0⟩ := hne
  have hlow : |x * f' / f x| - η / 2 ≤ flpCondSup f x ε := by
    have := hbound Δ0 Δ0.2.1 Δ0.2.2
    rw [abs_le] at this
    exact le_trans (by linarith [this.1]) (le_ciSup hbdd Δ0)
  rw [abs_lt]; constructor <;> linarith

/-- The relative forward error `|ŷ - y| / |y|` of a computed value `ŷ` of `y`. -/
noncomputable def flpForwardError (yhat y : ℝ) : ℝ :=
  |yhat - y| / |y|

/-- The relative backward error of `ŷ` as a value of `f` at `x`: the infimum of `|Δ| / |x|` over
the changes `Δ` with `f (x + Δ) = ŷ`. It is `∞` if there is no such change. The relative forward
error is `flpForwardError`. -/
@[book "def:flp-forward-backward"]
noncomputable def flpBackwardError (f : ℝ → ℝ) (x yhat : ℝ) : ENNReal :=
  ⨅ (Δ : ℝ) (_ : f (x + Δ) = yhat), ENNReal.ofReal (|Δ| / |x|)

/-- **Forward error from backward error.** Let `f` be twice continuously differentiable, with
`x ≠ 0` and `f x ≠ 0`. There are `C` and `η₀ > 0` such that for `0 ≤ η < η₀` and
`|Δ| ≤ η |x|`, the value `ŷ = f (x + Δ)` has the relative forward error at most
`κ_f(x) η + C η²`, where `κ_f(x) = |x f'(x) / f(x)|`.

In Lean: `f` is twice continuously differentiable on all of `ℝ`.

Partial: The case of a function that is twice continuously differentiable only on an interval
around `x` is left out. -/
@[book "thm:flp-forward-backward"]
theorem flp_forward_backward {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0)
    (hfx : f x ≠ 0) : ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η < η₀ → ∀ Δ, |Δ| ≤ η * |x| →
      flpForwardError (f (x + Δ)) (f x) ≤ |x * deriv f x / f x| * η + C * η ^ 2 := by
  have hd1 : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hf).deriv'
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdd : Differentiable ℝ (deriv f) := hd1.differentiable one_ne_zero
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).exists_bound_of_continuousOn
    (hd1.continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK x (by constructor <;> linarith))
  -- `|f'(t) - f'(x)| ≤ K |t - x|` near `x`
  have hlip : ∀ t ∈ Set.Icc (x - 1) (x + 1), ‖deriv f t - deriv f x‖ ≤ K * ‖t - x‖ := by
    intro t ht
    exact (convex_Icc (x - 1) (x + 1)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hdd z) hK (by constructor <;> linarith) ht
  have hax : 0 < |x| := abs_pos.2 hx
  have hafx : 0 < |f x| := abs_pos.2 hfx
  refine ⟨K * |x| ^ 2 / |f x|, 1 / |x|, by positivity, fun η hη0 hη1 Δ hΔ => ?_⟩
  have hΔ1 : |Δ| ≤ 1 := by
    rw [lt_div_iff₀ hax] at hη1; linarith
  -- the Taylor bound `|f(x + Δ) - f x - f'(x) Δ| ≤ K Δ²`
  have htay : |f (x + Δ) - f x - deriv f x * Δ| ≤ K * |Δ| * |Δ| := by
    set g : ℝ → ℝ := fun t => f t - deriv f x * t with hg
    have hgd : ∀ t, HasDerivAt g (deriv f t - deriv f x) t := fun t =>
      ((hdf t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv f x))).congr_deriv
        (by simp)
    have hseg : ∀ t ∈ Set.uIcc x (x + Δ), ‖deriv f t - deriv f x‖ ≤ K * |Δ| := by
      intro t ht
      have ht' : |t - x| ≤ |Δ| := by
        rw [Set.mem_uIcc] at ht
        rw [abs_le]
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
          rcases abs_cases Δ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      have htI : t ∈ Set.Icc (x - 1) (x + 1) := by
        rw [abs_le] at ht'; constructor <;> linarith [ht'.1, ht'.2]
      calc ‖deriv f t - deriv f x‖ ≤ K * ‖t - x‖ := hlip t htI
        _ ≤ K * |Δ| := mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact ht') hK0
    have := (convex_uIcc x (x + Δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hgd t).hasDerivWithinAt) hseg Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [hg, Real.norm_eq_abs, add_sub_cancel_left] at this
    calc |f (x + Δ) - f x - deriv f x * Δ|
        = |f (x + Δ) - deriv f x * (x + Δ) - (f x - deriv f x * x)| := by ring_nf
      _ ≤ K * |Δ| * |Δ| := this
  unfold flpForwardError
  rw [div_le_iff₀ hafx]
  have h1 : |f (x + Δ) - f x| ≤ |deriv f x| * |Δ| + K * |Δ| * |Δ| := by
    have := abs_add_le (f (x + Δ) - f x - deriv f x * Δ) (deriv f x * Δ)
    rw [sub_add_cancel, abs_mul] at this; linarith
  have h2 : |Δ| * |Δ| ≤ (η * |x|) ^ 2 := by
    rw [sq]; exact mul_le_mul hΔ hΔ (abs_nonneg _) (by positivity)
  have hk : |x * deriv f x / f x| * η * |f x| = |deriv f x| * (η * |x|) := by
    rw [abs_div, abs_mul]; field_simp
  have hC : K * |x| ^ 2 / |f x| * η ^ 2 * |f x| = K * (η * |x|) ^ 2 := by
    field_simp
  rw [add_mul, hk, hC]
  have := mul_le_mul_of_nonneg_left hΔ (abs_nonneg (deriv f x))
  have := mul_le_mul_of_nonneg_left h2 hK0
  nlinarith

/-! ### Stability -/

/-- The recurrence `I_n = 1 - n I_{n-1}` run from `I₀ + ε`. -/
def flpForwardRec (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => 1 - (n + 1) * flpForwardRec a n

/-- **The recurrence forwards and backwards.** If `I` satisfies `I_n = 1 - n I_{n-1}`, then the
recurrence run from `I₀ + ε` gives `I_n + (-1) ^ n n! ε`, and the recurrence
`I_{k-1} = (1 - I_k) / k` run down from `I_m + ε` gives `I_n + (-1) ^ (m - n) ε n! / m!`.

In Lean: `I` is any sequence that satisfies the recurrence, as the integrals `∫₀¹ xⁿ e^(x-1) dx` do.
The backward run is given as a sequence `J` with `J m = I m + ε` and `J (k - 1) = (1 - J k) / k`.

Partial: That the integrals satisfy the recurrence, and the bounds `1/(n + 2) < I_n < 1/(n + 1)`,
are left out. -/
@[book "prop:flp-recurrence-unstable"]
theorem flp_recurrence_unstable (I : ℕ → ℝ) (hI : ∀ n, I (n + 1) = 1 - (n + 1) * I n) (ε : ℝ) :
    (∀ n, flpForwardRec (I 0 + ε) n = I n + (-1) ^ n * n.factorial * ε) ∧
    ∀ m (J : ℕ → ℝ), J m = I m + ε → (∀ k, J k = (1 - J (k + 1)) / (k + 1)) →
      ∀ n ≤ m, J n = I n + (-1) ^ (m - n) * ε * n.factorial / m.factorial := by
  refine ⟨fun n => ?_, fun m J hJm hJ n hn => ?_⟩
  · induction n with
    | zero => simp [flpForwardRec]
    | succ n ih =>
      rw [flpForwardRec, ih, hI, Nat.factorial_succ]
      push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    clear hn
    induction k generalizing n with
    | zero =>
      simp only [add_zero, Nat.sub_self, pow_zero, one_mul] at hJm ⊢
      rw [hJm, mul_div_assoc, div_self (by positivity), mul_one]
    | succ k ih =>
      have h := ih (n + 1) (by rw [show n + 1 + k = n + (k + 1) by ring]; exact hJm)
      rw [show n + 1 + k = n + (k + 1) by ring, show n + (k + 1) - (n + 1) = k by omega] at h
      rw [hJ n, h, show n + (k + 1) - n = k + 1 by omega]
      have hIn : I n = (1 - I (n + 1)) / (n + 1) := by
        rw [hI, eq_div_iff (by positivity)]; ring
      rw [hIn, Nat.factorial_succ]
      have : ((n + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-! ### Horner's method -/

/-- Horner's method with the operations `fadd` and `fmul`: the value at `x` of
`a 0 + a 1 x + ⋯ + a n xⁿ` as `a 0 + x (a 1 + x (⋯ + x a n))`. With the exact operations it is
the recurrence `q_n = a_n`, `q_i = x q_{i+1} + a_i` of the book. -/
@[book "def:flp-horner"]
def flpHorner (fadd fmul : ℝ → ℝ → ℝ) (x : ℝ) : (ℕ → ℝ) → ℕ → ℝ
  | a, 0 => a 0
  | a, n + 1 => fadd (fmul x (flpHorner fadd fmul x (fun i => a (i + 1)) n)) (a 0)

/-- With exact operations Horner's method returns `p(x)`. -/
theorem flp_horner_exact (x : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    flpHorner (· + ·) (· * ·) x a n = ∑ i ∈ range (n + 1), a i * x ^ i := by
  induction n generalizing a with
  | zero => simp [flpHorner]
  | succ n ih =>
    change x * flpHorner (· + ·) (· * ·) x (fun i => a (i + 1)) n + a 0 = _
    rw [ih, sum_range_succ' _ (n + 1), mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring

/-- The backward form of Horner's method with the bounds `(1 + u) ^ (2 n) - 1`. -/
theorem flp_horner_aux {u : ℝ} {fadd fmul : ℝ → ℝ → ℝ}
    (hadd : FlpStandardModel u (· + ·) fadd) (hmul : FlpStandardModel u (· * ·) fmul) (x : ℝ)
    (n : ℕ) : ∀ a : ℕ → ℝ, ∃ θ : ℕ → ℝ,
      flpHorner fadd fmul x a n = ∑ i ∈ range (n + 1), a i * (1 + θ i) * x ^ i ∧
      ∀ i ∈ range (n + 1), |θ i| ≤ (1 + u) ^ (2 * n) - 1 := by
  induction n with
  | zero => exact fun a => ⟨0, by simp [flpHorner], fun i _ => by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨θ, hs, hθ⟩ := ih (fun i => a (i + 1))
    obtain ⟨ε, hε, hfe⟩ := hmul x (flpHorner fadd fmul x (fun i => a (i + 1)) n)
    obtain ⟨δ, hδ, hfd⟩ := hadd (fmul x (flpHorner fadd fmul x (fun i => a (i + 1)) n)) (a 0)
    refine ⟨fun i => if i = 0 then δ else (1 + θ (i - 1)) * (1 + ε) * (1 + δ) - 1, ?_, ?_⟩
    · change fadd (fmul x (flpHorner fadd fmul x (fun i => a (i + 1)) n)) (a 0) = _
      rw [hfd, hfe, hs, sum_range_succ' _ (n + 1)]
      dsimp only
      simp only [Nat.add_one_ne_zero, ite_false, ite_true, Nat.add_sub_cancel, pow_zero, mul_one]
      rw [mul_sum, sum_mul, add_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      ring
    · intro i hi
      dsimp only
      have h1u : 1 ≤ 1 + u := by linarith [abs_nonneg δ]
      by_cases h : i = 0
      · rw [ite_eq_left h]
        calc |δ| ≤ u := hδ
          _ = (1 + u) ^ 1 - 1 := by ring
          _ ≤ (1 + u) ^ (2 * (n + 1)) - 1 :=
            sub_le_sub_right (pow_le_pow_right₀ h1u (by omega)) 1
      · rw [ite_eq_right h]
        have h1 := flp_factor_step (hθ (i - 1) (by simp at hi ⊢; omega)) hε
        have h2 := flp_factor_step h1 hδ
        rw [show (1 + ((1 + θ (i - 1)) * (1 + ε) - 1)) * (1 + δ) - 1 =
          (1 + θ (i - 1)) * (1 + ε) * (1 + δ) - 1 by ring] at h2
        rwa [show 2 * n + 1 + 1 = 2 * (n + 1) by ring] at h2

/-- **Horner's method is backward stable.** Under the standard model the computed value is
`∑ aᵢ (1 + θᵢ) xⁱ` with `|θᵢ| ≤ γ_{2n}`, so `|q̂₀ - p(x)| ≤ γ_{2n} ∑ |aᵢ| |x|ⁱ`. -/
@[book "thm:flp-horner-backward"]
theorem flp_horner_backward {u : ℝ} (hu : 0 ≤ u) {fadd fmul : ℝ → ℝ → ℝ}
    (hadd : FlpStandardModel u (· + ·) fadd) (hmul : FlpStandardModel u (· * ·) fmul)
    (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (hn : 2 * n * u < 1) :
    (∃ θ : ℕ → ℝ, flpHorner fadd fmul x a n = ∑ i ∈ range (n + 1), a i * (1 + θ i) * x ^ i ∧
      ∀ i ∈ range (n + 1), |θ i| ≤ flpGamma u (2 * n)) ∧
    |flpHorner fadd fmul x a n - ∑ i ∈ range (n + 1), a i * x ^ i| ≤
      flpGamma u (2 * n) * ∑ i ∈ range (n + 1), |a i| * |x| ^ i := by
  obtain ⟨θ, hs, hθ⟩ := flp_horner_aux hadd hmul x n a
  have hg : (1 + u) ^ (2 * n) - 1 ≤ flpGamma u (2 * n) :=
    flp_pow_le_gamma hu (by push_cast; linarith)
  have hall : ∀ i ∈ range (n + 1), |θ i| ≤ flpGamma u (2 * n) := fun i hi => (hθ i hi).trans hg
  refine ⟨⟨θ, hs, hall⟩, ?_⟩
  rw [hs, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [show a i * (1 + θ i) * x ^ i - a i * x ^ i = θ i * (a i * x ^ i) by ring, abs_mul,
    abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hall i hi) (by positivity)

end Math3.C1
