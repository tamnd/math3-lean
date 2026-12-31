/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# F8 Chapter 6: polynomials at large arguments

* The bound `rcfmRootBound p`, which is `1 + |c₀| + … + |cₙ₋₁|`, and the sign of a monic polynomial
  outside of it, `rcfm_root_bound`.
* A polynomial of odd degree has two values with opposite signs, `rcfm_odd_signs`.
-/

namespace Math3.F8

open Polynomial Finset

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The number `M = 1 + |c₀| + … + |cₙ₋₁|` for a polynomial `p` of degree `n`. -/
noncomputable def rcfmRootBound (p : K[X]) : K := 1 + ∑ j ∈ range p.natDegree, |p.coeff j|

theorem rcfm_one_le_rootBound (p : K[X]) : 1 ≤ rcfmRootBound p :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem rcfm_rootBound_pos (p : K[X]) : 0 < rcfmRootBound p :=
  zero_lt_one.trans_le (rcfm_one_le_rootBound p)

/-- A sum has the sign of its larger term. -/
theorem rcfm_sign_add {a b : K} (h : |a| < |b|) : SignType.sign (a + b) = SignType.sign b := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [abs_of_neg hb] at h
    rw [sign_neg hb, sign_neg (by linarith)]
  · rw [hb, abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg a))
  · rw [abs_of_pos hb] at h
    rw [sign_pos hb, sign_pos (by linarith)]

/-- The lower terms of a polynomial are smaller than the leading power outside of the bound. -/
theorem rcfm_lower_terms {p : K[X]} (hn : 1 ≤ p.natDegree) {x : K} (hx : rcfmRootBound p ≤ |x|) :
    |∑ j ∈ range p.natDegree, p.coeff j * x ^ j| < |x ^ p.natDegree| := by
  have h1 : 1 ≤ |x| := (rcfm_one_le_rootBound p).trans hx
  have h2 : ∑ j ∈ range p.natDegree, |p.coeff j| < |x| :=
    lt_of_lt_of_le (lt_one_add _) hx
  calc |∑ j ∈ range p.natDegree, p.coeff j * x ^ j|
      ≤ ∑ j ∈ range p.natDegree, |p.coeff j * x ^ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range p.natDegree, |p.coeff j| * |x| ^ (p.natDegree - 1) := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_pow]
        have h3 := mem_range.1 hj
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)
    _ = (∑ j ∈ range p.natDegree, |p.coeff j|) * |x| ^ (p.natDegree - 1) :=
        (sum_mul _ _ _).symm
    _ < |x| * |x| ^ (p.natDegree - 1) :=
        mul_lt_mul_of_pos_right h2 (pow_pos (zero_lt_one.trans_le h1) _)
    _ = |x ^ p.natDegree| := by
        rw [← pow_succ', Nat.sub_add_cancel hn, abs_pow]

/-- **Large arguments.** "Let `K` be an ordered field, and let `p = xⁿ + cₙ₋₁xⁿ⁻¹ + … + c₀` with
`n ≥ 1` and `cⱼ ∈ K`. Put `M = 1 + |c₀| + … + |cₙ₋₁|`. If `|x| ≥ M`, then `p(x)` has the sign of
`xⁿ`. In particular all roots of `p` in `K` lie in `(-M, M)`."

In Lean: `M` is `rcfmRootBound p`, and the sign is `SignType.sign`. -/
@[book "lem:rcfm-root-bound"]
theorem rcfm_root_bound {p : K[X]} (hp : p.Monic) (hn : 1 ≤ p.natDegree) :
    (∀ x : K, rcfmRootBound p ≤ |x| →
      SignType.sign (p.eval x) = SignType.sign (x ^ p.natDegree)) ∧
    ∀ x : K, p.IsRoot x → x ∈ Set.Ioo (-rcfmRootBound p) (rcfmRootBound p) := by
  have h1 : ∀ x : K, rcfmRootBound p ≤ |x| →
      SignType.sign (p.eval x) = SignType.sign (x ^ p.natDegree) := fun x hx => by
    rw [eval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_mul]
    exact rcfm_sign_add (rcfm_lower_terms hn hx)
  refine ⟨h1, fun x hx => abs_lt.1 (not_le.1 fun h => ?_)⟩
  have h2 := h1 x h
  have h3 : p.eval x = 0 := hx
  rw [h3, sign_zero] at h2
  have h4 : x = 0 := eq_zero_of_pow_eq_zero (sign_eq_zero_iff.1 h2.symm)
  rw [h4, abs_zero] at h
  exact absurd h (not_le.2 (rcfm_rootBound_pos p))

/-- A polynomial of odd degree has values with opposite signs at some `-M` and `M`. -/
theorem rcfm_odd_signs {p : K[X]} (h : Odd p.natDegree) :
    ∃ M : K, 0 < M ∧ p.eval (-M) * p.eval M < 0 := by
  have h0 : p ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h
    exact absurd h (by decide)
  have lc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 h0)
  have hq := monic_mul_leadingCoeff_inv h0
  have hd : (p * C p.leadingCoeff⁻¹).natDegree = p.natDegree := natDegree_mul_C lc
  have h1 := (rcfm_root_bound hq (hd.symm ▸ h.pos)).1
  have M0 := rcfm_rootBound_pos (p * C p.leadingCoeff⁻¹)
  refine ⟨rcfmRootBound (p * C p.leadingCoeff⁻¹), M0, ?_⟩
  generalize rcfmRootBound (p * C p.leadingCoeff⁻¹) = M at h1 M0
  have h2 := h1 M (le_abs_self M)
  have h3 := h1 (-M) (by rw [abs_neg]; exact le_abs_self M)
  rw [hd] at h2 h3
  have h4 := sign_eq_one_iff.1 (h2.trans (sign_pos (pow_pos M0 _)))
  have h5 := sign_eq_neg_one_iff.1 (h3.trans (sign_neg (h.pow_neg_iff.2 (neg_lt_zero.2 M0))))
  rw [eval_mul, eval_C] at h4 h5
  have h6 := mul_neg_of_neg_of_pos h5 h4
  by_contra h7
  have h8 := mul_nonneg (not_lt.1 h7) (mul_self_nonneg p.leadingCoeff⁻¹)
  have h9 : p.eval (-M) * p.leadingCoeff⁻¹ * (p.eval M * p.leadingCoeff⁻¹) =
      p.eval (-M) * p.eval M * (p.leadingCoeff⁻¹ * p.leadingCoeff⁻¹) := by ring
  rw [h9] at h6
  exact absurd h6 (not_lt.2 h8)

/-- A polynomial with only positive values has an even degree. -/
theorem rcfm_even_of_pos {p : K[X]} (h : ∀ x : K, 0 < p.eval x) : Even p.natDegree := by
  by_contra h1
  obtain ⟨M, -, h2⟩ := rcfm_odd_signs (Nat.not_even_iff_odd.1 h1)
  exact absurd h2 (not_lt.2 (mul_pos (h _) (h _)).le)

end Math3.F8
