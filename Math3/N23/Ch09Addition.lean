/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Math3.Core

/-!
# N23 Chapter 9: Neumann's addition theorem

The addition theorem for `J_0` in Chapter 9 of N23 Special Functions, Asymptotics and
Approximation. The function `J_ν` is `Complex.besselJ ν` of Mathlib.

The proof here compares two double series with the same generating function. The product of the
exponential series gives `exp ((z / 2) (t - 1 / t)) = ∑ J_n(z) t ^ n` over all integers `n`. The
product of two such series, and the product of two exponential series with other parameters, are the
same function of `t` on the unit circle. So their mean values over the circle agree. One mean value
is the series of the theorem and the other one is the power series of `J_0`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory Complex
open scoped Nat Real

/-! ## The mean value of a series of powers on the unit circle -/

/-- For an absolutely convergent series `∑ f x t ^ (d x)` on the unit circle, the terms with
`d x = 0` give the mean value over the circle. -/
private theorem hasSum_mean {ι : Type*} [Countable ι] {f : ι → ℂ} {d : ι → ℤ}
    (hf : Summable fun x => ‖f x‖) {G : ℝ → ℂ}
    (hG : ∀ θ : ℝ, HasSum (fun x => f x * cexp (θ * I) ^ d x) (G θ)) :
    HasSum (fun x => if d x = 0 then f x else 0)
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), G θ) := by
  have hpow : ∀ (k : ℤ) (θ : ℝ), cexp (θ * I) ^ k = cexp ((k * I) * θ) := by
    intro k θ
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have h1 : HasSum (fun x => ∫ θ in (0 : ℝ)..(2 * π), f x * cexp (θ * I) ^ d x)
      (∫ θ in (0 : ℝ)..(2 * π), G θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun x _ => ‖f x‖) (fun x => ?_) (fun x => ?_) ?_ ?_ ?_
    · have hc : Continuous fun θ : ℝ => f x * cexp (θ * I) ^ d x := by
        simp only [hpow]
        fun_prop
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow, mul_one]
    · exact Eventually.of_forall fun θ _ => hf
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ => hG θ
  refine (h1.mul_left (2 * π : ℂ)⁻¹).congr_fun fun x => ?_
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [intervalIntegral.integral_const_mul]
  by_cases h : d x = 0
  · rw [ite_eq_left h, h]
    have h2 : ∫ θ in (0 : ℝ)..(2 * π), cexp (θ * I) ^ (0 : ℤ) = 2 * π := by
      simp only [zpow_zero]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      push_cast
      rfl
    rw [h2, mul_comm (f x), inv_mul_cancel_left₀ hpi]
  · rw [ite_eq_right h]
    have hc : (d x : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) I_ne_zero
    have h2 : ∫ θ in (0 : ℝ)..(2 * π), cexp (θ * I) ^ d x = 0 := by
      simp only [hpow]
      rw [integral_exp_mul_complex hc]
      have h3 : (d x : ℂ) * I * ((2 * π : ℝ) : ℂ) = d x * (2 * π * I) := by
        push_cast
        ring
      rw [h3, Complex.exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
        zero_div]
    rw [h2, mul_zero, mul_zero]

/-! ## The generating function -/

private theorem hasSum_besselJ_nat (m : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => (z / 2) ^ (m + j) / ((m + j)! : ℂ) * ((-(z / 2)) ^ j / (j ! : ℂ)))
      (besselJ m z) := by
  have hs := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(m : ℂ) + 1})
    (-(z / 2) ^ 2)).hasSum
  have hF : regularizedHGFun 0 {(m : ℂ) + 1} (-(z / 2) ^ 2) =
      ∑' j : ℕ, (-(z / 2) ^ 2) ^ j * regularizedHGFunCoeff 0 {(m : ℂ) + 1} j := by
    rw [regularizedHGFun, FormalMultilinearSeries.sum]
    exact tsum_congr fun n => by simp
  rw [← hF] at hs
  have hJ : besselJ m z = (z / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-(z / 2) ^ 2) := by
    rw [besselJ, cpow_natCast]
  rw [hJ]
  refine (hs.mul_left ((z / 2) ^ m)).congr_fun fun j => ?_
  have h2 : Gamma ((m : ℂ) + 1 + j) = ((m + j)! : ℂ) := by
    rw [← Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, h2]
  have h3 : (-(z / 2) ^ 2) ^ j = (z / 2) ^ j * (-(z / 2)) ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h3, pow_add]
  ring

/-- The product of two series of complex numbers, as a double series. -/
private theorem hasSum_mul_prod {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun x : ι × κ => f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- The pairs of natural numbers, ordered by their difference and their minimum. -/
private def diffEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun x := (x.1.toNat + x.2, (-x.1).toNat + x.2)
  invFun y := ((y.1 : ℤ) - y.2, min y.1 y.2)
  left_inv x := by
    obtain ⟨n, j⟩ := x
    refine Prod.ext ?_ ?_
    · change ((n.toNat + j : ℕ) : ℤ) - ((-n).toNat + j : ℕ) = n
      lia
    · change min (n.toNat + j) ((-n).toNat + j) = j
      lia
  right_inv y := by
    obtain ⟨i, k⟩ := y
    refine Prod.ext ?_ ?_
    · change ((i : ℤ) - k).toNat + min i k = i
      lia
    · change (-((i : ℤ) - k)).toNat + min i k = k
      lia

private theorem diffEquiv_apply (x : ℤ × ℕ) :
    diffEquiv x = (x.1.toNat + x.2, (-x.1).toNat + x.2) := rfl

/-- The terms of the product of the two exponential series, for the pairs of `diffEquiv`. -/
private noncomputable def genTerm (z t : ℂ) (n : ℤ) (j : ℕ) : ℂ :=
  (z / 2 * t) ^ (n.toNat + j) / ((n.toNat + j)! : ℂ) *
    ((-(z / 2) * t⁻¹) ^ ((-n).toNat + j) / (((-n).toNat + j)! : ℂ))

private theorem hasSum_pow_div_factorial (w : ℂ) :
    HasSum (fun i : ℕ => w ^ i / (i ! : ℂ)) (cexp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private theorem hasSum_genTerm (z t : ℂ) :
    HasSum (fun x : ℤ × ℕ => genTerm z t x.1 x.2) (cexp (z / 2 * (t - t⁻¹))) := by
  have h3 := hasSum_mul_prod (hasSum_pow_div_factorial (z / 2 * t))
    (hasSum_pow_div_factorial (-(z / 2) * t⁻¹))
  have h4 : cexp (z / 2 * (t - t⁻¹)) = cexp (z / 2 * t) * cexp (-(z / 2) * t⁻¹) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h4]
  refine (diffEquiv.hasSum_iff.2 h3).congr_fun fun x => ?_
  simp only [Function.comp_apply, diffEquiv_apply, genTerm]

private theorem genTerm_natCast (z : ℂ) {t : ℂ} (ht : t ≠ 0) (m j : ℕ) :
    genTerm z t m j =
      (z / 2) ^ (m + j) / ((m + j)! : ℂ) * ((-(z / 2)) ^ j / (j ! : ℂ)) * t ^ m := by
  have e1 : t ^ (m + j) * t⁻¹ ^ j = t ^ m := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  have e2 : (m : ℤ).toNat = m := by lia
  have e3 : (-(m : ℤ)).toNat = 0 := by lia
  rw [genTerm, e2, e3, zero_add, mul_pow, mul_pow, ← e1]
  ring

private theorem genTerm_neg (z : ℂ) {t : ℂ} (ht : t ≠ 0) (m j : ℕ) :
    genTerm z t (-(m : ℤ)) j =
      (-1) ^ m * ((z / 2) ^ (m + j) / ((m + j)! : ℂ) * ((-(z / 2)) ^ j / (j ! : ℂ))) *
        t⁻¹ ^ m := by
  have e1 : t ^ j * t⁻¹ ^ (m + j) = t⁻¹ ^ m := by
    rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  have e2 : (-(-(m : ℤ))).toNat = m := by lia
  have e3 : (-(m : ℤ)).toNat = 0 := by lia
  have e4 : (-(z / 2)) ^ (m + j) = (-1) ^ m * (z / 2) ^ m * (-(z / 2)) ^ j := by
    rw [pow_add, neg_pow (z / 2) m]
  rw [genTerm, e2, e3, zero_add, mul_pow, mul_pow, ← e1, e4, pow_add (z / 2) m j]
  ring

/-- The generating function of the Bessel functions with an integer order. -/
theorem hasSum_besselJ_mul_zpow (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ => besselJ n z * t ^ n) (cexp (z / 2 * (t - t⁻¹))) := by
  refine (hasSum_genTerm z t).prod_fiberwise fun n => ?_
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have h5 := (hasSum_besselJ_nat m z).mul_right (t ^ m)
    rw [Int.cast_natCast, zpow_natCast]
    exact h5.congr_fun fun j => genTerm_natCast z ht m j
  · have h5 := ((hasSum_besselJ_nat m z).mul_left ((-1) ^ m)).mul_right (t⁻¹ ^ m)
    have h6 : besselJ ((-(m : ℤ) : ℤ) : ℂ) z = (-1) ^ m * besselJ m z := by
      have h7 := besselJ_neg_int m z
      rw [zpow_natCast, Int.cast_natCast] at h7
      rw [Int.cast_neg, Int.cast_natCast, h7]
    rw [h6, zpow_neg, zpow_natCast, ← inv_pow]
    exact h5.congr_fun fun j => genTerm_neg z ht m j

theorem summable_norm_besselJ_int (z : ℂ) : Summable fun n : ℤ => ‖besselJ n z‖ := by
  have h := (hasSum_besselJ_mul_zpow z one_ne_zero).summable.norm
  simpa only [one_zpow, mul_one] using h

/-! ## The addition theorem -/

private theorem hasSum_mean_exp (P Q : ℂ) :
    HasSum (fun x : ℕ × ℕ => if (x.1 : ℤ) - x.2 = 0 then
      P ^ x.1 / (x.1 ! : ℂ) * (Q ^ x.2 / (x.2 ! : ℂ)) else 0)
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        cexp (P * cexp (θ * I)) * cexp (Q * (cexp (θ * I))⁻¹)) := by
  refine hasSum_mean (f := fun x : ℕ × ℕ => P ^ x.1 / (x.1 ! : ℂ) * (Q ^ x.2 / (x.2 ! : ℂ)))
    (d := fun x : ℕ × ℕ => (x.1 : ℤ) - x.2) ?_ fun θ => ?_
  · exact (hasSum_mul_prod (hasSum_pow_div_factorial P)
      (hasSum_pow_div_factorial Q)).summable.norm
  · have ht : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (θ * I) = t at ht ⊢
    have h4 := hasSum_mul_prod (hasSum_pow_div_factorial (P * t))
      (hasSum_pow_div_factorial (Q * t⁻¹))
    refine h4.congr_fun fun x => ?_
    rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_pow, mul_pow, inv_pow]
    ring

private theorem hasSum_mean_bessel (a b : ℂ) {s : ℂ} (hs : s ≠ 0)
    (hb : Summable fun m : ℤ => ‖besselJ m b * s ^ m‖) :
    HasSum (fun x : ℤ × ℤ => if x.1 - x.2 = 0 then
      besselJ x.1 a * (besselJ x.2 b * s ^ x.2) else 0)
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        cexp ((a / 2 - b / 2 * s⁻¹) * cexp (θ * I)) *
          cexp (-(a / 2 - b / 2 * s) * (cexp (θ * I))⁻¹)) := by
  refine hasSum_mean (f := fun x : ℤ × ℤ => besselJ x.1 a * (besselJ x.2 b * s ^ x.2))
    (d := fun x : ℤ × ℤ => x.1 - x.2) ?_ fun θ => ?_
  · exact (hasSum_mul_prod (summable_norm_besselJ_int a).of_norm.hasSum
      hb.of_norm.hasSum).summable.norm
  · have ht : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (θ * I) = t at ht ⊢
    have h5 := hasSum_mul_prod (hasSum_besselJ_mul_zpow a ht)
      (hasSum_besselJ_mul_zpow b (mul_ne_zero hs (inv_ne_zero ht)))
    have h6 : cexp ((a / 2 - b / 2 * s⁻¹) * t) * cexp (-(a / 2 - b / 2 * s) * t⁻¹) =
        cexp (a / 2 * (t - t⁻¹)) * cexp (b / 2 * (s * t⁻¹ - (s * t⁻¹)⁻¹)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, mul_inv, inv_inv]
      congr 1
      ring
    rw [h6]
    refine h5.congr_fun fun x => ?_
    rw [zpow_sub₀ ht, mul_zpow, inv_zpow]
    ring

/-- The terms on the diagonal of a double series. -/
private theorem hasSum_diag {ι : Type*} {d : ι × ι → ℤ} (hd : ∀ x, d x = 0 ↔ x.1 = x.2)
    {f : ι × ι → ℂ} {c : ℂ} (h : HasSum (fun x => if d x = 0 then f x else 0) c) :
    HasSum (fun k : ι => f (k, k)) c := by
  have i1 : Function.Injective fun k : ι => (k, k) := fun x y h => congrArg Prod.fst h
  have h3 := (i1.hasSum_iff fun x hx => ite_eq_right fun h => hx
    ⟨x.1, Prod.ext rfl ((hd x).1 h)⟩).2 h
  refine h3.congr_fun fun k => ?_
  rw [Function.comp_apply, ite_eq_left ((hd (k, k)).2 rfl)]

private theorem hasSum_addition (a b : ℂ) {s r : ℂ} (hs : s ≠ 0)
    (hr : r ^ 2 = a ^ 2 + b ^ 2 - a * b * (s + s⁻¹))
    (hb : Summable fun m : ℤ => ‖besselJ m b * s ^ m‖) :
    HasSum (fun n : ℤ => besselJ n a * (besselJ n b * s ^ n)) (besselJ 0 r) := by
  have hPQ : (a / 2 - b / 2 * s⁻¹) * -(a / 2 - b / 2 * s) = r / 2 * (-(r / 2)) := by
    have h1 : (a / 2 - b / 2 * s⁻¹) * -(a / 2 - b / 2 * s) =
        -((a ^ 2 + b ^ 2 * (s * s⁻¹) - a * b * (s + s⁻¹)) / 4) := by
      ring
    rw [h1, mul_inv_cancel₀ hs, mul_one, ← hr]
    ring
  have h1 := hasSum_mean_exp (a / 2 - b / 2 * s⁻¹) (-(a / 2 - b / 2 * s))
  have h2 := hasSum_mean_bessel a b hs hb
  generalize a / 2 - b / 2 * s⁻¹ = P at hPQ h1 h2
  generalize -(a / 2 - b / 2 * s) = Q at hPQ h1 h2
  generalize (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
    cexp (P * cexp (θ * I)) * cexp (Q * (cexp (θ * I))⁻¹) = c at h1 h2
  have h3 := hasSum_diag (fun x => by lia) h1
  have h4 := hasSum_diag (fun x => by lia) h2
  dsimp only at h3 h4
  have h5 : HasSum (fun k : ℕ => (r / 2) ^ (0 + k) / ((0 + k)! : ℂ) *
      ((-(r / 2)) ^ k / (k ! : ℂ))) c := by
    refine h3.congr_fun fun k => ?_
    rw [zero_add, div_mul_div_comm, div_mul_div_comm, ← mul_pow, ← mul_pow, hPQ]
  have h6 := hasSum_besselJ_nat 0 r
  rw [Nat.cast_zero] at h6
  rw [h6.unique h5]
  exact h4

private theorem besselJ_neg_mul (n : ℤ) (a b : ℂ) :
    besselJ ((-n : ℤ) : ℂ) a * besselJ ((-n : ℤ) : ℂ) b = besselJ n a * besselJ n b := by
  rw [Int.cast_neg, besselJ_neg_int, besselJ_neg_int, mul_mul_mul_comm, ← mul_zpow, neg_one_mul,
    neg_neg, one_zpow, one_mul]

/-- For all real numbers `a`, `b` and `θ`, the number `J_0(√(a² + b² - 2ab cos θ))` is the sum of
`J_n(a) J_n(b) e^{inθ}` over all integers `n`, and it is
`J_0(a) J_0(b) + 2 ∑_{n ≥ 1} J_n(a) J_n(b) cos nθ`. The series converge absolutely and uniformly in
`θ`: the absolute values of the terms are at most the numbers `|J_n(a) J_n(b)|`, whose sum is
finite.

The number under the root is not negative. This is part of the statement. -/
@[book "thm:bsfn-addition"]
theorem bsfn_addition (a b : ℝ) :
    (∀ θ : ℝ, 0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ ∧
      HasSum (fun n : ℤ => besselJ n a * besselJ n b * cexp (n * θ * I))
        (besselJ 0 (√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ)) ∧
      HasSum (fun n : ℕ => 2 * (besselJ ((n + 1 : ℕ) : ℂ) a * besselJ ((n + 1 : ℕ) : ℂ) b *
          (Real.cos ((n + 1 : ℕ) * θ) : ℂ)))
        (besselJ 0 (√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ) -
          besselJ 0 a * besselJ 0 b)) ∧
    Summable (fun n : ℤ => ‖besselJ n a * besselJ n b‖) ∧
    ∀ (θ : ℝ) (n : ℤ), ‖besselJ n a * besselJ n b * cexp (n * θ * I)‖ ≤
        ‖besselJ n a * besselJ n b‖ ∧
      ‖besselJ n a * besselJ n b * (Real.cos (n * θ) : ℂ)‖ ≤ ‖besselJ n a * besselJ n b‖ := by
  have key : ∀ θ : ℝ, 0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ ∧
      HasSum (fun n : ℤ => besselJ n a * besselJ n b * cexp (n * θ * I))
        (besselJ 0 (√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ)) := by
    intro θ
    have h0 : 0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
      have h1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (a - b * Real.cos θ), sq_nonneg (b * Real.sin θ)]
    refine ⟨h0, ?_⟩
    have hs : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    have hr : ((√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ) : ℂ) ^ 2 =
        (a : ℂ) ^ 2 + (b : ℂ) ^ 2 - a * b * (cexp (θ * I) + (cexp (θ * I))⁻¹) := by
      rw [← ofReal_pow, Real.sq_sqrt h0, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]
      push_cast
      ring
    have hb : Summable fun m : ℤ => ‖besselJ m b * cexp (θ * I) ^ m‖ := by
      refine (summable_norm_besselJ_int b).congr fun m => ?_
      rw [norm_mul, norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow, mul_one]
    refine (hasSum_addition a b hs hr hb).congr_fun fun n => ?_
    rw [← Complex.exp_int_mul, ← mul_assoc, ← mul_assoc]
  have hsum : Summable fun n : ℤ => ‖besselJ n a * besselJ n b‖ := by
    have h := (key 0).2.summable.norm
    refine h.congr fun n => ?_
    rw [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  refine ⟨fun θ => ⟨(key θ).1, (key θ).2, ?_⟩, hsum, fun θ n => ⟨?_, ?_⟩⟩
  · have h1 := (hasSum_nat_add_iff' 1).2 (key θ).2.nat_add_neg
    rw [Finset.sum_range_one] at h1
    have h2 : besselJ 0 (√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ) -
        besselJ 0 a * besselJ 0 b =
        besselJ 0 (√(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) : ℝ) +
          besselJ ((0 : ℤ) : ℂ) a * besselJ ((0 : ℤ) : ℂ) b * cexp (((0 : ℤ) : ℂ) * θ * I) -
          (besselJ (((0 : ℕ) : ℤ) : ℂ) a * besselJ (((0 : ℕ) : ℤ) : ℂ) b *
              cexp ((((0 : ℕ) : ℤ) : ℂ) * θ * I) +
            besselJ ((-((0 : ℕ) : ℤ) : ℤ) : ℂ) a * besselJ ((-((0 : ℕ) : ℤ) : ℤ) : ℂ) b *
              cexp (((-((0 : ℕ) : ℤ) : ℤ) : ℂ) * θ * I)) := by
      simp only [Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      ring
    rw [h2]
    refine h1.congr_fun fun n => ?_
    rw [besselJ_neg_mul, ← mul_add, Int.cast_neg, Int.cast_natCast]
    have h3 : 2 * (Real.cos ((n + 1 : ℕ) * θ) : ℂ) = cexp (((n + 1 : ℕ) : ℂ) * θ * I) +
        cexp (-((n + 1 : ℕ) : ℂ) * θ * I) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      push_cast
      ring_nf
    rw [← h3]
    ring
  · have h1 : (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I := by push_cast; rfl
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_mul (besselJ n a * besselJ n b), Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

end Math3.N23
