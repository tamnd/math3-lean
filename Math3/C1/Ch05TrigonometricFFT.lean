/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# C1 Chapter 5: Trigonometric Interpolation and the FFT

The statements of Chapter 5 of C1 Numerical Analysis. The discrete Fourier transform of length
`N` is Mathlib's `ZMod.dft` on functions `ZMod N → ℂ`, with `(𝓕 f) k = ∑ j, ω^{-jk} f j`, where
`ω^m` is `ZMod.stdAddChar m = exp (2 π i m / N)`. The chapter states the inverse transform, the
trigonometric interpolant and the interpolation theorem, the spectral derivative, the butterfly
and the radix-2 FFT with its cost, the bit-reversal permutation, the circular convolution, the
convolution theorem and zero padding, and the discrete cosine transform with the Chebyshev
coefficients by one FFT.

These statements are not stated here: the aliasing formula `thm:tgi-aliasing`, the geometric
convergence `thm:tgi-geometric`, and the trapezoidal rule for periodic functions
`prop:tgi-trapezoid-periodic`. The matrix form of the spectral derivative is not stated either.
-/

namespace Math3.C1

open Complex Finset ZMod ComplexConjugate

/-! ### The inverse transform and the interpolant -/

/-- The inverse transform (`prop:tgi-inverse`): `f j = (1/N) ∑ k, ω^{jk} F_k`, and the inverse is
also a forward transform, `f = (1/N) conj G`, where `G` is the transform of `conj F`. -/
@[book "prop:tgi-inverse"]
theorem tgi_inverse {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∀ j, f j = (N : ℂ)⁻¹ * ∑ k : ZMod N, stdAddChar (k * j) * 𝓕 f k) ∧
    f = fun j => (N : ℂ)⁻¹ * conj (𝓕 (fun k => conj (𝓕 f k)) j) := by
  have h1 : ∀ j, f j = (N : ℂ)⁻¹ * ∑ k : ZMod N, stdAddChar (k * j) * 𝓕 f k := by
    intro j
    have h := congrFun (LinearEquiv.symm_apply_apply (ZMod.dft (N := N) (E := ℂ)) f) j
    rw [invDFT_apply] at h
    simpa only [smul_eq_mul] using h.symm
  refine ⟨h1, funext fun j => ?_⟩
  rw [h1 j, dft_apply, map_sum]
  refine congrArg (HMul.hMul (N : ℂ)⁻¹) (Finset.sum_congr rfl fun k _ => ?_)
  rw [smul_eq_mul, map_mul (starRingEnd ℂ), Complex.conj_conj, AddChar.map_neg_eq_conj,
    Complex.conj_conj]

/-- The discrete coefficient `c̃_k = F_k / N` for an integer index `k`. -/
noncomputable def tgiCoeff {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * 𝓕 f (k : ZMod N)

/-- The trigonometric interpolant (`def:tgi-interpolant`) of the samples `f` at the points
`x_j = 2 π j / N`. For odd `N = 2n + 1` it is `∑_{|k| ≤ n} c̃_k e^{ikx}`; for even `N = 2n` it is
`∑_{|k| < n} c̃_k e^{ikx} + c̃_n cos nx`. -/
@[book "def:tgi-interpolant"]
noncomputable def tgiInterp (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (x : ℝ) : ℂ :=
  if N % 2 = 1 then
    ∑ k ∈ Icc (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), tgiCoeff f k * exp (k * x * I)
  else
    (∑ k ∈ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), tgiCoeff f k * exp (k * x * I)) +
      tgiCoeff f (N / 2 : ℕ) * (Real.cos ((N / 2 : ℕ) * x) : ℂ)

/-- A function of the space `𝒯_N` with the coefficients `a`: it has the shape of the interpolant,
`∑_{|k| ≤ n} a_k e^{ikx}` for odd `N = 2n + 1` and `∑_{|k| < n} a_k e^{ikx} + a_n cos nx` for even
`N = 2n`. -/
noncomputable def tgiTrig (N : ℕ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  if N % 2 = 1 then
    ∑ k ∈ Icc (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), a k * exp (k * x * I)
  else
    (∑ k ∈ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), a k * exp (k * x * I)) +
      a (N / 2 : ℕ) * (Real.cos ((N / 2 : ℕ) * x) : ℂ)

theorem tgiInterp_eq_trig {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    tgiInterp N f = tgiTrig N (tgiCoeff f) :=
  rfl

/-- A set of integers that holds one representative of each class mod `N`, the one with
`-N < 2 k ≤ N`, gives the sum over `ZMod N`. -/
theorem tgi_sum_valMinAbs {N : ℕ} [NeZero N] (S : Finset ℤ)
    (hS : ∀ k, k ∈ S ↔ k * 2 ∈ Set.Ioc (-(N : ℤ)) N) (g : ZMod N → ℂ) :
    ∑ k ∈ S, g k = ∑ x : ZMod N, g x :=
  Finset.sum_nbij' (fun k => (k : ZMod N)) ZMod.valMinAbs (fun _ _ => mem_univ _)
    (fun x _ => (hS _).2 x.valMinAbs_mem_Ioc)
    (fun k hk => (ZMod.valMinAbs_spec _ _).2 ⟨rfl, (hS k).1 hk⟩)
    (fun x _ => x.coe_valMinAbs) (fun _ _ => rfl)

/-- The sum over `ZMod N` as a sum over `0, ..., N - 1`. -/
theorem tgi_sum_zmod_range {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ x : ZMod N, g x = ∑ m ∈ range N, g m :=
  Finset.sum_nbij' ZMod.val (fun m => (m : ZMod N)) (fun x _ => mem_range.2 x.val_lt)
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun m hm => ZMod.val_cast_of_lt (mem_range.1 hm))
    (fun x _ => by rw [ZMod.natCast_zmod_val])

/-- At the node `x_j = 2 π j / N`, the exponential `e^{ikx_j}` is `ω^{jk}`, so a sum over one
set of representatives becomes a sum over `ZMod N`. -/
theorem tgi_sum_node {N : ℕ} [NeZero N] (S : Finset ℤ)
    (hS : ∀ k, k ∈ S ↔ k * 2 ∈ Set.Ioc (-(N : ℤ)) N) (a : ℤ → ℂ) (j : ℕ) :
    ∑ k ∈ S, a k * exp (k * ((2 * Real.pi * j / N : ℝ) : ℂ) * I) =
      ∑ x : ZMod N, a x.valMinAbs * stdAddChar (x * (j : ZMod N)) := by
  refine Eq.trans ?_
    (tgi_sum_valMinAbs S hS fun x => a x.valMinAbs * stdAddChar (x * (j : ZMod N)))
  refine sum_congr rfl fun k hk => ?_
  rw [(ZMod.valMinAbs_spec _ _).2 ⟨rfl, (hS k).1 hk⟩,
    show (k : ZMod N) * (j : ZMod N) = ((k * j : ℤ) : ZMod N) by push_cast; ring,
    ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- For even `N = 2 n` the cosine term at a node is an exponential: `cos (n x_j) = e^{inx_j}`. -/
theorem tgi_cos_node {N : ℕ} [NeZero N] (hN : N % 2 = 0) (j : ℕ) :
    (Real.cos ((N / 2 : ℕ) * (2 * Real.pi * j / N)) : ℂ) =
      exp ((((N / 2 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi * j / N : ℝ) : ℂ) * I) := by
  have hN0 : ((N / 2 : ℕ) : ℝ) ≠ 0 := by
    have := NeZero.pos N
    exact_mod_cast (show N / 2 ≠ 0 by omega)
  have hN2 : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N = 2 * (N / 2))
  have hθ : ((N / 2 : ℕ) : ℝ) * (2 * Real.pi * j / N) = j * Real.pi := by
    rw [hN2]
    field_simp
  rw [show (((N / 2 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi * j / N : ℝ) : ℂ) = ((j * Real.pi : ℝ) : ℂ) by
      rw [← hθ, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast],
    hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_nat_mul_pi]
  simp

/-- The values of a function of `𝒯_N` at the nodes are the inverse transform of its coefficients,
read through the representatives `-N < 2 k ≤ N`. -/
theorem tgiTrig_node {N : ℕ} [NeZero N] (a : ℤ → ℂ) (j : ℕ) :
    tgiTrig N a (2 * Real.pi * j / N) =
      ∑ x : ZMod N, a x.valMinAbs * stdAddChar (x * (j : ZMod N)) := by
  rw [tgiTrig]
  split_ifs with h
  · exact tgi_sum_node _ (fun k => by simp only [mem_Icc, Set.mem_Ioc]; omega) a j
  · have hN : N % 2 = 0 := by omega
    have := NeZero.pos N
    rw [tgi_cos_node hN, add_comm,
      ← sum_insert (f := fun k : ℤ => a k * exp (k * ((2 * Real.pi * j / N : ℝ) : ℂ) * I))
        (show ((N / 2 : ℕ) : ℤ) ∉ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ) by simp),
      insert_right_Ioo (show -((N / 2 : ℕ) : ℤ) < (N / 2 : ℕ) by omega)]
    exact tgi_sum_node _ (fun k => by simp only [mem_Ioc, Set.mem_Ioc]; omega) a j

/-- If the samples are real, then `c̃_{-k}` is the conjugate of `c̃_k`. -/
theorem tgiCoeff_neg {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∀ j, conj (f j) = f j)
    (k : ℤ) : tgiCoeff f (-k) = conj (tgiCoeff f k) := by
  rw [tgiCoeff, tgiCoeff, map_mul, map_inv₀, Complex.conj_natCast, dft_apply, dft_apply,
    map_sum]
  refine congrArg ((N : ℂ)⁻¹ * ·) (sum_congr rfl fun j _ => ?_)
  rw [smul_eq_mul, smul_eq_mul, map_mul, hf, Int.cast_neg, mul_neg, neg_neg,
    ← AddChar.map_neg_eq_conj, neg_neg]

/-- A sum over a set that is closed under `k ↦ -k` does not change when `k` becomes `-k`. -/
theorem tgi_sum_neg (S : Finset ℤ) (hS : ∀ k ∈ S, -k ∈ S) (h : ℤ → ℂ) :
    ∑ k ∈ S, h (-k) = ∑ k ∈ S, h k :=
  Finset.sum_nbij' Neg.neg Neg.neg hS hS (fun k _ => neg_neg k) (fun k _ => neg_neg k)
    (fun _ _ => rfl)

/-- Trigonometric interpolation (`thm:tgi-interpolant`): the interpolant takes the value `f_j` at
`x_j = 2 π j / N`; a function of `𝒯_N` with these values has the coefficients `c̃_k`, so it is
the interpolant; and if all `f_j` are real, then `p(x)` is real for every real `x`.

In Lean: the coefficients of `𝒯_N` are indexed by the integers `k` with `-N < 2 k ≤ N`, that is
`|k| ≤ n` for `N = 2 n + 1` and `-n < k ≤ n` for `N = 2 n`. A real value is a fixed point of
`conj`. -/
@[book "thm:tgi-interpolant"]
theorem tgi_interpolant {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∀ j : ℕ, tgiInterp N f (2 * Real.pi * j / N) = f j) ∧
    (∀ a : ℤ → ℂ, (∀ j : ℕ, tgiTrig N a (2 * Real.pi * j / N) = f j) →
      ∀ k : ℤ, k * 2 ∈ Set.Ioc (-(N : ℤ)) N → a k = tgiCoeff f k) ∧
    ((∀ j, conj (f j) = f j) → ∀ x : ℝ, conj (tgiInterp N f x) = tgiInterp N f x) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨fun j => ?_, fun a ha k hk => ?_, fun hf x => ?_⟩
  · rw [tgiInterp_eq_trig, tgiTrig_node, (tgi_inverse f).1 j, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [tgiCoeff, ZMod.coe_valMinAbs]
    ring
  · set g : ZMod N → ℂ := fun x => a x.valMinAbs with hg
    have hf : f = (N : ℂ) • 𝓕⁻ g := by
      funext y
      rw [← ZMod.natCast_zmod_val y, ← ha, tgiTrig_node, Pi.smul_apply, invDFT_apply, smul_smul,
        mul_inv_cancel₀ hN0, one_smul]
      exact sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
    have hF : 𝓕 f = (N : ℂ) • g := by rw [hf, _root_.map_smul, LinearEquiv.apply_symm_apply]
    rw [tgiCoeff, hF, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    exact congrArg a ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, hk⟩).symm
  · have hterm : ∀ k : ℤ, conj (tgiCoeff f k * exp (k * x * I)) =
        tgiCoeff f (-k) * exp (((-k : ℤ) : ℂ) * x * I) := by
      intro k
      rw [map_mul, ← Complex.exp_conj, ← tgiCoeff_neg hf, map_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_I, map_intCast, Int.cast_neg]
      ring_nf
    rw [tgiInterp]
    split_ifs with h
    · rw [map_sum, sum_congr rfl fun k _ => hterm k]
      exact tgi_sum_neg _ (fun k hk => by simp only [mem_Icc] at hk ⊢; omega)
        fun k => tgiCoeff f k * exp (k * x * I)
    · have hn : ((N / 2 : ℕ) : ZMod N) = -((N / 2 : ℕ) : ZMod N) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← Nat.cast_add, show N / 2 + N / 2 = N by omega, ZMod.natCast_self]
      have hc : conj (tgiCoeff f (N / 2 : ℕ)) = tgiCoeff f (N / 2 : ℕ) := by
        rw [← tgiCoeff_neg hf, tgiCoeff, tgiCoeff, Int.cast_neg, Int.cast_natCast, ← hn]
      rw [map_add, map_sum, sum_congr rfl fun k _ => hterm k, map_mul, hc, Complex.conj_ofReal]
      exact congrArg (· + _) (tgi_sum_neg _ (fun k hk => by simp only [mem_Ioo] at hk ⊢; omega)
        fun k => tgiCoeff f k * exp (k * x * I))

/-- The multipliers of the spectral derivative for `N = 2 n`: `d_k = i k` for `k < n`, `d_n = 0`,
and `d_k = i (k - N)` for `n < k < N`. -/
noncomputable def tgiSpecMult (N k : ℕ) : ℂ :=
  if k < N / 2 then k * I else if k = N / 2 then 0 else ((k : ℂ) - N) * I

/-- The derivative of a term `c e^{ikx}` of the interpolant. -/
theorem tgi_hasDerivAt_term (c : ℂ) (k : ℤ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => c * exp (k * x * I)) (c * (exp (k * y * I) * (k * 1 * I))) y :=
  ((((hasDerivAt_id y).ofReal_comp).const_mul (k : ℂ)).mul_const I).cexp.const_mul c

/-- The spectral derivative (`prop:tgi-spectral-derivative`): for `N = 2 n`, the derivative of the
interpolant at the node `x_j` is `w_j = ∑_{k < N} d_k c̃_k ω^{jk}`.

In Lean: the statement gives the derivative as a `HasDerivAt`.

Partial: The matrix form `w = D f`, with the entries
`D_{jl} = (1/2) (-1)^{j - l} cot ((j - l) h / 2)` for `j ≠ l` and `D_{jj} = 0`, is left out. -/
@[book "prop:tgi-spectral-derivative"]
theorem tgi_spectral_derivative {N : ℕ} [NeZero N] (hN : N % 2 = 0) (f : ZMod N → ℂ) (j : ℕ) :
    HasDerivAt (tgiInterp N f)
      (∑ k ∈ range N, tgiSpecMult N k * tgiCoeff f k * stdAddChar ((k : ZMod N) * (j : ZMod N)))
      (2 * Real.pi * j / N) := by
  have hpos : 0 < N / 2 := by have := NeZero.pos N; omega
  have hfun : tgiInterp N f = fun x : ℝ =>
      (∑ k ∈ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ), tgiCoeff f k * exp (k * x * I)) +
        tgiCoeff f (N / 2 : ℕ) * (Real.cos ((N / 2 : ℕ) * x) : ℂ) := by
    funext x
    rw [tgiInterp, ite_eq_right (show ¬N % 2 = 1 by omega)]
  have hcos : HasDerivAt (fun x : ℝ => tgiCoeff f (N / 2 : ℕ) * (Real.cos ((N / 2 : ℕ) * x) : ℂ))
      (tgiCoeff f (N / 2 : ℕ) * ((-Real.sin ((N / 2 : ℕ) * (2 * Real.pi * j / N)) *
        ((N / 2 : ℕ) * 1) : ℝ) : ℂ)) (2 * Real.pi * j / N) :=
    ((((hasDerivAt_id _).const_mul ((N / 2 : ℕ) : ℝ)).cos).ofReal_comp).const_mul _
  have hsin : Real.sin ((N / 2 : ℕ) * (2 * Real.pi * j / N)) = 0 := by
    have hN2 : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show N = 2 * (N / 2) by omega)
    have hn0 : ((N / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hθ : ((N / 2 : ℕ) : ℝ) * (2 * Real.pi * j / N) = j * Real.pi := by
      rw [hN2]
      field_simp
    rw [hθ, Real.sin_nat_mul_pi]
  rw [hfun]
  refine ((HasDerivAt.fun_sum fun k _ => tgi_hasDerivAt_term (tgiCoeff f k) k _).add
    hcos).congr_deriv ?_
  rw [hsin, neg_zero, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
  -- The term `k = n` has the multiplier `0`, so the sum runs over `-n < k ≤ n`.
  have hIoo : ∑ k ∈ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ),
      tgiCoeff f k * (exp (k * ((2 * Real.pi * j / N : ℝ) : ℂ) * I) * (k * 1 * I)) =
      ∑ k ∈ Ioc (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ),
        (if k = ((N / 2 : ℕ) : ℤ) then 0 else (k : ℂ) * I) * tgiCoeff f k *
          exp (k * ((2 * Real.pi * j / N : ℝ) : ℂ) * I) := by
    rw [← insert_right_Ioo (show -((N / 2 : ℕ) : ℤ) < (N / 2 : ℕ) by omega),
      sum_insert (show ((N / 2 : ℕ) : ℤ) ∉ Ioo (-((N / 2 : ℕ) : ℤ)) (N / 2 : ℕ) by simp),
      ite_eq_left rfl, zero_mul, zero_mul, zero_add]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (show k ≠ ((N / 2 : ℕ) : ℤ) by simp only [mem_Ioo] at hk; omega)]
    ring
  rw [hIoo, tgi_sum_node _ (fun k => by simp only [mem_Ioc, Set.mem_Ioc]; omega) _ j,
    tgi_sum_zmod_range]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.1 hm
  have hc : tgiCoeff f ((m : ZMod N).valMinAbs) = tgiCoeff f m := by
    rw [tgiCoeff, tgiCoeff, ZMod.coe_valMinAbs, Int.cast_natCast]
  rw [hc, tgiSpecMult]
  rcases lt_trichotomy m (N / 2) with h | h | h
  · rw [ZMod.valMinAbs_natCast_of_le_half h.le,
      ite_eq_right (show (m : ℤ) ≠ ((N / 2 : ℕ) : ℤ) by omega), ite_eq_left h, Int.cast_natCast]
  · rw [ZMod.valMinAbs_natCast_of_le_half h.le,
      ite_eq_left (show (m : ℤ) = ((N / 2 : ℕ) : ℤ) by omega),
      ite_eq_right (show ¬m < N / 2 by omega), ite_eq_left h]
  · rw [ZMod.valMinAbs_natCast_of_half_lt h hm',
      ite_eq_right (show (m : ℤ) - N ≠ ((N / 2 : ℕ) : ℤ) by omega),
      ite_eq_right (show ¬m < N / 2 by omega),
      ite_eq_right (show m ≠ N / 2 by omega)]
    push_cast
    ring

/-! ### The FFT -/

/-- The butterfly (`def:tgi-butterfly`) with the twiddle factor `w`:
`(a, b) ↦ (a + w b, a - w b)`. -/
@[book "def:tgi-butterfly"]
def tgiButterfly (w : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + w * p.2, p.1 - w * p.2)

/-- The root of unity `ω_N^{-1} = e^{-2 π i / N}` of the forward transform. -/
noncomputable def tgiRoot (N : ℕ) : ℂ :=
  exp (-(2 * Real.pi * I / N))

/-- The root of length `2 M`, squared, is the root of length `M`. -/
theorem tgiRoot_sq (M : ℕ) : tgiRoot (2 * M) ^ 2 = tgiRoot M := by
  rw [tgiRoot, tgiRoot, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The unscaled transform of length `N` of a sequence: `F_k = ∑_{j < N} f_j ω^{-jk}`. -/
noncomputable def tgiDft (N : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range N, f j * tgiRoot N ^ (j * k)

/-- The radix-2 FFT of length `2 ^ p`: the transform of the even samples plus the twiddle factor
`ω^{-k}` times the transform of the odd samples. -/
noncomputable def tgiFft : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, f, _ => f 0
  | p + 1, f, k => tgiFft p (fun m => f (2 * m)) k +
      tgiRoot (2 ^ (p + 1)) ^ k * tgiFft p (fun m => f (2 * m + 1)) k

/-- The number of butterflies of the radix-2 FFT of length `2 ^ p`: two transforms of half the
length and `2 ^ p` butterflies to join them. -/
def tgiFftButterflies : ℕ → ℕ
  | 0 => 0
  | p + 1 => 2 * tgiFftButterflies p + 2 ^ p

theorem tgi_sum_range_two_mul (g : ℕ → ℂ) (M : ℕ) :
    ∑ j ∈ range (2 * M), g j =
      ∑ m ∈ range M, g (2 * m) + ∑ m ∈ range M, g (2 * m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

theorem tgiFft_eq_dft (p : ℕ) (f : ℕ → ℂ) (k : ℕ) : tgiFft p f k = tgiDft (2 ^ p) f k := by
  induction p generalizing f with
  | zero => simp [tgiFft, tgiDft]
  | succ p ih =>
    rw [tgiFft, ih, ih, tgiDft, tgiDft, tgiDft, pow_succ, mul_comm (2 ^ p) 2,
      tgi_sum_range_two_mul, mul_sum, ← tgiRoot_sq (2 ^ p)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun m _ => ?_) (sum_congr rfl fun m _ => ?_)
    · rw [← pow_mul]
      ring
    · rw [← pow_mul]
      ring

theorem tgiFftButterflies_eq (p : ℕ) : 2 * tgiFftButterflies p = 2 ^ p * p := by
  induction p with
  | zero => simp [tgiFftButterflies]
  | succ p ih =>
    rw [tgiFftButterflies, ih]
    ring

/-- The cost of the radix-2 FFT (`thm:tgi-fft-count`): for `N = 2 ^ p` the recursion computes
the transform, and it uses `(N / 2) log₂ N` butterflies, that is, twice the count is
`N log₂ N`. -/
@[book "thm:tgi-fft-count"]
theorem tgi_fft_count (p : ℕ) (f : ℕ → ℂ) :
    (∀ k, tgiFft p f k = tgiDft (2 ^ p) f k) ∧ 2 * tgiFftButterflies p = 2 ^ p * p :=
  ⟨tgiFft_eq_dft p f, tgiFftButterflies_eq p⟩

/-- The bit reversal (`def:tgi-bit-reversal`) of `j` with `p` bits: the lowest bit of `j` becomes
the highest bit of the result. -/
@[book "def:tgi-bit-reversal"]
def tgiBitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, j => j % 2 * 2 ^ p + tgiBitRev p (j / 2)

theorem tgiBitRev_lt (p j : ℕ) : tgiBitRev p j < 2 ^ p := by
  induction p generalizing j with
  | zero => simp [tgiBitRev]
  | succ p ih =>
    rw [tgiBitRev, pow_succ]
    have h1 := ih (j / 2)
    have h2 : j % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j two_pos)
    nlinarith

/-! ### Convolution -/

/-- The circular convolution (`def:tgi-circular-convolution`):
`(a ⊛ b)_j = ∑ m, a_m b_{j - m}`, with the index taken mod `N`. -/
@[book "def:tgi-circular-convolution"]
noncomputable def tgiCircConv {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  ∑ m : ZMod N, a m * b (j - m)

/-- The convolution theorem (`thm:tgi-convolution`): the transform of the circular convolution is
the entrywise product of the transforms. -/
@[book "thm:tgi-convolution"]
theorem tgi_convolution {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (tgiCircConv a b) k = 𝓕 a k * 𝓕 b k := by
  rw [dft_apply, dft_apply, dft_apply, Finset.sum_mul_sum]
  simp only [tgiCircConv, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight m)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

/-- The index `j - m` mod `N` of the circular convolution, read back as a natural number. -/
theorem tgi_val_sub {N : ℕ} [NeZero N] {j m : ℕ} (hj : j < N) (hm : m < N) :
    ((j : ZMod N) - m).val = if m ≤ j then j - m else N + j - m := by
  split_ifs with h
  · rw [← Nat.cast_sub h, ZMod.val_cast_of_lt (show j - m < N by omega)]
  · rw [show (j : ZMod N) - m = ((N + j - m : ℕ) : ZMod N) by
        rw [Nat.cast_sub (show m ≤ N + j by omega), Nat.cast_add, ZMod.natCast_self, zero_add],
      ZMod.val_cast_of_lt (show N + j - m < N by omega)]

/-- Zero padding (`prop:tgi-zero-padding`): let `a` vanish from the index `L` on and `b` from the
index `M` on, and let `N ≥ L + M - 1`. Then the circular convolution of length `N` of the padded
vectors has the entries `∑_{m ≤ j} a_m b_{j - m}` of the linear convolution for `j < N`, and the
entries with `j ≥ L + M - 1` are zero.

In Lean: the padded vector of length `N` is `x ↦ a x.val` on `ZMod N`. -/
@[book "prop:tgi-zero-padding"]
theorem tgi_zero_padding {N L M : ℕ} [NeZero N] (hN : L + M - 1 ≤ N) {a b : ℕ → ℂ}
    (ha : ∀ m, L ≤ m → a m = 0) (hb : ∀ m, M ≤ m → b m = 0) {j : ℕ} (hj : j < N) :
    tgiCircConv (fun x => a x.val) (fun x => b x.val) (j : ZMod N) =
      ∑ m ∈ range (j + 1), a m * b (j - m) ∧
    (L + M - 1 ≤ j → ∑ m ∈ range (j + 1), a m * b (j - m) = 0) := by
  refine ⟨?_, fun hj' => sum_eq_zero fun m hm => ?_⟩
  · rw [tgiCircConv, tgi_sum_zmod_range, ← sum_range_add_sum_Ico _ (show j + 1 ≤ N by omega)]
    have hrest : ∑ m ∈ Ico (j + 1) N, a (m : ZMod N).val * b ((j : ZMod N) - m).val = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hm' := mem_Ico.1 hm
      rw [ZMod.val_cast_of_lt hm'.2, tgi_val_sub hj hm'.2, ite_eq_right (show ¬m ≤ j by omega)]
      by_cases hL : L ≤ m
      · rw [ha m hL, zero_mul]
      · rw [hb (N + j - m) (by omega), mul_zero]
    rw [hrest, add_zero]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [ZMod.val_cast_of_lt (show m < N by omega), tgi_val_sub hj (show m < N by omega),
      ite_eq_left (show m ≤ j by omega)]
  · have hm' := mem_range.1 hm
    by_cases hL : L ≤ m
    · rw [ha m hL, zero_mul]
    · rw [hb (j - m) (by omega), mul_zero]

/-! ### The discrete cosine transform -/

/-- The discrete cosine transform (`def:tgi-dct`) of `y_0, ..., y_n`:
`Y_k = ∑'' y_j cos (j k π / n)`, where the terms `j = 0` and `j = n` are halved. -/
@[book "def:tgi-dct"]
noncomputable def tgiDct (n : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1),
    (if j = 0 ∨ j = n then 1 / 2 else 1) * y j * Real.cos (j * k * Real.pi / n)

/-- A sum over `0, ..., 2 n` of a sequence with `φ (2 n - j) = s φ j` folds onto `0, ..., n`. -/
theorem tgi_sum_reflect (n : ℕ) (s : ℝ) (φ : ℕ → ℝ) (h : ∀ j ≤ 2 * n, φ (2 * n - j) = s * φ j) :
    ∑ j ∈ range (2 * n + 1), φ j = ∑ j ∈ range n, φ j + s * ∑ j ∈ range (n + 1), φ j := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, sum_range_add, mul_sum]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  change φ (n + (n + 1 - 1 - i)) = s * φ i
  rw [show n + (n + 1 - 1 - i) = 2 * n - i by omega, h i (by omega)]

/-- Chebyshev coefficients by one FFT (`prop:tgi-chebyshev-dct`): let `g_j = y_j` for `j ≤ n`,
extended by `g_{2n - j} = g_j`. Then the unscaled transform of length `2 n` of `g` is
`G_k = 2 Y_k`, twice the discrete cosine transform of `y_0, ..., y_n`, so it is real.

In Lean: with `y_j = f(cos (j π / n))` the coefficients of the book are `c_k = (2 / n) Y_k`, and
the interpolant halves `c_0` and `c_n`; so `c_k = G_k / n` for `0 < k < n` and
`c_0 = G_0 / (2 n)`, `c_n = G_n / (2 n)` follow from `G_k = 2 Y_k` by arithmetic.

Partial: The formulas `c_k = G_k / n` for `0 < k < n` and `c_0 = G_0 / (2 n)`, `c_n = G_n / (2 n)`
for the coefficients of the interpolant are left out. -/
@[book "prop:tgi-chebyshev-dct"]
theorem tgi_chebyshev_dct {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (k : ℕ) :
    tgiDft (2 * n) (fun j => (y (if j ≤ n then j else 2 * n - j) : ℂ)) k =
      2 * (tgiDct n y k : ℂ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hroot : ∀ j : ℕ, tgiRoot (2 * n) ^ (j * k) =
      (Real.cos (j * k * Real.pi / n) : ℂ) - (Real.sin (j * k * Real.pi / n) : ℂ) * I := by
    intro j
    rw [tgiRoot, ← Complex.exp_nat_mul,
      show ((j * k : ℕ) : ℂ) * -(2 * Real.pi * I / ((2 * n : ℕ) : ℂ)) =
        ((-(j * k * Real.pi / n) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hG : tgiDft (2 * n) (fun j => (y (if j ≤ n then j else 2 * n - j) : ℂ)) k =
      ((∑ j ∈ range (2 * n),
        y (if j ≤ n then j else 2 * n - j) * Real.cos (j * k * Real.pi / n) : ℝ) : ℂ) -
      ((∑ j ∈ range (2 * n),
        y (if j ≤ n then j else 2 * n - j) * Real.sin (j * k * Real.pi / n) : ℝ) : ℂ) * I := by
    rw [tgiDft, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hroot, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  -- The reflection `j ↦ 2 n - j` keeps the samples and the cosines and changes the sign of the
  -- sines.
  have hθ : ∀ j ≤ 2 * n, ((2 * n - j : ℕ) : ℝ) * k * Real.pi / n =
      k * (2 * Real.pi) - j * k * Real.pi / n := by
    intro j hj
    rw [Nat.cast_sub hj]
    push_cast
    field_simp
  have hg : ∀ j ≤ 2 * n, y (if 2 * n - j ≤ n then 2 * n - j else 2 * n - (2 * n - j)) =
      y (if j ≤ n then j else 2 * n - j) := by
    intro j hj
    split_ifs with h1 h2 h2 <;> congr 1 <;> omega
  have hsym : ∀ (s : ℝ) (t : ℝ → ℝ), (∀ x, t (k * (2 * Real.pi) - x) = s * t x) →
      ∀ j ≤ 2 * n, y (if 2 * n - j ≤ n then 2 * n - j else 2 * n - (2 * n - j)) *
        t ((2 * n - j : ℕ) * k * Real.pi / n) =
          s * (y (if j ≤ n then j else 2 * n - j) * t (j * k * Real.pi / n)) := by
    intro s t ht j hj
    rw [hg j hj, hθ j hj, ht]
    ring
  have hC := tgi_sum_reflect n 1
    (fun j => y (if j ≤ n then j else 2 * n - j) * Real.cos (j * k * Real.pi / n))
    (hsym 1 Real.cos fun x => by rw [(Real.cos_periodic.nat_mul k).sub_eq', Real.cos_neg, one_mul])
  have hS := tgi_sum_reflect n (-1)
    (fun j => y (if j ≤ n then j else 2 * n - j) * Real.sin (j * k * Real.pi / n))
    (hsym (-1) Real.sin fun x => by
      rw [(Real.sin_periodic.nat_mul k).sub_eq', Real.sin_neg, neg_one_mul])
  have e2n : (if 2 * n ≤ n then 2 * n else 2 * n - 2 * n) = 0 := by split_ifs <;> omega
  have a2n : ((2 * n : ℕ) : ℝ) * k * Real.pi / n = k * (2 * Real.pi) := by
    push_cast
    field_simp
  have an : (n : ℝ) * k * Real.pi / n = k * Real.pi := by field_simp
  rw [sum_range_succ, sum_range_succ, ite_eq_left le_rfl, e2n, a2n, an,
    Real.cos_periodic.nat_mul_eq k, Real.cos_zero] at hC
  rw [sum_range_succ, sum_range_succ, ite_eq_left le_rfl, e2n, a2n, an] at hS
  have hD : ∑ j ∈ range n, (if j = 0 ∨ j = n then 1 / 2 else 1) * y j *
      Real.cos (j * k * Real.pi / n) =
      ∑ j ∈ range n, y (if j ≤ n then j else 2 * n - j) * Real.cos (j * k * Real.pi / n) -
        y 0 / 2 := by
    have hsum : ∑ j ∈ range n, (if j = 0 then y 0 / 2 else 0) = y 0 / 2 := by
      rw [sum_ite_eq' (range n) 0 fun _ => y 0 / 2, ite_eq_left (mem_range.2 (by omega : 0 < n))]
    rw [← hsum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [ite_eq_left (Or.inl rfl), ite_eq_left (Nat.zero_le n), ite_eq_left rfl, Nat.cast_zero,
        zero_mul, zero_mul, zero_div, Real.cos_zero]
      ring
    · rw [ite_eq_right (show ¬(j = 0 ∨ j = n) by omega), ite_eq_left (show j ≤ n by omega),
        ite_eq_right (show j ≠ 0 by omega)]
      ring
  have hS' : ∑ j ∈ range (2 * n),
      y (if j ≤ n then j else 2 * n - j) * Real.sin (j * k * Real.pi / n) = 0 := by
    have h0 : Real.sin (k * (2 * Real.pi)) = 0 := by
      rw [Real.sin_periodic.nat_mul_eq k, Real.sin_zero]
    rw [h0, Real.sin_nat_mul_pi] at hS
    linarith
  have hC' : ∑ j ∈ range (2 * n),
      y (if j ≤ n then j else 2 * n - j) * Real.cos (j * k * Real.pi / n) = 2 * tgiDct n y k := by
    rw [tgiDct, sum_range_succ, ite_eq_left (Or.inr rfl), an, hD]
    linarith
  rw [hG, hS', hC', Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

end Math3.C1
