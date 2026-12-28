/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N23 Chapter 13: Bernstein polynomials and moduli of smoothness

The first two sections of Chapter 13 of N23 Special Functions, Asymptotics and Approximation: the
rate of the Bernstein polynomials (Popoviciu, Voronovskaya), the two moduli of continuity, the means
of Steklov, and the class of Zygmund.

A function on an interval or on the circle is a function `f : ℝ → ℝ` with a set `S` of the points
that count. The set `S` is the interval, or it is `univ` for a function with a period.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

/-! ## The two moduli -/

/-- The modulus of continuity `ω(f, δ)` of `f` on `S`: the least upper bound of `|f x - f y|` for
`x, y ∈ S` with `|x - y| ≤ δ`. -/
noncomputable def modulus (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {d | ∃ x ∈ S, ∃ y ∈ S, |x - y| ≤ δ ∧ d = |f x - f y|}

/-- Let `f` be continuous on `[a, b]` or on the circle. The *second modulus of continuity* of `f` is
`ω₂(f, δ) = sup_{0 < h ≤ δ} sup_x |f(x + h) - 2 f(x) + f(x - h)|` for `δ > 0`, where `x` is such
that `x - h` and `x + h` are in the domain `S`. -/
@[book "def:jkbn-second-modulus"]
noncomputable def secondModulus (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {d | ∃ h, 0 < h ∧ h ≤ δ ∧ ∃ x, x - h ∈ S ∧ x + h ∈ S ∧
    d = |f (x + h) - 2 * f x + f (x - h)|}

/-- The function `f` is bounded on `S`. A continuous function on `[a, b]` or on the circle has this
property. -/
def IsBoundedFun (S : Set ℝ) (f : ℝ → ℝ) : Prop := ∃ M, ∀ x ∈ S, |f x| ≤ M

theorem isBoundedFun_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsBoundedFun (Icc a b) f :=
  isCompact_Icc.exists_bound_of_continuousOn hf

theorem isBoundedFun_periodic {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) : IsBoundedFun univ f := by
  obtain ⟨M, hM⟩ := isBoundedFun_Icc (a := 0) (b := T) hf.continuousOn
  refine ⟨M, fun x _ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hT x
  rw [hxy]
  exact hM y (Ico_subset_Icc_self hy)

section Moduli

variable {S : Set ℝ} {f : ℝ → ℝ}

theorem bddAbove_modulus (hb : IsBoundedFun S f) (δ : ℝ) :
    BddAbove {d | ∃ x ∈ S, ∃ y ∈ S, |x - y| ≤ δ ∧ d = |f x - f y|} := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M + M, ?_⟩
  rintro d ⟨x, hx, y, hy, -, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM x hx) (hM y hy))

theorem abs_sub_le_modulus (hb : IsBoundedFun S f) {δ x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : |x - y| ≤ δ) : |f x - f y| ≤ modulus S f δ :=
  le_csSup (bddAbove_modulus hb δ) ⟨x, hx, y, hy, h, rfl⟩

theorem modulus_nonneg (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : 0 ≤ modulus S f δ := by
  refine Real.sSup_nonneg ?_
  rintro d ⟨x, -, y, -, -, rfl⟩
  exact abs_nonneg _

theorem modulus_le {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ δ → |f x - f y| ≤ C) : modulus S f δ ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro d ⟨x, hx, y, hy, hxy, rfl⟩
  exact h x hx y hy hxy

theorem bddAbove_secondModulus (hS : S.OrdConnected) (hb : IsBoundedFun S f) (δ : ℝ) :
    BddAbove {d | ∃ h, 0 < h ∧ h ≤ δ ∧ ∃ x, x - h ∈ S ∧ x + h ∈ S ∧
      d = |f (x + h) - 2 * f x + f (x - h)|} := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨4 * M, ?_⟩
  rintro d ⟨h, h0, -, x, hx1, hx2, rfl⟩
  have h1 := abs_le.1 (hM _ hx1)
  have h2 := abs_le.1 (hM _ hx2)
  have h3 := abs_le.1 (hM x (hS.out hx1 hx2 ⟨by linarith, by linarith⟩))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_second_difference_le (hS : S.OrdConnected) (hb : IsBoundedFun S f) {δ h x : ℝ}
    (h0 : 0 < h) (hδ : h ≤ δ) (hx1 : x - h ∈ S) (hx2 : x + h ∈ S) :
    |f (x + h) - 2 * f x + f (x - h)| ≤ secondModulus S f δ :=
  le_csSup (bddAbove_secondModulus hS hb δ) ⟨h, h0, hδ, x, hx1, hx2, rfl⟩

theorem secondModulus_nonneg (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : 0 ≤ secondModulus S f δ := by
  refine Real.sSup_nonneg ?_
  rintro d ⟨h, -, -, x, -, -, rfl⟩
  exact abs_nonneg _

theorem secondModulus_le {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ h, 0 < h → h ≤ δ → ∀ x, x - h ∈ S → x + h ∈ S →
      |f (x + h) - 2 * f x + f (x - h)| ≤ C) : secondModulus S f δ ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro d ⟨k, h0, hk, x, hx1, hx2, rfl⟩
  exact h k h0 hk x hx1 hx2

theorem modulus_mono (hb : IsBoundedFun S f) : Monotone (modulus S f) := fun _ _ hδ =>
  modulus_le (modulus_nonneg _ _ _) fun _ hx _ hy hxy => abs_sub_le_modulus hb hx hy (hxy.trans hδ)

theorem secondModulus_mono (hS : S.OrdConnected) (hb : IsBoundedFun S f) :
    Monotone (secondModulus S f) := fun _ _ hδ =>
  secondModulus_le (secondModulus_nonneg _ _ _) fun _ h0 hh _ hx1 hx2 =>
    abs_second_difference_le hS hb h0 (hh.trans hδ) hx1 hx2

theorem modulus_add_le (hS : S.OrdConnected) (hb : IsBoundedFun S f) {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (hδ' : 0 ≤ δ') : modulus S f (δ + δ') ≤ modulus S f δ + modulus S f δ' := by
  have key (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (hxy : x ≤ y) (h : y - x ≤ δ + δ') :
      |f x - f y| ≤ modulus S f δ + modulus S f δ' := by
    have hz1 : x ≤ min y (x + δ) := le_min hxy (by linarith)
    have hz : min y (x + δ) ∈ S := hS.out hx hy ⟨hz1, min_le_left _ _⟩
    refine (abs_sub_le _ (f (min y (x + δ))) _).trans (add_le_add
      (abs_sub_le_modulus hb hx hz ?_) (abs_sub_le_modulus hb hz hy ?_))
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [min_le_right y (x + δ)]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [min_le_left y (x + δ)])]
      rcases min_choice y (x + δ) with h1 | h1 <;> rw [h1] <;> linarith
  refine modulus_le (add_nonneg (modulus_nonneg _ _ _) (modulus_nonneg _ _ _))
    fun x hx y hy hxy => ?_
  rcases le_total x y with h | h
  · exact key x hx y hy h (by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy)
  · rw [abs_sub_comm]
    exact key y hy x hx h (by rwa [abs_of_nonneg (by linarith)] at hxy)

theorem modulus_natCast_mul_le (hS : S.OrdConnected) (hb : IsBoundedFun S f) {δ : ℝ} (hδ : 0 ≤ δ)
    (m : ℕ) : modulus S f ((m + 1 : ℕ) * δ) ≤ (m + 1 : ℕ) * modulus S f δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((m + 1 + 1 : ℕ) : ℝ) * δ = (m + 1 : ℕ) * δ + δ := by push_cast; ring
    have h2 : ((m + 1 + 1 : ℕ) : ℝ) * modulus S f δ =
        (m + 1 : ℕ) * modulus S f δ + modulus S f δ := by push_cast; ring
    rw [h1, h2]
    exact (modulus_add_le hS hb (by positivity) hδ).trans (by gcongr)

theorem modulus_mul_le (hS : S.OrdConnected) (hb : IsBoundedFun S f) {δ c : ℝ} (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) : modulus S f (c * δ) ≤ (1 + c) * modulus S f δ := by
  have h1 : c ≤ (⌊c⌋₊ + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one c).le
  have h2 : ((⌊c⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + c := by push_cast; linarith [Nat.floor_le hc]
  calc modulus S f (c * δ) ≤ modulus S f ((⌊c⌋₊ + 1 : ℕ) * δ) := modulus_mono hb (by gcongr)
    _ ≤ (⌊c⌋₊ + 1 : ℕ) * modulus S f δ := modulus_natCast_mul_le hS hb hδ _
    _ ≤ (1 + c) * modulus S f δ := mul_le_mul_of_nonneg_right h2 (modulus_nonneg _ _ _)

/-- The change of `f` over any distance, by the modulus at `δ`. -/
theorem abs_sub_le_one_add_mul_modulus (hS : S.OrdConnected) (hb : IsBoundedFun S f) {δ x y : ℝ}
    (hδ : 0 < δ) (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ (1 + |x - y| / δ) * modulus S f δ :=
  (abs_sub_le_modulus hb hx hy (by rw [div_mul_cancel₀ _ hδ.ne'])).trans
    (modulus_mul_le hS hb hδ.le (by positivity))

theorem secondModulus_le_two_mul_modulus (hS : S.OrdConnected) (hb : IsBoundedFun S f) (δ : ℝ) :
    secondModulus S f δ ≤ 2 * modulus S f δ := by
  refine secondModulus_le (mul_nonneg zero_le_two (modulus_nonneg _ _ _))
    fun h h0 hh x hx1 hx2 => ?_
  have hx : x ∈ S := hS.out hx1 hx2 ⟨by linarith, by linarith⟩
  have h1 := abs_le.1 (abs_sub_le_modulus hb hx2 hx (δ := δ)
    (by rw [add_sub_cancel_left, abs_of_pos h0]; exact hh))
  have h2 := abs_le.1 (abs_sub_le_modulus hb hx hx1 (δ := δ)
    (by rw [sub_sub_cancel, abs_of_pos h0]; exact hh))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Moduli

/-- **Rules for the moduli.** Let `f` be continuous on `[a, b]` or on the circle, and let
`δ, δ', λ > 0`.

1. The functions `ω(f, ·)` and `ω₂(f, ·)` do not decrease, and
   `ω(f, δ + δ') ≤ ω(f, δ) + ω(f, δ')`.
2. `ω(f, λδ) ≤ (1 + λ) ω(f, δ)`.
3. `ω₂(f, δ) ≤ 2 ω(f, δ)`.
4. If `ω(f, δ_j) / δ_j → 0` for a sequence `δ_j → 0`, then `f` is constant.

Here `S` is any interval of `ℝ` or `ℝ` itself, and it is enough that `f` is bounded on `S`. -/
@[book "prop:jkbn-moduli-rules"]
theorem moduli_rules {S : Set ℝ} (hS : S.OrdConnected) {f : ℝ → ℝ} (hb : IsBoundedFun S f) :
    (Monotone (modulus S f) ∧ Monotone (secondModulus S f) ∧
      ∀ δ > 0, ∀ δ' > 0, modulus S f (δ + δ') ≤ modulus S f δ + modulus S f δ') ∧
    (∀ δ > 0, ∀ c > 0, modulus S f (c * δ) ≤ (1 + c) * modulus S f δ) ∧
    (∀ δ > 0, secondModulus S f δ ≤ 2 * modulus S f δ) ∧
    ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun j => modulus S f (δ j) / δ j) atTop (𝓝 0) → ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  refine ⟨⟨modulus_mono hb, secondModulus_mono hS hb,
    fun δ h δ' h' => modulus_add_le hS hb h.le h'.le⟩,
    fun δ h c hc => modulus_mul_le hS hb h.le hc.le,
    fun δ _ => secondModulus_le_two_mul_modulus hS hb δ, fun δ hδ h0 h1 x hx y hy => ?_⟩
  have h2 : Tendsto (fun j => (δ j + |x - y|) * (modulus S f (δ j) / δ j)) atTop
      (𝓝 ((0 + |x - y|) * 0)) := (h0.add_const _).mul h1
  rw [mul_zero] at h2
  have h3 : |f x - f y| ≤ 0 := by
    refine ge_of_tendsto' h2 fun j => ?_
    refine (abs_sub_le_one_add_mul_modulus hS hb (hδ j) hx hy).trans_eq ?_
    have := (hδ j).ne'
    field_simp
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

/-- A continuous function `f` of period `2π` is in the *Zygmund class* if there is a `C` with
`ω₂(f, h) ≤ C h` for all `h > 0`. -/
@[book "def:jkbn-zygmund"]
def IsZygmund (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
    ∃ C : ℝ, ∀ h > 0, secondModulus univ f h ≤ C * h

/-! ## Bernstein polynomials -/

/-- The sum `∑_k g(k) b_{n,k}(x)` with the Bernstein basis `b_{n,k}(x) = (n choose k) x^k
(1 - x)^(n - k)`. -/
def bernsteinSum (n : ℕ) (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), g k * (n.choose k * x ^ k * (1 - x) ^ (n - k))

/-- The Bernstein polynomial `B_n f(x) = ∑_{k=0}^n f(k/n) (n choose k) x^k (1 - x)^(n - k)`. -/
noncomputable def bernsteinPoly (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  bernsteinSum n x fun k => f (k / n)

theorem bernsteinSum_add (n : ℕ) (x : ℝ) (g h : ℕ → ℝ) :
    bernsteinSum n x (fun k => g k + h k) = bernsteinSum n x g + bernsteinSum n x h := by
  simp only [bernsteinSum, add_mul, Finset.sum_add_distrib]

theorem bernsteinSum_const_mul (n : ℕ) (x c : ℝ) (g : ℕ → ℝ) :
    bernsteinSum n x (fun k => c * g k) = c * bernsteinSum n x g := by
  simp only [bernsteinSum, mul_assoc, Finset.mul_sum]

theorem bernsteinSum_mono {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {g h : ℕ → ℝ}
    (hgh : ∀ k ≤ n, g k ≤ h k) : bernsteinSum n x g ≤ bernsteinSum n x h := by
  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (hgh k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) ?_
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h0 := hx.1
  positivity

theorem bernsteinSum_succ (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    bernsteinSum (n + 1) x g =
      (1 - x) * bernsteinSum n x g + x * bernsteinSum n x fun k => g (k + 1) := by
  have h1 : (1 - x) * bernsteinSum n x g =
      ∑ k ∈ Finset.range (n + 1), g (k + 1) *
        (n.choose (k + 1) * x ^ (k + 1) * (1 - x) ^ (n - k)) + g 0 * (1 - x) ^ (n + 1) := by
    have h2 : (1 - x) * bernsteinSum n x g =
        ∑ k ∈ Finset.range (n + 1 + 1), g k * (n.choose k * x ^ k * (1 - x) ^ (n + 1 - k)) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, bernsteinSum, Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), pow_succ]
      ring
    rw [h2, Finset.sum_range_succ']
    simp
  rw [h1, bernsteinSum, Finset.sum_range_succ', bernsteinSum, Finset.mul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    push_cast
    ring
  · simp

theorem bernsteinSum_one (n : ℕ) (x : ℝ) : bernsteinSum n x (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [bernsteinSum]
  | succ n ih =>
    rw [bernsteinSum_succ, ih]
    ring

theorem bernsteinSum_const (n : ℕ) (x c : ℝ) : bernsteinSum n x (fun _ => c) = c := by
  have := bernsteinSum_const_mul n x c fun _ => 1
  simpa [bernsteinSum_one] using this

/-- The first four moments. -/
theorem bernsteinSum_pow (n : ℕ) (x : ℝ) :
    bernsteinSum n x (fun k => (k : ℝ)) = n * x ∧
    bernsteinSum n x (fun k => (k : ℝ) ^ 2) = n * x + n * (n - 1) * x ^ 2 ∧
    bernsteinSum n x (fun k => (k : ℝ) ^ 3) =
      n * x + 3 * n * (n - 1) * x ^ 2 + n * (n - 1) * (n - 2) * x ^ 3 ∧
    bernsteinSum n x (fun k => (k : ℝ) ^ 4) =
      n * x + 7 * n * (n - 1) * x ^ 2 + 6 * n * (n - 1) * (n - 2) * x ^ 3 +
        n * (n - 1) * (n - 2) * (n - 3) * x ^ 4 := by
  induction n with
  | zero => simp [bernsteinSum]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) = fun k : ℕ => (k : ℝ) + 1 := by
      funext k; push_cast; ring
    have e2 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2) = fun k : ℕ => (k : ℝ) ^ 2 + (2 * k + 1) := by
      funext k; push_cast; ring
    have e3 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 3) =
        fun k : ℕ => (k : ℝ) ^ 3 + (3 * (k : ℝ) ^ 2 + (3 * k + 1)) := by
      funext k; push_cast; ring
    have e4 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 4) =
        fun k : ℕ => (k : ℝ) ^ 4 + (4 * (k : ℝ) ^ 3 + (6 * (k : ℝ) ^ 2 + (4 * k + 1))) := by
      funext k; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bernsteinSum_succ, e1, bernsteinSum_add, bernsteinSum_one, h1]
      push_cast
      ring
    · rw [bernsteinSum_succ, e2, bernsteinSum_add, bernsteinSum_add, bernsteinSum_const_mul,
        bernsteinSum_one, h1, h2]
      push_cast
      ring
    · rw [bernsteinSum_succ, e3, bernsteinSum_add, bernsteinSum_add, bernsteinSum_add,
        bernsteinSum_const_mul, bernsteinSum_const_mul, bernsteinSum_one, h1, h2, h3]
      push_cast
      ring
    · rw [bernsteinSum_succ, e4, bernsteinSum_add, bernsteinSum_add, bernsteinSum_add,
        bernsteinSum_add, bernsteinSum_const_mul, bernsteinSum_const_mul, bernsteinSum_const_mul,
        bernsteinSum_one, h1, h2, h3, h4]
      push_cast
      ring

/-- The first central moment is 0. -/
theorem bernsteinSum_sub {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinSum n x (fun k => (k : ℝ) / n - x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have e : (fun k : ℕ => (k : ℝ) / n - x) = fun k : ℕ => (n : ℝ)⁻¹ * k + -x := by
    funext k
    ring
  rw [e, bernsteinSum_add, bernsteinSum_const_mul, bernsteinSum_const, (bernsteinSum_pow n x).1]
  field_simp
  ring

/-- The second central moment is `x (1 - x) / n`. -/
theorem bernsteinSum_sub_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinSum n x (fun k => ((k : ℝ) / n - x) ^ 2) = x * (1 - x) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have e : (fun k : ℕ => ((k : ℝ) / n - x) ^ 2) =
      fun k : ℕ => (n : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 + (-2 * x * (n : ℝ)⁻¹ * k + x ^ 2) := by
    funext k
    ring
  obtain ⟨h1, h2, -, -⟩ := bernsteinSum_pow n x
  rw [e, bernsteinSum_add, bernsteinSum_add, bernsteinSum_const_mul, bernsteinSum_const_mul,
    bernsteinSum_const, h1, h2]
  field_simp
  ring

/-- The fourth central moment is at most `1 / n²`. -/
theorem bernsteinSum_sub_pow_four {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bernsteinSum n x (fun k => ((k : ℝ) / n - x) ^ 4) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (fun k : ℕ => ((k : ℝ) / n - x) ^ 4) = fun k : ℕ => (n : ℝ)⁻¹ ^ 4 * (k : ℝ) ^ 4 +
      (-4 * x * (n : ℝ)⁻¹ ^ 3 * (k : ℝ) ^ 3 + (6 * x ^ 2 * (n : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 +
        (-4 * x ^ 3 * (n : ℝ)⁻¹ * k + x ^ 4))) := by
    funext k
    ring
  obtain ⟨h1, h2, h3, h4⟩ := bernsteinSum_pow n x
  rw [e, bernsteinSum_add, bernsteinSum_add, bernsteinSum_add, bernsteinSum_add,
    bernsteinSum_const_mul, bernsteinSum_const_mul, bernsteinSum_const_mul,
    bernsteinSum_const_mul, bernsteinSum_const, h1, h2, h3, h4]
  set X := x * (1 - x) with hX
  have hX0 : 0 ≤ X := mul_nonneg hx.1 (by linarith [hx.2])
  have hX4 : X ≤ 1 / 4 := by rw [hX]; nlinarith [sq_nonneg (x - 1 / 2)]
  have key : (n : ℝ)⁻¹ ^ 4 * (n * x + 7 * n * (n - 1) * x ^ 2 + 6 * n * (n - 1) * (n - 2) * x ^ 3 +
      n * (n - 1) * (n - 2) * (n - 3) * x ^ 4) + (-4 * x * (n : ℝ)⁻¹ ^ 3 *
      (n * x + 3 * n * (n - 1) * x ^ 2 + n * (n - 1) * (n - 2) * x ^ 3) +
      (6 * x ^ 2 * (n : ℝ)⁻¹ ^ 2 * (n * x + n * (n - 1) * x ^ 2) +
        (-4 * x ^ 3 * (n : ℝ)⁻¹ * (n * x) + x ^ 4))) =
      (3 * n * X ^ 2 + X * (1 - 6 * X)) / (n : ℝ) ^ 3 := by
    rw [hX]
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 3 * n * X ^ 2 + X * (1 - 6 * X) ≤ n := by
    have h6 : X ^ 2 ≤ 1 / 16 := by nlinarith
    have h7 : n * X ^ 2 ≤ n * (1 / 16) := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg n)
    nlinarith [sq_nonneg X]
  calc (3 * n * X ^ 2 + X * (1 - 6 * X)) * (n : ℝ) ^ 2 ≤ n * (n : ℝ) ^ 2 := by gcongr
    _ = 1 * (n : ℝ) ^ 3 := by ring

/-- **Popoviciu's theorem.** Let `f ∈ C[0, 1]` and `n ≥ 1`. Then
`|B_n f(x) - f(x)| ≤ 3/2 ω(f, n^(-1/2))` for all `x ∈ [0, 1]`. -/
@[book "thm:jkbn-popoviciu"]
theorem popoviciu {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernsteinPoly f n x - f x| ≤ 3 / 2 * modulus (Icc 0 1) f (1 / √n) := by
  have hb := isBoundedFun_Icc hf
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn1
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn1.le
  set ω := modulus (Icc 0 1) f (1 / √n) with hω
  have hω0 : 0 ≤ ω := modulus_nonneg _ _ _
  -- the bound of one term, with `2ab ≤ a² + b²` in place of the Cauchy-Schwarz inequality
  have hterm (k : ℕ) (hk : k ≤ n) :
      |f (k / n) - f x| ≤ (5 / 4) * ω + ω * n * ((k : ℝ) / n - x) ^ 2 := by
    have h1 : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn1).2 (by exact_mod_cast hk)⟩
    have h2 := abs_sub_le_one_add_mul_modulus ordConnected_Icc hb (one_div_pos.2 hs) h1 hx
    rw [← hω, div_div_eq_mul_div, div_one] at h2
    have h3 : |(k : ℝ) / n - x| * √n ≤ 1 / 4 + n * ((k : ℝ) / n - x) ^ 2 := by
      have h4 := sq_nonneg (|(k : ℝ) / n - x| * √n - 1 / 2)
      have h5 : (|(k : ℝ) / n - x| * √n) ^ 2 = n * ((k : ℝ) / n - x) ^ 2 := by
        rw [mul_pow, sq_abs, hs2]
        ring
      nlinarith
    nlinarith
  have h1 : bernsteinPoly f n x - f x = bernsteinSum n x fun k => f (k / n) - f x := by
    have h2 := bernsteinSum_add n x (fun k => f (k / n)) fun _ => -f x
    rw [bernsteinSum_const] at h2
    simp only [bernsteinPoly, sub_eq_add_neg]
    exact h2.symm
  have h2 : |bernsteinSum n x fun k => f (k / n) - f x| ≤
      bernsteinSum n x fun k => (5 / 4) * ω + ω * n * ((k : ℝ) / n - x) ^ 2 := by
    refine abs_le.2 ⟨?_, bernsteinSum_mono hx fun k hk => (abs_le.1 (hterm k hk)).2⟩
    have h3 := bernsteinSum_mono hx (n := n)
      (g := fun k => -1 * ((5 / 4) * ω + ω * n * ((k : ℝ) / n - x) ^ 2))
      (h := fun k => f (k / n) - f x) fun k hk => by linarith [(abs_le.1 (hterm k hk)).1]
    rw [bernsteinSum_const_mul] at h3
    linarith
  rw [h1]
  refine h2.trans ?_
  rw [bernsteinSum_add, bernsteinSum_const, bernsteinSum_const_mul, bernsteinSum_sub_sq hn]
  have h3 : ω * n * (x * (1 - x) / n) = ω * (x * (1 - x)) := by field_simp
  have h4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [h3]
  nlinarith

/-- Taylor's formula with a small remainder, at an interior point. -/
theorem taylor_two_peano {f f' : ℝ → ℝ} {x L : ℝ} (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y)
    (h2 : HasDerivAt f' L x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, |y - x| < δ →
      |f y - f x - f' x * (y - x) - L / 2 * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 := by
  have h3 := (hasDerivAt_iff_isLittleO.1 h2).def hε
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h1.and h3)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let φ : ℝ → ℝ := fun z => f z - f x - f' x * (z - x) - L / 2 * (z - x) ^ 2
  have hφ (z : ℝ) (hz : z ∈ Metric.closedBall x |y - x|) :
      HasDerivWithinAt φ (f' z - f' x - (z - x) * L) (Metric.closedBall x |y - x|) z := by
    have h5 := (h4 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hy)).1
    have h6 : HasDerivAt (fun z => z - x) 1 z := (hasDerivAt_id z).sub_const x
    refine HasDerivAt.hasDerivWithinAt ?_
    refine (((h5.sub_const (f x)).sub (h6.const_mul (f' x))).sub
      ((h6.pow 2).const_mul (L / 2))).congr_deriv ?_
    push_cast
    ring
  have hbound (z : ℝ) (hz : z ∈ Metric.closedBall x |y - x|) :
      ‖f' z - f' x - (z - x) * L‖ ≤ ε * |y - x| := by
    have h5 := (h4 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hy)).2
    rw [smul_eq_mul] at h5
    refine h5.trans ?_
    have h6 : ‖z - x‖ ≤ |y - x| := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hz
    gcongr
  have h5 := (convex_closedBall x |y - x|).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
    (Metric.mem_closedBall_self (abs_nonneg _))
    (show y ∈ Metric.closedBall x |y - x| from Metric.mem_closedBall.2 (Real.dist_eq y x).le)
  have h6 : φ x = 0 := by simp [φ]
  rw [h6, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h5
  exact h5

/-- **Voronovskaya's theorem.** Let `f` be bounded on `[0, 1]`, and suppose that `f''(x)` exists at
a point `x ∈ [0, 1]`. Then `n (B_n f(x) - f(x)) → x (1 - x) / 2 · f''(x)` for `n → ∞`.

The second derivative `L` is the derivative at `x` of a function `f'` that is the derivative of `f`
at the points of `[0, 1]` near `x`. -/
@[book "thm:jkbn-voronovskaya"]
theorem voronovskaya {f f' : ℝ → ℝ} (hb : IsBoundedFun (Icc 0 1) f) {x L : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ᶠ y in 𝓝[Icc 0 1] x, HasDerivWithinAt f (f' y) (Icc 0 1) y)
    (h2 : HasDerivWithinAt f' L (Icc 0 1) x) :
    Tendsto (fun n : ℕ => (n : ℝ) * (bernsteinPoly f n x - f x)) atTop
      (𝓝 (x * (1 - x) / 2 * L)) := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [bernsteinPoly, bernsteinSum, Finset.sum_range_succ', Finset.sum_eq_zero (by simp)]
    simp
  rcases hx.2.eq_or_lt with rfl | hx1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
    rw [bernsteinPoly, bernsteinSum, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
    · simp [hn0]
    · have := Finset.mem_range.1 hk
      rw [sub_self, zero_pow (by lia), mul_zero, mul_zero]
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx0 hx1
  have h1' : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y := by
    rw [nhdsWithin_eq_nhds.2 hnhds] at h1
    filter_upwards [h1, Ioo_mem_nhds hx0 hx1] with y hy hy1
    exact hy.hasDerivAt (Icc_mem_nhds hy1.1 hy1.2)
  have h2' : HasDerivAt f' L x := h2.hasDerivAt hnhds
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  let φ : ℝ → ℝ := fun y => f y - f x - f' x * (y - x) - L / 2 * (y - x) ^ 2
  -- the remainder as a sum
  have hsum (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) * (bernsteinPoly f n x - f x) - x * (1 - x) / 2 * L =
      n * bernsteinSum n x fun k => φ (k / n) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
    have e : (fun k : ℕ => f (k / n)) = fun k : ℕ => φ (k / n) +
        (f x + (f' x * ((k : ℝ) / n - x) + L / 2 * ((k : ℝ) / n - x) ^ 2)) := by
      funext k
      simp only [φ]
      ring
    rw [bernsteinPoly, e, bernsteinSum_add, bernsteinSum_add, bernsteinSum_add,
      bernsteinSum_const, bernsteinSum_const_mul, bernsteinSum_const_mul, bernsteinSum_sub hn,
      bernsteinSum_sub_sq hn]
    field_simp
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := taylor_two_peano h1' h2' (half_pos hε)
  set R : ℝ := 2 * M + |f' x| + |L| with hR
  have hR0 : 0 ≤ R := by positivity
  have hbound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |φ y| ≤ ε / 2 * (y - x) ^ 2 + R / δ ^ 4 * (y - x) ^ 4 := by
    rcases lt_or_ge |y - x| δ with h | h
    · exact (hφ y h).trans (le_add_of_nonneg_right (by positivity))
    · have hd : |y - x| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
      have h3 : |φ y| ≤ R := by
        have e1 : |f' x * (y - x)| ≤ |f' x| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) hd
        have e2 : |L / 2 * (y - x) ^ 2| ≤ |L| := by
          rw [abs_mul, abs_div, abs_two, abs_pow]
          have : |y - x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hd
          nlinarith [abs_nonneg L]
        have e3 := abs_le.1 (hM y hy)
        have e4 := abs_le.1 (hM x hx)
        have e5 := abs_le.1 e1
        have e6 := abs_le.1 e2
        simp only [φ]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : δ ^ 4 ≤ (y - x) ^ 4 := by
        have : δ ^ 4 ≤ |y - x| ^ 4 := by gcongr
        rwa [Even.pow_abs (by decide)] at this
      have h5 : R ≤ R / δ ^ 4 * (y - x) ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      have : 0 ≤ ε / 2 * (y - x) ^ 2 := by positivity
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ ^ 4 / (ε / 2))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by lia
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsmall : R / δ ^ 4 / n < ε / 2 := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ (half_pos hε)] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (by lia : N ≤ n)
    nlinarith
  have hmem (k : ℕ) (hk : k ≤ n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hnpos).2 (by exact_mod_cast hk)⟩
  have hs : |bernsteinSum n x fun k => φ (k / n)| ≤ bernsteinSum n x fun k =>
      ε / 2 * ((k : ℝ) / n - x) ^ 2 + R / δ ^ 4 * ((k : ℝ) / n - x) ^ 4 := by
    refine abs_le.2 ⟨?_, bernsteinSum_mono hx fun k hk => (abs_le.1 (hbound _ (hmem k hk))).2⟩
    have h3 := bernsteinSum_mono hx (n := n) (g := fun k =>
      -1 * (ε / 2 * ((k : ℝ) / n - x) ^ 2 + R / δ ^ 4 * ((k : ℝ) / n - x) ^ 4))
      (h := fun k => φ (k / n)) fun k hk => by linarith [(abs_le.1 (hbound _ (hmem k hk))).1]
    rw [bernsteinSum_const_mul] at h3
    linarith
  rw [bernsteinSum_add, bernsteinSum_const_mul, bernsteinSum_const_mul,
    bernsteinSum_sub_sq hn1] at hs
  have h4 := bernsteinSum_sub_pow_four hn1 hx
  rw [Real.dist_eq, hsum n hn1, abs_mul, abs_of_pos hnpos]
  have hx4 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
  calc (n : ℝ) * |bernsteinSum n x fun k => φ (k / n)|
      ≤ n * (ε / 2 * (x * (1 - x) / n) + R / δ ^ 4 * (1 / (n : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hs.trans ?_) hnpos.le
        gcongr
    _ = ε / 2 * (x * (1 - x)) + R / δ ^ 4 / n := by field_simp
    _ < ε := by nlinarith

/-! ## Means of Steklov -/

/-- The mean of Steklov `f_h(x) = 1/h ∫_{-h/2}^{h/2} f(x + t) dt`. -/
noncomputable def steklov (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (-(h / 2))..(h / 2), f (x + t)

theorem hasDerivAt_steklov {f : ℝ → ℝ} (hf : Continuous f) (h x : ℝ) :
    HasDerivAt (steklov h f) (h⁻¹ * (f (x + h / 2) - f (x - h / 2))) x := by
  have e : steklov h f = fun x => h⁻¹ *
      ((∫ t in (0 : ℝ)..(x + h / 2), f t) - ∫ t in (0 : ℝ)..(x - h / 2), f t) := by
    funext x
    rw [steklov, intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
      intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
  rw [e]
  have h1 (y : ℝ) : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (((h1 _).comp_add_const x (h / 2)).sub ((h1 _).comp_sub_const x (h / 2))).const_mul _

theorem continuous_steklov {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) : Continuous (steklov h f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_steklov hf h x).continuousAt

theorem deriv_steklov {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) :
    deriv (steklov h f) = fun x => h⁻¹ * (f (x + h / 2) - f (x - h / 2)) :=
  funext fun x => (hasDerivAt_steklov hf h x).deriv

theorem contDiff_steklov {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) :
    ContDiff ℝ 1 (steklov h f) := by
  rw [contDiff_one_iff_deriv, deriv_steklov hf]
  exact ⟨fun x => (hasDerivAt_steklov hf h x).differentiableAt, by fun_prop⟩

theorem deriv_deriv_steklov {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) :
    deriv (deriv (steklov h (steklov h f))) =
      fun x => h⁻¹ ^ 2 * (f (x + h) - 2 * f x + f (x - h)) := by
  rw [deriv_steklov (continuous_steklov hf h)]
  funext x
  have h1 := (((hasDerivAt_steklov hf h _).comp_add_const x (h / 2)).sub
    ((hasDerivAt_steklov hf h _).comp_sub_const x (h / 2))).const_mul h⁻¹
  refine h1.deriv.trans ?_
  rw [add_assoc, add_halves, add_sub_cancel_right, sub_add_cancel, sub_sub, add_halves]
  ring

/-- A mean over `[-h/2, h/2]` of a function that is at most `C` is at most `C`. -/
theorem abs_mean_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (-(h / 2)) (h / 2), |g t| ≤ C) :
    |h⁻¹ * ∫ t in (-(h / 2))..(h / 2), g t| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(h / 2)) (b := h / 2)
    (f := g) (C := C) fun t ht => hg t (by
      rw [uIoc_of_le (by linarith)] at ht
      exact Ioc_subset_Icc_self ht)
  rw [sub_neg_eq_add, add_halves, abs_of_pos hh, Real.norm_eq_abs] at h1
  rw [abs_mul, abs_of_pos (inv_pos.2 hh), inv_mul_le_iff₀ hh, mul_comm]
  exact h1

/-- **Steklov means.** Let `f` be continuous with period `2π`, let `h > 0`, let
`f_h(x) = 1/h ∫_{-h/2}^{h/2} f(x + t) dt`, and let `f_hh = (f_h)_h`.

1. The function `f_h` has a continuous derivative, and `‖f - f_h‖ ≤ ω(f, h/2)` and
   `‖f_h'‖ ≤ ω(f, h) / h`.
2. The function `f_hh` has a continuous second derivative, and `‖f - f_hh‖ ≤ ω₂(f, h) / 2` and
   `‖f_hh''‖ ≤ ω₂(f, h) / h²`. -/
@[book "lem:jkbn-steklov"]
theorem steklov_bounds {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    {h : ℝ} (hh : 0 < h) :
    (ContDiff ℝ 1 (steklov h f) ∧ (∀ x, |f x - steklov h f x| ≤ modulus univ f (h / 2)) ∧
      ∀ x, |deriv (steklov h f) x| ≤ 1 / h * modulus univ f h) ∧
    ContDiff ℝ 2 (steklov h (steklov h f)) ∧
      (∀ x, |f x - steklov h (steklov h f) x| ≤ 1 / 2 * secondModulus univ f h) ∧
      ∀ x, |deriv (deriv (steklov h (steklov h f))) x| ≤ 1 / h ^ 2 * secondModulus univ f h := by
  have hb : IsBoundedFun univ f := isBoundedFun_periodic hf Real.two_pi_pos hp
  have hconst (c : ℝ) : h⁻¹ * ∫ _ in (-(h / 2))..(h / 2), c = c := by
    rw [intervalIntegral.integral_const, sub_neg_eq_add, add_halves, smul_eq_mul,
      inv_mul_cancel_left₀ hh.ne']
  have hsub {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
      (h⁻¹ * ∫ t in (-(h / 2))..(h / 2), g t) - c =
        h⁻¹ * ∫ t in (-(h / 2))..(h / 2), (g t - c) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), mul_sub, hconst]
  refine ⟨⟨contDiff_steklov hf h, fun x => ?_, fun x => ?_⟩, ?_, fun x => ?_, fun x => ?_⟩
  · rw [abs_sub_comm, steklov, hsub (by fun_prop)]
    refine abs_mean_le hh fun t ht => abs_sub_le_modulus hb (mem_univ _) (mem_univ _) ?_
    rw [add_sub_cancel_left]
    exact abs_le.2 ht
  · rw [deriv_steklov hf, abs_mul, abs_of_pos (inv_pos.2 hh), one_div]
    refine mul_le_mul_of_nonneg_left
      (abs_sub_le_modulus hb (mem_univ _) (mem_univ _) (le_of_eq ?_)) (inv_nonneg.2 hh.le)
    rw [show x + h / 2 - (x - h / 2) = h by ring, abs_of_pos hh]
  · have h1 : ContDiff ℝ 1 (deriv (steklov h (steklov h f))) := by
      rw [deriv_steklov (continuous_steklov hf h)]
      have h2 := contDiff_steklov hf h
      exact contDiff_const.mul ((h2.comp (contDiff_id.add contDiff_const)).sub
        (h2.comp (contDiff_id.sub contDiff_const)))
    exact (contDiff_succ_iff_deriv (n := 1)).2 ⟨fun x =>
      (hasDerivAt_steklov (continuous_steklov hf h) h x).differentiableAt, by simp, h1⟩
  · -- the mean over `(s, t)` and over `(-s, -t)`
    have hc := continuous_steklov hf h
    have hneg (g : ℝ → ℝ) (y : ℝ) : steklov h g y =
        h⁻¹ * ∫ t in (-(h / 2))..(h / 2), g (y - t) := by
      have := intervalIntegral.integral_comp_neg (a := -(h / 2)) (b := h / 2) fun t => g (y + t)
      rw [neg_neg] at this
      rw [steklov, ← this]
      simp only [sub_eq_add_neg]
    have h1 : 2 * (steklov h (steklov h f) x - f x) = h⁻¹ * ∫ s in (-(h / 2))..(h / 2),
        (steklov h f (x + s) + steklov h f (x - s) - 2 * f x) := by
      rw [← hsub (by fun_prop), intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s => steklov h f (x + s)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s => steklov h f (x - s)).intervalIntegrable _ _),
        mul_add, ← hneg (steklov h f) x]
      rw [← steklov]
      ring
    have h2 (s : ℝ) : steklov h f (x + s) + steklov h f (x - s) - 2 * f x =
        h⁻¹ * ∫ t in (-(h / 2))..(h / 2), (f (x + s + t) + f (x - s - t) - 2 * f x) := by
      rw [← hsub (by fun_prop), intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t => f (x + s + t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => f (x - s - t)).intervalIntegrable _ _),
        mul_add, ← hneg f (x - s)]
      rw [← steklov]
    have h3 : |2 * (steklov h (steklov h f) x - f x)| ≤ secondModulus univ f h := by
      rw [h1]
      refine abs_mean_le hh fun s hs => ?_
      rw [h2]
      refine abs_mean_le hh fun t ht => ?_
      have key (u : ℝ) (hu0 : 0 < u) (hu : u ≤ h) :
          |f (x + u) + f (x - u) - 2 * f x| ≤ secondModulus univ f h := by
        rw [add_sub_right_comm]
        exact abs_second_difference_le ordConnected_univ hb hu0 hu (mem_univ _) (mem_univ _)
      rw [add_assoc, sub_sub]
      rcases lt_trichotomy (s + t) 0 with h0 | h0 | h0
      · have := key (-(s + t)) (by linarith) (by linarith [hs.1, ht.1])
        rwa [sub_neg_eq_add, ← sub_eq_add_neg, add_comm (f (x - (s + t)))] at this
      · rw [h0, add_zero, sub_zero, ← two_mul, sub_self, abs_zero]
        exact secondModulus_nonneg _ _ _
      · exact key (s + t) h0 (by linarith [hs.2, ht.2])
    rw [abs_mul, abs_two] at h3
    rw [abs_sub_comm]
    linarith
  · rw [deriv_deriv_steklov hf, abs_mul, abs_of_pos (by positivity), inv_pow, one_div]
    exact mul_le_mul_of_nonneg_left (abs_second_difference_le ordConnected_univ hb hh le_rfl
      (mem_univ _) (mem_univ _)) (by positivity)

end Math3.N23
