/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Math3.Core

/-!
# N3 Chapter 11: Derivatives in Banach Spaces

The statements of Chapter 11 of N3 Real Analysis. Mathlib writes `HasFDerivAt f A a` for the
Fréchet derivative, `HasLineDerivAt ℝ f w a v` for the derivative in the direction `v`,
`HasStrictFDerivAt f A a` for the strict derivative and `ContDiffOn ℝ 1 f U` for a `C^1` map. A map
on an open set `U ⊆ X` is here a map on all of `X`: the statements at a point only use the values
of the map near the point.

These statements are not stated here: `prop:bder-superposition` on the map `f ↦ g ∘ f` of
`C[a, b]`, `prop:bder-energy-critical`, which needs the Riemann integral, `prop:bder-gateaux-c1`,
and the theorems of Newton and Kantorovich (`thm:bder-newton`, `thm:bder-kantorovich`).
-/

namespace Math3.N3

open Filter Topology Set Asymptotics

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### The Fréchet derivative -/

/-- Let `f : X → Y` and `a ∈ X`. The map `f` is differentiable at `a` with the Fréchet derivative
`A ∈ L(X, Y)` when `‖f (a + h) - f a - A h‖ / ‖h‖ → 0` as `h → 0`. Here we write `x = a + h`, so
the quotient is `‖x - a‖⁻¹ * ‖f x - f a - A (x - a)‖` and `x → a`. -/
@[book "def:bder-frechet"]
def IsFrechetDerivBook (f : X → Y) (A : X →L[ℝ] Y) (a : X) : Prop :=
  Tendsto (fun x => ‖x - a‖⁻¹ * ‖f x - f a - A (x - a)‖) (𝓝 a) (𝓝 0)

/-- The Fréchet derivative of the book is `HasFDerivAt` of Mathlib. -/
theorem isFrechetDerivBook_iff (f : X → Y) (A : X →L[ℝ] Y) (a : X) :
    IsFrechetDerivBook f A a ↔ HasFDerivAt f A a :=
  hasFDerivAt_iff_tendsto.symm

/-- Let `f` be differentiable at `a`. Then the derivative `A` is unique, and `f` is continuous at
`a`. -/
@[book "prop:bder-unique"]
theorem frechet_unique {f : X → Y} {A B : X →L[ℝ] Y} {a : X} (hA : HasFDerivAt f A a)
    (hB : HasFDerivAt f B a) : A = B ∧ ContinuousAt f a :=
  ⟨hA.unique hB, hA.continuousAt⟩

/-- The case `X = Y` of `prop:bder-inverse-operators`, in the ring `L(X)`, whose group of units is
`GL(X)`. -/
theorem inverse_operators_self [CompleteSpace X] (A : (X →L[ℝ] X)ˣ) :
    (∀ B : X →L[ℝ] X, ‖B - A‖ < ‖(↑A⁻¹ : X →L[ℝ] X)‖⁻¹ → IsUnit B) ∧
    IsOpen {B : X →L[ℝ] X | IsUnit B} ∧
    (∃ D : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X), HasFDerivAt Ring.inverse D (A : X →L[ℝ] X) ∧
      ∀ H, D H = -(↑A⁻¹ * H * ↑A⁻¹)) ∧
    ContinuousAt Ring.inverse (A : X →L[ℝ] X) :=
  ⟨fun B h => (A.ofNearby B h).isUnit, Units.isOpen,
    ⟨_, hasFDerivAt_ringInverse A, fun H => by simp⟩, NormedRing.inverse_continuousAt A⟩

/-- Let `X` and `Y` be Banach spaces, and let `A ∈ GL(X, Y)` with `β = ‖A⁻¹‖`.
1. Each `B ∈ L(X, Y)` with `‖B - A‖ < 1 / β` is invertible, and
   `‖B⁻¹‖ ≤ β / (1 - β ‖B - A‖)`. So `GL(X, Y)` is open in `L(X, Y)`.
2. The map `inv(B) = B⁻¹` on `GL(X, Y)` is differentiable at `A`, with
   `D inv(A) H = -A⁻¹ H A⁻¹` for `H ∈ L(X, Y)`.
3. The map `inv` is continuous.

In Lean: `A` is a continuous linear equivalence `X ≃L[ℝ] Y`. A map `B` is in `GL(X, Y)` when
`B.IsInvertible`, that is, when it comes from such an equivalence `e`, and then `B⁻¹` is `e.symm`.
The map `inv` is `ContinuousLinearMap.inverse`. Part 1 is stated for `β ‖B - A‖ < 1`, which is
`‖B - A‖ < 1 / β` when `β ≠ 0`. -/
@[book "prop:bder-inverse-operators"]
theorem inverse_operators [CompleteSpace X] (A : X ≃L[ℝ] Y) :
    let β := ‖(A.symm : Y →L[ℝ] X)‖
    (∀ B : X →L[ℝ] Y, β * ‖B - (A : X →L[ℝ] Y)‖ < 1 → ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = B ∧
      ‖(e.symm : Y →L[ℝ] X)‖ ≤ β / (1 - β * ‖B - (A : X →L[ℝ] Y)‖)) ∧
    IsOpen {B : X →L[ℝ] Y | B.IsInvertible} ∧
    (∃ D : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] X),
      HasFDerivAt ContinuousLinearMap.inverse D (A : X →L[ℝ] Y) ∧
      ∀ H, D H = -((A.symm : Y →L[ℝ] X) ∘L H ∘L (A.symm : Y →L[ℝ] X))) ∧
    ∀ B : X →L[ℝ] Y, B.IsInvertible → ContinuousAt ContinuousLinearMap.inverse B := by
  intro β
  have hβ : 0 ≤ β := norm_nonneg _
  refine ⟨fun B hB => ?_, ?_, ?_, fun B hB => (hB.contDiffAt_map_inverse (n := 0)).continuousAt⟩
  · set c := ‖B - (A : X →L[ℝ] Y)‖ with hc
    set T : X →L[ℝ] X := (A.symm : Y →L[ℝ] X) ∘L ((A : X →L[ℝ] Y) - B) with hT
    have hTn : ‖T‖ < 1 := by
      calc ‖T‖ ≤ β * ‖(A : X →L[ℝ] Y) - B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = β * c := by rw [norm_sub_rev]
        _ < 1 := hB
    let e : X ≃L[ℝ] Y := (ContinuousLinearEquiv.unitsEquiv ℝ X (Units.oneSub T hTn)).trans A
    have he : (e : X →L[ℝ] Y) = B := by
      ext x
      simp [e, T, Units.oneSub]
    refine ⟨e, he, ?_⟩
    have hd : 0 < 1 - β * c := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hβ hd.le) fun y => ?_
    set x := (e.symm : Y →L[ℝ] X) y with hx
    have hBx : B x = y := by
      rw [← he, hx]
      simp
    have h1 : ‖x‖ ≤ β * ‖A x‖ := by
      calc ‖x‖ = ‖(A.symm : Y →L[ℝ] X) (A x)‖ := by simp
        _ ≤ β * ‖A x‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖A x‖ ≤ ‖y‖ + c * ‖x‖ := by
      calc ‖A x‖ = ‖y - (B - (A : X →L[ℝ] Y)) x‖ := by
            rw [sub_apply, hBx]
            simp
        _ ≤ ‖y‖ + ‖(B - (A : X →L[ℝ] Y)) x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + c * ‖x‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith
  · exact ContinuousLinearEquiv.isOpen
  · let S : Y →L[ℝ] X := A.symm
    let L₂ : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X) := ContinuousLinearMap.compL ℝ X Y X S
    let L₁ : (X →L[ℝ] X) →L[ℝ] (Y →L[ℝ] X) := (ContinuousLinearMap.compL ℝ Y X X).flip S
    have hfun : ContinuousLinearMap.inverse = L₁ ∘ Ring.inverse ∘ L₂ := funext fun f => by
      rw [ContinuousLinearMap.inverse_eq_ringInverse A f]
      rfl
    have h1 : L₂ (A : X →L[ℝ] Y) = ((1 : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) := by
      ext x
      simp [L₂, S]
    have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (X →L[ℝ] X)ˣ)
    rw [← h1] at hR
    refine ⟨L₁ ∘L (-ContinuousLinearMap.mulLeftRight ℝ (X →L[ℝ] X) ↑(1 : (X →L[ℝ] X)ˣ)⁻¹
      ↑(1 : (X →L[ℝ] X)ˣ)⁻¹) ∘L L₂, ?_, fun H => ?_⟩
    · rw [hfun]
      exact L₁.hasFDerivAt.comp _ (hR.comp _ L₂.hasFDerivAt)
    · ext y
      simp [L₁, L₂, S]

/-! ### The Gâteaux derivative -/

/-- The map `f` is Gâteaux differentiable at `a` with the Gâteaux derivative `G ∈ L(X, Y)` when the
derivative `∂_v f(a)` in the direction `v` exists and equals `G v` for each `v ∈ X`. -/
@[book "def:bder-gateaux"]
def HasGateauxDerivBook (f : X → Y) (G : X →L[ℝ] Y) (a : X) : Prop :=
  ∀ v, HasLineDerivAt ℝ f (G v) a v

/-- Let `f` be differentiable at `a`. Then `f` is Gâteaux differentiable at `a`, and
`∂_v f(a) = Df(a) v` for each `v ∈ X`. -/
@[book "prop:bder-frechet-gateaux"]
theorem frechet_gateaux {f : X → Y} {A : X →L[ℝ] Y} {a : X} (h : HasFDerivAt f A a) :
    HasGateauxDerivBook f A a :=
  fun v => h.hasLineDerivAt v

/-- The map `f(x, y) = x^3 y / (x^6 + y^2)`, with `f(0, 0) = 0`. In Lean the division by `0` gives
`0`, so the value at the origin needs no special case. -/
noncomputable def gateauxExample (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 * p.2 / (p.1 ^ 6 + p.2 ^ 2)

/-- Let `f(x, y) = x^3 y / (x^6 + y^2)` for `(x, y) ≠ (0, 0)`, and `f(0, 0) = 0`. Then `f` has the
Gâteaux derivative `0` at the origin, but `f` is not continuous there, so it is not differentiable
there. -/
@[book "prop:bder-gateaux-not-frechet"]
theorem gateaux_not_frechet :
    HasGateauxDerivBook gateauxExample 0 0 ∧ ¬ ContinuousAt gateauxExample 0 ∧
      ¬ DifferentiableAt ℝ gateauxExample 0 := by
  have hnc : ¬ ContinuousAt gateauxExample 0 := by
    intro hc
    have hpath : Tendsto (fun x : ℝ => ((x, x ^ 3) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 (0 : ℝ × ℝ)) := by
      have h := (continuous_id.prodMk (continuous_pow 3)).tendsto (0 : ℝ)
      simp only [id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h1 := hc.tendsto.comp hpath
    have h2 : Tendsto (fun x : ℝ => gateauxExample (x, x ^ 3)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h6 : 0 < x ^ 6 := (by decide : Even 6).pow_pos hx
      simp only [gateauxExample]
      rw [eq_div_iff (add_pos_of_pos_of_nonneg h6 (sq_nonneg _)).ne']
      ring
    have := tendsto_nhds_unique h1 h2
    norm_num [gateauxExample] at this
  refine ⟨fun v => ?_, hnc, fun hd => hnc hd.continuousAt⟩
  have key : ∀ t : ℝ, |gateauxExample (0 + t • v)| ≤ |v.1| ^ 3 / |v.2| * t ^ 2 := by
    intro t
    rw [zero_add]
    rcases eq_or_ne v.2 0 with hw | hw
    · simp [gateauxExample, hw]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [gateauxExample]
    simp only [gateauxExample, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hd : 0 < (t * v.2) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero ht hw)))
    have hden : (t * v.2) ^ 2 ≤ (t * v.1) ^ 6 + (t * v.2) ^ 2 :=
      le_add_of_nonneg_left (by positivity)
    rw [abs_div, abs_of_pos (hd.trans_le hden)]
    calc |(t * v.1) ^ 3 * (t * v.2)| / ((t * v.1) ^ 6 + (t * v.2) ^ 2)
        ≤ |(t * v.1) ^ 3 * (t * v.2)| / (t * v.2) ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) hd hden
      _ = |v.1| ^ 3 / |v.2| * t ^ 2 := by
        have hw' : |v.2| ≠ 0 := abs_ne_zero.2 hw
        rw [abs_mul, abs_pow, abs_mul, abs_mul, ← sq_abs (t * v.2), abs_mul]
        field_simp
        rw [sq_abs]
        ring
  change HasDerivAt (fun t : ℝ => gateauxExample (0 + t • v)) (0 : ℝ) 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun t : ℝ => gateauxExample (0 + t • v)) =O[𝓝 0] fun t : ℝ => t ^ 2 :=
    IsBigO.of_bound (|v.1| ^ 3 / |v.2|) (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      exact key t)
  refine (hO.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2))).congr_left fun t => ?_
  simp [gateauxExample]

/-! ### The rules of the calculus -/

/-- Let `f` be differentiable at `a`, and let `g` be differentiable at `b = f(a)`. Then `g ∘ f` is
differentiable at `a`, and `D(g ∘ f)(a) = Dg(b) Df(a)`. -/
@[book "thm:bder-chain-rule"]
theorem chain_rule {f : X → Y} {g : Y → Z} {A : X →L[ℝ] Y} {B : Y →L[ℝ] Z} {a : X}
    (hf : HasFDerivAt f A a) (hg : HasFDerivAt g B (f a)) :
    HasFDerivAt (g ∘ f) (B.comp A) a :=
  hg.comp a hf

/-- Let `b : Y₁ × Y₂ → Z` be a bounded bilinear map, and let `f : X → Y₁` and `g : X → Y₂` be
differentiable at `a`. Then `p(x) = b(f(x), g(x))` is differentiable at `a`, and
`Dp(a) h = b(Df(a) h, g(a)) + b(f(a), Dg(a) h)`. -/
@[book "cor:bder-product-rule"]
theorem product_rule {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {b : Y₁ × Y₂ → Z} (hb : IsBoundedBilinearMap ℝ b)
    {f : X → Y₁} {g : X → Y₂} {A : X →L[ℝ] Y₁} {B : X →L[ℝ] Y₂} {a : X}
    (hf : HasFDerivAt f A a) (hg : HasFDerivAt g B a) :
    ∃ P : X →L[ℝ] Z, HasFDerivAt (fun x => b (f x, g x)) P a ∧
      ∀ h, P h = b (A h, g a) + b (f a, B h) :=
  ⟨(hb.deriv (f a, g a)).comp (A.prod B), (hb.hasFDerivAt (f a, g a)).comp a (hf.prodMk hg),
    fun h => by simp [hb.deriv_apply, add_comm]⟩

/-! ### The mean value theorem -/

/-- Let `φ : [0, 1] → Y` be continuous and differentiable at each point of `(0, 1)`, with
`‖φ'(t)‖ ≤ M` there. Then `‖φ(1) - φ(0)‖ ≤ M`. -/
@[book "lem:bder-mean-value-curve"]
theorem mean_value_curve {φ φ' : ℝ → Y} {M : ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (hM : ∀ t ∈ Ioo (0 : ℝ) 1, ‖φ' t‖ ≤ M) :
    ‖φ 1 - φ 0‖ ≤ M := by
  have step : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖φ 1 - φ ε‖ ≤ M * (1 - ε) := fun ε hε =>
    norm_image_sub_le_of_norm_deriv_right_le_segment
      (hc.mono (Icc_subset_Icc hε.1.le le_rfl))
      (fun x hx => (hd x ⟨hε.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hM x ⟨hε.1.trans_le hx.1, hx.2⟩) 1 ⟨hε.2.le, le_rfl⟩
  have h0 : ContinuousWithinAt φ (Ioi 0) 0 :=
    (hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
  have hl : Tendsto (fun ε => ‖φ 1 - φ ε‖) (𝓝[>] 0) (𝓝 ‖φ 1 - φ 0‖) :=
    (tendsto_const_nhds.sub h0.tendsto).norm
  have hr : Tendsto (fun ε : ℝ => M * (1 - ε)) (𝓝[>] 0) (𝓝 (M * (1 - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hl hr
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) step)
  simpa using this

/-- Let `U ⊆ X` be open, let `f` be differentiable on `U`, and let the segment `[a, b]` lie in
`U`. If `‖Df(x)‖ ≤ C` on `[a, b]`, then `‖f(b) - f(a)‖ ≤ C ‖b - a‖`. More generally, for each
`T ∈ L(X, Y)`, if `‖Df(x) - T‖ ≤ C` on `[a, b]`, then `‖f(b) - f(a) - T(b - a)‖ ≤ C ‖b - a‖`.

In Lean: the supremum of the book is any bound `C`. -/
@[book "thm:bder-mean-value"]
theorem mean_value {f : X → Y} {U : Set X} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    {a b : X} (hab : segment ℝ a b ⊆ U) :
    (∀ C, (∀ x ∈ segment ℝ a b, ‖fderiv ℝ f x‖ ≤ C) → ‖f b - f a‖ ≤ C * ‖b - a‖) ∧
    ∀ (T : X →L[ℝ] Y) (C : ℝ), (∀ x ∈ segment ℝ a b, ‖fderiv ℝ f x - T‖ ≤ C) →
      ‖f b - f a - T (b - a)‖ ≤ C * ‖b - a‖ := by
  have hd : ∀ x ∈ segment ℝ a b, HasFDerivWithinAt f (fderiv ℝ f x) (segment ℝ a b) x :=
    fun x hx => (hf.differentiableAt (hU.mem_nhds (hab hx))).hasFDerivAt.hasFDerivWithinAt
  exact ⟨fun C hC => (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hC
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b),
    fun T C hC => (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hC
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)⟩

/-- Let `U ⊆ X` be open and connected, and let `f : U → Y` be differentiable with `Df(x) = 0` for
each `x ∈ U`. Then `f` is constant on `U`. -/
@[book "prop:bder-zero-derivative"]
theorem zero_derivative {f : X → Y} {U : Set X} (hU : IsOpen U) (hU' : IsConnected U)
    (hf : DifferentiableOn ℝ f U) (h0 : ∀ x ∈ U, fderiv ℝ f x = 0) : ∃ c, ∀ x ∈ U, f x = c :=
  hU.exists_is_const_of_fderiv_eq_zero hU'.isPreconnected hf h0

/-! ### `C^1` maps and strict derivatives -/

/-- A map `f : U → Y` is a `C^1` map when it is differentiable on `U` and the map
`Df : U → L(X, Y)` is continuous for the operator norm. -/
@[book "def:bder-c1"]
def IsC1Book (f : X → Y) (U : Set X) : Prop :=
  DifferentiableOn ℝ f U ∧ ContinuousOn (fderiv ℝ f) U

/-- On an open set, a `C^1` map of the book is `ContDiffOn ℝ 1` of Mathlib. -/
theorem isC1Book_iff {f : X → Y} {U : Set X} (hU : IsOpen U) :
    IsC1Book f U ↔ ContDiffOn ℝ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU, contDiffOn_zero]
  simp [IsC1Book]

/-- A map `f` has the strict derivative `A ∈ L(X, Y)` at `a` when
`‖f(x) - f(x') - A(x - x')‖ / ‖x - x'‖ → 0` as `x, x' → a` with `x ≠ x'`. In Lean this is the
little-o form: `f(x) - f(x') - A(x - x') = o(x - x')` as `(x, x') → (a, a)`. -/
@[book "def:bder-strict"]
def HasStrictDerivBook (f : X → Y) (A : X →L[ℝ] Y) (a : X) : Prop :=
  (fun p : X × X => f p.1 - f p.2 - A (p.1 - p.2)) =o[𝓝 (a, a)] fun p => p.1 - p.2

/-- The strict derivative of the book is `HasStrictFDerivAt` of Mathlib. -/
theorem hasStrictDerivBook_iff (f : X → Y) (A : X →L[ℝ] Y) (a : X) :
    HasStrictDerivBook f A a ↔ HasStrictFDerivAt f A a :=
  hasStrictFDerivAt_iff_isLittleO.symm

/-- Let `f` be a `C^1` map, and let `a ∈ U`. Then `f` is strictly differentiable at `a` with the
strict derivative `Df(a)`. Moreover, for each `ε > 0` there is `δ > 0` with
`‖f(x) - f(x')‖ ≤ (‖Df(a)‖ + ε) ‖x - x'‖` for `x, x' ∈ B(a, δ)`. -/
@[book "prop:bder-c1-strict"]
theorem c1_strict {f : X → Y} {a : X} (hf : ContDiffAt ℝ 1 f a) :
    HasStrictFDerivAt f (fderiv ℝ f a) a ∧
      ∀ ε : NNReal, 0 < ε →
        ∃ δ > 0, LipschitzOnWith (‖fderiv ℝ f a‖₊ + ε) f (Metric.ball a δ) := by
  have hs : HasStrictFDerivAt f (fderiv ℝ f a) a :=
    hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨hs, fun ε hε => ?_⟩
  obtain ⟨s, hs', hL⟩ := hs.exists_lipschitzOnWith_of_nnNorm_lt _ (lt_add_of_pos_right _ hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs'
  exact ⟨δ, hδ, hL.mono hball⟩

/-! ### The inverse and implicit function theorems -/

/-- Let `f : X → Y` and `a ∈ X`. Let `U₀` be an open set that contains `a`, and let `V₀` be an open
set that contains `f(a)`, such that `f` maps `U₀` bijectively onto `V₀`. The inverse `g : V₀ → U₀`
of this bijection is a local inverse of `f` at `a`. -/
@[book "def:bder-local-inverse"]
def IsLocalInverseBook (f : X → Y) (g : Y → X) (U₀ : Set X) (V₀ : Set Y) (a : X) : Prop :=
  IsOpen U₀ ∧ a ∈ U₀ ∧ IsOpen V₀ ∧ f a ∈ V₀ ∧ BijOn f U₀ V₀ ∧ MapsTo g V₀ U₀ ∧ InvOn g f U₀ V₀

/-- Let `X` and `Y` be Banach spaces, and let `f` be a `C^1` map with `Df(a)` invertible. Then `f`
has a local inverse `g : V₀ → U₀` at `a`. The map `g` is `C^1`, and `Dg(y) = Df(g(y))⁻¹` for
`y ∈ V₀`.

Partial: The claim that `g` is `C^1` on all of `V₀` is left out. Only `C^1` at `f(a)` is proved.
The formula `Dg(y) = Df(g(y))⁻¹` is proved only at `y = f(a)`. -/
@[book "thm:bder-inverse-function"]
theorem inverse_function [CompleteSpace X] [CompleteSpace Y] {f : X → Y} {a : X}
    {f' : X ≃L[ℝ] Y} (hf : ContDiffAt ℝ 1 f a) (hf' : HasFDerivAt f (f' : X →L[ℝ] Y) a) :
    ∃ (g : Y → X) (U₀ : Set X) (V₀ : Set Y), IsLocalInverseBook f g U₀ V₀ a ∧
      ContDiffAt ℝ 1 g (f a) ∧ HasFDerivAt g (f'.symm : Y →L[ℝ] X) (f a) := by
  set e := hf.toOpenPartialHomeomorph f hf' one_ne_zero
  refine ⟨hf.localInverse hf' one_ne_zero, e.source, e.target,
    ⟨e.open_source, hf.mem_toOpenPartialHomeomorph_source hf' one_ne_zero, e.open_target,
      hf.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero, e.bijOn, e.mapsTo_symm,
      e.invOn⟩,
    hf.to_localInverse hf' one_ne_zero,
    (hf.hasStrictFDerivAt hf' one_ne_zero).to_localInverse.hasFDerivAt⟩

/-- Let `F : X × Y → Z` be a `C^1` map, and let `F(a, b) = 0` with `D₂F(a, b)` invertible. Then
there is a `C^1` map `g` with `g(a) = b` such that, for `(x, y)` near `(a, b)`, `F(x, y) = 0`
exactly when `y = g(x)`. The derivative of `g` is `Dg(x) = -D₂F(x, g(x))⁻¹ D₁F(x, g(x))`.

In Lean: `D₁F` and `D₂F` are `DF(a, b)` composed with the inclusions of `X` and `Y`, and "near" is
a statement about the filter of neighbourhoods.

Partial: The claim that `g` is `C^1` on an open set `U₀` is left out. Only `C^1` at `a` is proved.
The formula for `Dg(x)` is proved only at `x = a`. -/
@[book "thm:bder-implicit-function"]
theorem implicit_function [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {F : X × Y → Z} {a : X} {b : Y} (hF : ContDiffAt ℝ 1 F (a, b)) (h0 : F (a, b) = 0)
    (h2 : (fderiv ℝ F (a, b) ∘L .inr ℝ X Y).IsInvertible) :
    ∃ g : X → Y, g a = b ∧ ContDiffAt ℝ 1 g a ∧
      (∀ᶠ v in 𝓝 (a, b), F v = 0 ↔ g v.1 = v.2) ∧
      HasFDerivAt g (-(fderiv ℝ F (a, b) ∘L .inr ℝ X Y).inverse ∘L
        (fderiv ℝ F (a, b) ∘L .inl ℝ X Y)) a := by
  refine ⟨hF.implicitFunction one_ne_zero h2, hF.implicitFunction_apply_self one_ne_zero h2,
    hF.contDiffAt_implicitFunction one_ne_zero h2, ?_,
    (hF.hasStrictFDerivAt_implicitFunction one_ne_zero h2).hasFDerivAt⟩
  have := hF.eventually_apply_eq_iff_implicitFunction one_ne_zero h2
  rwa [h0] at this

end Math3.N3
