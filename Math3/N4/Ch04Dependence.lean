/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N4 Chapter 4: Dependence on Data

The statements of Chapter 4 of N4 Ordinary Differential Equations. As in Chapter 3, the book works
in `ℝ^n`, and here `E` is a real normed space. A function that the book takes continuous on
`[a, b]` and integrates is here a function on `ℝ` that is continuous on `ℝ`; only its values on
`[a, b]` matter, and each continuous function on `[a, b]` has a continuous extension to `ℝ`.

A one-step method `y_{k+1} = y_k + h Φ(t_k, y_k, h)` has the increment function
`Φ : ℝ → E → ℝ → E`, and the times `t_k = t₀ + k h`.

These statements are not stated here: the integral form of the lemma of Gronwall `thm:dep-gronwall`,
the part of `thm:dep-continuous` for `t < t₀`, the continuity and the differentiability of the flow
(`lem:dep-near`, `prop:dep-flow-continuous`, `prop:dep-parameters`, `thm:dep-differentiable`,
`cor:dep-ck`, `cor:dep-parameter-derivative`), the theorem of Liouville and its consequences
(`lem:dep-det`, `thm:dep-liouville`, `prop:dep-volume`), the conditions for the order of a
Runge-Kutta method `prop:dep-rk4-order`, `def:dep-adaptive`, and the part of
`prop:dep-lorenz-bounded` on the bound of the solutions.
-/

namespace Math3.N4

open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The lemma of Gronwall -/

/-- A function that is continuous on `[a, b]` agrees on `[a, b]` with a function that is
continuous on `ℝ`. -/
theorem exists_continuous_eqOn_Icc {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) : ∃ v : ℝ → ℝ, Continuous v ∧ EqOn v u (Icc a b) :=
  ⟨fun s => u (projIcc a b hab s),
    hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s =>
      (projIcc a b hab s).2,
    fun s hs => by simp [projIcc_of_mem hab hs]⟩

/-- The affine Gronwall bound for a function `u` that is continuous on `ℝ`. The right side
`w(t) = C + ∫_a^t (L u + ε)` has the derivative `L u + ε ≤ L w + ε`, and
`le_gronwallBound_of_liminf_deriv_right_le` bounds `w`. -/
theorem gronwall_affine_of_continuous {u : ℝ → ℝ} {a b C L ε : ℝ} (hu : Continuous u)
    (hL : 0 < L)
    (h : ∀ t ∈ Icc a b, u t ≤ C + ∫ s in a..t, (L * u s + ε)) :
    ∀ t ∈ Icc a b,
      u t ≤ C * Real.exp (L * (t - a)) + ε / L * (Real.exp (L * (t - a)) - 1) := by
  have hc : Continuous fun s => L * u s + ε := by fun_prop
  have hw : ∀ t, HasDerivAt (fun t => C + ∫ s in a..t, (L * u s + ε)) (L * u t + ε) t :=
    fun t => ((hc.integral_hasStrictDerivAt a t).hasDerivAt).const_add C
  have key := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun t => C + ∫ s in a..t, (L * u s + ε)) (f' := fun t => L * u t + ε)
    (δ := C) (K := L) (ε := ε) (a := a) (b := b)
    (fun t _ => (hw t).continuousAt.continuousWithinAt)
    (fun x _ r hr => ((hw x).hasDerivWithinAt.liminf_right_slope_le hr).mono
      fun z hz => by simpa only [slope, vsub_eq_sub, smul_eq_mul] using hz)
    (by simp)
    (fun x hx => by
      have hux := h x (Ico_subset_Icc_self hx)
      nlinarith)
  intro t ht
  have hk := key t ht
  rw [gronwallBound_of_K_ne_0 hL.ne'] at hk
  exact (h t ht).trans hk

/-- Let `u` be continuous on `[a, b]`, let `C ≥ 0`, `L > 0` and `ε ≥ 0`, and let
`u(t) ≤ C + ∫_a^t (L u(s) + ε) ds` for all `t ∈ [a, b]`. Then
`u(t) ≤ C e^{L(t - a)} + (ε/L)(e^{L(t - a)} - 1)` for all `t ∈ [a, b]`.

In Lean: the conditions `C ≥ 0` and `ε ≥ 0` are not needed. The proof extends `u` from `[a, b]`
to a continuous function on `ℝ` and uses `gronwall_affine_of_continuous`. -/
@[book "cor:dep-gronwall-affine"]
theorem gronwall_affine_book {u : ℝ → ℝ} {a b C L ε : ℝ} (hu : ContinuousOn u (Icc a b))
    (hL : 0 < L) (h : ∀ t ∈ Icc a b, u t ≤ C + ∫ s in a..t, (L * u s + ε)) :
    ∀ t ∈ Icc a b,
      u t ≤ C * Real.exp (L * (t - a)) + ε / L * (Real.exp (L * (t - a)) - 1) := by
  intro t ht
  obtain ⟨v, hvc, hvu⟩ := exists_continuous_eqOn_Icc (ht.1.trans ht.2) hu
  have hint : ∀ t ∈ Icc a b, ∫ s in a..t, (L * v s + ε) = ∫ s in a..t, (L * u s + ε) :=
    fun t ht => intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp only [hvu ⟨hs.1, hs.2.trans ht.2⟩]
  have hk := gronwall_affine_of_continuous hvc hL
    (fun t ht => by rw [hvu ht, hint t ht]; exact h t ht) t ht
  rwa [hvu ht] at hk

/-- The differential Gronwall bound for a function `β` that is continuous on `ℝ`. The function
`u(t) exp(-∫_a^t β)` has a derivative `≤ 0` on `(a, b)`, so it decreases on `[a, b]` by
`antitoneOn_of_deriv_nonpos`. -/
theorem gronwall_differential_of_continuous {u u' β : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hβ : Continuous β)
    (h : ∀ t ∈ Ioo a b, u' t ≤ β t * u t) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (∫ s in a..t, β s) := by
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in a..t, β s) (β t) t :=
    fun t => (hβ.integral_hasStrictDerivAt a t).hasDerivAt
  have hIc : Continuous fun t => ∫ s in a..t, β s :=
    continuous_iff_continuousAt.2 fun t => (hI t).continuousAt
  have hg : ∀ t ∈ Ioo a b, HasDerivAt (fun t => u t * Real.exp (-∫ s in a..t, β s))
      (u' t * Real.exp (-∫ s in a..t, β s) +
        u t * (Real.exp (-∫ s in a..t, β s) * -β t)) t :=
    fun t ht => (hu' t ht).mul (hI t).neg.exp
  have hanti : AntitoneOn (fun t => u t * Real.exp (-∫ s in a..t, β s)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact hu.mul (Real.continuous_exp.comp hIc.neg).continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hg t ht).deriv]
      have h1 := h t ht
      have he := Real.exp_pos (-∫ s in a..t, β s)
      have h2 : (u' t - β t * u t) * Real.exp (-∫ s in a..t, β s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
      nlinarith
  intro t ht
  have hg' := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hg'
  have he := Real.exp_pos (∫ s in a..t, β s)
  calc u t = u t * Real.exp (-∫ s in a..t, β s) * Real.exp (∫ s in a..t, β s) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ u a * Real.exp (∫ s in a..t, β s) := mul_le_mul_of_nonneg_right hg' he.le

/-- Let `u` be differentiable on `[a, b]` with `u'(t) ≤ β(t) u(t)`, where `β` is continuous of
any sign. Then `u(t) ≤ u(a) exp(∫_a^t β)` on `[a, b]`.

In Lean: `u` is continuous on `[a, b]` and differentiable on `(a, b)`, and `β` is continuous on
`[a, b]`. The proof extends `β` to a continuous function on `ℝ` and uses
`gronwall_differential_of_continuous`. -/
@[book "prop:dep-gronwall-differential"]
theorem gronwall_differential_book {u u' β : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hβ : ContinuousOn β (Icc a b))
    (h : ∀ t ∈ Ioo a b, u' t ≤ β t * u t) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (∫ s in a..t, β s) := by
  intro t ht
  obtain ⟨γ, hγc, hγβ⟩ := exists_continuous_eqOn_Icc (ht.1.trans ht.2) hβ
  have hk := gronwall_differential_of_continuous hu hu' hγc
    (fun s hs => by rw [hγβ (Ioo_subset_Icc_self hs)]; exact h s hs) t ht
  have hI : ∫ s in a..t, γ s = ∫ s in a..t, β s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact hγβ ⟨hs.1, hs.2.trans ht.2⟩
  rwa [hI] at hk

/-! ### Continuous dependence -/

/-- Let `x, y : J → ℝ^n` solve `x' = f(t, x)` and `y' = g(t, y)`, let `D` contain the graphs of
`x` and `y`, and let `L > 0` and `ε ≥ 0` be numbers with `‖f(t, u) - f(t, v)‖ ≤ L ‖u - v‖` and
`‖f(t, v) - g(t, v)‖ ≤ ε` for all `(t, u), (t, v) ∈ D`. Then for all `t ∈ J`,
`‖x(t) - y(t)‖ ≤ ‖x(t₀) - y(t₀)‖ e^{L|t - t₀|} + (ε/L)(e^{L|t - t₀|} - 1)`.

In Lean: the part for `t ≥ t₀`, on `J = [t₀, b]`, through
`dist_le_of_approx_trajectories_ODE_of_mem`. The solutions are continuous on `[t₀, b]` and have
their derivatives within `[t, ∞)` at each `t ∈ [t₀, b)`.

Partial: The bound for the times `t < t₀` is left out. -/
@[book "thm:dep-continuous"]
theorem continuous_dependence_book {f g : ℝ → E → E} {x y : ℝ → E} {t₀ b L ε : ℝ}
    {D : Set (ℝ × E)} (hL : 0 < L)
    (hx : ContinuousOn x (Icc t₀ b))
    (hx' : ∀ t ∈ Ico t₀ b, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc t₀ b))
    (hy' : ∀ t ∈ Ico t₀ b, HasDerivWithinAt y (g t (y t)) (Ici t) t)
    (hxD : ∀ t ∈ Ico t₀ b, (t, x t) ∈ D) (hyD : ∀ t ∈ Ico t₀ b, (t, y t) ∈ D)
    (hlip : ∀ t u v, (t, u) ∈ D → (t, v) ∈ D → ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hfg : ∀ t v, (t, v) ∈ D → ‖f t v - g t v‖ ≤ ε) :
    ∀ t ∈ Icc t₀ b, ‖x t - y t‖ ≤
      ‖x t₀ - y t₀‖ * Real.exp (L * (t - t₀)) + ε / L * (Real.exp (L * (t - t₀)) - 1) := by
  have hK : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL.le
  have h := dist_le_of_approx_trajectories_ODE_of_mem (v := f) (s := fun t => {z | (t, z) ∈ D})
    (K := L.toNNReal) (εf := 0) (εg := ε) (δ := ‖x t₀ - y t₀‖)
    (fun t _ => LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [dist_eq_norm, dist_eq_norm, hK]
      exact hlip t u v hu hv)
    hx hx' (fun t _ => by simp) hxD hy hy'
    (fun t ht => by
      rw [dist_eq_norm, norm_sub_rev]
      exact hfg t (y t) (hyD t ht))
    hyD (by rw [dist_eq_norm])
  intro t ht
  have ht' := h t ht
  rw [hK, gronwallBound_of_K_ne_0 hL.ne', zero_add, dist_eq_norm] at ht'
  exact ht'

/-- Let `D_x f` be continuous on `U`, and let `x` be a solution of `x' = f(t, x)` on an open
interval `J` with `t₀ ∈ J`. The linear system `X' = A(t) X`, `A(t) = D_x f(t, x(t))`,
`X(t₀) = I`, for an `n × n` matrix `X(t)`, is the variational equation along `x`.

In Lean: a predicate for a solution `X` of the variational equation on `J`. The matrices are the
continuous linear maps of `E`, the product is the composition, and `Df t v` is the derivative
`D_x f(t, v)`. -/
@[book "def:dep-variational"]
def IsVariationalSolBook (Df : ℝ → E → E →L[ℝ] E) (x : ℝ → E) (t₀ : ℝ) (X : ℝ → E →L[ℝ] E)
    (J : Set ℝ) : Prop :=
  X t₀ = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ J, HasDerivAt X ((Df t (x t)).comp (X t)) t

/-! ### One-step methods -/

/-- The increment function `Φ` of a one-step method satisfies a Lipschitz condition with the
constant `Λ` if `‖Φ(t, u, h) - Φ(t, v, h)‖ ≤ Λ ‖u - v‖` for all `t ∈ [t₀, T]`, all `u, v` and all
`h ∈ (0, h₀]`. -/
@[book "def:dep-increment"]
def IsLipschitzIncrementBook (Φ : ℝ → E → ℝ → E) (t₀ T h₀ Λ : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ T, ∀ u v : E, ∀ h ∈ Ioc 0 h₀, ‖Φ t u h - Φ t v h‖ ≤ Λ * ‖u - v‖

/-- The local error of the method at the time `t` with the step `h` is
`τ(t, h) = x(t + h) - x(t) - h Φ(t, x(t), h)`. -/
def localErrorBook (Φ : ℝ → E → ℝ → E) (x : ℝ → E) (t h : ℝ) : E :=
  x (t + h) - x t - h • Φ t (x t) h

/-- The method has the order `p` if for each `f` of class `C^p` there are numbers `C` and `h₀ > 0`
with `‖τ(t, h)‖ ≤ C h^{p+1}` for all `t ∈ [t₀, T - h]` and `h ∈ (0, h₀]`.

In Lean: the bound of the local error along one solution `x`.

Partial: The bound is for one field and one solution, and the condition that it holds for each field
`f` of class `C^p` is left out. -/
def HasLocalErrorOrderBook (Φ : ℝ → E → ℝ → E) (x : ℝ → E) (t₀ T : ℝ) (p : ℕ) : Prop :=
  ∃ C h₀ : ℝ, 0 < h₀ ∧
    ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc t₀ (T - h), ‖localErrorBook Φ x t h‖ ≤ C * h ^ (p + 1)

/-- The discrete lemma of Gronwall for the first `N` steps. -/
theorem discrete_gronwall_le_book {e : ℕ → ℝ} {a b : ℝ} {N : ℕ} (ha : 0 < a) (hb : 0 ≤ b)
    (he₀ : 0 ≤ e 0) (he : ∀ k < N, e (k + 1) ≤ (1 + a) * e k + b) :
    ∀ k ≤ N, e k ≤ Real.exp (k * a) * e 0 + b / a * (Real.exp (k * a) - 1) := by
  have step : ∀ k ≤ N, e k ≤ (1 + a) ^ k * e 0 + b / a * ((1 + a) ^ k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := he k (by omega)
      calc e (k + 1) ≤ (1 + a) * e k + b := h2
        _ ≤ (1 + a) * ((1 + a) ^ k * e 0 + b / a * ((1 + a) ^ k - 1)) + b := by nlinarith
        _ = (1 + a) ^ (k + 1) * e 0 + b / a * ((1 + a) ^ (k + 1) - 1) := by
          field_simp
          ring
  intro k hk
  have hpow : (1 + a) ^ k ≤ Real.exp (k * a) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  have h1 := step k hk
  nlinarith [mul_le_mul_of_nonneg_right hpow he₀, mul_le_mul_of_nonneg_left hpow hba]

/-- Let `e₀, e₁, ...` be numbers with `e_{k+1} ≤ (1 + a) e_k + b` for all `k`, where `a > 0` and
`b ≥ 0`. Then `e_k ≤ e^{ka} e₀ + (b/a)(e^{ka} - 1)` when `e₀ ≥ 0`. -/
@[book "prop:dep-discrete-gronwall"]
theorem discrete_gronwall_book {e : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he₀ : 0 ≤ e 0)
    (he : ∀ k, e (k + 1) ≤ (1 + a) * e k + b) (k : ℕ) :
    e k ≤ Real.exp (k * a) * e 0 + b / a * (Real.exp (k * a) - 1) :=
  discrete_gronwall_le_book (N := k) ha hb he₀ (fun j _ => he j) k le_rfl

/-- Let the method `y_{k+1} = y_k + h Φ(t_k, y_k, h)` have an increment function with the
Lipschitz constant `Λ` and a local error with `‖τ(t, h)‖ ≤ C h^{p+1}` along the solution `x`.
Then for all `k ≤ N`,
`‖y_k - x(t_k)‖ ≤ e^{Λ(t_k - t₀)} ‖y₀ - x(t₀)‖ + (C h^p / Λ)(e^{Λ(t_k - t₀)} - 1)`.

In Lean: the step `h > 0` is fixed, `t_k = t₀ + k h`, and the Lipschitz condition and the bound
of the local error are asked at the times `t_k` with `k < N`. The constant `Λ` is positive. The
error `e_k = ‖y_k - x(t_k)‖` satisfies `e_{k+1} ≤ (1 + hΛ) e_k + C h^{p+1}`, and the discrete lemma
of Gronwall gives the bound. -/
@[book "thm:dep-global-error"]
theorem global_error_book {Φ : ℝ → E → ℝ → E} {x : ℝ → E} {y : ℕ → E} {t₀ h Λ C : ℝ} {p N : ℕ}
    (hh : 0 < h) (hΛ : 0 < Λ) (hC : 0 ≤ C)
    (hy : ∀ k < N, y (k + 1) = y k + h • Φ (t₀ + k * h) (y k) h)
    (hlip : ∀ k < N, ∀ u v, ‖Φ (t₀ + k * h) u h - Φ (t₀ + k * h) v h‖ ≤ Λ * ‖u - v‖)
    (hτ : ∀ k < N, ‖localErrorBook Φ x (t₀ + k * h) h‖ ≤ C * h ^ (p + 1)) :
    ∀ k ≤ N, ‖y k - x (t₀ + k * h)‖ ≤ Real.exp (Λ * (t₀ + k * h - t₀)) * ‖y 0 - x t₀‖ +
      C * h ^ p / Λ * (Real.exp (Λ * (t₀ + k * h - t₀)) - 1) := by
  have hrec : ∀ k < N, ‖y (k + 1) - x (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤
      (1 + h * Λ) * ‖y k - x (t₀ + k * h)‖ + C * h ^ (p + 1) := by
    intro k hk
    set tk := t₀ + k * h
    have ht : t₀ + ((k + 1 : ℕ) : ℝ) * h = tk + h := by
      simp only [tk]
      push_cast
      ring
    have hid : y (k + 1) - x (t₀ + ((k + 1 : ℕ) : ℝ) * h) = (y k - x tk) +
        h • (Φ tk (y k) h - Φ tk (x tk) h) - localErrorBook Φ x tk h := by
      rw [ht, hy k hk]
      simp only [localErrorBook, smul_sub]
      abel
    rw [hid]
    calc ‖(y k - x tk) + h • (Φ tk (y k) h - Φ tk (x tk) h) - localErrorBook Φ x tk h‖
        ≤ ‖y k - x tk‖ + ‖h • (Φ tk (y k) h - Φ tk (x tk) h)‖ + ‖localErrorBook Φ x tk h‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖y k - x tk‖ + h * (Λ * ‖y k - x tk‖) + C * h ^ (p + 1) := by
          rw [norm_smul, Real.norm_of_nonneg hh.le]
          gcongr
          · exact hlip k hk _ _
          · exact hτ k hk
      _ = (1 + h * Λ) * ‖y k - x tk‖ + C * h ^ (p + 1) := by ring
  have hd := discrete_gronwall_le_book (e := fun k => ‖y k - x (t₀ + k * h)‖) (a := h * Λ)
    (b := C * h ^ (p + 1)) (N := N) (by positivity) (by positivity) (norm_nonneg _) hrec
  intro k hk
  have hk' := hd k hk
  simp only [Nat.cast_zero, zero_mul, add_zero] at hk'
  have h1 : Λ * (t₀ + k * h - t₀) = k * (h * Λ) := by ring
  have h2 : C * h ^ p / Λ = C * h ^ (p + 1) / (h * Λ) := by
    field_simp
    ring
  rw [h1, h2]
  exact hk'

/-! ### The Lorenz equations -/

/-- Let `V(x, y, z) = x^2 + y^2 + (z - σ - ρ)^2`. Along each solution of the Lorenz equations
`x' = σ(y - x)`, `y' = x(ρ - z) - y`, `z' = xy - βz`,
`dV/dt = -2(σx^2 + y^2 + βz^2 - β(σ + ρ)z)`.

In Lean: the first part of the proposition, at one time `t`.

Partial: The bound `V(x(t)) ≤ max(V(x(0)), M)`, and with it that each solution exists for all
`t ≥ 0` and stays bounded, is left out. -/
theorem lorenz_deriv_book {σ ρ β : ℝ} {x y z : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (σ * (y t - x t)) t) (hy : HasDerivAt y (x t * (ρ - z t) - y t) t)
    (hz : HasDerivAt z (x t * y t - β * z t) t) :
    HasDerivAt (fun s => x s ^ 2 + y s ^ 2 + (z s - σ - ρ) ^ 2)
      (-2 * (σ * x t ^ 2 + y t ^ 2 + β * z t ^ 2 - β * (σ + ρ) * z t)) t := by
  have hz' := (hz.sub_const σ).sub_const ρ
  have h := ((hx.mul hx).add (hy.mul hy)).add (hz'.mul hz')
  convert h using 1
  · funext s
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · ring

/-- Let `A` be an invariant set of a flow `φ` on which all solutions exist for `t ≥ 0`. The flow has
sensitive dependence on initial conditions on `A` if there is a `δ > 0` such that for each `ξ ∈ A`
and each `ε > 0` there are a point `η ∈ A` with `‖η - ξ‖ < ε` and a time `t ≥ 0` with
`‖φ_t(η) - φ_t(ξ)‖ ≥ δ`.

In Lean: the flow is a function `φ : ℝ → E → E`. The conditions on `A` are not part of the
definition. -/
@[book "def:dep-sensitive"]
def IsSensitiveBook (φ : ℝ → E → E) (A : Set E) : Prop :=
  ∃ δ > 0, ∀ ξ ∈ A, ∀ ε > 0, ∃ η ∈ A, ‖η - ξ‖ < ε ∧ ∃ t ≥ 0, δ ≤ ‖φ t η - φ t ξ‖

end Math3.N4
