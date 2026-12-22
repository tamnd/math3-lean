/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# C1 Chapter 10: One-Step Methods

The statements of Chapter 10 of C1 Numerical Analysis for the problem `y' = f(t, y)`,
`y(t₀) = y₀`, with values in a real normed space `E`: one-step methods, the local truncation
error, consistency and order, the discrete Gronwall lemma and the convergence of one-step
methods, Taylor methods, Runge-Kutta methods, the error estimate of an embedded pair, the
implicit Euler and trapezoidal methods, and the solution of the implicit equation by fixed point
iteration.

These statements are not stated here: consistency and order one
`prop:osm-consistent-order-one`, the order of Taylor methods `prop:osm-taylor-order`, the order
conditions `thm:osm-order-conditions`, the order of the classical method `thm:osm-rk4-order`,
the Butcher barriers `prop:osm-butcher-barrier`, and the orders of the implicit methods
`thm:osm-trapezoid-order`.
-/

namespace Math3.C1

open Finset Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### One-step methods and their errors -/

/-- A one-step method (`def:osm-one-step`) with the increment function `Φ(t, y; h)`:
`y_{n+1} = y_n + h Φ(t_n, y_n; h)` with `t_n = t₀ + n h`. -/
@[book "def:osm-one-step"]
noncomputable def osmOneStep (Φ : ℝ → E → ℝ → E) (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => osmOneStep Φ t₀ h y₀ n + h • Φ (t₀ + n * h) (osmOneStep Φ t₀ h y₀ n) h

/-- The local truncation error (`def:osm-local-error`) at step `n + 1` of the solution `y`:
`τ_{n+1} = y(t_{n+1}) - y(t_n) - h Φ(t_n, y(t_n); h)`. -/
@[book "def:osm-local-error"]
noncomputable def osmLocalError (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t₀ h : ℝ) (n : ℕ) : E :=
  y (t₀ + (n + 1) * h) - y (t₀ + n * h) - h • Φ (t₀ + n * h) (y (t₀ + n * h)) h

/-- The global error `e_n = y(t_n) - y_n`. -/
noncomputable def osmGlobalError (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t₀ h : ℝ) (y₀ : E) (n : ℕ) :
    E :=
  y (t₀ + n * h) - osmOneStep Φ t₀ h y₀ n

/-- A consistent method (`def:osm-consistent`): `Φ(t, y; h) → f(t, y)` as `h → 0⁺`. -/
@[book "def:osm-consistent"]
def OsmConsistent (Φ : ℝ → E → ℝ → E) (f : ℝ → E → E) : Prop :=
  ∀ t y, Tendsto (fun h => Φ t y h) (𝓝[>] 0) (𝓝 (f t y))

/-- The order of a method (`def:osm-order`) on the solution `y` up to the time `T`: there are
`C` and `h₀ > 0` with `‖τ_{n+1}‖ ≤ C h^{p+1}` for `0 < h ≤ h₀` and `t_{n+1} ≤ T`. The method has
order `p` if this holds for the solution of each problem with a smooth enough `f`. -/
@[book "def:osm-order"]
def OsmHasOrder (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t₀ T : ℝ) (p : ℕ) : Prop :=
  ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ n : ℕ, t₀ + (n + 1) * h ≤ T →
    ‖osmLocalError Φ y t₀ h n‖ ≤ C * h ^ (p + 1)

/-! ### Gronwall and convergence -/

/-- The recursion `a_{k+1} ≤ (1 + x) a_k + δ` for `k < N` gives
`a_n ≤ (1 + x)^n a_0 + (δ / x) ((1 + x)^n - 1)` for `n ≤ N`. -/
theorem osm_gronwall_pow {a : ℕ → ℝ} {x δ : ℝ} (hx : 0 < x) {N : ℕ}
    (ha : ∀ k < N, a (k + 1) ≤ (1 + x) * a k + δ) :
    ∀ n ≤ N, a n ≤ (1 + x) ^ n * a 0 + δ / x * ((1 + x) ^ n - 1) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ha n (by omega)
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ 1 + x)
    have hq : δ / x * x = δ := div_mul_cancel₀ δ hx.ne'
    have e : (1 + x) * ((1 + x) ^ n * a 0 + δ / x * ((1 + x) ^ n - 1)) + δ =
        (1 + x) ^ (n + 1) * a 0 + δ / x * ((1 + x) ^ (n + 1) - 1) := by
      linear_combination -hq
    linarith

/-- The recursion `a_{k+1} ≤ (1 + x) a_k + δ` for `k < N`, with `x > 0`, `a_0 ≥ 0` and `δ ≥ 0`,
gives `a_N ≤ e^{N x} a_0 + (δ / x) (e^{N x} - 1)`. -/
theorem osm_gronwall_le {a : ℕ → ℝ} {x δ : ℝ} (hx : 0 < x) (ha0 : 0 ≤ a 0) (hδ : 0 ≤ δ)
    {N : ℕ} (ha : ∀ k < N, a (k + 1) ≤ (1 + x) * a k + δ) :
    a N ≤ Real.exp (N * x) * a 0 + δ / x * (Real.exp (N * x) - 1) := by
  have h1 := osm_gronwall_pow hx ha N le_rfl
  have hP : (1 + x) ^ N ≤ Real.exp (N * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
  have h2 : (1 + x) ^ N * a 0 ≤ Real.exp (N * x) * a 0 := mul_le_mul_of_nonneg_right hP ha0
  have h3 : δ / x * ((1 + x) ^ N - 1) ≤ δ / x * (Real.exp (N * x) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ hx.le)
  linarith

/-- The discrete Gronwall lemma (`lem:osm-discrete-gronwall`): if `a_n ≥ 0`, `h, Λ > 0`,
`δ ≥ 0` and `a_{n+1} ≤ (1 + h Λ) a_n + δ` for all `n`, then
`a_n ≤ e^{n h Λ} a_0 + (δ / (h Λ)) (e^{n h Λ} - 1)`. -/
@[book "lem:osm-discrete-gronwall"]
theorem osm_discrete_gronwall {a : ℕ → ℝ} {h Λ δ : ℝ} (ha0 : ∀ n, 0 ≤ a n) (hh : 0 < h)
    (hΛ : 0 < Λ) (hδ : 0 ≤ δ) (ha : ∀ n, a (n + 1) ≤ (1 + h * Λ) * a n + δ) (n : ℕ) :
    a n ≤ Real.exp (n * h * Λ) * a 0 + δ / (h * Λ) * (Real.exp (n * h * Λ) - 1) := by
  have h1 := osm_gronwall_le (N := n) (mul_pos hh hΛ) (ha0 0) hδ fun k _ => ha k
  rw [← mul_assoc] at h1
  exact h1

/-- The convergence of one-step methods (`thm:osm-convergence`): if `‖τ_{n+1}‖ ≤ C h^{p+1}`
while `t_{n+1} ≤ T`, and `Φ` is Lipschitz in `y` with the constant `Λ` on `[t₀, T]`, then for
`t_n ≤ T`, `‖y(t_n) - y_n‖ ≤ e^{Λ (t_n - t₀)} ‖y(t₀) - y₀‖ + (C h^p / Λ) (e^{Λ (t_n - t₀)} - 1)`. -/
@[book "thm:osm-convergence"]
theorem osm_convergence {Φ : ℝ → E → ℝ → E} {y : ℝ → E} {t₀ T h Λ C : ℝ} {p : ℕ} {y₀ : E}
    (hh : 0 < h) (hΛ : 0 < Λ) (hC : 0 ≤ C)
    (hτ : ∀ n : ℕ, t₀ + (n + 1) * h ≤ T → ‖osmLocalError Φ y t₀ h n‖ ≤ C * h ^ (p + 1))
    (hL : ∀ t, t₀ ≤ t → t ≤ T → ∀ u w, ‖Φ t u h - Φ t w h‖ ≤ Λ * ‖u - w‖)
    (n : ℕ) (hn : t₀ + n * h ≤ T) :
    ‖y (t₀ + n * h) - osmOneStep Φ t₀ h y₀ n‖ ≤
      Real.exp (Λ * (t₀ + n * h - t₀)) * ‖y t₀ - y₀‖ +
        C * h ^ p / Λ * (Real.exp (Λ * (t₀ + n * h - t₀)) - 1) := by
  have step : ∀ k < n, ‖y (t₀ + ((k + 1 : ℕ) : ℝ) * h) - osmOneStep Φ t₀ h y₀ (k + 1)‖ ≤
      (1 + h * Λ) * ‖y (t₀ + k * h) - osmOneStep Φ t₀ h y₀ k‖ + C * h ^ (p + 1) := by
    intro k hk
    have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
    have hk1 : t₀ + (k + 1) * h ≤ T := by
      have := mul_le_mul_of_nonneg_right hkn hh.le
      linarith
    have hk0 : t₀ ≤ t₀ + k * h := by
      have : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    have hkT : t₀ + k * h ≤ T := by linarith
    have e : y (t₀ + ((k + 1 : ℕ) : ℝ) * h) - osmOneStep Φ t₀ h y₀ (k + 1) =
        (y (t₀ + k * h) - osmOneStep Φ t₀ h y₀ k) +
          h • (Φ (t₀ + k * h) (y (t₀ + k * h)) h - Φ (t₀ + k * h) (osmOneStep Φ t₀ h y₀ k) h) +
          osmLocalError Φ y t₀ h k := by
      rw [osmLocalError, Nat.cast_succ]
      change _ - (osmOneStep Φ t₀ h y₀ k + h • Φ (t₀ + k * h) (osmOneStep Φ t₀ h y₀ k) h) = _
      rw [smul_sub]
      abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    have h3 := add_le_add (add_le_add (le_refl ‖y (t₀ + k * h) - osmOneStep Φ t₀ h y₀ k‖)
      (mul_le_mul_of_nonneg_left (hL _ hk0 hkT (y (t₀ + k * h)) (osmOneStep Φ t₀ h y₀ k))
        hh.le)) (hτ k hk1)
    linarith
  have g := osm_gronwall_le (a := fun k : ℕ => ‖y (t₀ + k * h) - osmOneStep Φ t₀ h y₀ k‖)
    (mul_pos hh hΛ) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hh.le _)) step
  have e1 : (n : ℝ) * (h * Λ) = Λ * (t₀ + n * h - t₀) := by ring
  have e2 : C * h ^ (p + 1) / (h * Λ) = C * h ^ p / Λ := by
    rw [div_eq_div_iff (mul_pos hh hΛ).ne' hΛ.ne']
    ring
  simp only [Nat.cast_zero, zero_mul, add_zero, osmOneStep] at g
  rw [e1, e2] at g
  exact g

/-! ### Taylor and Runge-Kutta methods -/

/-- The Taylor method of order `p` (`def:osm-taylor`), from the total derivatives
`F k = f^{[k]}` of `f`: `Φ(t, y; h) = ∑_{k=1}^{p} h^{k-1} / k! f^{[k-1]}(t, y)`. -/
@[book "def:osm-taylor"]
noncomputable def osmTaylor (F : ℕ → ℝ → E → E) (p : ℕ) (t : ℝ) (y : E) (h : ℝ) : E :=
  ∑ k ∈ range p, (h ^ k / ((k + 1).factorial : ℝ)) • F k t y

/-- A Runge-Kutta step (`def:osm-runge-kutta`) with `s` stages and the coefficients `A`, `b` and
`c`: there are slopes `k_i = f(t_n + c_i h, y_n + h ∑_j a_{ij} k_j)`, and
`y_{n+1} = y_n + h ∑_i b_i k_i`. -/
@[book "def:osm-runge-kutta"]
def OsmRungeKutta {s : ℕ} (A : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ)
    (y ynext : E) : Prop :=
  ∃ k : Fin s → E, (∀ i, k i = f (t + c i * h) (y + h • ∑ j, A i j • k j)) ∧
    ynext = y + h • ∑ i, b i • k i

/-- A Runge-Kutta method is explicit if `a_{ij} = 0` for `j ≥ i`. -/
def OsmRkExplicit {s : ℕ} (A : Fin s → Fin s → ℝ) : Prop :=
  ∀ i j, i ≤ j → A i j = 0

omit [NormedSpace ℝ E] in
/-- The error estimate of an embedded pair (`thm:osm-embedded-estimate`): let `y_{n+1}` and
`ŷ_{n+1}` come from the same `y_n = y(t_n)`, and let the method of order `p` have the local error
`‖y(t_{n+1}) - y_{n+1}‖ ≤ C h^{p+1}`. Then `y_{n+1} - ŷ_{n+1}` differs from the local error
`τ̂_{n+1} = y(t_{n+1}) - ŷ_{n+1}` of the other method by at most `C h^{p+1}`. -/
@[book "thm:osm-embedded-estimate"]
theorem osm_embedded_estimate {yt y₁ ŷ₁ : E} {C h : ℝ} {p : ℕ} (hy : ‖yt - y₁‖ ≤ C * h ^ (p + 1)) :
    ‖(y₁ - ŷ₁) - (yt - ŷ₁)‖ ≤ C * h ^ (p + 1) := by
  have e : (y₁ - ŷ₁) - (yt - ŷ₁) = -(yt - y₁) := by abel
  rw [e, norm_neg]
  exact hy

/-! ### Implicit methods -/

/-- The implicit Euler method and the trapezoidal method (`def:osm-implicit-euler`), as the
`θ`-method `y_{n+1} = y_n + h ((1 - θ) f(t_n, y_n) + θ f(t_{n+1}, y_{n+1}))`: `θ = 1` is the
implicit Euler method and `θ = 1/2` is the trapezoidal method. The value `y_{n+1}` is a solution
of this equation. -/
@[book "def:osm-implicit-euler"]
def OsmThetaStep (θ : ℝ) (f : ℝ → E → E) (t h : ℝ) (y ynext : E) : Prop :=
  ynext = y + h • ((1 - θ) • f t y + θ • f (t + h) ynext)

/-- The implicit equation has a solution (`prop:osm-implicit-solvable`): if `f(t_{n+1}, ·)` is
Lipschitz with the constant `L`, `θ ≥ 0` and `θ h L < 1`, then `z = y_n + h θ f(t_{n+1}, z) + g`
has exactly one solution, and the fixed point iteration converges to it from any start, with
`‖z^{(k)} - z‖ ≤ (θ h L)^k ‖z^{(0)} - z‖`. -/
@[book "prop:osm-implicit-solvable"]
theorem osm_implicit_solvable [CompleteSpace E] {f : ℝ → E → E} {L h θ t : ℝ} (hL0 : 0 ≤ L)
    (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hf : ∀ u w, ‖f t u - f t w‖ ≤ L * ‖u - w‖) (hc : θ * h * L < 1)
    (yn g : E) :
    (∃! z, z = yn + (h * θ) • f t z + g) ∧
      ∀ z, z = yn + (h * θ) • f t z + g → ∀ (z₀ : E) (k : ℕ),
        ‖(fun w => yn + (h * θ) • f t w + g)^[k] z₀ - z‖ ≤ (θ * h * L) ^ k * ‖z₀ - z‖ := by
  set G : E → E := fun w => yn + (h * θ) • f t w + g
  have hK : 0 ≤ θ * h * L := mul_nonneg (mul_nonneg hθ hh) hL0
  have hG : ∀ u w, ‖G u - G w‖ ≤ θ * h * L * ‖u - w‖ := by
    intro u w
    have e : G u - G w = (h * θ) • (f t u - f t w) := by
      change (yn + (h * θ) • f t u + g) - (yn + (h * θ) • f t w + g) = _
      rw [smul_sub]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (mul_nonneg hh hθ)]
    calc h * θ * ‖f t u - f t w‖ ≤ h * θ * (L * ‖u - w‖) :=
          mul_le_mul_of_nonneg_left (hf u w) (mul_nonneg hh hθ)
      _ = θ * h * L * ‖u - w‖ := by ring
  have hiter : ∀ (k : ℕ) u w, ‖G^[k] u - G^[k] w‖ ≤ (θ * h * L) ^ k * ‖u - w‖ := by
    intro k
    induction k with
    | zero => intro u w; simp
    | succ k ih =>
      intro u w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ‖G (G^[k] u) - G (G^[k] w)‖ ≤ θ * h * L * ‖G^[k] u - G^[k] w‖ := hG _ _
        _ ≤ θ * h * L * ((θ * h * L) ^ k * ‖u - w‖) := mul_le_mul_of_nonneg_left (ih u w) hK
        _ = (θ * h * L) ^ (k + 1) * ‖u - w‖ := by ring
  have hfix : ∀ z, z = G z → ∀ (z₀ : E) (k : ℕ), ‖G^[k] z₀ - z‖ ≤ (θ * h * L) ^ k * ‖z₀ - z‖ := by
    intro z hz z₀ k
    have hk : G^[k] z = z := Function.iterate_fixed hz.symm k
    calc ‖G^[k] z₀ - z‖ = ‖G^[k] z₀ - G^[k] z‖ := by rw [hk]
      _ ≤ _ := hiter k z₀ z
  have hcon : ContractingWith ⟨θ * h * L, hK⟩ G :=
    ⟨NNReal.coe_lt_coe.mp hc, LipschitzWith.of_dist_le_mul fun u w => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hG u w⟩
  have hw : G (ContractingWith.fixedPoint G hcon) = ContractingWith.fixedPoint G hcon :=
    ContractingWith.fixedPoint_isFixedPt hcon
  refine ⟨⟨ContractingWith.fixedPoint G hcon, hw.symm, fun z' hz' => ?_⟩, hfix⟩
  have hz'' : G z' = z' := hz'.symm
  have h1 := hG z' (ContractingWith.fixedPoint G hcon)
  rw [hz'', hw] at h1
  have h2 : ‖z' - ContractingWith.fixedPoint G hcon‖ ≤ 0 := by
    nlinarith [norm_nonneg (z' - ContractingWith.fixedPoint G hcon)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

end Math3.C1
