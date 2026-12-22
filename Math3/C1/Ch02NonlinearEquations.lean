/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Math3.Core

/-!
# C1 Chapter 2: Nonlinear Equations

The statements of Chapter 2 of C1 Numerical Analysis. The methods are maps on real numbers or on
pairs of real numbers: one step of regula falsi `nleRegulaFalsi`, Aitken's value `nleAitken`,
Newton's map `nleNewton`, the secant method `nleSecant`, and Newton's method for systems
`nleNewtonSystem`, whose linear system is solved by the inverse of the derivative.

These statements are not stated here: the linear rate of regula falsi
`prop:nle-regula-falsi-linear`, the order of a fixed point iteration
`thm:nle-fixed-point-order`, the order of Steffensen's method `thm:nle-steffensen`, the local
convergence of Newton's method `thm:nle-newton-local`, the monotone convergence
`prop:nle-newton-convex`, the order of the secant method `thm:nle-secant-order`, and the local
convergence of Newton's method for systems `thm:nle-newton-system`. They need Taylor's theorem
with a remainder at each step.
-/

namespace Math3.C1

open Filter Topology

/-! ### Brackets -/

/-- The zero of the chord through `(a, f a)` and `(b, f b)`. -/
noncomputable def nleChord (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  b - f b * (b - a) / (f b - f a)

/-- One step of regula falsi on the bracket `(a, b)`: take the zero `x` of the chord, and replace
by `x` the end at which `f` has the sign of `f x`.

In Lean: the test for the sign is `0 < f x f a`. If `f x = 0`, the method stops, and the step
returns the bracket `(a, x)`. -/
@[book "def:nle-regula-falsi"]
noncomputable def nleRegulaFalsi (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < f (nleChord f ab.1 ab.2) * f ab.1 then (nleChord f ab.1 ab.2, ab.2)
  else (ab.1, nleChord f ab.1 ab.2)

/-- The zero of the chord lies in the bracket. -/
theorem nleChord_mem {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : f a * f b < 0) :
    nleChord f a b ∈ Set.Ioo a b := by
  have hd : f b - f a ≠ 0 := by
    intro h
    have : f b = f a := by linarith
    rw [this] at hf; nlinarith [sq_nonneg (f a)]
  have key : nleChord f a b = a + (b - a) * (-f a / (f b - f a)) := by
    have h1 : (f b - f a) / (f b - f a) = 1 := div_self hd
    unfold nleChord
    linear_combination (a - b) * h1
  rcases lt_or_gt_of_ne hd with h | h
  · have ha : 0 < f a := by nlinarith
    have hb : f b < 0 := by nlinarith
    have h1 : 0 < -f a / (f b - f a) := div_pos_of_neg_of_neg (by linarith) h
    have h2 : -f a / (f b - f a) < 1 := by rw [div_lt_one_of_neg h]; linarith
    rw [key]; constructor <;> nlinarith
  · have ha : f a < 0 := by nlinarith
    have hb : 0 < f b := by nlinarith
    have h1 : 0 < -f a / (f b - f a) := div_pos (by linarith) h
    have h2 : -f a / (f b - f a) < 1 := by rw [div_lt_one h]; linarith
    rw [key]; constructor <;> nlinarith

/-! ### Fixed point iteration -/

/-- **Superlinear convergence.** A sequence `x_n → p` with errors `e_n = x_n - p ≠ 0` converges
superlinearly if `e_{n+1} / e_n → 0`. -/
@[book "def:nle-superlinear"]
def NleSuperlinear (x : ℕ → ℝ) (p : ℝ) : Prop :=
  (∀ n, x n ≠ p) ∧ Tendsto x atTop (𝓝 p) ∧
    Tendsto (fun n => (x (n + 1) - p) / (x n - p)) atTop (𝓝 0)

/-- The asymptotic error constant `λ` of the order `q ≥ 1`: `|e_{n+1}| / |e_n| ^ q → λ` with
`0 < λ`, and `λ < 1` for `q = 1`. -/
def NleAsymptoticConstant (x : ℕ → ℝ) (p q l : ℝ) : Prop :=
  1 ≤ q ∧ (∀ n, x n ≠ p) ∧ Tendsto x atTop (𝓝 p) ∧
    Tendsto (fun n => |x (n + 1) - p| / |x n - p| ^ q) atTop (𝓝 l) ∧ 0 < l ∧ (q = 1 → l < 1)

/-- Aitken's value `x̂_n = x_n - (Δx_n)² / Δ²x_n`. -/
noncomputable def nleAitken (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n - (x (n + 1) - x n) ^ 2 / (x (n + 2) - 2 * x (n + 1) + x n)

/-- **Aitken's process accelerates.** Let `e_{n+1} = (C + δ_n) e_n` with `|C| < 1`, `δ_n → 0`
and `e_n ≠ 0`. Then `Δ²x_n ≠ 0` for large `n`, and `(x̂_n - p) / e_n → 0`. -/
@[book "prop:nle-aitken"]
theorem nle_aitken {x δ : ℕ → ℝ} {p C : ℝ} (hC : |C| < 1) (hδ : Tendsto δ atTop (𝓝 0))
    (he : ∀ n, x n - p ≠ 0) (hrec : ∀ n, x (n + 1) - p = (C + δ n) * (x n - p)) :
    (∀ᶠ n in atTop, x (n + 2) - 2 * x (n + 1) + x n ≠ 0) ∧
      Tendsto (fun n => (nleAitken x n - p) / (x n - p)) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun n => (C + δ (n + 1)) * (C + δ n) - 2 * (C + δ n) + 1 :=
    ⟨_, rfl⟩
  have hDlim : Tendsto D atTop (𝓝 ((C - 1) ^ 2)) := by
    have h1 : Tendsto (fun n => δ (n + 1)) atTop (𝓝 0) := hδ.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto D atTop (𝓝 ((C + 0) * (C + 0) - 2 * (C + 0) + 1)) := by
      rw [hD]
      exact (((tendsto_const_nhds.add h1).mul (tendsto_const_nhds.add hδ)).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hδ))).add tendsto_const_nhds
    convert h2 using 2
    ring
  have hC1 : (C - 1) ^ 2 ≠ 0 := by
    have : C < 1 := (abs_lt.mp hC).2
    exact pow_ne_zero 2 (by linarith)
  have hDev : ∀ᶠ n in atTop, D n ≠ 0 := hDlim.eventually_ne hC1
  have h2 : ∀ n, x (n + 2) - 2 * x (n + 1) + x n = (x n - p) * D n := by
    intro n
    have a := hrec n
    have b : x (n + 2) - p = (C + δ (n + 1)) * (x (n + 1) - p) := hrec (n + 1)
    rw [hD]
    linear_combination b + (C + δ (n + 1) - 2) * a
  refine ⟨hDev.mono fun n hn => by rw [h2]; exact mul_ne_zero (he n) hn, ?_⟩
  have hlim : Tendsto (fun n => 1 - (C - 1 + δ n) ^ 2 / D n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => 1 - (C - 1 + δ n) ^ 2 / D n) atTop
        (𝓝 (1 - (C - 1 + 0) ^ 2 / (C - 1) ^ 2)) :=
      tendsto_const_nhds.sub (((tendsto_const_nhds.add hδ).pow 2).div hDlim hC1)
    rwa [add_zero, div_self hC1, sub_self] at h3
  refine hlim.congr' (hDev.mono fun n hn => ?_)
  have hd1 : x (n + 1) - x n = (C - 1 + δ n) * (x n - p) := by linear_combination hrec n
  have hen := he n
  have e3 : ((C - 1 + δ n) * (x n - p)) ^ 2 / ((x n - p) * D n) =
      (C - 1 + δ n) ^ 2 / D n * (x n - p) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hen hn) hn]
    ring
  dsimp only
  rw [nleAitken, h2 n, hd1, e3, eq_div_iff hen]
  ring

/-! ### Newton's method -/

/-- Newton's map `N(x) = x - f(x) / f'(x)`. -/
noncomputable def nleNewton (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / deriv f x

/-- **Newton's method at a multiple root.** Let `f(x) = (x - p) ^ m h(x)` with `m ≥ 2`, `h`
continuously differentiable and `h(p) ≠ 0`. Then `(N(x) - p) / (x - p) → (m - 1) / m`, and the
modified map `N_m(x) = x - m f(x) / f'(x)` has `(N_m(x) - p) / (x - p)² → h'(p) / (m h(p))`.

In Lean: `h` is continuously differentiable on all of `ℝ`. -/
@[book "prop:nle-multiple-root"]
theorem nle_multiple_root {f h : ℝ → ℝ} {p : ℝ} {m : ℕ} (hm : 2 ≤ m) (hh : ContDiff ℝ 1 h)
    (hp : h p ≠ 0) (hf : ∀ x, f x = (x - p) ^ m * h x) :
    Tendsto (fun x => (nleNewton f x - p) / (x - p)) (𝓝[≠] p) (𝓝 (((m : ℝ) - 1) / m)) ∧
      Tendsto (fun x => (x - m * f x / deriv f x - p) / (x - p) ^ 2) (𝓝[≠] p)
        (𝓝 (deriv h p / (m * h p))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hc : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hhc : Continuous h := hh.continuous
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun x => ((k + 1 : ℕ) : ℝ) * h x + (x - p) * deriv h x :=
    ⟨_, rfl⟩
  have hAc : Continuous A := by rw [hA]; fun_prop
  have hAp : A p = ((k + 1 : ℕ) : ℝ) * h p := by simp only [hA, sub_self, zero_mul, add_zero]
  have hAlim : Tendsto A (𝓝[≠] p) (𝓝 (((k + 1 : ℕ) : ℝ) * h p)) := by
    rw [← hAp]; exact (hAc.tendsto p).mono_left nhdsWithin_le_nhds
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmh : ((k + 1 : ℕ) : ℝ) * h p ≠ 0 := mul_ne_zero hk hp
  have hAev : ∀ᶠ x in 𝓝[≠] p, A x ≠ 0 := hAlim.eventually_ne hmh
  have hne : ∀ᶠ x in 𝓝[≠] p, x - p ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx => sub_ne_zero.mpr hx
  have hder : ∀ x, deriv f x = (x - p) ^ k * A x := by
    intro x
    have h0 : HasDerivAt (fun y => y - p) 1 x := (hasDerivAt_sub_const_iff p).mpr (hasDerivAt_id' x)
    have h1 : HasDerivAt (fun y => (y - p) ^ (k + 1) * h y)
        (((k + 1 : ℕ) : ℝ) * (x - p) ^ (k + 1 - 1) * 1 * h x + (x - p) ^ (k + 1) * deriv h x) x :=
      (h0.fun_pow (k + 1)).mul (hd x).hasDerivAt
    rw [show f = fun y => (y - p) ^ (k + 1) * h y from funext hf, h1.deriv]
    simp only [hA, Nat.add_sub_cancel]
    push_cast
    ring
  have hq : ∀ x, x - p ≠ 0 → A x ≠ 0 → f x / deriv f x = (x - p) * h x / A x := by
    intro x hx hAx
    rw [hder, hf, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hx) hAx) hAx]
    ring
  constructor
  · have hlim : Tendsto (fun x => 1 - h x / A x) (𝓝[≠] p)
        (𝓝 (1 - h p / (((k + 1 : ℕ) : ℝ) * h p))) :=
      tendsto_const_nhds.sub (((hhc.tendsto p).mono_left nhdsWithin_le_nhds).div hAlim hmh)
    have hval : 1 - h p / (((k + 1 : ℕ) : ℝ) * h p) =
        (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [mul_comm, ← div_div, div_self hp, sub_div, div_self hk]
    rw [hval] at hlim
    refine hlim.congr' ((hne.and hAev).mono fun x hx => ?_)
    dsimp only
    rw [nleNewton, hq x hx.1 hx.2, eq_div_iff hx.1]
    ring
  · have hlim : Tendsto (fun x => deriv h x / A x) (𝓝[≠] p)
        (𝓝 (deriv h p / (((k + 1 : ℕ) : ℝ) * h p))) :=
      ((hc.tendsto p).mono_left nhdsWithin_le_nhds).div hAlim hmh
    refine hlim.congr' ((hne.and hAev).mono fun x hx => ?_)
    have e1 : (x - p) * A x / A x = x - p := mul_div_cancel_right₀ _ hx.2
    have e2 : A x - ((k + 1 : ℕ) : ℝ) * h x = (x - p) * deriv h x := by
      simp only [hA]; ring
    dsimp only
    rw [mul_div_assoc, hq x hx.1 hx.2, eq_div_iff (pow_ne_zero 2 hx.1)]
    calc deriv h x / A x * (x - p) ^ 2 = (x - p) * ((x - p) * deriv h x) / A x := by ring
      _ = (x - p) * (A x - ((k + 1 : ℕ) : ℝ) * h x) / A x := by rw [e2]
      _ = (x - p) * A x / A x - ((k + 1 : ℕ) : ℝ) * ((x - p) * h x / A x) := by ring
      _ = _ := by rw [e1]; ring

/-! ### The secant method -/

/-- One step of the secant method on the pair `(x_{n-1}, x_n)`. -/
noncomputable def nleSecantStep (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2, q.2 - f q.2 * (q.2 - q.1) / (f q.2 - f q.1))

/-- The **secant method** from `x₀` and `x₁`: `x_{n+1} = x_n - f(x_n) (x_n - x_{n-1}) /
(f(x_n) - f(x_{n-1}))`.

In Lean: the sequence is defined for all `n`; it is the method as long as
`f(x_n) ≠ f(x_{n-1})`. -/
@[book "def:nle-secant"]
noncomputable def nleSecant (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  ((nleSecantStep f)^[n] (x₀, x₁)).1

theorem nleSecant_succ (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    nleSecant f x₀ x₁ (n + 1) = ((nleSecantStep f)^[n] (x₀, x₁)).2 := by
  rw [nleSecant, Function.iterate_succ_apply']
  rfl

/-- The recurrence of the secant method. -/
theorem nleSecant_succ_succ (f : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    nleSecant f x₀ x₁ (n + 1 + 1) = nleSecant f x₀ x₁ (n + 1) -
      f (nleSecant f x₀ x₁ (n + 1)) * (nleSecant f x₀ x₁ (n + 1) - nleSecant f x₀ x₁ n) /
        (f (nleSecant f x₀ x₁ (n + 1)) - f (nleSecant f x₀ x₁ n)) := by
  rw [nleSecant_succ f x₀ x₁ (n + 1), nleSecant_succ, nleSecant, Function.iterate_succ_apply']
  rfl

/-! ### Systems of equations -/

/-- **Contractions in a norm.** Let `D` be a closed nonempty set in a finite dimensional normed
space, and let `g : D → D` satisfy `‖g x - g y‖ ≤ L ‖x - y‖` with `L < 1`. Then `g` has exactly
one fixed point `p` in `D`, and the iterates from every `x₀ ∈ D` satisfy
`‖x_n - p‖ ≤ L ^ n ‖x₁ - x₀‖ / (1 - L)`.

In Lean: `ℝⁿ` with a norm is any finite dimensional real normed space. -/
@[book "prop:nle-contraction-rn"]
theorem nle_contraction_rn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : IsClosed D) (hne : D.Nonempty) {g : E → E}
    (hgD : Set.MapsTo g D D) {L : ℝ} (hL0 : 0 ≤ L) (hL : L < 1)
    (hg : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ∃ p ∈ D, g p = p ∧ (∀ q ∈ D, g q = q → q = p) ∧
      ∀ x₀ ∈ D, ∀ n : ℕ, ‖g^[n] x₀ - p‖ ≤ L ^ n * ‖g x₀ - x₀‖ / (1 - L) := by
  have hmem : ∀ x₀ ∈ D, ∀ n, g^[n] x₀ ∈ D := fun x₀ hx n => hgD.iterate n hx
  have hstep : ∀ x₀ ∈ D, ∀ n, dist (g^[n] x₀) (g^[n + 1] x₀) ≤ ‖g x₀ - x₀‖ * L ^ n := by
    intro x₀ hx n
    induction n with
    | zero => simp [dist_eq_norm']
    | succ n ih =>
      rw [dist_eq_norm] at ih ⊢
      simp only [Function.iterate_succ_apply'] at ih ⊢
      calc ‖g (g^[n] x₀) - g (g (g^[n] x₀))‖ ≤ L * ‖g^[n] x₀ - g (g^[n] x₀)‖ :=
            hg _ (hmem x₀ hx n) _ (hgD (hmem x₀ hx n))
        _ ≤ L * (‖g x₀ - x₀‖ * L ^ n) := mul_le_mul_of_nonneg_left ih hL0
        _ = ‖g x₀ - x₀‖ * L ^ (n + 1) := by ring
  have hlim : ∀ x₀ ∈ D, ∃ q ∈ D, g q = q ∧ Tendsto (fun n => g^[n] x₀) atTop (𝓝 q) := by
    intro x₀ hx
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric L _ hL (hstep x₀ hx))
    have hqD : q ∈ D := hD.mem_of_tendsto hq (Eventually.of_forall (hmem x₀ hx))
    refine ⟨q, hqD, ?_, hq⟩
    have h1 : Tendsto (fun n => g (g^[n] x₀)) atTop (𝓝 (g q)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => hg _ (hmem x₀ hx n) _ hqD) ?_
      have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp hq).const_mul L
      rwa [mul_zero] at h3
    have h2 : Tendsto (fun n => g (g^[n] x₀)) atTop (𝓝 q) := by
      refine (hq.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, hpD, hfix, -⟩ := hlim x₀ hx₀
  have huniq : ∀ q ∈ D, g q = q → q = p := by
    intro q hq hgq
    have h := hg q hq p hpD
    rw [hgq, hfix] at h
    have h0 : ‖q - p‖ ≤ 0 := by nlinarith [norm_nonneg (q - p)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  refine ⟨p, hpD, hfix, huniq, fun x hx n => ?_⟩
  obtain ⟨q, hqD, hgq, hq⟩ := hlim x hx
  rw [huniq q hqD hgq] at hq
  calc ‖g^[n] x - p‖ = dist (g^[n] x) p := (dist_eq_norm _ _).symm
    _ ≤ ‖g x - x‖ * L ^ n / (1 - L) := dist_le_of_le_geometric_of_tendsto L _ hL (hstep x hx) hq n
    _ = L ^ n * ‖g x - x‖ / (1 - L) := by ring

/-- **Newton's method for systems.** The step solves `J_f(x_n) s_n = -f(x_n)` and takes
`x_{n+1} = x_n + s_n`.

In Lean: the Jacobian matrix is the derivative `fderiv ℝ f x`, and the solution of the linear
system is `s = (fderiv ℝ f x)⁻¹ (-f x)` with `ContinuousLinearMap.inverse`. It is the method as
long as the derivative is invertible; see `nleNewtonSystem_spec`. -/
@[book "def:nle-newton-system"]
noncomputable def nleNewtonSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : E) : E :=
  x + (fderiv ℝ f x).inverse (-f x)

/-- If the derivative is invertible, the step `s = x_{n+1} - x_n` solves `J_f(x_n) s = -f(x_n)`. -/
theorem nleNewtonSystem_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (x : E) (e : E ≃L[ℝ] E) (he : fderiv ℝ f x = e) :
    fderiv ℝ f x (nleNewtonSystem f x - x) = -f x := by
  rw [nleNewtonSystem, add_sub_cancel_left, he, ContinuousLinearMap.inverse_equiv]
  simp

end Math3.C1
