/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.MonotoneContinuity
import Math3.Core

/-!
# N1 Chapter 17: A first look at differential equations

This module states and proves the results of Chapter 17 of the volume N1.

* A first order equation `y' = f(x, y)` has a function `f : ℝ → ℝ → ℝ`, a domain
  `D : Set (ℝ × ℝ)` and solutions on intervals. The derivative of a solution is taken within the
  interval (Mathlib's `HasDerivWithinAt`), so an end point of a closed interval has a one-sided
  derivative. An interval is a set with `Set.OrdConnected`.
* The equation `y' = ky`, separation of variables, and linear equations of first order.
* The equation `y'' + y = 0`.
* The Lipschitz condition, the integral form of an initial value problem, the theorem of Picard
  and Lindelöf with the uniform convergence of the Picard iterates, and Grönwall's inequality.
* Euler's method with its error bound, and Heun's method.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Differential equations and initial value problems -/

/-- Differential equation of first order: let `D ⊆ ℝ²` and `f : D → ℝ`. The equation
`y' = f(x, y)` is a differential equation of first order. A solution of it on an interval `I`
with more than one point is a differentiable function `y : I → ℝ` with `(x, y(x)) ∈ D` and
`y'(x) = f(x, y(x))` for all `x ∈ I`.

In Lean: `f` is a function `ℝ → ℝ → ℝ` of which only the values on `D` matter, `y` is a function
`ℝ → ℝ` of which only the values on `I` matter, and `y'(x)` is the derivative of `y` within `I`
at `x` (one-sided at an end point of `I`). -/
@[book "def:ode-first-order"]
def odeIsSolution (D : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  I.OrdConnected ∧ I.Nontrivial ∧ ∀ x ∈ I, (x, y x) ∈ D ∧ HasDerivWithinAt y (f x (y x)) I x

/-- Initial value problem: let `f : D → ℝ` and `(x₀, y₀) ∈ D`. The initial value problem
`y' = f(x, y)`, `y(x₀) = y₀` asks for a solution `y` of `y' = f(x, y)` on an interval `I` that
contains `x₀`, with `y(x₀) = y₀`. The condition `y(x₀) = y₀` is the initial condition.

In Lean: `odeIsIVPSolution D f x₀ y₀ I y` says that `y` solves the problem on `I`. -/
@[book "def:solution-ivp"]
def odeIsIVPSolution (D : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) (I : Set ℝ)
    (y : ℝ → ℝ) : Prop :=
  odeIsSolution D f I y ∧ x₀ ∈ I ∧ y x₀ = y₀

/-- A function with derivative `0` within an interval is constant on it. -/
theorem ode_eq_of_hasDerivWithinAt_zero {I : Set ℝ} (hI : I.OrdConnected) {w : ℝ → ℝ}
    (hw : ∀ x ∈ I, HasDerivWithinAt w 0 I x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    w b = w a := by
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w) (f' := fun _ => 0)
    (C := 0) hw (fun _ _ => by simp) ha hb
  simpa [sub_eq_zero] using this

/-- The fundamental theorem of calculus within an interval: if `g` is continuous on the interval
`I` and `x₀ ∈ I`, then `u ↦ ∫ t in x₀..u, g t` has the derivative `g x` within `I` at each
`x ∈ I`. -/
theorem ode_hasDerivWithinAt_integral {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivWithinAt (fun u => ∫ t in x₀..u, g t) (g x) I x := by
  obtain ⟨a, haI, hax, ha⟩ : ∃ a ∈ I, a ≤ x ∧ Ici a ∈ 𝓝[I] x := by
    by_cases h : ∃ a ∈ I, a < x
    · obtain ⟨a, haI, hax⟩ := h
      exact ⟨a, haI, hax.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hax)⟩
    · refine ⟨x, hx, le_rfl, mem_of_superset self_mem_nhdsWithin fun z hz => ?_⟩
      exact not_lt.1 fun hzx => h ⟨z, hz, hzx⟩
  obtain ⟨b, hbI, hxb, hb⟩ : ∃ b ∈ I, x ≤ b ∧ Iic b ∈ 𝓝[I] x := by
    by_cases h : ∃ b ∈ I, x < b
    · obtain ⟨b, hbI, hxb⟩ := h
      exact ⟨b, hbI, hxb.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxb)⟩
    · refine ⟨x, hx, le_rfl, mem_of_superset self_mem_nhdsWithin fun z hz => ?_⟩
      exact not_lt.1 fun hzx => h ⟨z, hz, hzx⟩
  have hab : Icc a b ∈ 𝓝[I] x := by
    rw [← Ici_inter_Iic]
    exact inter_mem ha hb
  have hsub : Icc a b ⊆ I := hI.out haI hbI
  have : Fact (x ∈ Icc a b) := ⟨⟨hax, hxb⟩⟩
  have hcont : ContinuousOn g (Icc a b) := hg.mono hsub
  have hd : HasDerivWithinAt (fun u => ∫ t in x₀..u, g t) (g x) (Icc a b) x :=
    integral_hasDerivWithinAt_right ((hg.mono (hI.uIcc_subset hx₀ hx)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont x ⟨hax, hxb⟩)
  exact (hasDerivWithinAt_inter' hab).1 (hd.mono inter_subset_right)

/-! ### Linear equations of first order and the equation `y' = ky` -/

/-- The core of the linear equation: if `P' = p` and `Q' = e^P q` within the interval `I`, with
`P(x₀) = Q(x₀) = 0`, then the solutions of `y' = q - p y` on `I` with `y(x₀) = y₀` are the
functions equal to `e^(-P) (y₀ + Q)` on `I`. -/
theorem ode_linear_aux {p q P Q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hP : ∀ x ∈ I, HasDerivWithinAt P (p x) I x)
    (hQ : ∀ x ∈ I, HasDerivWithinAt Q (Real.exp (P x) * q x) I x)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ I) (hP₀ : P x₀ = 0) (hQ₀ : Q x₀ = 0) (y : ℝ → ℝ) :
    ((∀ x ∈ I, HasDerivWithinAt y (q x - p x * y x) I x) ∧ y x₀ = y₀) ↔
      ∀ x ∈ I, y x = Real.exp (-P x) * (y₀ + Q x) := by
  have hz : ∀ x ∈ I, HasDerivWithinAt (fun u => Real.exp (-P u) * (y₀ + Q u))
      (q x - p x * (Real.exp (-P x) * (y₀ + Q x))) I x := by
    intro x hx
    have h1 := ((hP x hx).neg.exp).mul ((hQ x hx).const_add y₀)
    have he : Real.exp (-P x) * Real.exp (P x) = 1 := by
      rw [← Real.exp_add]
      simp
    convert h1 using 1
    linear_combination (-q x) * he
  constructor
  · rintro ⟨hy, hy₀⟩ x hx
    have hw : ∀ u ∈ I, HasDerivWithinAt
        (fun u => (y u - Real.exp (-P u) * (y₀ + Q u)) * Real.exp (P u)) 0 I u := by
      intro u hu
      have h2 := ((hy u hu).sub (hz u hu)).mul (hP u hu).exp
      convert h2 using 1
      simp only [Pi.sub_apply]
      ring
    have h0 := ode_eq_of_hasDerivWithinAt_zero hI hw hx₀ hx
    have hr : (y x₀ - Real.exp (-P x₀) * (y₀ + Q x₀)) * Real.exp (P x₀) = 0 := by
      simp [hy₀, hP₀, hQ₀]
    rw [hr] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h (Real.exp_pos _).ne'
  · intro h
    refine ⟨fun x hx => ?_, ?_⟩
    · have := (hz x hx).congr_of_mem (fun u hu => h u hu) hx
      rwa [← h x hx] at this
    · simpa [hP₀, hQ₀] using h x₀ hx₀

/-- Linear equations of first order: let `p` and `q` be continuous on an interval `I`, let
`x₀ ∈ I` and `y₀ ∈ ℝ`, and let `P(x) = ∫_{x₀}^x p(t) dt`. The problem `y' + p(x)y = q(x)`,
`y(x₀) = y₀` has exactly one solution on `I`, namely
`y(x) = e^(-P(x)) (y₀ + ∫_{x₀}^x e^(P(t)) q(t) dt)`.

In Lean: the equation is written `y' = q(x) - p(x) y` with `D = ℝ²`, the interval `I` has more
than one point, and the statement says that the solutions on `I` are exactly the functions equal
to the formula on `I`. -/
@[book "thm:linear-first-order"]
theorem ode_linear_first_order {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (hp : ContinuousOn p I) (hq : ContinuousOn q I) {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ I) (y : ℝ → ℝ) :
    odeIsIVPSolution univ (fun x y => q x - p x * y) x₀ y₀ I y ↔
      ∀ x ∈ I, y x = Real.exp (-∫ t in x₀..x, p t) *
        (y₀ + ∫ t in x₀..x, Real.exp (∫ s in x₀..t, p s) * q t) := by
  have hP : ∀ x ∈ I, HasDerivWithinAt (fun u => ∫ t in x₀..u, p t) (p x) I x :=
    fun x hx => ode_hasDerivWithinAt_integral hI hp hx₀ hx
  have hPc : ContinuousOn (fun u => ∫ t in x₀..u, p t) I :=
    fun x hx => (hP x hx).continuousWithinAt
  have hQ : ∀ x ∈ I, HasDerivWithinAt
      (fun u => ∫ t in x₀..u, Real.exp (∫ s in x₀..t, p s) * q t)
      (Real.exp (∫ s in x₀..x, p s) * q x) I x :=
    fun x hx => ode_hasDerivWithinAt_integral hI
      ((Real.continuous_exp.comp_continuousOn hPc).mul hq) hx₀ hx
  refine Iff.trans ?_ (ode_linear_aux hI hP hQ hx₀ (by simp) (by simp) y)
  constructor
  · rintro ⟨⟨-, -, hsol⟩, -, hy₀⟩
    exact ⟨fun x hx => (hsol x hx).2, hy₀⟩
  · rintro ⟨hd, hy₀⟩
    exact ⟨⟨hI, hI', fun x hx => ⟨mem_univ _, hd x hx⟩⟩, hx₀, hy₀⟩

/-- The solutions of `y' = ky`: let `k` be real and let `I` be an interval. The solutions of
`y' = ky` on `I` are exactly the functions `y(x) = Ce^(kx)` with a real constant `C`. For
`x₀ ∈ I` and real `y₀`, the initial value problem `y' = ky`, `y(x₀) = y₀` has exactly one
solution on `I`, `y(x) = y₀ e^(k(x - x₀))`.

In Lean: the interval `I` has more than one point (as a solution needs), `D = ℝ²`, and two
solutions count as the same when they agree on `I`. -/
@[book "thm:exp-ode-unique"]
theorem ode_exp_unique {k : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) :
    (∀ y : ℝ → ℝ, odeIsSolution univ (fun _ y => k * y) I y ↔
        ∃ C : ℝ, ∀ x ∈ I, y x = C * Real.exp (k * x)) ∧
    ∀ x₀ ∈ I, ∀ y₀ : ℝ, ∀ y : ℝ → ℝ,
      odeIsIVPSolution univ (fun _ y => k * y) x₀ y₀ I y ↔
        ∀ x ∈ I, y x = y₀ * Real.exp (k * (x - x₀)) := by
  have hivp : ∀ x₀ ∈ I, ∀ y₀ : ℝ, ∀ y : ℝ → ℝ,
      odeIsIVPSolution univ (fun _ y => k * y) x₀ y₀ I y ↔
        ∀ x ∈ I, y x = y₀ * Real.exp (k * (x - x₀)) := by
    intro x₀ hx₀ y₀ y
    have hP : ∀ x ∈ I, HasDerivWithinAt (fun u => -k * (u - x₀)) (-k) I x := by
      intro x _
      simpa using (((hasDerivAt_id' x).sub_const x₀).const_mul (-k)).hasDerivWithinAt
    have hQ : ∀ x ∈ I, HasDerivWithinAt (fun _ => (0 : ℝ))
        (Real.exp (-k * (x - x₀)) * (fun _ => (0 : ℝ)) x) I x := by
      intro x _
      simpa using hasDerivWithinAt_const x I (0 : ℝ)
    have key := ode_linear_aux hI hP hQ hx₀ (by simp) rfl (y₀ := y₀) y
    have e1 : ∀ x, (fun _ => (0 : ℝ)) x - -k * y x = k * y x := fun x => by ring
    have e2 : ∀ x, Real.exp (-(-k * (x - x₀))) * (y₀ + (fun _ => (0 : ℝ)) x) =
        y₀ * Real.exp (k * (x - x₀)) := fun x => by
      rw [show -(-k * (x - x₀)) = k * (x - x₀) by ring]
      ring
    simp only [e1, e2] at key
    constructor
    · rintro ⟨⟨-, -, hsol⟩, -, hy₀⟩
      exact key.1 ⟨fun x hx => (hsol x hx).2, hy₀⟩
    · intro h
      obtain ⟨hd, hy₀⟩ := key.2 h
      exact ⟨⟨hI, hI', fun x hx => ⟨mem_univ _, hd x hx⟩⟩, hx₀, hy₀⟩
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨C, hC⟩ => ?_⟩, hivp⟩
  · obtain ⟨x₀, hx₀⟩ := hI'.nonempty
    have h := (hivp x₀ hx₀ (y x₀) y).1 ⟨hy, hx₀, rfl⟩
    refine ⟨y x₀ / Real.exp (k * x₀), fun x hx => ?_⟩
    rw [h x hx, mul_sub, Real.exp_sub]
    ring
  · obtain ⟨x₀, hx₀⟩ := hI'.nonempty
    refine ((hivp x₀ hx₀ (C * Real.exp (k * x₀)) y).2 fun x hx => ?_).1
    rw [hC x hx, mul_assoc, ← Real.exp_add, show k * x₀ + k * (x - x₀) = k * x by ring]

/-! ### Separable equations -/

/-- The core of separation of variables, with `G' = g` on the open set `I`, `H' = 1/h` on the
open interval `J₀`, `G(x₀) = H(y₀) = 0` and `h > 0` on `J₀`: `H` is injective on `J₀`, a function
`y` on an interval `I₀ ⊆ I` that contains `x₀`, with values in `J₀`, solves `y' = g(x)h(y)`,
`y(x₀) = y₀` exactly when `H(y(x)) = G(x)` on `I₀`, and `H(y(x)) = G(x)` has a solution `y` with
values in `J₀` on an open interval around `x₀`. -/
theorem ode_separable_aux {g h G H : ℝ → ℝ} {I J₀ : Set ℝ} {x₀ y₀ : ℝ} (hIo : IsOpen I)
    (hx₀ : x₀ ∈ I) (hGd : ∀ x ∈ I, HasDerivAt G (g x) x) (hG0 : G x₀ = 0)
    (hJ₀o : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hy₀ : y₀ ∈ J₀)
    (hHd : ∀ b ∈ J₀, HasDerivAt H (h b)⁻¹ b) (hH0 : H y₀ = 0) (hpos : ∀ b ∈ J₀, 0 < h b) :
    InjOn H J₀ ∧
    (∀ I₀ ⊆ I, I₀.OrdConnected → x₀ ∈ I₀ → ∀ y : ℝ → ℝ, (∀ x ∈ I₀, y x ∈ J₀) →
      (((∀ x ∈ I₀, HasDerivWithinAt y (g x * h (y x)) I₀ x) ∧ y x₀ = y₀) ↔
        ∀ x ∈ I₀, H (y x) = G x)) ∧
    ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ I ∧ ∃ y : ℝ → ℝ, (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), y x ∈ J₀) ∧
      ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), H (y x) = G x := by
  have hHc : ContinuousOn H J₀ := fun b hb => (hHd b hb).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn H J₀ := by
    refine strictMonoOn_of_deriv_pos hJ₀c.convex hHc fun b hb => ?_
    rw [hJ₀o.interior_eq] at hb
    rw [(hHd b hb).deriv]
    exact inv_pos.2 (hpos b hb)
  have hinj : InjOn H J₀ := hmono.injOn
  have himg : ∀ b ∈ J₀, H '' J₀ ∈ 𝓝 (H b) := by
    intro b hb
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ₀o b hb
    have hb1 : b - ε / 2 ∈ J₀ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hb2 : b + ε / 2 ∈ J₀ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hIcc : Icc (b - ε / 2) (b + ε / 2) ⊆ J₀ := hJ₀c.out hb1 hb2
    have hsub : Icc (H (b - ε / 2)) (H (b + ε / 2)) ⊆ H '' J₀ :=
      (intermediate_value_Icc (by linarith) (hHc.mono hIcc)).trans (image_mono hIcc)
    have h1 : H (b - ε / 2) < H b := hmono hb1 hb (by linarith)
    have h2 : H b < H (b + ε / 2) := hmono hb hb2 (by linarith)
    exact mem_of_superset (Icc_mem_nhds h1 h2) hsub
  have hKmem : ∀ s ∈ H '' J₀, Function.invFunOn H J₀ s ∈ J₀ :=
    fun s hs => Function.invFunOn_mem hs
  have hKeq : ∀ s ∈ H '' J₀, H (Function.invFunOn H J₀ s) = s :=
    fun s hs => Function.invFunOn_eq hs
  have hKH : ∀ b ∈ J₀, Function.invFunOn H J₀ (H b) = b :=
    fun b hb => hinj.leftInvOn_invFunOn hb
  have hKd : ∀ s ∈ H '' J₀, HasDerivAt (Function.invFunOn H J₀)
      (h (Function.invFunOn H J₀ s)) s := by
    intro s hs
    have hKs := hKmem s hs
    have hsn : H '' J₀ ∈ 𝓝 s := by
      have := himg _ hKs
      rwa [hKeq s hs] at this
    have hmonoK : MonotoneOn (Function.invFunOn H J₀) (H '' J₀) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      rw [hKH u hu, hKH v hv]
      exact (hmono.le_iff_le hu hv).1 huv
    have hKc : ContinuousAt (Function.invFunOn H J₀) s := by
      refine continuousAt_of_monotoneOn_of_image_mem_nhds hmonoK hsn ?_
      rw [hinj.leftInvOn_invFunOn.image_image]
      exact hJ₀o.mem_nhds hKs
    have := HasDerivAt.of_local_left_inverse hKc (hHd _ hKs) (inv_pos.2 (hpos _ hKs)).ne'
      (by filter_upwards [hsn] with t ht using hKeq t ht)
    rwa [inv_inv] at this
  refine ⟨hinj, fun I₀ hI₀ hI₀c hx₀I₀ y hy => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hd, hyx₀⟩ x hx
    have hw : ∀ u ∈ I₀, HasDerivWithinAt (fun u => H (y u) - G u) 0 I₀ u := by
      intro u hu
      have h1 := (hHd (y u) (hy u hu)).comp_hasDerivWithinAt u (hd u hu)
      have h2 := (hGd u (hI₀ hu)).hasDerivWithinAt (s := I₀)
      have hne := (hpos _ (hy u hu)).ne'
      exact (h1.sub h2).congr_deriv (by
        rw [mul_comm (g u), ← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_self])
    have := ode_eq_of_hasDerivWithinAt_zero hI₀c hw hx₀I₀ hx
    rw [hyx₀, hH0, hG0, sub_zero] at this
    linarith
  · intro hHG
    have hGx : ∀ x ∈ I₀, G x ∈ H '' J₀ := fun x hx => ⟨y x, hy x hx, hHG x hx⟩
    have hyK : ∀ x ∈ I₀, y x = Function.invFunOn H J₀ (G x) := fun x hx => by
      rw [← hHG x hx, hKH _ (hy x hx)]
    refine ⟨fun x hx => ?_, ?_⟩
    · have h1 := (hKd (G x) (hGx x hx)).comp_hasDerivWithinAt x
        ((hGd x (hI₀ hx)).hasDerivWithinAt (s := I₀))
      rw [← hyK x hx, mul_comm (h (y x))] at h1
      exact h1.congr_of_mem (fun u hu => hyK u hu) hx
    · have := hHG x₀ hx₀I₀
      rw [hG0, ← hH0] at this
      exact hinj (hy x₀ hx₀I₀) hy₀ this
  · have hGc : ContinuousAt G x₀ := (hGd x₀ hx₀).continuousAt
    have h1 : H '' J₀ ∈ 𝓝 (G x₀) := by
      rw [hG0, ← hH0]
      exact himg y₀ hy₀
    have hev : ∀ᶠ x in 𝓝 x₀, x ∈ I ∧ G x ∈ H '' J₀ := by
      filter_upwards [hIo.mem_nhds hx₀, hGc.preimage_mem_nhds h1] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hIoo : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ∈ I ∧ G x ∈ H '' J₀ := by
      intro x hx
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨δ, hδ, fun x hx => (hIoo x hx).1, fun x => Function.invFunOn H J₀ (G x),
      fun x hx => hKmem _ (hIoo x hx).2, fun x hx => hKeq _ (hIoo x hx).2⟩

/-- Separation of variables: let `g` be continuous on an open interval `I` and `h` continuous on
an open interval `J`. Let `x₀ ∈ I` and `y₀ ∈ J` with `h(y₀) ≠ 0`, and let `J₀ ⊆ J` be an open
interval around `y₀` on which `h` has no zero. Let `G(x) = ∫_{x₀}^x g(t) dt` and
`H(y) = ∫_{y₀}^y dt / h(t)` for `y ∈ J₀`. A function `y` on an interval `I₀ ⊆ I` that contains
`x₀`, with values in `J₀`, solves `y' = g(x)h(y)`, `y(x₀) = y₀`, if and only if `H(y(x)) = G(x)`
for all `x ∈ I₀`. There is such a solution on an open interval around `x₀`, and on each interval
it is unique.

In Lean: the domain of the equation is `D = I × J`, and the interval `I₀` has more than one point.
The hypotheses that `J` is an open interval, `y₀ ∈ J` and `h(y₀) ≠ 0` follow from the others or
are not needed, and are left out. The open interval around `x₀` is `(x₀ - δ, x₀ + δ)`. -/
@[book "prop:ode-separable"]
theorem ode_separable {g h : ℝ → ℝ} {I J J₀ : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hg : ContinuousOn g I) (hh : ContinuousOn h J) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hJ₀o : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hJ₀J : J₀ ⊆ J) (hy₀ : y₀ ∈ J₀)
    (hJ₀h : ∀ b ∈ J₀, h b ≠ 0) :
    (∀ I₀ ⊆ I, I₀.OrdConnected → I₀.Nontrivial → x₀ ∈ I₀ → ∀ y : ℝ → ℝ,
      (∀ x ∈ I₀, y x ∈ J₀) →
      (odeIsIVPSolution (I ×ˢ J) (fun x y => g x * h y) x₀ y₀ I₀ y ↔
        ∀ x ∈ I₀, ∫ t in y₀..y x, (h t)⁻¹ = ∫ t in x₀..x, g t)) ∧
    (∃ δ > 0, ∃ y : ℝ → ℝ, (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), y x ∈ J₀) ∧
      odeIsIVPSolution (I ×ˢ J) (fun x y => g x * h y) x₀ y₀ (Ioo (x₀ - δ) (x₀ + δ)) y) ∧
    (∀ I₀ ⊆ I, ∀ y z : ℝ → ℝ, (∀ x ∈ I₀, y x ∈ J₀) → (∀ x ∈ I₀, z x ∈ J₀) →
      odeIsIVPSolution (I ×ˢ J) (fun x y => g x * h y) x₀ y₀ I₀ y →
      odeIsIVPSolution (I ×ˢ J) (fun x y => g x * h y) x₀ y₀ I₀ z → ∀ x ∈ I₀, y x = z x) := by
  have hinvc : ContinuousOn (fun t => (h t)⁻¹) J₀ := (hh.mono hJ₀J).inv₀ hJ₀h
  have hGd : ∀ x ∈ I, HasDerivAt (fun x => ∫ t in x₀..x, g t) (g x) x := fun x hx =>
    (ode_hasDerivWithinAt_integral hIc hg hx₀ hx).hasDerivAt (hIo.mem_nhds hx)
  have hHd : ∀ b ∈ J₀, HasDerivAt (fun b => ∫ t in y₀..b, (h t)⁻¹) (h b)⁻¹ b := fun b hb =>
    (ode_hasDerivWithinAt_integral hJ₀c hinvc hy₀ hb).hasDerivAt (hJ₀o.mem_nhds hb)
  have hsign : (∀ b ∈ J₀, 0 < h b) ∨ (∀ b ∈ J₀, h b < 0) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ := hc
    have hsub : uIcc p q ⊆ J₀ := hJ₀c.uIcc_subset hp hq
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc ((hh.mono hJ₀J).mono hsub)
      (mem_uIcc.2 (Or.inl ⟨hp', hq'⟩))
    exact hJ₀h c (hsub hc) hc0
  have key : InjOn (fun b => ∫ t in y₀..b, (h t)⁻¹) J₀ ∧
      (∀ I₀ ⊆ I, I₀.OrdConnected → x₀ ∈ I₀ → ∀ y : ℝ → ℝ, (∀ x ∈ I₀, y x ∈ J₀) →
        (((∀ x ∈ I₀, HasDerivWithinAt y (g x * h (y x)) I₀ x) ∧ y x₀ = y₀) ↔
          ∀ x ∈ I₀, ∫ t in y₀..y x, (h t)⁻¹ = ∫ t in x₀..x, g t)) ∧
      ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ I ∧ ∃ y : ℝ → ℝ,
        (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), y x ∈ J₀) ∧
        ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ∫ t in y₀..y x, (h t)⁻¹ = ∫ t in x₀..x, g t := by
    rcases hsign with hpos | hneg
    · exact ode_separable_aux hIo hx₀ hGd (by simp) hJ₀o hJ₀c hy₀ hHd (by simp) hpos
    · obtain ⟨h1, h2, h3⟩ := ode_separable_aux (g := fun x => -g x) (h := fun b => -h b)
        (G := fun x => -∫ t in x₀..x, g t) (H := fun b => -∫ t in y₀..b, (h t)⁻¹) hIo hx₀
        (fun x hx => (hGd x hx).neg) (by simp) hJ₀o hJ₀c hy₀
        (fun b hb => (hHd b hb).neg.congr_deriv neg_inv) (by simp)
        (fun b hb => neg_pos.2 (hneg b hb))
      refine ⟨fun a ha b hb hab => h1 ha hb (congrArg Neg.neg hab), fun I₀ hI₀ hc hx y hy => ?_, ?_⟩
      · have := h2 I₀ hI₀ hc hx y hy
        simp only [neg_mul_neg, neg_inj] at this
        exact this
      · obtain ⟨δ, hδ, hsub, y, hy, hHG⟩ := h3
        exact ⟨δ, hδ, hsub, y, hy, fun x hx => neg_inj.1 (hHG x hx)⟩
  obtain ⟨hinj, hiff, hex⟩ := key
  have hsol_iff : ∀ I₀ ⊆ I, I₀.OrdConnected → I₀.Nontrivial → x₀ ∈ I₀ → ∀ y : ℝ → ℝ,
      (∀ x ∈ I₀, y x ∈ J₀) →
      (odeIsIVPSolution (I ×ˢ J) (fun x y => g x * h y) x₀ y₀ I₀ y ↔
        ((∀ x ∈ I₀, HasDerivWithinAt y (g x * h (y x)) I₀ x) ∧ y x₀ = y₀)) := by
    intro I₀ hI₀ hc hnt hx y hy
    constructor
    · rintro ⟨⟨-, -, hs⟩, -, hy0⟩
      exact ⟨fun x hx => (hs x hx).2, hy0⟩
    · rintro ⟨hd, hy0⟩
      exact ⟨⟨hc, hnt, fun x hx => ⟨⟨hI₀ hx, hJ₀J (hy x hx)⟩, hd x hx⟩⟩, hx, hy0⟩
  refine ⟨fun I₀ hI₀ hc hnt hx y hy => (hsol_iff I₀ hI₀ hc hnt hx y hy).trans
    (hiff I₀ hI₀ hc hx y hy), ?_, ?_⟩
  · obtain ⟨δ, hδ, hsub, y, hy, hHG⟩ := hex
    have hnt : (Ioo (x₀ - δ) (x₀ + δ)).Nontrivial :=
      ⟨x₀ - δ / 2, ⟨by linarith, by linarith⟩, x₀ + δ / 2, ⟨by linarith, by linarith⟩,
        by linarith⟩
    have hx : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    exact ⟨δ, hδ, y, hy, (hsol_iff _ hsub ordConnected_Ioo hnt hx y hy).2
      ((hiff _ hsub ordConnected_Ioo hx y hy).2 hHG)⟩
  · intro I₀ hI₀ y z hy hz hys hzs x hx
    have h1 := (hsol_iff I₀ hI₀ hys.1.1 hys.1.2.1 hys.2.1 y hy).1 hys
    have h2 := (hsol_iff I₀ hI₀ hys.1.1 hys.1.2.1 hys.2.1 z hz).1 hzs
    have e1 := (hiff I₀ hI₀ hys.1.1 hys.2.1 y hy).1 h1 x hx
    have e2 := (hiff I₀ hI₀ hys.1.1 hys.2.1 z hz).1 h2 x hx
    exact hinj (hy x hx) (hz x hx) (e1.trans e2.symm)

/-! ### The equation `y'' + y = 0` -/

/-- A twice differentiable `y` with `y'' + y = 0` on `ℝ` is `y(0) cos x + y'(0) sin x`. -/
theorem ode_sin_cos_eq {y : ℝ → ℝ} (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (h : ∀ x, deriv (deriv y) x + y x = 0) (x : ℝ) :
    y x = y 0 * Real.cos x + deriv y 0 * Real.sin x := by
  obtain ⟨a, ha⟩ : ∃ a, a = y 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = deriv y 0 := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hE : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt
      (fun u => (y u - (a * Real.cos u + b * Real.sin u)) *
          (y u - (a * Real.cos u + b * Real.sin u)) +
        (deriv y u - (-a * Real.sin u + b * Real.cos u)) *
          (deriv y u - (-a * Real.sin u + b * Real.cos u))) 0 univ u := by
    intro u _
    have h1 : HasDerivAt (fun u => y u - (a * Real.cos u + b * Real.sin u))
        (deriv y u - (-a * Real.sin u + b * Real.cos u)) u := by
      have := ((Real.hasDerivAt_cos u).const_mul a).add ((Real.hasDerivAt_sin u).const_mul b)
      convert (hy u).hasDerivAt.sub this using 1
      ring
    have h2 : HasDerivAt (fun u => deriv y u - (-a * Real.sin u + b * Real.cos u))
        (-(y u - (a * Real.cos u + b * Real.sin u))) u := by
      have := ((Real.hasDerivAt_sin u).const_mul (-a)).add ((Real.hasDerivAt_cos u).const_mul b)
      convert (hy' u).hasDerivAt.sub this using 1
      linear_combination -(h u)
    convert ((h1.mul h1).add (h2.mul h2)).hasDerivWithinAt using 1
    ring
  have h0 := ode_eq_of_hasDerivWithinAt_zero ordConnected_univ hE (mem_univ 0) (mem_univ x)
  simp only [← ha, ← hb, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add,
    sub_self] at h0
  have hs1 := mul_self_nonneg (y x - (a * Real.cos x + b * Real.sin x))
  have hs2 := mul_self_nonneg (deriv y x - (-a * Real.sin x + b * Real.cos x))
  have hsq : (y x - (a * Real.cos x + b * Real.sin x)) *
      (y x - (a * Real.cos x + b * Real.sin x)) = 0 := by linarith
  have := mul_self_eq_zero.1 hsq
  linarith

/-- The solutions of `y'' + y = 0`: let `y : ℝ → ℝ` be twice differentiable with `y'' + y = 0`
on `ℝ`. Then `y(x) = a cos x + b sin x` with `a = y(0)` and `b = y'(0)`. So for given `y(0)` and
`y'(0)` the equation has exactly one solution on `ℝ`.

In Lean: "twice differentiable" is `Differentiable ℝ y` and `Differentiable ℝ (deriv y)`, and
`y''` is `deriv (deriv y)`. The second part says that for all `a` and `b` there is exactly one
such function `z` with `z(0) = a` and `z'(0) = b`. -/
@[book "thm:sin-cos-ode"]
theorem ode_sin_cos {y : ℝ → ℝ} (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (h : ∀ x, deriv (deriv y) x + y x = 0) :
    (∀ x, y x = y 0 * Real.cos x + deriv y 0 * Real.sin x) ∧
    ∀ a b : ℝ, ∃! z : ℝ → ℝ, Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧
      (∀ x, deriv (deriv z) x + z x = 0) ∧ z 0 = a ∧ deriv z 0 = b := by
  refine ⟨ode_sin_cos_eq hy hy' h, fun a b =>
    ⟨fun x => a * Real.cos x + b * Real.sin x, ?_, ?_⟩⟩
  · have hd : deriv (fun x => a * Real.cos x + b * Real.sin x) =
        fun x => -a * Real.sin x + b * Real.cos x := by
      funext x
      have : HasDerivAt (fun x => a * Real.cos x + b * Real.sin x)
          (a * -Real.sin x + b * Real.cos x) x :=
        ((Real.hasDerivAt_cos x).const_mul a).add ((Real.hasDerivAt_sin x).const_mul b)
      rw [this.deriv]
      ring
    have hd2 : deriv (fun x => -a * Real.sin x + b * Real.cos x) =
        fun x => -(a * Real.cos x + b * Real.sin x) := by
      funext x
      have : HasDerivAt (fun x => -a * Real.sin x + b * Real.cos x)
          (-a * Real.cos x + b * -Real.sin x) x :=
        ((Real.hasDerivAt_sin x).const_mul (-a)).add ((Real.hasDerivAt_cos x).const_mul b)
      rw [this.deriv]
      ring
    refine ⟨by fun_prop, ?_, ?_, by simp, ?_⟩
    · rw [hd]
      fun_prop
    · intro x
      rw [hd, hd2]
      ring
    · rw [hd]
      simp
  · rintro z ⟨hz, hz', hz'', rfl, rfl⟩
    funext x
    exact ode_sin_cos_eq hz hz' hz'' x

/-! ### The Lipschitz condition and the integral equation -/

/-- Lipschitz condition: let `D ⊆ ℝ²`. A function `f : D → ℝ` satisfies a Lipschitz condition in
`y` on `D` with the constant `L ≥ 0` if `|f(x, y) - f(x, z)| ≤ L |y - z|` for all
`(x, y), (x, z) ∈ D`. -/
@[book "def:lipschitz"]
def odeLipschitzY (D : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y z : ℝ, (x, y) ∈ D → (x, z) ∈ D → |f x y - f x z| ≤ L * |y - z|

/-- The Lipschitz condition in `y` says that each function `y ↦ f(x, y)` is Lipschitz in the
sense of Mathlib on the slice of `D` at `x`. -/
theorem odeLipschitzY_iff {D : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    odeLipschitzY D f L ↔ ∀ x, LipschitzOnWith (Real.toNNReal L) (f x) {y | (x, y) ∈ D} := by
  unfold odeLipschitzY
  simp only [hL, true_and]
  refine ⟨fun h x => lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz => ?_,
    fun h x y z hy hz => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact h x y z hy hz
  · have := lipschitzOnWith_iff_dist_le_mul.1 (h x) y hy z hz
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL] at this

/-- The integral form: let `f : D → ℝ` be continuous, let `I` be an interval with `x₀ ∈ I`, and
let `y : I → ℝ` be continuous with `(x, y(x)) ∈ D` for `x ∈ I`. Then `y` solves the initial value
problem `y' = f(x, y)`, `y(x₀) = y₀` on `I` if and only if
`y(x) = y₀ + ∫_{x₀}^x f(t, y(t)) dt` for all `x ∈ I`.

In Lean: "`f : D → ℝ` continuous" is `ContinuousOn (Function.uncurry f) D`, and the interval `I`
has more than one point. -/
@[book "lem:ode-integral-equation"]
theorem ode_integral_equation {D : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I : Set ℝ} {x₀ y₀ : ℝ}
    {y : ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) D) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (hx₀ : x₀ ∈ I) (hy : ContinuousOn y I) (hD : ∀ x ∈ I, (x, y x) ∈ D) :
    odeIsIVPSolution D f x₀ y₀ I y ↔ ∀ x ∈ I, y x = y₀ + ∫ t in x₀..x, f t (y t) := by
  have hg : ContinuousOn (fun t => f t (y t)) I :=
    hf.comp (continuousOn_id.prodMk hy) fun t ht => hD t ht
  constructor
  · rintro ⟨⟨-, -, hsol⟩, -, hy₀⟩ x hx
    have hw : ∀ u ∈ I, HasDerivWithinAt
        (fun u => y u - (y₀ + ∫ t in x₀..u, f t (y t))) 0 I u := by
      intro u hu
      exact ((hsol u hu).2.sub ((ode_hasDerivWithinAt_integral hI hg hx₀ hu).const_add
        y₀)).congr_deriv (sub_self _)
    have := ode_eq_of_hasDerivWithinAt_zero hI hw hx₀ hx
    simp only [hy₀, integral_same, add_zero, sub_self] at this
    linarith
  · intro h
    refine ⟨⟨hI, hI', fun x hx => ⟨hD x hx, ?_⟩⟩, hx₀, by simpa using h x₀ hx₀⟩
    exact ((ode_hasDerivWithinAt_integral hI hg hx₀ hx).const_add y₀).congr_of_mem
      (fun u hu => h u hu) hx

/-! ### Picard iteration and the theorem of Picard and Lindelöf -/

/-- The Picard iterates: `φ₀(x) = y₀` and `φ_{n+1}(x) = y₀ + ∫_{x₀}^x f(t, φ_n(t)) dt`. -/
noncomputable def odePicard (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => y₀
  | n + 1 => fun x => y₀ + ∫ t in x₀..x, f t (odePicard f x₀ y₀ n t)

/-- If `|g(t)| ≤ c |t - x₀|^m` between `x₀` and `x`, then
`|∫_{x₀}^x g(t) dt| ≤ c |x - x₀|^(m+1) / (m + 1)`. -/
theorem ode_abs_integral_le_pow {g : ℝ → ℝ} {x₀ x c : ℝ} {m : ℕ}
    (hg : IntervalIntegrable g volume x₀ x)
    (hb : ∀ t ∈ uIcc x₀ x, |g t| ≤ c * |t - x₀| ^ m) :
    |∫ t in x₀..x, g t| ≤ c * |x - x₀| ^ (m + 1) / (m + 1) := by
  rcases le_total x₀ x with hx | hx
  · have h1 : |∫ t in x₀..x, g t| ≤ ∫ t in x₀..x, c * (t - x₀) ^ m := by
      refine (abs_integral_le_integral_abs hx).trans
        (integral_mono_on hx hg.abs ?_ fun t ht => ?_)
      · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow m)).intervalIntegrable
          _ _
      · have := hb t (by rw [uIcc_of_le hx]; exact ht)
        rwa [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
    have h2 : ∫ t in x₀..x, c * (t - x₀) ^ m = c * (x - x₀) ^ (m + 1) / (m + 1) := by
      have e := intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ m) (a := x₀) (b := x) x₀
      rw [intervalIntegral.integral_const_mul, e, integral_pow, sub_self,
        zero_pow (Nat.succ_ne_zero m), sub_zero, mul_div_assoc]
    rw [abs_of_nonneg (sub_nonneg.2 hx), ← h2]
    exact h1
  · have h1 : |∫ t in x₀..x, g t| ≤ ∫ t in x..x₀, c * (x₀ - t) ^ m := by
      rw [integral_symm, abs_neg]
      refine (abs_integral_le_integral_abs hx).trans
        (integral_mono_on hx hg.symm.abs ?_ fun t ht => ?_)
      · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable
          _ _
      · have := hb t (by rw [uIcc_of_ge hx]; exact ht)
        rwa [abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub] at this
    have h2 : ∫ t in x..x₀, c * (x₀ - t) ^ m = c * (x₀ - x) ^ (m + 1) / (m + 1) := by
      have e := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ m) (a := x) (b := x₀) x₀
      rw [intervalIntegral.integral_const_mul, e, integral_pow, sub_self,
        zero_pow (Nat.succ_ne_zero m), sub_zero, mul_div_assoc]
    rw [abs_of_nonpos (sub_nonpos.2 hx), neg_sub, ← h2]
    exact h1

/-- Picard and Lindelöf: let `a, b > 0` and `R = [x₀ - a, x₀ + a] × [y₀ - b, y₀ + b]`. Let
`f : R → ℝ` be continuous, with `|f| ≤ M` on `R` for a number `M > 0`, and let `f` satisfy a
Lipschitz condition in `y` on `R` with the constant `L`. Let `h = min(a, b/M)` and
`J = [x₀ - h, x₀ + h]`. Then the problem `y' = f(x, y)`, `y(x₀) = y₀` has exactly one solution on
`J`, and the Picard iterates converge to it uniformly on `J`.

In Lean: "exactly one solution" says that there is a solution `y` on `J` and that each solution
`z` on `J` agrees with `y` on `J`; the iterates are `odePicard f x₀ y₀ n`. -/
@[book "thm:picard-lindelof"]
theorem ode_picard_lindelof {f : ℝ → ℝ → ℝ} {x₀ y₀ a b M L h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn (Function.uncurry f) (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)))
    (hM : 0 < M)
    (hfM : ∀ x y, (x, y) ∈ Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b) → |f x y| ≤ M)
    (hLip : odeLipschitzY (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f L)
    (hh : h = min a (b / M)) :
    ∃ y, odeIsIVPSolution (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f x₀ y₀
        (Icc (x₀ - h) (x₀ + h)) y ∧
      (∀ z, odeIsIVPSolution (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f x₀ y₀
        (Icc (x₀ - h) (x₀ + h)) z → ∀ x ∈ Icc (x₀ - h) (x₀ + h), z x = y x) ∧
      TendstoUniformlyOn (odePicard f x₀ y₀) y atTop (Icc (x₀ - h) (x₀ + h)) := by
  have hh0 : 0 < h := by
    rw [hh]
    exact lt_min ha (div_pos hb hM)
  have hha : h ≤ a := hh ▸ min_le_left _ _
  have hhb : M * h ≤ b := by
    have : h ≤ b / M := hh ▸ min_le_right _ _
    rwa [le_div_iff₀ hM, mul_comm] at this
  have hJa : ∀ {x}, x ∈ Icc (x₀ - h) (x₀ + h) → x ∈ Icc (x₀ - a) (x₀ + a) :=
    fun hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₀J : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hJdist : ∀ {x}, x ∈ Icc (x₀ - h) (x₀ + h) → |x - x₀| ≤ h :=
    fun hx => abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hJnt : (Icc (x₀ - h) (x₀ + h)).Nontrivial :=
    ⟨x₀ - h, ⟨le_rfl, by linarith⟩, x₀ + h, ⟨by linarith, le_rfl⟩, by linarith⟩
  have hcomp : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (x₀ - h) (x₀ + h)) →
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), φ x ∈ Icc (y₀ - b) (y₀ + b)) →
      ContinuousOn (fun t => f t (φ t)) (Icc (x₀ - h) (x₀ + h)) :=
    fun φ hφ hφb => hf.comp (continuousOn_id.prodMk hφ) fun t ht => ⟨hJa ht, hφb t ht⟩
  have hint_le : ∀ φ : ℝ → ℝ, (∀ x ∈ Icc (x₀ - h) (x₀ + h), φ x ∈ Icc (y₀ - b) (y₀ + b)) →
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), |∫ t in x₀..x, f t (φ t)| ≤ M * |x - x₀| := by
    intro φ hφb x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x) (C := M)
      (f := fun t => f t (φ t)) fun t ht => by
        have htJ := ordConnected_Icc.uIcc_subset hx₀J hx (uIoc_subset_uIcc ht)
        rw [Real.norm_eq_abs]
        exact hfM t (φ t) ⟨hJa htJ, hφb t htJ⟩
    rw [Real.norm_eq_abs] at this
    exact this
  -- the iterates are continuous on `J` with values in `[y₀ - b, y₀ + b]`
  have hQ : ∀ n, ContinuousOn (odePicard f x₀ y₀ n) (Icc (x₀ - h) (x₀ + h)) ∧
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), odePicard f x₀ y₀ n x ∈ Icc (y₀ - b) (y₀ + b) := by
    intro n
    induction n with
    | zero =>
      exact ⟨continuousOn_const, fun x _ =>
        show y₀ ∈ Icc (y₀ - b) (y₀ + b) from ⟨by linarith, by linarith⟩⟩
    | succ n ih =>
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact ((ode_hasDerivWithinAt_integral ordConnected_Icc (hcomp _ ih.1 ih.2) hx₀J
          hx).const_add y₀).continuousWithinAt
      · have h1 := hint_le _ ih.2 x hx
        have h3 : M * |x - x₀| ≤ M * h := mul_le_mul_of_nonneg_left (hJdist hx) hM.le
        have h4 := abs_le.1 (h1.trans (h3.trans hhb))
        change y₀ + ∫ t in x₀..x, f t (odePicard f x₀ y₀ n t) ∈ Icc (y₀ - b) (y₀ + b)
        constructor <;> linarith [h4.1, h4.2]
  -- the distance of the iterates to any solution
  have hest : ∀ z, odeIsIVPSolution (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f x₀ y₀
      (Icc (x₀ - h) (x₀ + h)) z → ∀ n, ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      |odePicard f x₀ y₀ n x - z x| ≤
        M * L ^ n * |x - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro z hz
    have hzc : ContinuousOn z (Icc (x₀ - h) (x₀ + h)) :=
      fun x hx => (hz.1.2.2 x hx).2.continuousWithinAt
    have hzR : ∀ x ∈ Icc (x₀ - h) (x₀ + h), z x ∈ Icc (y₀ - b) (y₀ + b) :=
      fun x hx => (hz.1.2.2 x hx).1.2
    have hzi := (ode_integral_equation hf ordConnected_Icc hJnt hx₀J hzc
      fun x hx => (hz.1.2.2 x hx).1).1 hz
    have hzc' := hcomp z hzc hzR
    intro n
    induction n with
    | zero =>
      intro x hx
      have e : odePicard f x₀ y₀ 0 x - z x = -∫ t in x₀..x, f t (z t) := by
        rw [hzi x hx]
        change y₀ - _ = _
        ring
      rw [e, abs_neg]
      simpa using hint_le z hzR x hx
    | succ n ih =>
      intro x hx
      have hφc := hcomp _ (hQ n).1 (hQ n).2
      have hsub : uIcc x₀ x ⊆ Icc (x₀ - h) (x₀ + h) := ordConnected_Icc.uIcc_subset hx₀J hx
      have e : odePicard f x₀ y₀ (n + 1) x - z x =
          ∫ t in x₀..x, (f t (odePicard f x₀ y₀ n t) - f t (z t)) := by
        rw [hzi x hx, intervalIntegral.integral_sub (hφc.mono hsub).intervalIntegrable
          (hzc'.mono hsub).intervalIntegrable]
        change y₀ + _ - _ = _
        ring
      rw [e]
      have hb' := ode_abs_integral_le_pow (c := L * (M * L ^ n / ((n + 1).factorial : ℝ)))
        (m := n + 1) ((hφc.sub hzc').mono hsub).intervalIntegrable fun t ht => by
          have htJ := hsub ht
          calc |f t (odePicard f x₀ y₀ n t) - f t (z t)|
              ≤ L * |odePicard f x₀ y₀ n t - z t| :=
                hLip.2 t _ _ ⟨hJa htJ, (hQ n).2 t htJ⟩ ⟨hJa htJ, hzR t htJ⟩
            _ ≤ L * (M * L ^ n * |t - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left (ih t htJ) hLip.1
            _ = L * (M * L ^ n / ((n + 1).factorial : ℝ)) * |t - x₀| ^ (n + 1) := by ring
      refine hb'.trans (le_of_eq ?_)
      have hf0 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      ring
  -- uniform convergence to any solution
  have hconv : ∀ z, odeIsIVPSolution (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f x₀ y₀
      (Icc (x₀ - h) (x₀ + h)) z →
      TendstoUniformlyOn (odePicard f x₀ y₀) z atTop (Icc (x₀ - h) (x₀ + h)) := by
    intro z hz
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (L * h)).const_mul (M * h)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm, Real.dist_eq]
    refine lt_of_le_of_lt ((hest z hz n x hx).trans ?_) hn
    have hML : 0 ≤ M * L ^ n := mul_nonneg hM.le (pow_nonneg hLip.1 n)
    have h1 : |x - x₀| ^ (n + 1) ≤ h ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) (hJdist hx) _
    calc M * L ^ n * |x - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ)
        ≤ M * L ^ n * h ^ (n + 1) / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hML) (Nat.cast_nonneg _)
      _ ≤ M * L ^ n * h ^ (n + 1) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hML (pow_nonneg hh0.le _))
            (Nat.cast_pos.2 n.factorial_pos) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
      _ = M * h * ((L * h) ^ n / (n.factorial : ℝ)) := by ring
  -- existence, from the fixed point of Mathlib's Picard map
  have hPL : IsPicardLindelof f (⟨x₀, hx₀J⟩ : Icc (x₀ - h) (x₀ + h)) y₀ ⟨b, hb.le⟩ 0
      ⟨M, hM.le⟩ (Real.toNNReal L) := by
    refine ⟨fun t ht => ?_, fun v hv => ?_, fun t ht v hv => ?_, ?_⟩
    · refine ((odeLipschitzY_iff hLip.1).1 hLip t).mono fun v hv => ?_
      have hv' : v ∈ Icc (y₀ - b) (y₀ + b) := by
        rw [← Real.closedBall_eq_Icc]
        exact hv
      exact ⟨hJa ht, hv'⟩
    · have hv' : v ∈ Icc (y₀ - b) (y₀ + b) := by
        rw [← Real.closedBall_eq_Icc]
        exact hv
      exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨hJa ht, hv'⟩
    · have hv' : v ∈ Icc (y₀ - b) (y₀ + b) := by
        rw [← Real.closedBall_eq_Icc]
        exact hv
      rw [Real.norm_eq_abs]
      exact hfM t v ⟨hJa ht, hv'⟩
    · change M * max (x₀ + h - x₀) (x₀ - (x₀ - h)) ≤ b - 0
      rw [show x₀ + h - x₀ = h by ring, show x₀ - (x₀ - h) = h by ring, max_self, sub_zero]
      exact hhb
  obtain ⟨α, hα⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self (NNReal.coe_nonneg 0))
  have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL _).1 hα
  have hyb : ∀ x, α.compProj x ∈ Icc (y₀ - b) (y₀ + b) := fun x => by
    rw [← Real.closedBall_eq_Icc]
    exact ODE.FunSpace.compProj_mem_closedBall α hPL.mul_max_le
  have hyint : ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      α.compProj x = y₀ + ∫ t in x₀..x, f t (α.compProj t) := by
    intro x hx
    exact (ODE.FunSpace.compProj_of_mem hx).trans (hfix ⟨x, hx⟩)
  have hysol : odeIsIVPSolution (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)) f x₀ y₀
      (Icc (x₀ - h) (x₀ + h)) α.compProj :=
    (ode_integral_equation hf ordConnected_Icc hJnt hx₀J α.continuous_compProj.continuousOn
      fun x hx => ⟨hJa hx, hyb x⟩).2 hyint
  refine ⟨α.compProj, hysol, fun z hz x hx => ?_, hconv _ hysol⟩
  exact tendsto_nhds_unique ((hconv z hz).tendsto_at hx) ((hconv _ hysol).tendsto_at hx)

/-! ### Grönwall's inequality -/

/-- Grönwall's inequality: let `u` be continuous and `u ≥ 0` on `[x₀, x₁]`, and let `C, L ≥ 0`
with `u(x) ≤ C + L ∫_{x₀}^x u(t) dt` for all `x ∈ [x₀, x₁]`. Then `u(x) ≤ C e^(L(x - x₀))` for all
`x ∈ [x₀, x₁]`.

In Lean: the hypotheses `u ≥ 0` and `C ≥ 0` are kept as in the book, although the proof does not
use them. -/
@[book "thm:gronwall"]
theorem ode_gronwall {u : ℝ → ℝ} {x₀ x₁ C L : ℝ} (hu : ContinuousOn u (Icc x₀ x₁))
    (_hu0 : ∀ x ∈ Icc x₀ x₁, 0 ≤ u x) (_hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : ∀ x ∈ Icc x₀ x₁, u x ≤ C + L * ∫ t in x₀..x, u t) :
    ∀ x ∈ Icc x₀ x₁, u x ≤ C * Real.exp (L * (x - x₀)) := by
  have hU : ∀ x ∈ Icc x₀ x₁, HasDerivWithinAt (fun v => C + L * ∫ t in x₀..v, u t)
      (L * u x) (Icc x₀ x₁) x := fun x hx =>
    ((ode_hasDerivWithinAt_integral ordConnected_Icc hu ⟨le_rfl, hx.1.trans hx.2⟩ hx).const_mul
      L).const_add C
  have hUc : ContinuousOn (fun v => C + L * ∫ t in x₀..v, u t) (Icc x₀ x₁) :=
    fun x hx => (hU x hx).continuousWithinAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f' := fun x => L * u x) (K := L)
    (ε := 0) (δ := C) hUc (fun x hx r hr => ?_) (by simp) (fun x hx => ?_)
  · intro x hx
    rw [← gronwallBound_ε0]
    exact (h x hx).trans (key x hx)
  · have hx' : x ∈ Icc x₀ x₁ := Ico_subset_Icc_self hx
    have hd := ((hU x hx').mono (Icc_subset_Icc_left hx.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hx.2)
    exact (hd.liminf_right_slope_le hr).mono fun z hz => by
      rwa [slope_def_module, smul_eq_mul] at hz
  · have hx' : x ∈ Icc x₀ x₁ := Ico_subset_Icc_self hx
    have := mul_le_mul_of_nonneg_left (h x hx') hL
    simpa using this

/-! ### Euler's method and Heun's method -/

/-- The points of Euler's method: `x_k = x₀ + kh`. -/
def odeEulerX (x₀ h : ℝ) (k : ℕ) : ℝ :=
  x₀ + k * h

/-- Euler's method: let `f : D → ℝ`, `(x₀, y₀) ∈ D` and `h > 0`. Euler's method with the step `h`
computes the points `x_k = x₀ + kh` and the values `y_{k+1} = y_k + h f(x_k, y_k)`,
`k = 0, 1, 2, ...`, as long as `(x_k, y_k) ∈ D`. The value `y_k` is the approximation to `y(x_k)`.

In Lean: `odeEulerY f x₀ y₀ h k` is `y_k` and `odeEulerX x₀ h k` is `x_k`. The function `f` is
defined on all of `ℝ²`, so the values are defined for all `k`; the condition `(x_k, y_k) ∈ D` is
left to the statements that use them. -/
@[book "def:euler-method"]
def odeEulerY (f : ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 => odeEulerY f x₀ y₀ h k + h * f (odeEulerX x₀ h k) (odeEulerY f x₀ y₀ h k)

/-- The loop of Euler's method: from step `k` with the value `yk`, make `m` more steps and list
the new values. -/
def odeEulerLoop (f : ℝ → ℝ → ℝ) (x₀ h : ℝ) : ℕ → ℕ → ℝ → List ℝ
  | 0, _, _ => []
  | m + 1, k, yk =>
    let x := x₀ + k * h
    let y := yk + h * f x yk
    y :: odeEulerLoop f x₀ h m (k + 1) y

/-- Euler's method, as an algorithm.
1. input: the function `f`, the start `(x₀, y₀)`, the step `h > 0` and the number of steps `n`
2. for `k = 0, 1, ..., n - 1`: set `x_k = x₀ + kh` and `y_{k+1} = y_k + h f(x_k, y_k)`
3. return `y₀, y₁, ..., y_n`

In Lean: the result is the list `[y₀, y₁, ..., y_n]`; `odeEulerRun_eq` shows that its entries are
the values `odeEulerY f x₀ y₀ h k` of the definition. -/
@[book "alg:euler-method"]
def odeEulerRun (f : ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (n : ℕ) : List ℝ :=
  y₀ :: odeEulerLoop f x₀ h n 0 y₀

theorem odeEulerLoop_eq (f : ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (m k : ℕ) :
    odeEulerLoop f x₀ h m k (odeEulerY f x₀ y₀ h k) =
      (List.range' (k + 1) m).map (odeEulerY f x₀ y₀ h) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, ← ih (k + 1)]
    rfl

/-- The algorithm returns the values of Euler's method: `odeEulerRun f x₀ y₀ h n` is the list of
`y_k` for `k = 0, 1, ..., n`. -/
theorem odeEulerRun_eq (f : ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (n : ℕ) :
    odeEulerRun f x₀ y₀ h n = (List.range (n + 1)).map (odeEulerY f x₀ y₀ h) := by
  rw [List.range_eq_range', List.range'_succ, List.map_cons, odeEulerRun]
  exact congrArg _ (odeEulerLoop_eq f x₀ y₀ h n 0)

/-- One step of Euler's method has an error of at most `K h² / 2` when `|y''| ≤ K`: if `y' = F`
and `F' = y₂` within the interval `I`, with `|y₂| ≤ K` on `I`, and `s, s + h ∈ I` with `h ≥ 0`,
then `|y(s + h) - y(s) - h F(s)| ≤ K h² / 2`. -/
theorem ode_euler_local {y F y₂ : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {K s h : ℝ}
    (hy : ∀ x ∈ I, HasDerivWithinAt y (F x) I x)
    (hF : ∀ x ∈ I, HasDerivWithinAt F (y₂ x) I x) (hK : ∀ x ∈ I, |y₂ x| ≤ K)
    (hs : s ∈ I) (hsh : s + h ∈ I) (hh : 0 ≤ h) :
    |y (s + h) - y s - h * F s| ≤ K / 2 * (h * h) := by
  have hsub : Icc s (s + h) ⊆ I := hI.out hs hsh
  have hFl : ∀ t ∈ Icc s (s + h), |F t - F s| ≤ K * (t - s) := by
    intro t ht
    have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF
      (fun x hx => (Real.norm_eq_abs _).trans_le (hK x hx)) hs (hsub ht)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at this
  have hg : ∀ t ∈ Ico s (s + h), HasDerivWithinAt (fun t => y t - y s - (t - s) * F s)
      (F t - F s) (Ici t) t := by
    intro t ht
    have htI : t ∈ I := hsub (Ico_subset_Icc_self ht)
    have h1 : HasDerivWithinAt y (F t) (Ici t) t :=
      ((hy t htI).mono ((Icc_subset_Icc_left ht.1).trans hsub)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE ht.2)
    exact ((h1.sub_const (y s)).sub (((hasDerivWithinAt_id t (Ici t)).sub_const s).mul_const
      (F s))).congr_deriv (by ring)
  have hyc : ContinuousOn y I := fun x hx => (hy x hx).continuousWithinAt
  have hgc : ContinuousOn (fun t => y t - y s - (t - s) * F s) (Icc s (s + h)) :=
    ((hyc.mono hsub).sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary hgc hg
    (B := fun t => K / 2 * ((t - s) * (t - s))) (B' := fun t => K * (t - s)) (by simp)
    (fun t => ((((hasDerivAt_id' t).sub_const s).mul ((hasDerivAt_id' t).sub_const s)).const_mul
      (K / 2)).congr_deriv (by ring))
    (fun t ht => (Real.norm_eq_abs _).trans_le (hFl t (Ico_subset_Icc_self ht)))
    (x := s + h) ⟨by linarith, le_rfl⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at this
  exact this

/-- The error of Euler's method: let `f` satisfy a Lipschitz condition in `y` with the constant
`L > 0` on `[x₀, x₀ + T] × ℝ`. Let `y` be a solution of `y' = f(x, y)`, `y(x₀) = y₀` on
`[x₀, x₀ + T]` that is twice differentiable, with `|y''| ≤ K` there. Let `h > 0` and `nh ≤ T`.
Then the Euler values satisfy, for `k = 0, 1, ..., n`,
`|y(x_k) - y_k| ≤ K h / (2L) (e^(L(x_k - x₀)) - 1)`.

In Lean: `y'` is the derivative within `[x₀, x₀ + T]`, so `y'(x) = f(x, y(x))`, and `y''` is given
as a function `y₂` that is the derivative of `x ↦ f(x, y(x))` within `[x₀, x₀ + T]`. -/
@[book "prop:euler-method-error"]
theorem ode_euler_error {f : ℝ → ℝ → ℝ} {x₀ y₀ T L K h : ℝ} {n : ℕ} {y y₂ : ℝ → ℝ}
    (hf : odeLipschitzY (Icc x₀ (x₀ + T) ×ˢ univ) f L) (hL : 0 < L)
    (hy : odeIsIVPSolution (Icc x₀ (x₀ + T) ×ˢ univ) f x₀ y₀ (Icc x₀ (x₀ + T)) y)
    (hy₂ : ∀ x ∈ Icc x₀ (x₀ + T),
      HasDerivWithinAt (fun t => f t (y t)) (y₂ x) (Icc x₀ (x₀ + T)) x)
    (hK : ∀ x ∈ Icc x₀ (x₀ + T), |y₂ x| ≤ K) (hh : 0 < h) (hnh : n * h ≤ T) :
    ∀ k ≤ n, |y (odeEulerX x₀ h k) - odeEulerY f x₀ y₀ h k| ≤
      K * h / (2 * L) * (Real.exp (L * (odeEulerX x₀ h k - x₀)) - 1) := by
  obtain ⟨⟨-, -, hsol⟩, -, hy₀⟩ := hy
  have hX : ∀ k ≤ n, odeEulerX x₀ h k ∈ Icc x₀ (x₀ + T) := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h1 : (k : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hk' hh.le
    have h2 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
    exact ⟨by simp only [odeEulerX]; linarith, by simp only [odeEulerX]; linarith⟩
  have hx₀I : x₀ ∈ Icc x₀ (x₀ + T) :=
    ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh.le]⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x₀ hx₀I)
  have hpos : 0 ≤ 1 + h * L := by nlinarith
  have hstep : ∀ k, k + 1 ≤ n →
      |y (odeEulerX x₀ h (k + 1)) - odeEulerY f x₀ y₀ h (k + 1)| ≤
        (1 + h * L) * |y (odeEulerX x₀ h k) - odeEulerY f x₀ y₀ h k| + K / 2 * (h * h) := by
    intro k hk
    have hk0 := hX k (by omega)
    have hk1 := hX (k + 1) hk
    have hXs : odeEulerX x₀ h (k + 1) = odeEulerX x₀ h k + h := by
      simp only [odeEulerX]
      push_cast
      ring
    rw [hXs] at hk1 ⊢
    have hloc : |y (odeEulerX x₀ h k + h) - y (odeEulerX x₀ h k) -
        h * f (odeEulerX x₀ h k) (y (odeEulerX x₀ h k))| ≤ K / 2 * (h * h) :=
      ode_euler_local ordConnected_Icc (fun x hx => (hsol x hx).2) hy₂ hK hk0 hk1 hh.le
    have hlip := hf.2 (odeEulerX x₀ h k) (y (odeEulerX x₀ h k)) (odeEulerY f x₀ y₀ h k)
      ⟨hk0, mem_univ _⟩ ⟨hk0, mem_univ _⟩
    set a := odeEulerX x₀ h k
    set e := y a - odeEulerY f x₀ y₀ h k
    have heq : y (a + h) - odeEulerY f x₀ y₀ h (k + 1) =
        (y (a + h) - y a - h * f a (y a)) + e +
          h * (f a (y a) - f a (odeEulerY f x₀ y₀ h k)) := by
      rw [odeEulerY]
      ring
    rw [heq]
    have h3 := abs_add_three (y (a + h) - y a - h * f a (y a)) e
      (h * (f a (y a) - f a (odeEulerY f x₀ y₀ h k)))
    have h4 : |h * (f a (y a) - f a (odeEulerY f x₀ y₀ h k))| ≤ h * (L * |e|) := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hlip hh.le
    linarith
  have hmain : ∀ k ≤ n, |y (odeEulerX x₀ h k) - odeEulerY f x₀ y₀ h k| ≤
      K * h / (2 * L) * ((1 + h * L) ^ k - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [odeEulerX, odeEulerY, hy₀]
    | succ k ih =>
      intro hk
      have h1 := hstep k hk
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hpos
      have h3 : (1 + h * L) * (K * h / (2 * L) * ((1 + h * L) ^ k - 1)) + K / 2 * (h * h) =
          K * h / (2 * L) * ((1 + h * L) ^ (k + 1) - 1) := by
        field_simp
        ring
      linarith
  intro k hk
  refine (hmain k hk).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg hK0 hh.le) (by linarith)))
  have h1 : (1 + h * L) ^ k ≤ Real.exp (h * L) ^ k :=
    pow_le_pow_left₀ hpos (by linarith [Real.add_one_le_exp (h * L)]) k
  have h2 : Real.exp (h * L) ^ k = Real.exp (L * (odeEulerX x₀ h k - x₀)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [odeEulerX]
    ring
  linarith

/-- The loop of Heun's method: from step `k` with the value `yk`, make `m` more steps and list
the new values. -/
noncomputable def odeHeunLoop (f : ℝ → ℝ → ℝ) (x₀ h : ℝ) : ℕ → ℕ → ℝ → List ℝ
  | 0, _, _ => []
  | m + 1, k, yk =>
    let x := x₀ + k * h
    let s₁ := f x yk
    let s₂ := f (x + h) (yk + h * s₁)
    let y := yk + h * (s₁ + s₂) / 2
    y :: odeHeunLoop f x₀ h m (k + 1) y

/-- Heun's method, as an algorithm.
1. input: the function `f`, the start `(x₀, y₀)`, the step `h > 0` and the number of steps `n`
2. for `k = 0, 1, ..., n - 1`:
3. set `s₁ = f(x_k, y_k)` and `s₂ = f(x_k + h, y_k + h s₁)`
4. set `y_{k+1} = y_k + h (s₁ + s₂) / 2`
5. return `y₀, y₁, ..., y_n`

In Lean: the result is the list `[y₀, y₁, ..., y_n]`, with `x_k = x₀ + kh`. -/
@[book "alg:heun-method"]
noncomputable def odeHeunRun (f : ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (n : ℕ) : List ℝ :=
  y₀ :: odeHeunLoop f x₀ h n 0 y₀

end Math3.N1
