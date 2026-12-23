/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Math3.Core

/-!
# N4 Chapter 1: First-Order Equations

The statements of Chapter 1 of N4 Ordinary Differential Equations. A solution of `y' = f(t, y)` on
a set `J` is a function `y : ℝ → ℝ` with `HasDerivAt y (f t (y t)) t` at each `t ∈ J`; the values
of `y` outside `J` play no part. A function on the plane is a function on `ℝ × ℝ`.

These statements are not stated here: the fences `prop:foe-fences`, the test for exactness
`thm:foe-exact-test`, the second part of `prop:foe-exact-levels` on the solution through a point,
the integrating factors `prop:foe-integrating-factor`, the phase line `thm:foe-phase-line`, the
sign test `prop:foe-sign-test`, and the bifurcations (`def:foe-bifurcation`,
`lem:foe-no-bifurcation`, `prop:foe-saddle-node`).
-/

namespace Math3.N4

open Set Filter Topology

/-! ### Slope fields and exact equations -/

/-- The isocline of slope `c` of the equation `y' = f(t, y)` on an open set `U` of the plane is the
set `{(t, y) ∈ U : f(t, y) = c}`. The isocline of slope `0` is the nullcline.

In Lean: a set of points of `ℝ × ℝ`. -/
@[book "def:foe-isocline"]
def isoclineBook (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (c : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ U | f p.1 p.2 = c}

/-- A potential of the equation `M + N y' = 0` on `U` is a function `F` with `F_t = M` and
`F_y = N` on `U`.

In Lean: at each point `p ∈ U` the function `F` has the derivative `M p • fst + N p • snd`, the
linear map with the partial derivatives `M p` and `N p`. When `M` and `N` are continuous, `F` is
then of class `C^1` on an open set `U`. -/
@[book "def:foe-exact"]
def IsPotentialBook (F M N : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, HasFDerivAt F
    (M p • ContinuousLinearMap.fst ℝ ℝ ℝ + N p • ContinuousLinearMap.snd ℝ ℝ ℝ) p

/-- The equation `M + N y' = 0` is exact on `U` if it has a potential on `U`.

In Lean: the existence of a function `F` with `IsPotentialBook F M N U`. -/
@[book "def:foe-exact"]
def IsExactBook (M N : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ F, IsPotentialBook F M N U

/-- Let `F` be a potential of `M + N y' = 0` on `U`. A differentiable function `y` on an interval
`J`, with its graph in `U`, solves the equation if and only if `F(t, y(t))` is constant on `J`.

In Lean: the first part of the proposition, for an open interval `J = (a, b)`. The derivative of
`y` at `t` is `y' t`.

Partial: Part 2, that there is exactly one solution near a point `(t₀, y₀)` with `N(t₀, y₀) ≠ 0`,
and that its graph is a part of a level set of `F`, is left out. -/
@[book "prop:foe-exact-levels"]
theorem exact_solution_iff_const {F M N : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hF : IsPotentialBook F M N U) {y y' : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) (hU : ∀ t ∈ Ioo a b, (t, y t) ∈ U) :
    (∀ t ∈ Ioo a b, M (t, y t) + N (t, y t) * y' t = 0) ↔
      ∃ C, ∀ t ∈ Ioo a b, F (t, y t) = C := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => F (s, y s))
      (M (t, y t) + N (t, y t) * y' t) t := by
    intro t ht
    have h := (hF _ (hU t ht)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hy t ht))
    convert h using 1
    · rfl
    · simp
  constructor
  · intro h
    refine isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    simpa [h t ht] using (hd t ht).deriv
  · rintro ⟨C, hC⟩ t ht
    have hc : HasDerivAt (fun s => F (s, y s)) 0 t := by
      refine (hasDerivAt_const t C).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hC s hs
    exact (hd t ht).unique hc

/-! ### Substitutions -/

/-- A homogeneous equation of first order is an equation `y' = F(y / t)`, considered where
`t ≠ 0`.

In Lean: `y` solves the equation on a set `J` if `t ≠ 0` and `y` has the derivative `F (y t / t)`
at each `t ∈ J`. -/
@[book "def:foe-homogeneous"]
def IsHomogeneousSolBook (F : ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, t ≠ 0 ∧ HasDerivAt y (F (y t / t)) t

/-- A differentiable function `y` on an interval where `t ≠ 0` solves `y' = F(y / t)` if and only
if `v = y / t` solves the separable equation `t v' = F(v) - v`.

In Lean: on a set `J` with `0 ∉ J`. The equation for `v` is `v' = (F(v) - v) / t`. -/
@[book "prop:foe-homogeneous"]
theorem homogeneous_iff {F : ℝ → ℝ} {y : ℝ → ℝ} {J : Set ℝ} (hJ : ∀ t ∈ J, t ≠ 0) :
    IsHomogeneousSolBook F y J ↔
      ∀ t ∈ J, HasDerivAt (fun s => y s / s) ((F (y t / t) - y t / t) / t) t := by
  have key : ∀ t, t ≠ 0 → (HasDerivAt y (F (y t / t)) t ↔
      HasDerivAt (fun s => y s / s) ((F (y t / t) - y t / t) / t) t) := by
    intro t ht
    constructor
    · intro h
      convert h.div (hasDerivAt_id t) ht using 1
      · rfl
      · simp only [id_eq]
        field_simp
    · intro h
      have h2 := (hasDerivAt_id t).mul h
      have he : (fun s => s * (y s / s)) =ᶠ[𝓝 t] y := by
        filter_upwards [eventually_ne_nhds ht] with s hs
        field_simp
      convert h2.congr_of_eventuallyEq he.symm using 1
      simp only [id]
      field_simp
      ring
  constructor
  · intro h t ht
    exact (key t (hJ t ht)).1 (h t ht).2
  · intro h t ht
    exact ⟨hJ t ht, (key t (hJ t ht)).2 (h t ht)⟩

/-- Let `n ≠ 0, 1`. A Bernoulli equation is an equation `y' + p(t) y = q(t) y^n`.

In Lean: `y` solves the equation on a set `J` if it has the derivative `q t * y t ^ n - p t * y t`
at each `t ∈ J`, with the real power `y t ^ n`. The conditions on `n` are not part of the
definition. -/
@[book "def:foe-bernoulli"]
def IsBernoulliSolBook (p q : ℝ → ℝ) (n : ℝ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt y (q t * y t ^ n - p t * y t) t

/-- Let `y` be a positive differentiable function on an interval `J`, and let `w = y^(1 - n)`.
Then `y` solves `y' + p(t) y = q(t) y^n` on `J` if and only if `w` solves the linear equation
`w' + (1 - n) p(t) w = (1 - n) q(t)`.

In Lean: the derivative of `y` at `t` is `y' t`, and `n ≠ 1`. -/
@[book "prop:foe-bernoulli"]
theorem bernoulli_iff {p q y y' : ℝ → ℝ} {n : ℝ} {J : Set ℝ} (hn : n ≠ 1)
    (hy : ∀ t ∈ J, HasDerivAt y (y' t) t) (hpos : ∀ t ∈ J, 0 < y t) :
    IsBernoulliSolBook p q n y J ↔ ∀ t ∈ J, HasDerivAt (fun s => y s ^ (1 - n))
      ((1 - n) * q t - (1 - n) * p t * y t ^ (1 - n)) t := by
  have h1n : (1 - n) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have key : ∀ t ∈ J, (y' t = q t * y t ^ n - p t * y t ↔ HasDerivAt (fun s => y s ^ (1 - n))
      ((1 - n) * q t - (1 - n) * p t * y t ^ (1 - n)) t) := by
    intro t ht
    have hr := hpos t ht
    have hw := (hy t ht).rpow_const (p := 1 - n) (Or.inl hr.ne')
    have ha : 0 < y t ^ n := Real.rpow_pos_of_pos hr n
    have e1 : y t ^ (1 - n - 1) = (y t ^ n)⁻¹ := by
      rw [show 1 - n - 1 = -n by ring, Real.rpow_neg hr.le]
    have e2 : y t ^ (1 - n) = y t * (y t ^ n)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le]
    rw [e1] at hw
    rw [e2]
    constructor
    · intro h
      convert hw using 1
      rw [h]
      field_simp
    · intro h
      have hu := hw.unique h
      field_simp at hu
      rw [hu]
      ring
  constructor
  · intro h t ht
    exact (key t ht).1 ((hy t ht).unique (h t ht))
  · intro h t ht
    rw [← (key t ht).2 (h t ht)]
    exact hy t ht

/-- A Riccati equation is an equation `y' = q₀(t) + q₁(t) y + q₂(t) y^2`.

In Lean: `y` solves the equation on a set `J` if it has the derivative
`q₀ t + q₁ t * y t + q₂ t * y t ^ 2` at each `t ∈ J`. -/
@[book "def:foe-riccati"]
def IsRiccatiSolBook (q₀ q₁ q₂ : ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt y (q₀ t + q₁ t * y t + q₂ t * y t ^ 2) t

/-- Let `y₁` solve the Riccati equation on `J`. A function `y = y₁ + 1/v`, with `v ≠ 0`
differentiable, is a solution if and only if `v` solves `v' = -(q₁ + 2 q₂ y₁) v - q₂`.

In Lean: part 1 of the theorem. The derivative of `v` at `t` is `v' t`. Part 2 is
`riccati_iff_second_order`. -/
@[book "thm:foe-riccati-linear"]
theorem riccati_iff_linear {q₀ q₁ q₂ y₁ v v' : ℝ → ℝ} {J : Set ℝ}
    (hy₁ : IsRiccatiSolBook q₀ q₁ q₂ y₁ J) (hv : ∀ t ∈ J, HasDerivAt v (v' t) t)
    (hv₀ : ∀ t ∈ J, v t ≠ 0) :
    IsRiccatiSolBook q₀ q₁ q₂ (fun s => y₁ s + 1 / v s) J ↔
      ∀ t ∈ J, v' t = -(q₁ t + 2 * q₂ t * y₁ t) * v t - q₂ t := by
  have hd : ∀ t ∈ J, HasDerivAt (fun s => y₁ s + 1 / v s)
      (q₀ t + q₁ t * y₁ t + q₂ t * y₁ t ^ 2 + -v' t / v t ^ 2) t := by
    intro t ht
    have h := (hy₁ t ht).add ((hv t ht).inv (hv₀ t ht))
    simp only [one_div]
    exact h
  have key : ∀ t ∈ J, (q₀ t + q₁ t * y₁ t + q₂ t * y₁ t ^ 2 + -v' t / v t ^ 2 =
      q₀ t + q₁ t * (y₁ t + 1 / v t) + q₂ t * (y₁ t + 1 / v t) ^ 2 ↔
      v' t = -(q₁ t + 2 * q₂ t * y₁ t) * v t - q₂ t) := by
    intro t ht
    have h0 := hv₀ t ht
    constructor
    · intro h
      field_simp at h
      linear_combination -h
    · intro h
      rw [h]
      field_simp
      ring
  constructor
  · intro h t ht
    exact (key t ht).1 ((hd t ht).unique (h t ht))
  · intro h t ht
    have e := (key t ht).2 (h t ht)
    rw [← e]
    exact hd t ht

/-- Let `q₂` be of class `C^1` with no zeros on `J`. A function `y = -u'/(q₂ u)`, with `u` twice
differentiable and with no zeros, is a solution of the Riccati equation if and only if `u` solves
the linear equation of second order `u'' - (q₁ + q₂'/q₂) u' + q₀ q₂ u = 0`.

In Lean: part 2 of the theorem. The derivatives at `t` are `q₂' t`, `u' t` and `u'' t`, and `q₂'`
need not be continuous. -/
@[book "thm:foe-riccati-linear"]
theorem riccati_iff_second_order {q₀ q₁ q₂ q₂' u u' u'' : ℝ → ℝ} {J : Set ℝ}
    (hq : ∀ t ∈ J, HasDerivAt q₂ (q₂' t) t) (hq₀ : ∀ t ∈ J, q₂ t ≠ 0)
    (hu : ∀ t ∈ J, HasDerivAt u (u' t) t) (hu' : ∀ t ∈ J, HasDerivAt u' (u'' t) t)
    (hu₀ : ∀ t ∈ J, u t ≠ 0) :
    IsRiccatiSolBook q₀ q₁ q₂ (fun s => -u' s / (q₂ s * u s)) J ↔
      ∀ t ∈ J, u'' t - (q₁ t + q₂' t / q₂ t) * u' t + q₀ t * q₂ t * u t = 0 := by
  refine forall₂_congr fun t ht => ?_
  have h1 := hq₀ t ht
  have h2 := hu₀ t ht
  have hd := (hu' t ht).neg.div ((hq t ht).mul (hu t ht)) (mul_ne_zero h1 h2)
  have key : (-u'' t * (q₂ t * u t) - -u' t * (q₂' t * u t + q₂ t * u' t)) / (q₂ t * u t) ^ 2 -
      (q₀ t + q₁ t * (-u' t / (q₂ t * u t)) + q₂ t * (-u' t / (q₂ t * u t)) ^ 2) =
      -(u'' t - (q₁ t + q₂' t / q₂ t) * u' t + q₀ t * q₂ t * u t) / (q₂ t * u t) := by
    field_simp
    ring
  have h3 : HasDerivAt (fun s => -u' s / (q₂ s * u s)) _ t := hd
  constructor
  · intro h
    have e := h3.unique h
    simp only [Pi.neg_apply, Pi.mul_apply] at e
    rw [← sub_eq_zero, key, div_eq_zero_iff, neg_eq_zero] at e
    exact e.resolve_right (mul_ne_zero h1 h2)
  · intro h
    refine h3.congr_deriv (sub_eq_zero.1 ?_)
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [key, h, neg_zero, zero_div]

/-! ### Autonomous equations -/

/-- An autonomous equation is an equation `y' = f(y)`, in which the right side does not depend on
`t`.

In Lean: `y` solves the equation on a set `J` if it has the derivative `f (y t)` at each
`t ∈ J`. The condition that `f` is of class `C^1` is not part of the definition. -/
@[book "def:foe-autonomous"]
def IsAutonomousSolBook (f : ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt y (f (y t)) t

/-- A point `c` with `f(c) = 0` is an equilibrium of `y' = f(y)`. The constant function `y = c`
is then a solution.

In Lean: the condition `f c = 0`. -/
@[book "def:foe-equilibrium"]
def IsEquilibriumBook (f : ℝ → ℝ) (c : ℝ) : Prop :=
  f c = 0

/-- The constant function at an equilibrium is a solution on each set. -/
theorem IsEquilibriumBook.isAutonomousSolBook {f : ℝ → ℝ} {c : ℝ} (h : IsEquilibriumBook f c)
    (J : Set ℝ) : IsAutonomousSolBook f (fun _ => c) J := by
  intro t _
  rw [h]
  exact hasDerivAt_const t c

end Math3.N4
