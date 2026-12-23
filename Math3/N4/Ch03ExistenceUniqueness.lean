/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Math3.Core

/-!
# N4 Chapter 3: Existence and Uniqueness

The statements of Chapter 3 of N4 Ordinary Differential Equations. The book works in `ℝ^n`; here
`E` is a real normed space, and `ℝ^n` is the case `E = Fin n → ℝ`. The field `f(t, x)` of a system
`x' = f(t, x)` is a function `f : ℝ → E → E`, and the open set `U` of the book is a set of pairs
`(t, x)`. The field is defined on all of `ℝ × E`, and only its values on `U` matter.

A solution of `x' = f(t, x)` on an interval `J` is a function `x : ℝ → E` with its graph in `U`
and with the derivative `f(t, x(t))` within `J` at each `t ∈ J`, so that the end points of a
closed interval are allowed.

These statements are not stated here: `lem:exu-compact-lipschitz`, the Picard iterates in
`thm:exu-picard-lindelof`, the uniqueness `lem:exu-uniqueness`, the gluing of solutions
`lem:exu-gluing`, the existence of maximal solutions and their behaviour at the ends
(`thm:exu-maximal`, `thm:exu-blowup`, `cor:exu-blowup-strip`, `prop:exu-linear-growth`), the
theorem of Osgood `thm:exu-osgood`, the properties of the flow `thm:exu-flow`,
`prop:exu-orbits-disjoint`, and the change of time `prop:exu-time-change`.
-/

namespace Math3.N4

open Set Filter Topology Metric
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Lipschitz conditions -/

/-- The map `f : U → ℝ^n` is locally Lipschitz in `x` if each point of `U` has a neighbourhood
`V ⊆ U` and a number `L ≥ 0` with `‖f(t, x) - f(t, y)‖ ≤ L ‖x - y‖` for all
`(t, x), (t, y) ∈ V`.

In Lean: the neighbourhood `V` is a set in `𝓝 p`. -/
@[book "def:exu-locally-lipschitz"]
def IsLocallyLipschitzBook (f : ℝ → E → E) (U : Set (ℝ × E)) : Prop :=
  ∀ p ∈ U, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∃ L : ℝ, 0 ≤ L ∧
    ∀ t x y, (t, x) ∈ V → (t, y) ∈ V → ‖f t x - f t y‖ ≤ L * ‖x - y‖

/-- Let the partial derivatives `∂f_i/∂x_j` exist and be continuous on `U`. Then `f` is locally
Lipschitz in `x`.

In Lean: `U` is open, and the partial derivatives in `x` are given by a continuous map `D` from
`U` to the continuous linear maps of `E`, with `D (t, x)` the derivative of `f t` at `x`. The proof
takes a small ball around a point, on which `‖D‖` is bounded, and uses the mean value inequality
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`. -/
@[book "prop:exu-c1-lipschitz"]
theorem isLocallyLipschitz_of_fderiv_book {f : ℝ → E → E} {U : Set (ℝ × E)}
    {D : ℝ × E → E →L[ℝ] E} (hU : IsOpen U) (hD : ContinuousOn D U)
    (hf : ∀ t x, (t, x) ∈ U → HasFDerivAt (f t) (D (t, x)) x) :
    IsLocallyLipschitzBook f U := by
  intro p hp
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (hU.mem_nhds hp)) 1 one_pos
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.mp hU p hp
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hball : ∀ q ∈ ball p δ, q ∈ U ∧ ‖D q‖ ≤ ‖D p‖ + 1 := by
    intro q hq
    refine ⟨h₂ (ball_subset_ball (min_le_right _ _) hq), ?_⟩
    have h := h₁ (lt_of_lt_of_le (mem_ball.mp hq) (min_le_left _ _))
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (D q) (D p)]
  refine ⟨ball p.1 δ ×ˢ ball p.2 δ, ?_, ?_, ‖D p‖ + 1, by positivity, ?_⟩
  · rw [ball_prod_same]
    exact ball_mem_nhds p hδ
  · rw [ball_prod_same]
    exact fun q hq => (hball q hq).1
  · intro t x y hx hy
    have hz : ∀ z ∈ ball p.2 δ, (t, z) ∈ ball p δ := by
      intro z hz
      rw [← ball_prod_same]
      exact ⟨hx.1, hz⟩
    have h := (convex_ball p.2 δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f t) (f' := fun z => D (t, z))
      (fun z hz' => (hf t z (hball _ (hz z hz')).1).hasFDerivWithinAt)
      (fun z hz' => (hball _ (hz z hz')).2) hy.2 hx.2
    exact h

/-! ### Existence -/

/-- Two solutions of `x' = f(t, x)` on `[t₀ - h, t₀ + h]` with values in a set `S` on which `f` is
Lipschitz in `x`, and with the same value at `t₀`, are equal on this interval. -/
theorem ode_unique_Icc {f : ℝ → E → E} {t₀ h : ℝ} {S : Set E} {L : ℝ≥0} (h0 : 0 ≤ h)
    (hL : ∀ t ∈ Icc (t₀ - h) (t₀ + h), LipschitzOnWith L (f t) S) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt α (f t (α t)) (Icc (t₀ - h) (t₀ + h)) t ∧ α t ∈ S)
    (hβ : ∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt β (f t (β t)) (Icc (t₀ - h) (t₀ + h)) t ∧ β t ∈ S)
    (h₀ : β t₀ = α t₀) : EqOn β α (Icc (t₀ - h) (t₀ + h)) := by
  rcases h0.eq_or_lt with rfl | hpos
  · intro t ht
    have : t = t₀ := by linarith [ht.1, ht.2]
    rw [this, h₀]
  have hd : ∀ {γ : ℝ → E}, (∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt γ (f t (γ t)) (Icc (t₀ - h) (t₀ + h)) t ∧ γ t ∈ S) →
      ∀ t ∈ Ioo (t₀ - h) (t₀ + h), HasDerivAt γ (f t (γ t)) t := fun hγ t ht =>
    (hγ t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ODE_solution_unique_of_mem_Icc (s := fun _ => S)
    (fun t ht => hL t (Ioo_subset_Icc_self ht)) ⟨by linarith, by linarith⟩
    (fun t ht => (hβ t ht).1.continuousWithinAt) (hd hβ)
    (fun t ht => (hβ t (Ioo_subset_Icc_self ht)).2)
    (fun t ht => (hα t ht).1.continuousWithinAt) (hd hα)
    (fun t ht => (hα t (Ioo_subset_Icc_self ht)).2) h₀

/-- Under the hypotheses of Picard and Lindelöf in Mathlib, there is a solution with values in the
ball `B̄(x₀, r)`. -/
theorem exists_sol_mem_closedBall [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ}
    {t₀ : Icc tmin tmax} {x₀ : E} {r M L : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ r 0 M L) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧ α t ∈ closedBall x₀ r := by
  obtain ⟨α, hα₀, hα⟩ := hf.exists_eq_forall_mem_Icc_eq_picard (mem_closedBall_self le_rfl)
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf (mem_closedBall_self le_rfl)
  refine ⟨β.compProj, by rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀],
    fun t ht => ⟨?_, β.compProj_mem_closedBall hf.mul_max_le⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    β.continuous_compProj.continuousOn (fun _ ht' ↦ β.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hβ]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Let `f` be continuous and locally Lipschitz in `x`, and let `(t₀, x₀) ∈ U`. Let `a, r > 0` be
such that the box `R = [t₀ - a, t₀ + a] × B̄(x₀, r)` lies in `U`, let `M > 0` be a bound for `‖f‖`
on `R`, and let `h = min(a, r/M)`. Then the initial value problem `x' = f(t, x)`, `x(t₀) = x₀` has
exactly one solution on `[t₀ - h, t₀ + h]` with values in `B̄(x₀, r)`. The Picard iterates converge
to it uniformly.

In Lean: the field is Lipschitz in `x` with a constant `L` on the box, and continuous in `t`; for a
field that is locally Lipschitz this is `lem:exu-compact-lipschitz`. The space `E` is complete.

Partial: That the Picard iterates converge uniformly to the solution is left out. -/
@[book "thm:exu-picard-lindelof"]
theorem picard_lindelof_book [CompleteSpace E] {f : ℝ → E → E} {t₀ a : ℝ} {x₀ : E}
    {r M L : ℝ≥0} (ha : 0 < a) (hM : 0 < M)
    (hlip : ∀ t ∈ Icc (t₀ - a) (t₀ + a), LipschitzOnWith L (f t) (closedBall x₀ r))
    (hcont : ∀ x ∈ closedBall x₀ r, ContinuousOn (f · x) (Icc (t₀ - a) (t₀ + a)))
    (hbound : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ x ∈ closedBall x₀ r, ‖f t x‖ ≤ M) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ (∀ t ∈ Icc (t₀ - min a (r / M)) (t₀ + min a (r / M)),
        HasDerivWithinAt α (f t (α t)) (Icc (t₀ - min a (r / M)) (t₀ + min a (r / M))) t ∧
          α t ∈ closedBall x₀ r) ∧
      ∀ β : ℝ → E, β t₀ = x₀ → (∀ t ∈ Icc (t₀ - min a (r / M)) (t₀ + min a (r / M)),
        HasDerivWithinAt β (f t (β t)) (Icc (t₀ - min a (r / M)) (t₀ + min a (r / M))) t ∧
          β t ∈ closedBall x₀ r) →
        EqOn β α (Icc (t₀ - min a (r / M)) (t₀ + min a (r / M))) := by
  set h := min a ((r : ℝ) / M)
  have hM' : (0 : ℝ) < M := hM
  have hh0 : 0 ≤ h := le_min ha.le (div_nonneg r.coe_nonneg hM'.le)
  have hha : h ≤ a := min_le_left _ _
  have hIcc : Icc (t₀ - h) (t₀ + h) ⊆ Icc (t₀ - a) (t₀ + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hPL : IsPicardLindelof f (tmin := t₀ - h) (tmax := t₀ + h)
      ⟨t₀, by constructor <;> linarith⟩ x₀ r 0 M L :=
    { lipschitzOnWith := fun t ht => hlip t (hIcc ht)
      continuousOn := fun x hx => (hcont x hx).mono hIcc
      norm_le := fun t ht x hx => hbound t (hIcc ht) x hx
      mul_max_le := by
        change (M : ℝ) * max (t₀ + h - t₀) (t₀ - (t₀ - h)) ≤ (r : ℝ) - ((0 : ℝ≥0) : ℝ)
        rw [show t₀ + h - t₀ = h by ring, show t₀ - (t₀ - h) = h by ring, max_self,
          NNReal.coe_zero, sub_zero]
        calc (M : ℝ) * h ≤ M * (r / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM'.le
          _ = r := by field_simp }
  obtain ⟨α, hα₀, hα⟩ := exists_sol_mem_closedBall hPL
  exact ⟨α, hα₀, hα, fun β hβ₀ hβ =>
    ode_unique_Icc hh0 (fun t ht => hlip t (hIcc ht)) hα hβ (hβ₀.trans hα₀.symm)⟩

/-! ### Maximal solutions -/

/-- A solution of `x' = f(t, x)` on an interval `J`: the graph of `x` on `J` lies in `U`, and `x`
has the derivative `f(t, x(t))` within `J` at each `t ∈ J`. -/
def IsODESolBook (f : ℝ → E → E) (U : Set (ℝ × E)) (x : ℝ → E) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, (t, x t) ∈ U ∧ HasDerivWithinAt x (f t (x t)) J t

/-- A solution `x : J → ℝ^n` of `x' = f(t, x)` is a maximal solution if there is no solution on an
interval `J' ⊋ J` that agrees with `x` on `J`. Its interval `J` is then the maximal interval of the
solution.

In Lean: `J` is an interval (`OrdConnected`), `x` is a solution on `J`, and no solution on a larger
interval agrees with `x` on `J`. -/
@[book "def:exu-maximal"]
def IsMaximalSolBook (f : ℝ → E → E) (U : Set (ℝ × E)) (x : ℝ → E) (J : Set ℝ) : Prop :=
  J.OrdConnected ∧ IsODESolBook f U x J ∧
    ∀ (J' : Set ℝ) (y : ℝ → E), J'.OrdConnected → J ⊂ J' → EqOn y x J → ¬ IsODESolBook f U y J'

/-- Let `ω : [0, ∞) → [0, ∞)` be continuous and increasing, with `ω(0) = 0`, `ω(r) > 0` for
`r > 0`, and `∫_0^1 dr / ω(r) = ∞`. Such a function is a modulus of Osgood.

In Lean: the integral is the integral `∫⁻` of the function `1 / ω` with values in `[0, ∞]`, over
`(0, 1]`. -/
@[book "def:exu-osgood-condition"]
def IsOsgoodModulusBook (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 ∧ (∀ r, 0 < r → 0 < ω r) ∧
    ∫⁻ r in Ioc 0 1, ENNReal.ofReal (1 / ω r) = ∞

/-- The map `f` satisfies the Osgood condition with the modulus `ω` if
`‖f(t, x) - f(t, y)‖ ≤ ω(‖x - y‖)` for all `(t, x), (t, y) ∈ U`.

In Lean: the modulus `ω` is a function with `IsOsgoodModulusBook ω`. -/
@[book "def:exu-osgood-condition"]
def SatisfiesOsgoodBook (f : ℝ → E → E) (U : Set (ℝ × E)) (ω : ℝ → ℝ) : Prop :=
  IsOsgoodModulusBook ω ∧
    ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → ‖f t x - f t y‖ ≤ ω ‖x - y‖

/-! ### Flows -/

/-- For `ξ ∈ W` let `J(ξ)` be the maximal interval of the solution of `x' = f(x)` with `x(0) = ξ`,
and let `φ_t(ξ)` be the value of this solution at the time `t ∈ J(ξ)`. The map
`(t, ξ) ↦ φ_t(ξ)` is the flow of the system.

In Lean: a predicate on the pair `(J, φ)`. It says that for each `ξ ∈ W`, the function
`t ↦ φ t ξ` is the maximal solution of `x' = f(x)` in `W` with the value `ξ` at `0`, on the
interval `J ξ` that contains `0`. By the uniqueness of maximal solutions, there is at most one
such pair on the points of `W`. -/
@[book "def:exu-flow"]
def IsFlowBook (f : E → E) (W : Set E) (J : E → Set ℝ) (φ : ℝ → E → E) : Prop :=
  ∀ ξ ∈ W, (0 : ℝ) ∈ J ξ ∧ φ 0 ξ = ξ ∧ IsMaximalSolBook (fun _ => f) (univ ×ˢ W) (φ · ξ) (J ξ)

/-- The orbit of a point `ξ ∈ W` is the set `{φ_t(ξ) : t ∈ J(ξ)}` of the points of its maximal
solution.

In Lean: the image of `J ξ` under `t ↦ φ t ξ`. -/
@[book "def:exu-orbit"]
def orbitBook (J : E → Set ℝ) (φ : ℝ → E → E) (ξ : E) : Set E :=
  (φ · ξ) '' J ξ

/-- The part of the orbit with `t ≥ 0` is the forward orbit; the part with `t ≤ 0` is the
backward orbit.

In Lean: the forward orbit, the image of `J ξ ∩ [0, ∞)`. -/
@[book "def:exu-orbit"]
def forwardOrbitBook (J : E → Set ℝ) (φ : ℝ → E → E) (ξ : E) : Set E :=
  (φ · ξ) '' (J ξ ∩ Ici 0)

/-- A set `S ⊆ W` is an invariant set if the orbit of each point of `S` lies in `S`:
`φ_t(ξ) ∈ S` for all `ξ ∈ S` and `t ∈ J(ξ)`.

In Lean: the condition on the flow `(J, φ)`. -/
@[book "def:exu-invariant"]
def IsInvariantBook (J : E → Set ℝ) (φ : ℝ → E → E) (S : Set E) : Prop :=
  ∀ ξ ∈ S, ∀ t ∈ J ξ, φ t ξ ∈ S

/-- A set `S` is positively invariant if `φ_t(ξ) ∈ S` for all `ξ ∈ S` and all `t ∈ J(ξ)` with
`t ≥ 0`. -/
@[book "def:exu-invariant"]
def IsPositivelyInvariantBook (J : E → Set ℝ) (φ : ℝ → E → E) (S : Set E) : Prop :=
  ∀ ξ ∈ S, ∀ t ∈ J ξ, 0 ≤ t → φ t ξ ∈ S

/-- A function `H : W → ℝ` of class `C^1` is a first integral of `x' = f(x)` if
`∇H(x) · f(x) = 0` for all `x ∈ W`.

In Lean: the product `∇H(x) · f(x)` is the value `fderiv ℝ H x (f x)` of the derivative of `H` at
`x` on the vector `f x`. -/
@[book "def:exu-first-integral"]
def IsFirstIntegralBook (H : E → ℝ) (f : E → E) (W : Set E) : Prop :=
  ContDiffOn ℝ 1 H W ∧ ∀ x ∈ W, fderiv ℝ H x (f x) = 0

end Math3.N4
