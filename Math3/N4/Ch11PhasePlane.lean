/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.N4.Ch10Lyapunov

/-!
# N4 Ordinary Differential Equations, Chapter 11: the phase plane

The Lean form of the definitions and results of Chapter 11 of N4 Ordinary Differential Equations.
The planar system is `x' = f(x, y)`, `y' = g(x, y)`, with `f` and `g` real functions on `ℝ × ℝ`.
The Euclidean length of a vector `(u, v)` is `√(u² + v²)`, written out, since the norm of `ℝ × ℝ`
in Mathlib is the maximum norm. Mathlib has no theory of planar systems, so the definitions are
made here.

These statements are not stated here: the monotone solutions `prop:phpl-monotone`, the third part
of `thm:phpl-energy`, the period `prop:phpl-period` and the closed orbits `cor:phpl-minimum`, the
closed orbits and the averages in `thm:phpl-lotka-volterra`, the lift of an angle `lem:phpl-lift`,
the lemma of the dog `lem:phpl-dog`, the homotopy invariance `thm:phpl-index-homotopy`, the zero in
a disc `cor:phpl-index-disc`, the closed level `prop:phpl-closed-level`, the index of a linear
equilibrium `prop:phpl-index-types`, the sum of the indices `thm:phpl-index-sum`, the theorem of
Hopf `lem:phpl-hopf`, the index of a closed orbit `thm:phpl-orbit-encloses`, the strict decrease and
the closed orbits in `prop:phpl-gradient-no-cycle`, and the criterion of Dulac `thm:phpl-dulac`.
-/

namespace Math3.N4

open Set Real

/-! ### Nullclines -/

/-- The nullcline of `x'` for the system `x' = f(x, y)`, `y' = g(x, y)` is the set `{f = 0}`. -/
@[book "def:phpl-nullcline"]
def xNullclineBook (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | f z = 0}

/-- The nullcline of `y'` is the set `{g = 0}`. -/
@[book "def:phpl-nullcline"]
def yNullclineBook (g : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | g z = 0}

/-! ### Conservative systems -/

/-- Let `I` be an open interval and `V : I → ℝ` of class `C^2`. The system `x' = y`, `y' = -V'(x)`
on `W = I × ℝ` is a conservative system, and `V` is its potential energy.

In Lean: the field `(x, y) ↦ (y, -V'(x))` on `ℝ × ℝ`, with `V'` the derivative `deriv V`. The
conditions on `V` are not part of the definition. -/
@[book "def:phpl-conservative"]
noncomputable def conservativeFieldBook (V : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -deriv V z.1)

/-- The function `E(x, y) = y²/2 + V(x)` is the energy of the conservative system. -/
@[book "def:phpl-conservative"]
noncomputable def energyBook (V : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + V z.1

/-- For the conservative system, the energy `E` is a first integral, so each orbit lies in a level
set of `E`.

In Lean: the first statement. `V` has the derivative `V'` at each point, and `(x, y)` solves
`x' = y`, `y' = -V'(x)`. Then the derivative of `E(x(t), y(t))` is `0`. -/
@[book "thm:phpl-energy"]
theorem energy_deriv_book (V V' : ℝ → ℝ) (hV : ∀ u, HasDerivAt V (V' u) u) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (y t) t) (hy : ∀ t, HasDerivAt y (-V' (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => energyBook V (x s, y s)) 0 t := by
  have h : HasDerivAt (fun s => y s ^ 2 / 2 + V (x s))
      (((2 : ℕ) : ℝ) * y t ^ (2 - 1) * -V' (x t) / 2 + V' (x t) * y t) t :=
    (((hy t).pow 2).div_const 2).add ((hV (x t)).comp t (hx t))
  exact h.congr_deriv (by push_cast; ring)

/-- If `(x(t), y(t))` is a solution, then so is `(x(-t), -y(-t))`, so the portrait is symmetric
about the `x`-axis with the direction of time reversed.

In Lean: the second statement, with the same conditions as above.

Partial: Part 3, on the equilibria `(c, 0)` with `V'(c) = 0` and the saddles for `V''(c) < 0`, is
left out. -/
@[book "thm:phpl-energy"]
theorem energy_reversal_book (V' : ℝ → ℝ) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (y t) t) (hy : ∀ t, HasDerivAt y (-V' (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => x (-s)) (-y (-t)) t ∧
      HasDerivAt (fun s => -y (-s)) (-V' (x (-t))) t := by
  have h1 : HasDerivAt (fun s => x (-s)) (y (-t) * -1) t := (hx (-t)).comp t (hasDerivAt_neg t)
  have h2 : HasDerivAt (fun s => -y (-s)) (-(-V' (x (-t)) * -1)) t :=
    ((hy (-t)).comp t (hasDerivAt_neg t)).neg
  exact ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring)⟩

/-! ### The system of Lotka and Volterra -/

/-- Let `a, b, c, d > 0`. The Lotka-Volterra system is `x' = x (a - b y)`, `y' = y (-c + d x)` on
the closed quadrant `x, y ≥ 0`. Here `x` is the size of the prey population and `y` that of the
predators.

In Lean: the field on `ℝ × ℝ`. The signs of `a, b, c, d` and the quadrant are not part of the
definition. -/
@[book "def:phpl-lotka-volterra"]
def lotkaVolterraBook (a b c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (a - b * z.2), z.2 * (-c + d * z.1))

/-- Every orbit of the Lotka-Volterra system in the open quadrant `Q` other than the equilibrium
`p` is a closed orbit around `p`, the level curve of `H(x, y) = d x - c log x + b y - a log y`
through its points.

In Lean: the first step of the proof. Along a solution in `Q`, the derivative of `H(x(t), y(t))` is
`0`, so the orbit lies in a level curve of `H`.

Partial: That every orbit in `Q` other than `p` is a closed orbit around `p`, and the averages of
`x` and `y` over a period, are left out. -/
theorem lotka_volterra_integral_book (a b c d : ℝ) (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (x t * (a - b * y t)) t) (hy : HasDerivAt y (y t * (-c + d * x t)) t)
    (hx0 : 0 < x t) (hy0 : 0 < y t) :
    HasDerivAt (fun s => d * x s - c * log (x s) + b * y s - a * log (y s)) 0 t := by
  have hx1 : x t ≠ 0 := hx0.ne'
  have hy1 : y t ≠ 0 := hy0.ne'
  convert (((hx.const_mul d).sub ((hx.log hx1).const_mul c)).add (hy.const_mul b)).sub
    ((hy.log hy1).const_mul a) using 1
  field_simp
  ring

/-! ### The index -/

/-- Let `γ` be a closed curve on which the field `F` has no zero. Let `θ` be a continuous angle of
`u = F ∘ γ / ‖F ∘ γ‖`. The index of the curve `γ` with respect to `F` is
`I_F(γ) = (θ(1) - θ(0)) / 2π`.

In Lean: the property that the number `k` is the index. The curve is continuous on `[0, 1]` with
`γ(0) = γ(1)`, and `θ` is a continuous angle of `F ∘ γ` on `[0, 1]`. The lemma `lem:phpl-lift` of
the book gives such an angle and shows that `k` does not depend on it. -/
@[book "def:phpl-index-curve"]
def IsIndexCurveBook (F : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (k : ℝ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, F (γ s) ≠ 0) ∧
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, F (γ s) =
        √((F (γ s)).1 ^ 2 + (F (γ s)).2 ^ 2) • (cos (θ s), sin (θ s))) ∧
      k = (θ 1 - θ 0) / (2 * π)

/-- Let `p` be an equilibrium of `F`, and let `r₀ > 0` be such that the closed disc of radius `r₀`
about `p` contains no other equilibrium. The index of the equilibrium `p` is `I_F(γ_r)`, where
`γ_r(s) = p + r (cos 2πs, sin 2πs)` and `0 < r ≤ r₀`.

In Lean: the property that the number `k` is the index. The condition that the disc lies in `W` is
not part of the definition. -/
@[book "def:phpl-index-equilibrium"]
def IsIndexEquilibriumBook (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (k : ℝ) : Prop :=
  F p = 0 ∧ ∃ r₀ > 0, (∀ z : ℝ × ℝ, (z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2 ≤ r₀ ^ 2 → z ≠ p → F z ≠ 0) ∧
    ∀ r ∈ Ioc 0 r₀, IsIndexCurveBook F (fun s => p + r • (cos (2 * π * s), sin (2 * π * s))) k

/-! ### Gradient systems and Dulac functions -/

/-- Let `V : W → ℝ` be of class `C^2`. Along each solution of `x' = -∇V(x)` that is not an
equilibrium, `V` decreases strictly.

In Lean: for the plane `ℝ²`, written `EuclideanSpace ℝ (Fin 2)`, and a differentiable `V`. Along
each solution `V` does not increase. It is the case `n = 2` of `gradient_antitone_book` of Chapter
10.

Partial: That `V` decreases strictly and that there is no closed orbit are left out. -/
theorem gradient_antitone_plane_book (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hV : ∀ z, DifferentiableAt ℝ V z) (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ t, HasDerivAt x (gradientFieldBook V (x t)) t) :
    Antitone (fun s => V (x s)) :=
  gradient_antitone_book V hV x hx

/-- The divergence `div (B F) = ∂(B f)/∂x + ∂(B g)/∂y` of the field `B F = (B f, B g)`. -/
noncomputable def divProductBook (B f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun w => B w * f w) z (1, 0) + fderiv ℝ (fun w => B w * g w) z (0, 1)

/-- Let `D ⊆ W` be open. A function `B : D → ℝ` of class `C^1` is a Dulac function for `F = (f, g)`
on `D` if `div (B F) = ∂(B f)/∂x + ∂(B g)/∂y` is `≥ 0` at every point of `D` or `≤ 0` at every
point of `D`, and is not identically `0` on any nonempty open subset of `D`.

In Lean: `B` is a function on `ℝ × ℝ` of class `C^1` on `D`, and the divergence is
`divProductBook`. -/
@[book "def:phpl-dulac"]
def IsDulacBook (B f g : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ 1 B D ∧
    ((∀ z ∈ D, 0 ≤ divProductBook B f g z) ∨ ∀ z ∈ D, divProductBook B f g z ≤ 0) ∧
    ∀ U ⊆ D, IsOpen U → U.Nonempty → ∃ z ∈ U, divProductBook B f g z ≠ 0

end Math3.N4
