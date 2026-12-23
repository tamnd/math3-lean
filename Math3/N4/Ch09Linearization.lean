/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 9: linearization

The Lean form of the definitions and results of Chapter 9 of N4 Ordinary Differential Equations.
The autonomous system is `x' = f(x)` with `f : E → E` on a normed space `E`. As in Chapter 3, the
flow is a pair `(J, φ)`: `J ξ` is the interval of the maximal solution from `ξ`, and `φ t ξ` is its
value at the time `t`. Mathlib has no theory of the linearization of a flow, so the definitions are
made here.

These statements are not stated here: the derivative of the flow `prop:lzn-flow-derivative`, the
adapted inner product `lem:lzn-adapted`, the attracting and repelling equilibria
`thm:lzn-attracting` and `prop:lzn-repelling`, the conjugacy on a line `prop:lzn-one-dimension`,
the theorem of Hartman and Grobman `thm:lzn-hartman-grobman`, the stable manifold theorem
`thm:lzn-stable-manifold`, the planar saddle `prop:lzn-planar-saddle`, the linearization and the
limits of the solutions in `prop:lzn-center-fails`, and the theorem of Hopf `thm:lzn-hopf`.
-/

namespace Math3.N4

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The linearization -/

/-- Let `p` be an equilibrium of `x' = f(x)`, with `f` of class `C^1`. The linear system
`y' = A y` with `A = Df(p)` is the linearization of the system at `p`.

In Lean: the linear map `A = Df(p)`, the Fréchet derivative `fderiv ℝ f p`. The linear system is
`y' = A y` with this `A`. -/
@[book "def:lzn-linearization"]
noncomputable def linearizationBook (f : E → E) (p : E) : E →L[ℝ] E :=
  fderiv ℝ f p

/-! ### Hyperbolic equilibria -/

/-- A real `n × n` matrix `A` is hyperbolic when no eigenvalue of `A` has real part `0`.

In Lean: the eigenvalues are the complex roots of the characteristic polynomial of `A`, seen as a
complex matrix. -/
@[book "def:lzn-hyperbolic"]
def IsHyperbolicMatrixBook {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → z.re ≠ 0

/-- An equilibrium `p` of `x' = f(x)` is a hyperbolic equilibrium if no eigenvalue of `Df(p)` has
real part `0`.

In Lean: the field is on `ℝ^n`, written `Fin n → ℝ`. The matrix of `Df(p)` has the entry
`Df(p)(e_j)_i` in the row `i` and the column `j`. -/
@[book "def:lzn-hyperbolic"]
def IsHyperbolicEqBook {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) : Prop :=
  f p = 0 ∧ IsHyperbolicMatrixBook (Matrix.of fun i j => fderiv ℝ f p (Pi.single j 1) i)

/-! ### Topological conjugacy -/

/-- Let `φ_t` be the flow of `x' = f(x)` and `ψ_t` the flow of `y' = g(y)`, with equilibria `p` and
`q`. A topological conjugacy near `p` and `q` is a homeomorphism `h : U → V` between open
neighbourhoods `U` of `p` and `V` of `q`, with `h(p) = q`, such that `h(φ_t(x)) = ψ_t(h(x))` for
all `x ∈ U` and `t` with `φ_s(x) ∈ U` for all `s` between `0` and `t`.

In Lean: `h` is an open partial homeomorphism with the source `U` and the target `V`. The flows are
the maps `φ` and `ψ`, and the times `t` and `s` are in the intervals `Jφ x` of the solutions.
The condition that `p` and `q` are equilibria is not part of the definition. -/
@[book "def:lzn-conjugate"]
def IsTopConjugacyBook {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Jφ : E → Set ℝ) (φ : ℝ → E → E) (ψ : ℝ → F → F) (p : E) (q : F)
    (h : OpenPartialHomeomorph E F) : Prop :=
  p ∈ h.source ∧ h p = q ∧ ∀ x ∈ h.source, ∀ t ∈ Jφ x,
    (∀ s ∈ uIcc 0 t, s ∈ Jφ x ∧ φ s x ∈ h.source) → h (φ t x) = ψ t (h x)

/-! ### Stable and unstable sets -/

/-- Let `p` be an equilibrium. The stable set `W^s(p)` of `p` is the set of the points `ξ ∈ W`
whose solution exists for all `t ≥ 0` and satisfies `φ_t(ξ) → p` as `t → ∞`.

In Lean: the solution exists for all `t ≥ 0` when `[0, ∞) ⊆ J ξ`.

Partial: The local stable set for a neighbourhood `U` of `p` is left out. -/
@[book "def:lzn-stable-set"]
def stableSetBook (W : Set E) (J : E → Set ℝ) (φ : ℝ → E → E) (p : E) : Set E :=
  {ξ ∈ W | Ici 0 ⊆ J ξ ∧ Tendsto (φ · ξ) atTop (𝓝 p)}

/-- The unstable set `W^u(p)` is defined in the same way with `t ≤ 0` and `t → -∞`. -/
@[book "def:lzn-stable-set"]
def unstableSetBook (W : Set E) (J : E → Set ℝ) (φ : ℝ → E → E) (p : E) : Set E :=
  {ξ ∈ W | Iic 0 ⊆ J ξ ∧ Tendsto (φ · ξ) atBot (𝓝 p)}

/-! ### The linearization does not decide at a center -/

/-- For each `ε ∈ ℝ` the system `x' = -y + ε x (x² + y²)`, `y' = x + ε y (x² + y²)` reads
`r' = ε r³` in polar coordinates, and the solution from the radius `r₀ > 0` has
`r(t) = r₀ / √(1 - 2 ε r₀² t)`.

In Lean: the square `ρ = x² + y² = r²` of the radius has the derivative `ρ' = 2 ε ρ²` along each
solution, which is `r' = ε r³`. -/
theorem center_family_radius_deriv_book (ε : ℝ) (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-y t + ε * x t * (x t ^ 2 + y t ^ 2)) t)
    (hy : HasDerivAt y (x t + ε * y t * (x t ^ 2 + y t ^ 2)) t) :
    HasDerivAt (fun s => x s ^ 2 + y s ^ 2) (2 * ε * (x t ^ 2 + y t ^ 2) ^ 2) t := by
  convert HasDerivAt.add (hx.pow 2) (hy.pow 2) using 1
  push_cast
  ring

/-- The function `ρ(t) = r₀² / (1 - 2 ε r₀² t)`, the square of `r(t) = r₀ / √(1 - 2 ε r₀² t)`,
solves `ρ' = 2 ε ρ²` at each `t` with `1 - 2 ε r₀² t ≠ 0`.

Partial: The linearization, the equation `θ' = 1` and the behaviour of the solutions for each sign
of `ε` are left out. -/
theorem center_family_radius_sol_book (ε r₀ t : ℝ) (ht : 1 - 2 * ε * r₀ ^ 2 * t ≠ 0) :
    HasDerivAt (fun s => r₀ ^ 2 / (1 - 2 * ε * r₀ ^ 2 * s))
      (2 * ε * (r₀ ^ 2 / (1 - 2 * ε * r₀ ^ 2 * t)) ^ 2) t := by
  have h : HasDerivAt (fun s => 1 - 2 * ε * r₀ ^ 2 * s) (-(2 * ε * r₀ ^ 2)) t := by
    simpa using HasDerivAt.const_sub 1 (HasDerivAt.const_mul (2 * ε * r₀ ^ 2) (hasDerivAt_id' t))
  have h2 := HasDerivAt.div (hasDerivAt_const t (r₀ ^ 2)) h ht
  beta_reduce at h2
  convert h2 using 1
  field_simp
  ring

end Math3.N4
