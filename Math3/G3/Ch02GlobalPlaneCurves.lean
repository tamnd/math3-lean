/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Math3.G3.Ch01SpaceCurves

/-!
# G3 Chapter 2: global plane curves

This module states and proves the results of Chapter 2 of the volume G3.

* The signed curvature `gpcSignedCurvature`, angle functions `GpcAngleFunction` with their
  uniqueness, the derivative `θ' = κ_s` of an angle function, and the rebuilding of a plane curve
  from its signed curvature.
* The rotation index, convex curves, the total curvature and the tangent indicatrix.
* The isoperimetric ratio and its value `π/(n tan(π/n))` for the regular `n`-gon.
* Vertices and the two integrals `∫ κ_s' = 0` and `∫ κ_s' β = 0` of a closed curve.
* The algorithms of the angle function, the rotation index and the isoperimetric ratio of a
  closed polygon.

The plane `ℝ^2` is `ℝ × ℝ`. The vector `e(θ) = (cos θ, sin θ)` is `gpcE θ`, the rotation by a
right angle is `gpcJ`, and `det(u, v)` is `gpcDet u v`. Its norm in Mathlib is the max norm, so the
length of a vector is `gpcLen v`. Space curves are maps `ℝ → Fin 3 → ℝ` as in Chapter 1.

Not stated here: the signed curvature in any parameter (`prop:gpc-signed-formula`), the existence
in `thm:gpc-lifting`, the uniqueness in `thm:gpc-plane-fundamental`, the properties of the rotation
index (`thm:gpc-rotation-integer`), the rotation index as a winding number
(`prop:gpc-winding-tangent`), regular homotopies (`prop:gpc-homotopy-invariant`,
`thm:gpc-whitney-graustein`), the theorem of turning tangents (`thm:gpc-hopf`, `lem:gpc-secant`,
`thm:gpc-hopf-piecewise`), convex curves and the sign of the curvature (`thm:gpc-convex`), the
total curvature of plane curves (`cor:gpc-plane-total`), curves on the sphere
(`lem:gpc-sphere-distance`, `lem:gpc-hemisphere`), the theorems of Fenchel (`thm:gpc-fenchel`) and
of Fáry and Milnor (`thm:gpc-fary-milnor`), the isoperimetric inequality
(`thm:gpc-isoperimetric`), the growth and the limit of `Q_n` in `prop:gpc-polygons`, ovals
(`prop:gpc-oval`), the four vertex theorem (`thm:gpc-four-vertex`) and the theorem of Dahlberg
(`thm:gpc-dahlberg`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real MeasureTheory intervalIntegral

/-! ### Vectors of the plane -/

/-- The point `e(θ) = (cos θ, sin θ)` of the unit circle. -/
noncomputable def gpcE (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- The rotation `J(x, y) = (-y, x)` by a right angle. -/
def gpcJ (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- The determinant `det(u, v) = u₁ v₂ - u₂ v₁`. -/
def gpcDet (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The dot product of two vectors of the plane. -/
def gpcDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The length `√(v · v)` of a vector of the plane. -/
noncomputable def gpcLen (v : ℝ × ℝ) : ℝ := √(gpcDot v v)

theorem gpcLen_gpcE (θ : ℝ) : gpcLen (gpcE θ) = 1 := by
  rw [gpcLen, gpcDot, gpcE, ← sq, ← sq, cos_sq_add_sin_sq, sqrt_one]

theorem gpc_hasDerivAt_gpcE {θ : ℝ → ℝ} {θ' s : ℝ} (h : HasDerivAt θ θ' s) :
    HasDerivAt (fun u => gpcE (θ u)) (θ' • gpcJ (gpcE (θ s))) s := by
  refine (h.cos.prodMk h.sin).congr_deriv ?_
  simp only [gpcJ, gpcE, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-! ### The signed curvature and angle functions -/

/-- Signed curvature: the signed curvature of a unit speed plane curve `β` of class `C^2` is the
function `κ_s` with `T'(s) = κ_s(s) J T(s)`, that is, `κ_s = T' · J T = det(T, T')`.

In Lean: the formula `κ_s = det(T, T')` with `T = β'`. -/
@[book "def:gpc-signed-curvature"]
noncomputable def gpcSignedCurvature (β : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  gpcDet (deriv β s) (deriv (deriv β) s)

/-- Angle function: let `K ⊆ ℝ^m` and let `φ : K → S^1` be continuous. An angle function of `φ`
is a continuous function `θ : K → ℝ` with `φ(p) = e(θ(p))` for all `p ∈ K`. An angle function of
a regular plane curve is an angle function of its unit tangent.

In Lean: `K` is a set of any topological space. -/
@[book "def:gpc-angle-function"]
def GpcAngleFunction {X : Type*} [TopologicalSpace X] (φ : X → ℝ × ℝ) (K : Set X)
    (θ : X → ℝ) : Prop :=
  ContinuousOn θ K ∧ ∀ p ∈ K, φ p = gpcE (θ p)

/-- Existence and uniqueness of angle functions: let `K ⊆ ℝ^m` be compact and convex, let
`φ : K → S^1` be continuous, let `p₀ ∈ K` and let `θ₀` be an angle with `φ(p₀) = e(θ₀)`. Then
`φ` has exactly one angle function `θ` with `θ(p₀) = θ₀`.

In Lean: the uniqueness of the angle function, for a preconnected set `K` of any topological space.

Partial: The existence of the angle function is left out. -/
theorem gpc_lifting {X : Type*} [TopologicalSpace X] {φ : X → ℝ × ℝ} {K : Set X}
    (hK : IsPreconnected K) {θ₁ θ₂ : X → ℝ} (h₁ : GpcAngleFunction φ K θ₁)
    (h₂ : GpcAngleFunction φ K θ₂) {p₀ : X} (hp₀ : p₀ ∈ K) (h0 : θ₁ p₀ = θ₂ p₀) :
    ∀ p ∈ K, θ₁ p = θ₂ p := by
  have hcos : ∀ q ∈ K, cos (θ₁ q - θ₂ q) = 1 := by
    intro q hq
    have e := (h₁.2 q hq).symm.trans (h₂.2 q hq)
    simp only [gpcE, Prod.mk.injEq] at e
    rw [cos_sub, e.1, e.2, ← sq, ← sq, cos_sq_add_sin_sq]
  have hI : IsPreconnected ((fun q => θ₁ q - θ₂ q) '' K) := hK.image _ (h₁.1.sub h₂.1)
  have hz : (0 : ℝ) ∈ (fun q => θ₁ q - θ₂ q) '' K := ⟨p₀, hp₀, sub_eq_zero.2 h0⟩
  have hlt : ∀ x ∈ (fun q => θ₁ q - θ₂ q) '' K, -(2 * π) < x → x < 2 * π → x = 0 := by
    rintro x ⟨q, hq, rfl⟩ h1 h2
    exact (cos_eq_one_iff_of_lt_of_lt h1 h2).1 (hcos q hq)
  intro p hp
  by_contra hne
  have hv : θ₁ p - θ₂ p ≠ 0 := sub_ne_zero.2 hne
  have hpv : θ₁ p - θ₂ p ∈ (fun q => θ₁ q - θ₂ q) '' K := ⟨p, hp, rfl⟩
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hm := hI.Icc_subset hpv hz
      ⟨le_max_left (θ₁ p - θ₂ p) (-π), max_le hneg.le (by linarith [pi_pos])⟩
    have := hlt _ hm (by linarith [le_max_right (θ₁ p - θ₂ p) (-π), pi_pos])
      (by linarith [max_le hneg.le (show -π ≤ 0 by linarith [pi_pos]), pi_pos])
    have h3 : max (θ₁ p - θ₂ p) (-π) < 0 := max_lt hneg (by linarith [pi_pos])
    linarith
  · have hm := hI.Icc_subset hz hpv
      ⟨le_min hpos.le pi_pos.le, min_le_left (θ₁ p - θ₂ p) π⟩
    have := hlt _ hm (by linarith [le_min hpos.le pi_pos.le, pi_pos])
      (by linarith [min_le_right (θ₁ p - θ₂ p) π, pi_pos])
    have h3 : 0 < min (θ₁ p - θ₂ p) π := lt_min hpos pi_pos
    linarith

/-- At a point `s` where the angle `θ` is differentiable, `κ_s(s) = θ'(s)`. -/
theorem gpc_angle_derivative {β : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} {θ' s : ℝ}
    (hT : deriv β = fun u => gpcE (θ u)) (hθ : HasDerivAt θ θ' s) :
    gpcSignedCurvature β s = θ' := by
  rw [gpcSignedCurvature, hT, (gpc_hasDerivAt_gpcE hθ).deriv]
  simp only [gpcDet, gpcE, gpcJ, Prod.smul_mk, smul_eq_mul]
  linear_combination θ' * sin_sq_add_cos_sq (θ s)

open Filter Topology in
/-- The angle changes at the rate of the curvature: let `β` be a unit speed plane curve of class
`C^2` and `θ` an angle function of it. Then `θ` is of class `C^1` and `θ' = κ_s`.

In Lean: an angle function is a continuous `θ` with `β'(u) = e(θ(u))` for each `u`. -/
@[book "prop:gpc-angle-derivative"]
theorem gpc_angle_derivative_c1 {β : ℝ → ℝ × ℝ} (hβ : ContDiff ℝ 2 β) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hT : ∀ u, deriv β u = gpcE (θ u)) :
    ContDiff ℝ 1 θ ∧ ∀ s, deriv θ s = gpcSignedCurvature β s := by
  have h1 : ContDiff ℝ 1 (deriv β) := (contDiff_succ_iff_deriv.1 hβ).2.2
  have hd : Differentiable ℝ (deriv β) := h1.differentiable one_ne_zero
  have hc1 : Continuous (deriv β) := h1.continuous
  have hc2 : Continuous (deriv (deriv β)) := h1.continuous_deriv le_rfl
  have key : ∀ s, HasDerivAt θ (gpcSignedCurvature β s) s := by
    intro s
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ,
        L = cos (θ s) • ContinuousLinearMap.snd ℝ ℝ ℝ - sin (θ s) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ⟨_, rfl⟩
    have hL : ∀ v : ℝ × ℝ, L v = gpcDet (gpcE (θ s)) v := fun v => by
      rw [hLdef]
      simp [gpcDet, gpcE]
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun u => L (deriv β u) := ⟨_, rfl⟩
    have hg : HasDerivAt g (L (deriv (deriv β) s)) s := by
      rw [hgdef]
      exact L.hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt
    have hgs : g s = 0 := by
      rw [hgdef]
      simp only [hL, hT, gpcDet, gpcE]
      ring
    have h0 : HasDerivAt arcsin (1 / √(1 - 0 ^ 2)) (g s) := by
      rw [hgs]
      exact Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    have ha := h0.comp s hg
    have hb := ha.const_add (θ s)
    have hk : gpcSignedCurvature β s = L (deriv (deriv β) s) := by
      rw [gpcSignedCurvature, hL, hT]
    rw [hk]
    refine (hb.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ u in 𝓝 s, θ u ∈ Ioo (θ s - π / 2) (θ s + π / 2) :=
      hθ.continuousAt.eventually (Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos]))
    filter_upwards [hev] with u hu
    have e : L (deriv β u) = sin (θ u - θ s) := by
      rw [hL, hT, gpcDet, gpcE, gpcE, sin_sub]
      ring
    simp only [Function.comp_apply, hgdef, e]
    rw [arcsin_sin (by linarith [hu.1]) (by linarith [hu.2])]
    ring
  have hder : ∀ s, deriv θ s = gpcSignedCurvature β s := fun s => (key s).deriv
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun s => (key s).differentiableAt, ?_⟩, hder⟩
  rw [funext hder]
  unfold gpcSignedCurvature gpcDet
  fun_prop

/-- The angle `θ(s) = θ₀ + ∫_{s₀}^{s} κ(u) du` of the curve rebuilt from `κ`. -/
noncomputable def gpcRebuildAngle (κ : ℝ → ℝ) (s₀ θ₀ s : ℝ) : ℝ := θ₀ + ∫ u in s₀..s, κ u

/-- The curve `β(s) = p₀ + ∫_{s₀}^{s} e(θ(u)) du` rebuilt from `κ`. -/
noncomputable def gpcRebuild (κ : ℝ → ℝ) (s₀ : ℝ) (p₀ : ℝ × ℝ) (θ₀ s : ℝ) : ℝ × ℝ :=
  p₀ + ∫ u in s₀..s, gpcE (gpcRebuildAngle κ s₀ θ₀ u)

/-- The fundamental theorem for plane curves: let `κ` be continuous on an interval `I`, let
`s₀ ∈ I`, let `p₀ ∈ ℝ^2` and `θ₀ ∈ ℝ`. Put `θ(s) = θ₀ + ∫_{s₀}^{s} κ(u) du` and
`β(s) = p₀ + ∫_{s₀}^{s} e(θ(u)) du`. Then `β` is a unit speed curve of class `C^2` with signed
curvature `κ`, `β(s₀) = p₀` and `T(s₀) = e(θ₀)`. Every unit speed curve on `I` with signed
curvature `κ` is the image of `β` under one proper rigid motion.

In Lean: the existence, for `I = ℝ`. The curve has the tangent `e(θ)`, unit speed, signed curvature
`κ` and the initial values `p₀` and `e(θ₀)`.

Partial: That every other such curve is the image of `β` under one proper rigid motion is left
out. -/
theorem gpc_plane_fundamental {κ : ℝ → ℝ} (hκ : Continuous κ) (s₀ : ℝ) (p₀ : ℝ × ℝ) (θ₀ : ℝ) :
    deriv (gpcRebuild κ s₀ p₀ θ₀) = (fun s => gpcE (gpcRebuildAngle κ s₀ θ₀ s)) ∧
    (∀ s, gpcLen (deriv (gpcRebuild κ s₀ p₀ θ₀) s) = 1) ∧
    (∀ s, gpcSignedCurvature (gpcRebuild κ s₀ p₀ θ₀) s = κ s) ∧
    gpcRebuild κ s₀ p₀ θ₀ s₀ = p₀ ∧ deriv (gpcRebuild κ s₀ p₀ θ₀) s₀ = gpcE θ₀ := by
  have hθ : ∀ s, HasDerivAt (gpcRebuildAngle κ s₀ θ₀) (κ s) s := fun s =>
    ((hκ.integral_hasStrictDerivAt s₀ s).hasDerivAt).const_add θ₀
  have hθc : Continuous (gpcRebuildAngle κ s₀ θ₀) :=
    continuous_iff_continuousAt.2 fun s => (hθ s).continuousAt
  have hEc : Continuous fun u => gpcE (gpcRebuildAngle κ s₀ θ₀ u) :=
    (continuous_cos.comp hθc).prodMk (continuous_sin.comp hθc)
  have hd : deriv (gpcRebuild κ s₀ p₀ θ₀) = (fun s => gpcE (gpcRebuildAngle κ s₀ θ₀ s)) :=
    funext fun s => (((hEc.integral_hasStrictDerivAt s₀ s).hasDerivAt).const_add p₀).deriv
  refine ⟨hd, fun s => by rw [hd, gpcLen_gpcE], fun s => gpc_angle_derivative hd (hθ s), ?_, ?_⟩
  · simp [gpcRebuild]
  · simp [hd, gpcRebuildAngle]

/-! ### The rotation index and convex curves -/

/-- Rotation index: the rotation index of a closed regular plane curve `γ` of class `C^1` on
`[a, b]` is the integer `n_γ = (θ(b) - θ(a))/(2π)`, where `θ` is an angle function of `γ`.

In Lean: `GpcRotationIndex γ a b n` says that `θ(b) - θ(a) = 2π n` for an angle function `θ` of
the unit tangent on `[a, b]`. -/
@[book "def:gpc-rotation-index"]
def GpcRotationIndex (γ : ℝ → ℝ × ℝ) (a b : ℝ) (n : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, GpcAngleFunction (fun t => (gpcLen (deriv γ t))⁻¹ • deriv γ t) (Icc a b) θ ∧
    θ b - θ a = 2 * π * n

/-- Convex curve: a simple closed regular plane curve is a convex curve if, for each of its
points, the curve lies in one of the two closed half planes bounded by the tangent line at that
point.

In Lean: the condition on the half planes for the curve on `[a, b]`; the half planes bounded by
the tangent line at `γ(t)` are the signs of `det(γ'(t), x - γ(t))`. -/
@[book "def:gpc-convex-curve"]
def GpcConvex (γ : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, (∀ u ∈ Icc a b, 0 ≤ gpcDet (deriv γ t) (γ u - γ t)) ∨
    (∀ u ∈ Icc a b, gpcDet (deriv γ t) (γ u - γ t) ≤ 0)

/-- Total curvature: the total curvature of a closed regular curve `β` of class `C^2` and length
`L`, in the plane or in space, is `∫_0^L κ(s) ds`, where `κ ≥ 0` is its curvature.

In Lean: `β` is a curve in space, with the curvature `scvCurvature` of Chapter 1; a plane curve is
a curve in the plane `z = 0`. -/
@[book "def:gpc-total-curvature"]
noncomputable def gpcTotalCurvature (β : ℝ → Fin 3 → ℝ) (L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, scvCurvature β s

/-- Tangent indicatrix: the tangent indicatrix of a unit speed curve `β` in `ℝ^3` is the curve
`T = β'` on the unit sphere `S^2`.

In Lean: the unit tangent `scvTangent β` of Chapter 1, which is `β'` for a unit speed curve. -/
@[book "def:gpc-tangent-indicatrix"]
noncomputable def gpcTangentIndicatrix (β : ℝ → Fin 3 → ℝ) : ℝ → Fin 3 → ℝ :=
  scvTangent β

/-! ### The isoperimetric ratio -/

/-- Isoperimetric ratio: the isoperimetric ratio of a simple closed curve with length `L` that
bounds the area `A` is `Q = 4πA/L^2`. -/
@[book "def:gpc-isoperimetric-ratio"]
noncomputable def gpcIsoRatio (L A : ℝ) : ℝ := 4 * π * A / L ^ 2

/-- The length `2n sin(π/n)` of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def gpcPolygonLength (n : ℕ) : ℝ := 2 * n * sin (π / n)

/-- The area `(n/2) sin(2π/n)` of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def gpcPolygonArea (n : ℕ) : ℝ := n / 2 * sin (2 * π / n)

/-- Regular polygons: the regular `n`-gon has the isoperimetric ratio `Q_n = π/(n tan(π/n))`. The
ratio increases with `n` and tends to `1`.

In Lean: the formula for `Q_n`, from the length `2n sin(π/n)` and the area `(n/2) sin(2π/n)` of
the regular `n`-gon inscribed in the unit circle.

Partial: That the ratio increases with `n` and tends to `1` is left out. -/
@[book "prop:gpc-polygons"]
theorem gpc_polygons {n : ℕ} (hn : 3 ≤ n) :
    gpcIsoRatio (gpcPolygonLength n) (gpcPolygonArea n) = π / (n * tan (π / n)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < π / n := div_pos pi_pos (by linarith)
  have hx2 : π / n < π / 2 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc : 0 < cos (π / n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx2⟩
  rw [gpcIsoRatio, gpcPolygonLength, gpcPolygonArea, tan_eq_sin_div_cos,
    show 2 * π / n = 2 * (π / n) by ring, sin_two_mul]
  field_simp
  ring

/-! ### Vertices -/

/-- Vertex: a vertex of a regular plane curve `β` of class `C^3` is a point `β(s)` where
`κ_s'(s) = 0`. -/
@[book "def:gpc-vertex"]
def GpcVertex (β : ℝ → ℝ × ℝ) (s : ℝ) : Prop :=
  deriv (gpcSignedCurvature β) s = 0

/-- Two integrals of the curvature: let `β` be a closed unit speed plane curve of class `C^3` and
length `L`. Then `∫_0^L κ_s'(s) ds = 0` and `∫_0^L κ_s'(s) β(s) ds = 0`.

In Lean: from the Frenet equations `β' = T` and `N' = -κ_s T` on all of `ℝ`, with a continuous
derivative `κ_s'`, and the closing conditions at `0` and `L` for `β`, `N` and `κ_s`. -/
@[book "lem:gpc-moment"]
theorem gpc_moment {β T N : ℝ → ℝ × ℝ} {κ κ' : ℝ → ℝ} {L : ℝ}
    (hβ : ∀ s, HasDerivAt β (T s) s) (hN : ∀ s, HasDerivAt N (-(κ s) • T s) s)
    (hκ : ∀ s, HasDerivAt κ (κ' s) s) (hκ' : Continuous κ') (hβL : β L = β 0)
    (hNL : N L = N 0) (hκL : κ L = κ 0) :
    ∫ s in (0 : ℝ)..L, κ' s = 0 ∧ ∫ s in (0 : ℝ)..L, κ' s • β s = 0 := by
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun s => (hβ s).continuousAt
  refine ⟨?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt (fun s _ => hκ s) (hκ'.intervalIntegrable _ _), hκL,
      sub_self]
  · have hF : ∀ s, HasDerivAt (fun u => κ u • β u + N u) (κ' s • β s) s := fun s => by
      refine (((hκ s).smul (hβ s)).add (hN s)).congr_deriv ?_
      rw [neg_smul]
      abel
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hF s) ((hκ'.smul hβc).intervalIntegrable _ _),
      hκL, hβL, hNL, sub_self]

/-! ### Algorithms for closed polygons -/

/-- The turning angle `atan2(det(a, b), a · b)` from `a` to `b`, as the argument of the complex
number `a · b + i det(a, b)`. -/
noncomputable def gpcTurn (a b : ℝ × ℝ) : ℝ := Complex.arg ⟨gpcDot a b, gpcDet a b⟩

/-- The turning angle `εᵢ` at the vertex `pᵢ` of the closed polygon `p₀, …, p_{n-1}`, with the
indices taken modulo `n`. -/
noncomputable def gpcTurnAt (p : ℕ → ℝ × ℝ) (n i : ℕ) : ℝ :=
  gpcTurn (p (i % n) - p ((i + n - 1) % n)) (p ((i + 1) % n) - p (i % n))

/-- The angles `θᵢ` of the edges of a closed polygon: `θ₀` is the angle of the first edge, and
`θᵢ = θᵢ₋₁ + εᵢ`. -/
noncomputable def gpcPolyAngle (p : ℕ → ℝ × ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => Complex.arg ⟨(p (1 % n) - p 0).1, (p (1 % n) - p 0).2⟩
  | i + 1 => gpcPolyAngle p n i + gpcTurnAt p n (i + 1)

/-- Angle function and signed curvature of a closed polygon: the input is the vertices
`p₀, …, p_{n-1}` of a closed polygon, with no two neighbours equal. For each `i`, with indices
taken modulo `n`, compute the turning angle `εᵢ = atan2(det(a, b), a · b)` with `a = pᵢ - pᵢ₋₁`
and `b = pᵢ₊₁ - pᵢ`. Let `θ₀` be the angle of the first edge, in `(-π, π]`, and
`θᵢ = θᵢ₋₁ + εᵢ`. Estimate the signed curvature at `pᵢ` by `kᵢ = εᵢ/(½(‖a‖ + ‖b‖))`. Return
`θ₀, …, θ_{n-1}` and `k₀, …, k_{n-1}`. -/
@[book "alg:gpc-angle"]
noncomputable def gpcAngleAlg (p : ℕ → ℝ × ℝ) (n : ℕ) : List ℝ × List ℝ :=
  ((List.range n).map (gpcPolyAngle p n),
    (List.range n).map fun i => gpcTurnAt p n i /
      ((gpcLen (p (i % n) - p ((i + n - 1) % n)) + gpcLen (p ((i + 1) % n) - p (i % n))) / 2))

/-- Rotation index of a closed polygon: compute the turning angles `εᵢ` as in `alg:gpc-angle` and
return `(1/2π) Σ εᵢ` and the nearest integer. -/
@[book "alg:gpc-rotation-index"]
noncomputable def gpcRotationIndexAlg (p : ℕ → ℝ × ℝ) (n : ℕ) : ℝ × ℤ :=
  ((∑ i ∈ Finset.range n, gpcTurnAt p n i) / (2 * π),
    round ((∑ i ∈ Finset.range n, gpcTurnAt p n i) / (2 * π)))

/-- Isoperimetric ratio of a closed polygon: the input is the vertices of a closed simple polygon.
Compute the signed area `A = ½ Σ (xᵢ yᵢ₊₁ - xᵢ₊₁ yᵢ)` and the length `L = Σ ‖pᵢ₊₁ - pᵢ‖`, and
return `Q = 4π|A|/L^2`. -/
@[book "alg:gpc-isoperimetric"]
noncomputable def gpcIsoAlg (p : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  gpcIsoRatio (∑ i ∈ Finset.range n, gpcLen (p ((i + 1) % n) - p i))
    |(∑ i ∈ Finset.range n, gpcDet (p i) (p ((i + 1) % n))) / 2|

end Math3.G3
