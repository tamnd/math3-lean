/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Math3.G3.Ch08Geodesics

/-!
# G3 Chapter 12: surfaces of constant curvature

This module states and proves the results of Chapter 12 of the volume G3.

* The profiles of the surfaces of revolution with constant curvature, the tractrix and the
  pseudosphere.
* The hyperbolic plane: its curvature `K = -1`, the inversion as an isometry, its geodesics on
  half-circles and the area of a geodesic triangle.
* Complete surfaces.
* Chebyshev nets, the sine-Gordon equation and the area of a quadrilateral of the net.
* The algorithms that solve the sine-Gordon equation on a grid and build the surface of a
  solution.

Not stated here: the profiles of all surfaces of revolution with constant curvature
(`thm:ccs-revolution`, only the equation of each listed profile is checked), the claim that all
geodesics of `ℍ` lie on vertical half-lines and half-circles (`thm:ccs-hyperbolic-geodesics`, only
the curves on the half-circles are checked), the area formula of a quadrilateral of a Chebyshev net
(`prop:ccs-net-area`), the theorem of Minding (`thm:ccs-minding`), charts by lines of curvature and
by asymptotic curves (`lem:ccs-special-charts`), the lemma of Hilbert (`thm:ccs-hilbert-lemma`), the
theorem of Liebmann (`thm:ccs-liebmann`), compact surfaces with constant mean curvature
(`thm:ccs-constant-mean`), the theorem of Hopf and Rinow (`thm:ccs-hopf-rinow`), the exponential map
for `K ≤ 0` (`thm:ccs-hadamard`), the asymptotic Chebyshev net (`thm:ccs-chebyshev`), the global
asymptotic net (`lem:ccs-global-net`), the theorem of Hilbert (`thm:ccs-hilbert`), the theorem of
Efimov (`thm:ccs-efimov`) and the theorem of Nash and Kuiper (`thm:ccs-nash-kuiper`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Matrix

/-! ### Surfaces of revolution -/

/-- The profiles of the surfaces of revolution with constant curvature solve their equation:
each of the functions `as + b` (for `K = 0`), `C cos s` (for `K = 1`), and `C cosh s`,
`C sinh s` and `e^{-s}` (for `K = -1`) solves `φ'' + Kφ = 0`, so the surface has `K = -φ''/φ`
constant.

This is not the statement of `thm:ccs-revolution`: Lean checks only that each listed function
solves the equation of the profile, not that the profile of a surface of revolution with
constant curvature must be one of these functions. -/
theorem ccs_revolution (a b C s : ℝ) :
    deriv (deriv fun t => a * t + b) s = 0 ∧
      deriv (deriv fun t => C * cos t) s + C * cos s = 0 ∧
      deriv (deriv fun t => C * cosh t) s - C * cosh s = 0 ∧
      deriv (deriv fun t => C * sinh t) s - C * sinh s = 0 ∧
      deriv (deriv fun t => exp (-t)) s - exp (-s) = 0 := by
  have e0 : deriv (fun t => a * t + b) = fun _ => a := by
    funext t
    rw [(((hasDerivAt_id' (x := t)).const_mul a).add_const b).deriv, mul_one]
  have e1 : deriv (fun t => C * cos t) = fun t => -(C * sin t) := by
    funext t
    rw [((hasDerivAt_cos t).const_mul C).deriv]
    ring
  have e2 : deriv (fun t => C * cosh t) = fun t => C * sinh t := by
    funext t
    rw [((hasDerivAt_cosh t).const_mul C).deriv]
  have e3 : deriv (fun t => C * sinh t) = fun t => C * cosh t := by
    funext t
    rw [((hasDerivAt_sinh t).const_mul C).deriv]
  have e4 : deriv (fun t => exp (-t)) = fun t => -exp (-t) := by
    funext t
    rw [(hasDerivAt_neg t).exp.deriv]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, deriv_const]
  · rw [e1, ((hasDerivAt_sin s).const_mul C).fun_neg.deriv]
    ring
  · rw [e2, ((hasDerivAt_sinh s).const_mul C).deriv]
    ring
  · rw [e3, ((hasDerivAt_cosh s).const_mul C).deriv]
    ring
  · rw [e4, (hasDerivAt_neg s).exp.fun_neg.deriv]
    ring

/-- Tractrix and pseudosphere: the tractrix is the curve `β(v) = (sin v, cos v + log tan(v/2))`
with `0 < v < π` in the `xz`-plane. The pseudosphere is the surface of revolution of its part
with `π/2 < v < π` about the `z`-axis.

In Lean: the pseudosphere is a set in `ℝ^3`. -/
@[book "def:ccs-pseudosphere"]
def CcsPseudosphere : Set (Fin 3 → ℝ) :=
  {p | ∃ v ∈ Ioo (π / 2) π, ∃ θ : ℝ,
    p = ![sin v * cos θ, sin v * sin θ, cos v + log (tan (v / 2))]}

/-- The pseudosphere:
1. For `v ≠ π/2`, the tangent line of the tractrix at `β(v)` meets the `z`-axis at the distance
   `1` from `β(v)`.
2. Let `s = -log sin v` for `π/2 < v < π`. Then `s` is an arc length of the tractrix, it runs
   over `(0, ∞)`, and the pseudosphere has the chart of revolution with `φ = e^{-s}`. Its
   coefficients are `E = 1`, `F = 0`, `G = e^{-2s}`, and `K = -1`.

In Lean: the velocity of the tractrix is `(cos v, cos^2 v / sin v)`. The point of the tangent
line with the parameter `-sin v / cos v` lies on the `z`-axis at the distance `1`. For
`π/2 < v < π` the speed is `ds/dv = -cos v / sin v > 0`, `s > 0` and `e^{-s} = sin v`, and each
`s > 0` is `-log sin w` for some `w` in `(π/2, π)`. The function `φ = e^{-s}` solves
`φ'' - φ = 0` by `ccs_revolution`.

Partial: The chart of revolution of the pseudosphere and its coefficients `E = 1`, `F = 0`,
`G = e^{-2s}` and `K = -1` are not computed here; only the profile `φ = e^{-s} = sin v` is
given. -/
@[book "prop:ccs-pseudosphere"]
theorem ccs_pseudosphere {v : ℝ} (h0 : 0 < v) (hπ : v < π) :
    HasDerivAt (fun w => cos w + log (tan (w / 2))) (cos v ^ 2 / sin v) v ∧
      (cos v ≠ 0 → sin v + -(sin v / cos v) * cos v = 0 ∧
        (-(sin v / cos v) * cos v) ^ 2 + (-(sin v / cos v) * (cos v ^ 2 / sin v)) ^ 2 = 1) ∧
      (π / 2 < v → cos v ^ 2 + (cos v ^ 2 / sin v) ^ 2 = (-(cos v / sin v)) ^ 2 ∧
        0 < -(cos v / sin v) ∧ 0 < -log (sin v) ∧ exp (-(-log (sin v))) = sin v) ∧
      ∀ s > 0, ∃ w ∈ Ioo (π / 2) π, -log (sin w) = s := by
  have hs : 0 < sin v := sin_pos_of_pos_of_lt_pi h0 hπ
  have hs2 : 0 < sin (v / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 < cos (v / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsv : sin v = 2 * sin (v / 2) * cos (v / 2) := by
    rw [← sin_two_mul]
    ring_nf
  have hsc := sin_sq_add_cos_sq v
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · have h1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) v := (hasDerivAt_id v).div_const 2
    have h2' : HasDerivAt (tan ∘ fun w : ℝ => w / 2) (1 / cos (v / 2) ^ 2 * (1 / 2)) v :=
      (hasDerivAt_tan hc2.ne').comp v h1
    have h2 : HasDerivAt (fun w => tan (w / 2)) (1 / cos (v / 2) ^ 2 * (1 / 2)) v := h2'
    have ht : tan (v / 2) ≠ 0 := by
      rw [tan_eq_sin_div_cos]
      exact (div_pos hs2 hc2).ne'
    convert (hasDerivAt_cos v).add (h2.log ht) using 1
    rw [tan_eq_sin_div_cos]
    field_simp
    have hsc' : (2 * sin (v / 2) * cos (v / 2)) ^ 2 + cos v ^ 2 = 1 := by
      rw [← hsv]
      exact hsc
    rw [hsv]
    linear_combination (2 * cos (v / 2) * sin (v / 2)) * hsc'
  · intro hc
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination hsc
  · intro hv
    have hc : cos v < 0 := cos_neg_of_pi_div_two_lt_of_lt hv (by linarith)
    have hs1 : sin v < 1 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
      linear_combination cos v ^ 2 * hsc
    · exact neg_pos.2 (div_neg_of_neg_of_pos hc hs)
    · exact neg_pos.2 (log_neg hs hs1)
    · rw [neg_neg, exp_log hs]
  · have he0 : 0 < exp (-s) := exp_pos _
    have he1 : exp (-s) < 1 := by
      have := exp_lt_exp.2 (show -s < 0 by linarith)
      rwa [exp_zero] at this
    refine ⟨π - arcsin (exp (-s)), ⟨?_, ?_⟩, ?_⟩
    · have := arcsin_lt_pi_div_two.2 he1
      linarith
    · have := arcsin_pos.2 he0
      linarith
    · rw [sin_pi_sub, sin_arcsin (by linarith) he1.le, log_exp, neg_neg]

/-! ### The hyperbolic plane -/

/-- Hyperbolic plane: the hyperbolic plane `ℍ` is the abstract surface on the open half-plane
`{(u, v) : v > 0}` with `E = G = 1/v^2`, `F = 0` and `ds^2 = (du^2 + dv^2)/v^2`.

In Lean: the coefficient `E = G` as a function on the half-plane; `F = 0`. -/
@[book "def:ccs-hyperbolic-plane"]
noncomputable def ccsHyperbolicMetric (q : ℝ × ℝ) : ℝ := 1 / q.2 ^ 2

/-- Curvature and isometries of the hyperbolic plane: the hyperbolic plane has the Gauss
curvature `K = -1` at each point. The following maps of `ℍ` onto itself are isometries: the
translations `z ↦ z + b` with `b ∈ ℝ`, the dilations `z ↦ cz` with `c > 0`, the reflection
`u + iv ↦ -u + iv`, and the inversion `z ↦ z/|z|^2` in the unit circle.

In Lean: the formula of Brioschi with `λ = 1/v^2`, `λ_v = -2/v^3` and `λ_vv = 6/v^4` gives
`K = -1`. For the inversion, with `r = u^2 + v^2`, the image has the height `v/r` and the
partial derivatives `(a, b)` and `(b, -a)` with `a = (v^2 - u^2)/r^2` and `b = -2uv/r^2`. The
metric at the image takes them to `E = G = 1/v^2` and `F = 0`, and the inversion is its own
inverse, so it maps `ℍ` onto itself. The translation, the dilation and the reflection keep
`v > 0`, and with their partial derivatives `(1, 0), (0, 1)`, `(c, 0), (0, c)` and
`(-1, 0), (0, 1)` the metric at the image gives `E = G = 1/v^2` and `F = 0`; the terms of `F`
are `0` since the two columns are orthogonal.

Partial: The partial derivatives of the four maps are written out by hand and are not derived
in Lean. -/
@[book "thm:ccs-hyperbolic-curvature"]
theorem ccs_hyperbolic_curvature {u v : ℝ} (hv : 0 < v) :
    egrBrioschi (1 / v ^ 2) 0 (1 / v ^ 2) 0 (-2 / v ^ 3) 0 0 0 (-2 / v ^ 3) (6 / v ^ 4) 0 0 =
        -1 ∧
      ccsHyperbolicMetric (u / (u ^ 2 + v ^ 2), v / (u ^ 2 + v ^ 2)) *
          (((v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 2) ^ 2 +
            (-2 * u * v / (u ^ 2 + v ^ 2) ^ 2) ^ 2) = ccsHyperbolicMetric (u, v) ∧
      (0 < v / (u ^ 2 + v ^ 2) ∧
        (u / (u ^ 2 + v ^ 2)) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = u ∧
        (v / (u ^ 2 + v ^ 2)) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = v) ∧
      (∀ b : ℝ, ccsHyperbolicMetric (u + b, v) * (1 ^ 2 + 0 ^ 2) = ccsHyperbolicMetric (u, v)) ∧
      (∀ c : ℝ, 0 < c → 0 < c * v ∧
        ccsHyperbolicMetric (c * u, c * v) * (c ^ 2 + 0 ^ 2) = ccsHyperbolicMetric (u, v)) ∧
      ccsHyperbolicMetric (-u, v) * ((-1) ^ 2 + 0 ^ 2) = ccsHyperbolicMetric (u, v) := by
  have hv0 : v ≠ 0 := hv.ne'
  have hr : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ⟨by positivity, ?_, ?_⟩, fun b => by simp [ccsHyperbolicMetric],
    fun c hc => ⟨by positivity, ?_⟩, by simp [ccsHyperbolicMetric]⟩
  rotate_left 2
  · have hinv : (u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2 = 1 / (u ^ 2 + v ^ 2) := by
      rw [div_pow, div_pow, ← add_div, pow_two (u ^ 2 + v ^ 2), ← div_div, div_self hr]
    rw [hinv]
    field_simp
  · have hinv : (u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2 = 1 / (u ^ 2 + v ^ 2) := by
      rw [div_pow, div_pow, ← add_div, pow_two (u ^ 2 + v ^ 2), ← div_div, div_self hr]
    rw [hinv]
    field_simp
  · have hc0 : c ≠ 0 := hc.ne'
    simp only [ccsHyperbolicMetric, zero_pow two_ne_zero, add_zero]
    field_simp
  · rw [egr_isothermal (by positivity)]
    field_simp
    ring
  · simp only [ccsHyperbolicMetric]
    field_simp
    ring

/-- The half-circles of the hyperbolic plane carry geodesics: the curve `u = a + r tanh t`,
`v = r / cosh t` on the half-circle `(u - a)^2 + v^2 = r^2`, with its derivatives written out,
solves the geodesic equations `u'' - 2u'v'/v = 0` and `v'' + (u'^2 - v'^2)/v = 0` of `ℍ` and has
unit speed, for each `t ∈ ℝ`.

This is not the statement of `thm:ccs-hyperbolic-geodesics`: Lean checks only that the curves
on the half circles solve the geodesic equations with unit speed, not that each geodesic runs
along a vertical half line or a half circle, nor that exactly one of these curves passes through
each point in each direction. -/
theorem ccs_hyperbolic_geodesics {a r t u v u' v' u'' v'' : ℝ} (hr : r ≠ 0)
    (hu : u = a + r * sinh t / cosh t) (hv : v = r / cosh t) (hu' : u' = r / cosh t ^ 2)
    (hv' : v' = -(r * sinh t / cosh t ^ 2)) (hu'' : u'' = -(2 * r * sinh t / cosh t ^ 3))
    (hv'' : v'' = r * (sinh t ^ 2 - 1) / cosh t ^ 3) :
    (u - a) ^ 2 + v ^ 2 = r ^ 2 ∧ u'' - 2 * u' * v' / v = 0 ∧ v'' + (u' ^ 2 - v' ^ 2) / v = 0 ∧
      (u' ^ 2 + v' ^ 2) / v ^ 2 = 1 := by
  subst hu hv hu' hv' hu'' hv''
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  have h := cosh_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -r ^ 2 * h
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination -h

/-- Area of a hyperbolic triangle: a geodesic triangle `T` in `ℍ` with the angles `α`, `β`, `γ`
has the area `π - (α + β + γ)`. In particular `α + β + γ < π`, and the area of each triangle is
less than `π`.

In Lean: the area `A > 0` and the angles in `(0, π)` satisfy the theorem of Gauss and Bonnet with
`K = -1` and geodesic sides, `-A + (π - α) + (π - β) + (π - γ) = 2π`.

Partial: There is no geodesic triangle in `ℍ` here. The relation of Gauss and Bonnet for the
triangle, with `K = -1` and geodesic sides, is a hypothesis. -/
@[book "prop:ccs-hyperbolic-area"]
theorem ccs_hyperbolic_area {A α β γ : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hgb : -A + ((π - α) + (π - β) + (π - γ)) = 2 * π) :
    A = π - (α + β + γ) ∧ α + β + γ < π ∧ A < π := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Complete surfaces -/

/-- Complete surface: a connected regular surface `S`, or a connected abstract surface, is a
complete surface when each geodesic `γ : (a, b) → S` with unit speed is the restriction of a
geodesic defined on all of `ℝ`.

In Lean: for a regular surface `S` with the unit normal `N`. -/
@[book "def:ccs-complete"]
def CcsComplete (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ (γ : ℝ → Fin 3 → ℝ) (a b : ℝ), GeoGeodesic S N γ (Ioo a b) →
    (∀ t ∈ Ioo a b, deriv γ t ⬝ᵥ deriv γ t = 1) →
      ∃ δ : ℝ → Fin 3 → ℝ, GeoGeodesic S N δ univ ∧ EqOn δ γ (Ioo a b)

/-! ### Chebyshev nets and the sine-Gordon equation -/

/-- Chebyshev net: the coordinate curves of a chart `x` form a Chebyshev net when `E_v = 0` and
`G_u = 0`.

In Lean: for the coefficients `E` and `G` of the chart on the set `U`. -/
@[book "def:ccs-chebyshev-net"]
def CcsChebyshevNet (E G : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ U, HasDerivAt (fun v => E (q.1, v)) 0 q.2 ∧ HasDerivAt (fun u => G (u, q.2)) 0 q.1

/-- The sine-Gordon equation: in a chart with the coefficients `E = G = 1`, `F = cos θ` and
`EG - F^2 = sin^2 θ`, `K = -θ_uv / sin θ`. So the angle `θ` of the asymptotic Chebyshev chart of
a surface with `K = -1` solves the sine-Gordon equation `θ_uv = sin θ`.

In Lean: the formula of Brioschi with `F_u = -θ_u sin θ`, `F_v = -θ_v sin θ` and
`F_uv = -θ_u θ_v cos θ - θ_uv sin θ`, at a point. -/
@[book "thm:ccs-sine-gordon"]
theorem ccs_sine_gordon {θ θu θv θuv : ℝ} (hs : sin θ ≠ 0) :
    egrBrioschi 1 (cos θ) 1 0 0 (-(θu * sin θ)) (-(θv * sin θ)) 0 0 0
        (-(θu * θv * cos θ) - θuv * sin θ) 0 = -θuv / sin θ ∧
      (-θuv / sin θ = -1 → θuv = sin θ) := by
  have h := sin_sq_add_cos_sq θ
  have hD : (1 : ℝ) * 1 - cos θ ^ 2 = sin θ ^ 2 := by linear_combination -h
  refine ⟨?_, fun hK => ?_⟩
  · rw [egrBrioschi, hD, det_fin_three, det_fin_three]
    simp
    field_simp
    linear_combination (θu * θv * cos θ + θuv * sin θ) * h
  · field_simp at hK
    linarith

/-- Two steps for the quadrilaterals of a Chebyshev net: the area element `√(EG - F^2)` is
`sin θ` for `0 < θ < π`, which is `θ_uv` by the sine-Gordon equation, and the sum of four angles
in `(0, π)` with these signs is less than `2π`.

This is not the statement of `prop:ccs-net-area`: Lean shows only that the area element is the
sine of the angle and that the four angles give a sum less than `2π`, not the area formula of
the quadrilateral. -/
theorem ccs_net_area {θ a b c d : ℝ} (h0 : 0 < θ) (hπ : θ < π) (hb : 0 < b) (hc : 0 < c)
    (ha : a < π) (hd : d < π) :
    √(1 * 1 - cos θ ^ 2) = sin θ ∧ a - b - c + d < 2 * π := by
  refine ⟨?_, by linarith⟩
  rw [show (1 : ℝ) * 1 - cos θ ^ 2 = sin θ ^ 2 by linear_combination -sin_sq_add_cos_sq θ]
  exact sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h0.le hπ.le)

/-! ### The algorithms -/

/-- The value `θ_ij` of the grid for the sine-Gordon equation. The new corner of each cell
solves `t = θ_{i+1,j} + θ_{i,j+1} - θ_ij + h^2 sin m` by three steps of fixed-point iteration,
where `m` is the mean of the four corners. -/
noncomputable def ccsGoursat (a b : ℕ → ℝ) (h : ℝ) : ℕ → ℕ → ℝ
  | i, 0 => a i
  | 0, j + 1 => b (j + 1)
  | i + 1, j + 1 =>
    let p := ccsGoursat a b h (i + 1) j
    let q := ccsGoursat a b h i (j + 1)
    let o := ccsGoursat a b h i j
    (fun t => p + q - o + h ^ 2 * sin ((o + p + q + t) / 4))^[3] (p + q - o)

/-- The sine-Gordon equation on a grid: the input is the values `a_i = θ(u₀ + ih, v₀)` and
`b_j = θ(u₀, v₀ + jh)` for `0 ≤ i, j ≤ n`, with `a₀ = b₀`.
1. Put `θ_i0 = a_i` and `θ_0j = b_j`.
2. For `i` and `j` from `0` to `n - 1`, find `θ_{i+1,j+1}` from
   `θ_{i+1,j+1} = θ_{i+1,j} + θ_{i,j+1} - θ_ij + h^2 sin m`, where `m` is the mean of the four
   corners. Solve this by three steps of fixed-point iteration.
3. Return the grid `θ_ij`. -/
@[book "alg:ccs-goursat"]
noncomputable def ccsGoursatAlg (n : ℕ) (a b : ℕ → ℝ) (h : ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun i j => ccsGoursat a b h i j

/-- The derivative of the frame `(x, x_u, x_v, N)` in `u`, by the Gauss and Weingarten
equations of the chart: `x_uu = θ_u(cot θ x_u - x_v / sin θ)`, `x_uv = sin θ N` and
`N_u = cot θ x_u - x_v / sin θ`. -/
noncomputable def ccsAlongU (f : Fin 4 → Fin 3 → ℝ) (θ θu : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![f 1, θu • ((cos θ / sin θ) • f 1 - (1 / sin θ) • f 2), sin θ • f 3,
    (cos θ / sin θ) • f 1 - (1 / sin θ) • f 2]

/-- The derivative of the frame `(x, x_u, x_v, N)` in `v`: the equations of `ccsAlongU` with `u`
and `v` and with `x_u` and `x_v` swapped. -/
noncomputable def ccsAlongV (f : Fin 4 → Fin 3 → ℝ) (θ θv : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![f 2, sin θ • f 3, θv • ((cos θ / sin θ) • f 2 - (1 / sin θ) • f 1),
    (cos θ / sin θ) • f 2 - (1 / sin θ) • f 1]

/-- One step of the midpoint method for the frame, with the angle `θ₀` at the start, the angle
`θm` at the middle and the derivative `d` of the angle. -/
noncomputable def ccsMidStep (D : (Fin 4 → Fin 3 → ℝ) → ℝ → ℝ → Fin 4 → Fin 3 → ℝ)
    (f : Fin 4 → Fin 3 → ℝ) (θ₀ θm d h : ℝ) : Fin 4 → Fin 3 → ℝ :=
  f + h • D (f + (h / 2) • D f θ₀ d) θm d

/-- The frame at the point `i` of the first row. -/
noncomputable def ccsRow (θ : ℕ → ℕ → ℝ) (h : ℝ) : ℕ → Fin 4 → Fin 3 → ℝ
  | 0 => ![0, ![1, 0, 0], ![cos (θ 0 0), sin (θ 0 0), 0], ![0, 0, 1]]
  | i + 1 => ccsMidStep ccsAlongU (ccsRow θ h i) (θ i 0) ((θ i 0 + θ (i + 1) 0) / 2)
      ((θ (i + 1) 0 - θ i 0) / h) h

/-- The frame at the point `j` of the column `i`. -/
noncomputable def ccsColumn (θ : ℕ → ℕ → ℝ) (h : ℝ) (i : ℕ) : ℕ → Fin 4 → Fin 3 → ℝ
  | 0 => ccsRow θ h i
  | j + 1 => ccsMidStep ccsAlongV (ccsColumn θ h i j) (θ i j) ((θ i j + θ i (j + 1)) / 2)
      ((θ i (j + 1) - θ i j) / h) h

/-- The surface of a solution of the sine-Gordon equation: the input is a grid `θ_ij` with step
`h` and `0 < θ_ij < π`.
1. At the corner, start from `x = 0`, `x_u = e₁`, `x_v = (cos θ₀₀, sin θ₀₀, 0)` and `N = e₃`.
2. Integrate the frame along the first row by the Gauss and Weingarten equations and the
   midpoint method, with `θ` and `θ_u` at the middle of each step taken from the grid.
3. From each point of the first row, integrate the frame up the column in `v` in the same way.
4. Return the points `x_ij`. -/
@[book "alg:ccs-surface"]
noncomputable def ccsSurfaceAlg (θ : ℕ → ℕ → ℝ) (h : ℝ) (i j : ℕ) : Fin 3 → ℝ :=
  ccsColumn θ h i j 0

end Math3.G3
