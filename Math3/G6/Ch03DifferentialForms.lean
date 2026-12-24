/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Math3.N5.Ch13Elliptic
import Math3.G6.Ch01RiemannSurfaces

/-!
# G6 Chapter 3: Differential forms on Riemann surfaces

This module states and proves results of Chapter 3 of the volume G6.

* The differential `dz` on a torus and on the sphere, stated in the charts on `ℂ`.
* Holomorphic differentials on a Riemann surface, as holomorphic sections of the cotangent
  bundle, and the complex vector space `Ω(X)` they form.
* Meromorphic differentials, the order of a differential at a point, and the residue of a
  differential at a point.

A differential on `X` is a family `η` of complex linear maps `TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ`.
Its coefficient in the chart at `p` is `diffCoeffBook η p`: the function `f` with `η = f dz`
in the chart `z = extChartAt 𝓘(ℂ) p`.

Not stated here: differential forms of type `(1, 0)` and `(0, 1)`, the operators `∂` and `∂̄`
and the exterior derivative, the quotient of two differentials, the differentials on a
hyperelliptic curve and on a plane curve, the degree of a canonical divisor, closed forms and
the homotopy form of Cauchy's theorem, the period map and the periods, the period of an elliptic
curve by the arithmetic geometric mean, numerical loop integrals, the independence of the
residue of the chart, the residue theorem on a compact surface, the residues of an elliptic
function, and the star operator with the inner product of `1`-forms, its positivity and the
orthogonality of holomorphic and antiholomorphic forms. Mathlib has no differential forms on
manifolds, no exterior derivative and no integration over a manifold. Mathlib also has no
complex charts on the sphere `OnePoint ℂ` and no complex manifold structure on a torus
`ℂ / Λ`, so the two examples are stated in the charts on `ℂ`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

/-- **Proposition (the differential `dz` on a torus).** The differential `dz` on `ℂ` descends to
a differential on `ℂ/Λ` with no zero and no pole. Each differential on `ℂ/Λ` without poles is
`c dz` for a constant `c ∈ ℂ`.

In Lean: A differential without poles on `ℂ/Λ` is `g dz` with `g` entire on `ℂ` and periodic for the
lattice `Λ`, and the theorem says that such a `g` is constant. This is the second statement, by N5's
`elliptic_entire_const`.

Partial: The torus itself is left out, since Mathlib has no complex manifold structure on `ℂ/Λ`. The
first statement, that `dz` descends, is left out too. -/
theorem torus_dz_book (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) : ∃ c, ∀ z, g z = c :=
  Math3.N5.elliptic_entire_const L hg hp

/-- **Proposition (the differential `dz` on the sphere).** The differential `dz` on `ℂ` extends
to a differential on `ℙ¹`. In the chart `w = 1/z` at `∞` it is `dz = - dw / w²`, so it has no
zero, and its one pole is a double pole at `∞`. The only differential on `ℙ¹` without poles is
`0`.

In Lean: in the two charts `z` and `w = 1/z` of `ℙ¹`. The coefficient `-1/w²` of `dz` in the chart
`w` has order `-2` at `0`. A differential without poles is `f dz` on `ℂ` with `f` entire, and `h dw`
near `∞` with `h` holomorphic at `0` and `h w = -f(1/w)/w²` for `w ≠ 0`; then `f = 0` and `h = 0`.
The proof shows that `f` tends to `0` at `∞` and uses Liouville's theorem.

Partial: The sphere itself is left out, since Mathlib has no complex charts on `OnePoint ℂ`. The
statement is about the two charts. -/
@[book "prop:sdf-sphere-dz"]
theorem sphere_dz_book :
    meromorphicOrderAt (fun w : ℂ => -1 / w ^ 2) 0 = ((-2 : ℤ) : WithTop ℤ) ∧
    ∀ f h : ℂ → ℂ, Differentiable ℂ f → AnalyticAt ℂ h 0 →
      (∀ w ≠ 0, h w = -f (1 / w) / w ^ 2) → f = 0 ∧ h = 0 := by
  refine ⟨?_, fun f h hf hh hfh => ?_⟩
  · have hm : MeromorphicAt (fun w : ℂ => -1 / w ^ 2) 0 := by fun_prop
    rw [meromorphicOrderAt_eq_int_iff hm]
    refine ⟨fun _ => -1, analyticAt_const, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w _
    simp only [sub_zero, smul_eq_mul]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    ring
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have h1 : Tendsto (fun z : ℂ => -h z⁻¹ * z⁻¹ ^ 2) (cocompact ℂ) (𝓝 (-h 0 * 0 ^ 2)) :=
    ((hh.continuousAt.tendsto.comp hi).neg).mul (hi.pow 2)
  rw [zero_pow two_ne_zero, mul_zero] at h1
  have hlim : Tendsto f (cocompact ℂ) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({0} : Set ℂ)).compl_mem_cocompact]
      with z hz
    have hz' : z ≠ 0 := hz
    rw [hfh z⁻¹ (inv_ne_zero hz'), one_div, inv_inv]
    field_simp
  have hf0 : ∀ z, f z = 0 := fun z => hf.apply_eq_of_tendsto_cocompact z hlim
  have hh0 : ∀ w ≠ 0, h w = 0 := fun w hw => by rw [hfh w hw, hf0]; simp
  refine ⟨funext hf0, funext fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · have h2 : Tendsto h (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (hh0 w hw).symm)
    exact tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2
  · exact hh0 w hw

/-- **Definition (holomorphic differential).** A holomorphic differential on a Riemann surface
`X` is a form `ω` of type `(1, 0)` that is `f(z) dz` with `f` holomorphic in each chart `z`.
The complex vector space of the holomorphic differentials on `X` is written `Ω(X)`.

In Lean: `Ω(X)` is the type of analytic sections of the bundle of complex linear maps from the
tangent bundle of `X` to the trivial line bundle, that is, of the holomorphic cotangent bundle.
At each point such a section is `f dz` in a chart, and the section is analytic exactly when the
coefficients `f` are holomorphic. Mathlib gives this type its structure of a complex vector
space. -/
@[book "def:sdf-holomorphic-differential"]
abbrev HolDiffBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurfaceBook X] :=
  ContMDiffSection 𝓘(ℂ) (ℂ →L[ℂ] ℂ) ω
    (fun x : X => TangentSpace 𝓘(ℂ) x →L[ℂ] Bundle.Trivial X ℂ x)

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficient `f` of a differential `η = f dz` in the chart `z = extChartAt 𝓘(ℂ) p` at
`p`: the value of `η` on the tangent vector `∂/∂z` at the point with coordinate `z`. -/
noncomputable def diffCoeffBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) (p : X)
    (z : ℂ) : ℂ :=
  η ((extChartAt 𝓘(ℂ) p).symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) p).symm z (1 : ℂ))

/-- **Definition (meromorphic differential).** A meromorphic differential on `X` is a
holomorphic differential `ω` on `X \ P`, where `P ⊆ X` is a set without limit points in `X`,
with this property. In a chart `z` at each `p ∈ P` the coefficient `f` of `ω = f dz` has a pole
at `p`. The points of `P` are the poles of `ω`.

In Lean: A differential `η` is defined at every point of `X`, and it is meromorphic if in the chart
at each point `p` its coefficient is meromorphic at the image of `p`. The values of `η` at the poles
are junk values, which replace the domain `X \ P`. The poles are the points where the order is
negative. That they have no limit points is not proved here. -/
@[book "def:sdf-meromorphic-differential"]
def IsMeromorphicDiffBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) : Prop :=
  ∀ p, MeromorphicAt (diffCoeffBook η p) (extChartAt 𝓘(ℂ) p p)

/-- **Definition (order of a differential).** Let `ω` be a meromorphic differential that is not
`0`, and let `ω = f dz` in a chart `z` at `p`. The order `ord_p ω` is the order at `p` of the
meromorphic function `f`. The point `p` is a zero of order `k` if `ord_p ω = k > 0`, and a pole
of order `k` if `ord_p ω = -k < 0`.

In Lean: the order is taken in the chart `extChartAt 𝓘(ℂ) p` at `p`, with Mathlib's
`meromorphicOrderAt`. It is `⊤` where the coefficient vanishes near `p`. That the order does
not depend on the chart is not proved here. -/
@[book "def:sdf-order"]
noncomputable def ordDiffBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) (p : X) :
    WithTop ℤ :=
  meromorphicOrderAt (diffCoeffBook η p) (extChartAt 𝓘(ℂ) p p)

/-- **Definition (residue of a differential).** Let `p ∈ X`, and let `ω` be a holomorphic
differential on `U \ {p}` for a neighbourhood `U` of `p`. Let `z` be a chart centred at `p` and
`ω = f(z) dz` with the Laurent series `f(z) = ∑ cₙ zⁿ` on `0 < |z| < r`. The residue of a
meromorphic differential `ω` at `p` is `Res_p ω = c₋₁`. We use the same definition when `p` is
an essential singularity.

In Lean: the chart is `extChartAt 𝓘(ℂ) p`, centred at `p` after a translation, which does not
change `dz`. The coefficient `c₋₁` on the circle of radius `ρ` is N5's `residueBook`, and the
residue is its limit as `ρ` tends to `0` from above. When `η` is holomorphic on a punctured
neighbourhood of `p` the value of `residueBook` does not depend on small `ρ`, so the limit is
`c₋₁`. That the residue does not depend on the chart is not proved here. -/
@[book "def:sdf-residue"]
noncomputable def resDiffBook (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) (p : X) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ρ =>
    Math3.N5.residueBook (diffCoeffBook η p) (extChartAt 𝓘(ℂ) p p) ρ

end Surface

end Math3.G6
