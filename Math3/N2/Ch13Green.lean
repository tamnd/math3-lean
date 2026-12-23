/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Math3.Core

/-!
# N2 Chapter 13: Green's theorem

This module states and proves the results of Chapter 13 of the volume N2.

* Positively oriented boundaries `GreenPosOriented`, with the unit circle as an example.
* The scalar curl `greenCurl` and Green's theorem for a rectangle, from
  `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt` of Mathlib.
* Elementary regions `GreenElementary` and simple closed curves `GreenSimpleClosed`.
* The area of a rectangle as a line integral.
* The flux `greenFlux` across a curve, the divergence `greenDiv` and Green's theorem in flux form
  for a rectangle.

The plane is `ℝ × ℝ` and a vector field is a pair `(P, Q)` of real functions. The partial
derivatives `∂Q/∂x` and `∂P/∂y` are `fderiv ℝ Q p (1, 0)` and `fderiv ℝ P p (0, 1)`. The line
integral `∫_{∂R} P dx + Q dy` over the boundary of the rectangle `R = [a, b] × [c, d]` is the sum
`greenRectBoundary P Q a b c d` of the integrals over its four sides.

Not stated here: Green's theorem for an elementary region (`thm:green-elementary`), for a region
cut into pieces (`prop:green-pieces`) and in general (`thm:green-general`), the Jordan curve
theorem (`thm:jordan-curve`), the line integrals of the angle field (`prop:green-angle-field`) and
the shoelace formula (`prop:shoelace`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open scoped Interval
open MeasureTheory Set Filter Topology Real

/-! ### Positively oriented boundaries -/

/-- The rotation `(v₁, v₂) ↦ (-v₂, v₁)` of the plane by a quarter turn. -/
def greenRot (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- Positively oriented boundary: let `D ⊆ ℝ^2` be a closed and bounded set whose boundary is the
union of finitely many piecewise `C^1` closed curves that do not meet. A direction on each of these
curves is a positively oriented boundary of `D` if `D` lies to the left of each curve. That is, at
each point `p` of a curve where its velocity `v` exists and is not `0`, the points
`p + s(-v₂, v₁)` lie in `D` for all small `s > 0`.

In Lean: the condition on the left side, for a family `γ i` of curves. The conditions on `D` and on
the curves are not part of the definition. -/
@[book "def:positively-oriented-boundary"]
def GreenPosOriented (D : Set (ℝ × ℝ)) {k : ℕ} (γ : Fin k → ℝ → ℝ × ℝ) : Prop :=
  ∀ i t, DifferentiableAt ℝ (γ i) t → deriv (γ i) t ≠ 0 →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ i t + s • greenRot (deriv (γ i) t) ∈ D

/-- The unit circle, run counterclockwise, is a positively oriented boundary of the unit disc. -/
theorem greenPosOriented_circle :
    GreenPosOriented {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
      (fun (_ : Fin 1) t => (Real.cos t, Real.sin t)) := by
  intro _ t _ _
  have hd : deriv (fun t => (Real.cos t, Real.sin t)) t = (-Real.sin t, Real.cos t) :=
    (HasDerivAt.prodMk (hasDerivAt_cos t) (hasDerivAt_sin t)).deriv
  simp only [hd, greenRot]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (Real.cos t + s * -Real.cos t) ^ 2 + (Real.sin t + s * -Real.sin t) ^ 2 =
      (1 - s) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) by ring, sin_sq_add_cos_sq, mul_one]
  nlinarith [hs.1, hs.2]

/-! ### The scalar curl and Green's theorem for a rectangle -/

/-- Scalar curl: let `F = (P, Q)` be a vector field of class `C^1` on an open set `U ⊆ ℝ^2`. The
scalar curl of `F` is the function `curl F = ∂Q/∂x - ∂P/∂y` on `U`.

In Lean: the partial derivatives are values of the derivatives `fderiv ℝ Q p` and `fderiv ℝ P p`.
-/
@[book "def:scalar-curl"]
noncomputable def greenCurl (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)

/-- The scalar curl by the derivatives of the functions of one variable. -/
theorem greenCurl_eq {P Q : ℝ × ℝ → ℝ} {x y : ℝ} (hP : DifferentiableAt ℝ P (x, y))
    (hQ : DifferentiableAt ℝ Q (x, y)) :
    greenCurl P Q (x, y) = deriv (fun s => Q (s, y)) x - deriv (fun s => P (x, s)) y := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)
  have e1 : deriv (fun s => Q (s, y)) x = fderiv ℝ Q (x, y) (1, 0) :=
    (hQ.hasFDerivAt.comp_hasDerivAt x h1).deriv
  have e2 : deriv (fun s => P (x, s)) y = fderiv ℝ P (x, y) (0, 1) :=
    (hP.hasFDerivAt.comp_hasDerivAt y h2).deriv
  rw [greenCurl, e1, e2]

/-- The line integral `∫_{∂R} P dx + Q dy` over the positively oriented boundary of the rectangle
`R = [a, b] × [c, d]`: the sum of the integrals over the bottom, right, top and left sides. -/
noncomputable def greenRectBoundary (P Q : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) - (∫ x in a..b, P (x, d)) -
    ∫ y in c..d, Q (a, y)

/-- Green's theorem for a rectangle: let `R = [a, b] × [c, d]`, let `U` be an open set that contains
`R`, and let `F = (P, Q)` be a vector field of class `C^1` on `U`. Then
`∫_{∂R} P dx + Q dy = ∬_R (∂Q/∂x - ∂P/∂y) dA`.

In Lean: the double integral is the iterated integral, and the line integral is
`greenRectBoundary`. The proof applies `integral2_divergence_prod_of_hasFDerivAt` to `Q` and `-P`.
-/
@[book "thm:green-rectangle"]
theorem green_rectangle {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) {a b c d : ℝ}
    (hR : [[a, b]] ×ˢ [[c, d]] ⊆ U) :
    ∫ x in a..b, ∫ y in c..d, greenCurl P Q (x, y) = greenRectBoundary P Q a b c d := by
  have hsub : Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) ⊆ U := fun p hp =>
    hR ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f U → ∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p :=
    fun hf p hp => ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hc : ContinuousOn (fun p => fderiv ℝ Q p (1, 0) + (-fderiv ℝ P p) (0, 1)) U :=
    ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).add
      ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).neg.clm_apply continuousOn_const)
  have h := integral2_divergence_prod_of_hasFDerivAt Q (fun p => -P p) (fderiv ℝ Q)
    (fun p => -fderiv ℝ P p) a c b d (hQ.continuousOn.mono hR) (hP.continuousOn.neg.mono hR)
    (fun p hp => hd hQ p (hsub hp)) (fun p hp => (hd hP p (hsub hp)).neg)
    ((hc.mono hR).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  simp only [greenCurl, greenRectBoundary]
  rw [h]
  ring

/-! ### Elementary regions and simple closed curves -/

/-- Elementary region: a set `D ⊆ ℝ^2` is an elementary region if it has the three properties
below.
1. `D = {(x, y) : a ≤ x ≤ b, φ₁(x) ≤ y ≤ φ₂(x)}` for continuous functions `φ₁ ≤ φ₂` on `[a, b]`.
2. `D = {(x, y) : c ≤ y ≤ d, ψ₁(y) ≤ x ≤ ψ₂(y)}` for continuous functions `ψ₁ ≤ ψ₂` on `[c, d]`.
3. The boundary of `D` is a piecewise `C^1` closed curve.

In Lean: the properties 1 and 2.

Partial: Property 3, that the boundary of `D` is a piecewise `C^1` closed curve, is left out. -/
@[book "def:elementary-region"]
def GreenElementary (D : Set (ℝ × ℝ)) : Prop :=
  (∃ (a b : ℝ) (φ₁ φ₂ : ℝ → ℝ), ContinuousOn φ₁ (Icc a b) ∧ ContinuousOn φ₂ (Icc a b) ∧
      (∀ x ∈ Icc a b, φ₁ x ≤ φ₂ x) ∧ D = {p | p.1 ∈ Icc a b ∧ φ₁ p.1 ≤ p.2 ∧ p.2 ≤ φ₂ p.1}) ∧
  (∃ (c d : ℝ) (ψ₁ ψ₂ : ℝ → ℝ), ContinuousOn ψ₁ (Icc c d) ∧ ContinuousOn ψ₂ (Icc c d) ∧
      (∀ y ∈ Icc c d, ψ₁ y ≤ ψ₂ y) ∧ D = {p | p.2 ∈ Icc c d ∧ ψ₁ p.2 ≤ p.1 ∧ p.1 ≤ ψ₂ p.2})

/-- A rectangle is an elementary region. -/
theorem greenElementary_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    GreenElementary (Icc a b ×ˢ Icc c d) := by
  refine ⟨⟨a, b, fun _ => c, fun _ => d, continuousOn_const, continuousOn_const,
    fun _ _ => hcd, ?_⟩, ⟨c, d, fun _ => a, fun _ => b, continuousOn_const, continuousOn_const,
    fun _ _ => hab, ?_⟩⟩
  · ext p
    simp only [mem_prod, mem_Icc, mem_ofPred_eq]
  · ext p
    simp only [mem_prod, mem_Icc, mem_ofPred_eq]
    exact and_comm

/-- Simple closed curve: a simple closed curve is a curve `γ : [a, b] → ℝ^2` with `γ(a) = γ(b)`
that is injective on `[a, b)`.

In Lean: a curve is a map `γ : ℝ → ℝ × ℝ` that is continuous on `[a, b]`. -/
@[book "def:simple-closed-curve"]
def GreenSimpleClosed (γ : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧ InjOn γ (Ico a b)

/-! ### Area -/

/-- Area as a line integral: let `D` be a region for which Green's theorem holds, as in
`thm:green-general`. Then `area(D) = ∫_{∂D} x dy = -∫_{∂D} y dx = (1/2) ∫_{∂D} x dy - y dx`.

In Lean: the case of a rectangle `D = [a, b] × [c, d]` with `a ≤ b` and `c ≤ d`.

Partial: The area formula for a region `D` that is not a rectangle is left out. -/
theorem area_line_integral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume (Icc a b ×ˢ Icc c d)).toReal = greenRectBoundary 0 (fun p => p.1) a b c d ∧
    (volume (Icc a b ×ˢ Icc c d)).toReal = -greenRectBoundary (fun p => p.2) 0 a b c d ∧
    (volume (Icc a b ×ˢ Icc c d)).toReal =
      1 / 2 * greenRectBoundary (fun p => -p.2) (fun p => p.1) a b c d := by
  have hA : (volume (Icc a b ×ˢ Icc c d)).toReal = (b - a) * (d - c) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
      ENNReal.toReal_ofReal (sub_nonneg.2 hcd)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hA] <;> simp [greenRectBoundary] <;> ring

/-! ### Flux and divergence -/

/-- Flux across a curve: let `γ` be a regular closed curve with the unit tangent vector `T` and the
normal `n = (T₂, -T₁)`, and let `F = (P, Q)` be continuous on its trace. The flux of `F` across `γ`
is `∫_γ F · n ds = ∫_γ P dy - Q dx`.

In Lean: the right side `∫_a^b (P(γ(t)) y'(t) - Q(γ(t)) x'(t)) dt` for `γ = (x, y)` on `[a, b]`. -/
@[book "def:flux-plane"]
noncomputable def greenFlux (P Q : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (P (γ t) * (deriv γ t).2 - Q (γ t) * (deriv γ t).1)

/-- Divergence in the plane: let `F = (P, Q)` be a vector field of class `C^1` on an open set
`U ⊆ ℝ^2`. The divergence of `F` is the function `div F = ∂P/∂x + ∂Q/∂y` on `U`. -/
@[book "def:divergence-plane"]
noncomputable def greenDiv (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)

/-- Green's theorem in flux form: let `D` and `F = (P, Q)` be as in `thm:green-general`, and let
`n` be the unit normal of `∂D` that points out of `D`. Then `∫_{∂D} F · n ds = ∬_D div F dA`.

In Lean: the case of a rectangle `R`, as in `green_rectangle`. On the four sides of `R` the outward
normal is `(0, -1)`, `(1, 0)`, `(0, 1)` and `(-1, 0)`, so the flux is the line integral
`∫_{∂R} -Q dx + P dy`, which is `greenRectBoundary (-Q) P`.

Partial: The flux form for a region `D` that is not a rectangle is left out. -/
theorem green_flux_form {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) {a b c d : ℝ}
    (hR : [[a, b]] ×ˢ [[c, d]] ⊆ U) :
    ∫ x in a..b, ∫ y in c..d, greenDiv P Q (x, y) =
      greenRectBoundary (fun p => -Q p) P a b c d := by
  have h := green_rectangle hU hQ.neg hP hR
  have e : ∀ p, greenCurl (fun p => -Q p) P p = greenDiv P Q p := fun p => by
    simp only [greenCurl, greenDiv, fderiv_fun_neg, neg_apply]
    ring
  simp only [e] at h
  exact h

end Math3.N2
