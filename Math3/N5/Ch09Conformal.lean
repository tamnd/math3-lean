/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Schwarz
import Math3.N5.Ch08Harmonic

/-!
# N5 Chapter 9: Conformal Mapping

The statements of Chapter 9 of N5 Complex Analysis. A map is conformal at a point when it is
Mathlib's `ConformalAt`. The Möbius maps, the cross-ratio, the Cayley transform, the maps
`φ_a`, the hyperbolic distance and the Joukowski map are stated on `ℂ`, away from the points
where a denominator is `0`.

These statements are not stated here: the group law of the Möbius maps `thm:conf-mobius-group`,
circles to circles `thm:conf-circles`, three points `prop:conf-three-points`, the invariance of
the cross-ratio `thm:conf-cross-ratio`, the symmetry principle `thm:conf-symmetry`, the inverse of
a conformal map `prop:conf-inverse`, the automorphisms of the half plane
`prop:conf-half-plane-automorphisms` and of the disc `thm:conf-disc-automorphisms`, the
Schwarz-Pick lemma `thm:conf-schwarz-pick` and `cor:conf-hyperbolic-contraction`, the types of
Möbius maps `thm:conf-types`, the Schwarz-Christoffel formula `thm:conf-schwarz-christoffel`,
`prop:conf-harmonic-composition` and `cor:conf-dirichlet-transfer`.
-/

namespace Math3.N5

open Set Metric Complex ComplexConjugate

/-! ### Conformal maps -/

/-- A map `f` is conformal on an open set `U` when it is conformal at each point of `U`, that is,
when its real derivative at each point of `U` keeps the angles. -/
@[book "def:conf-conformal"]
def ConformalOnBook (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ a ∈ U, ConformalAt f a

/-- **Theorem (holomorphic maps are conformal).** A function `f` that is complex differentiable at
`z` with `f'(z) ≠ 0` is conformal at `z`.

In Lean: Mathlib's `DifferentiableAt.conformalAt`. The converse is
`conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj` in Mathlib. -/
@[book "thm:conf-holomorphic-conformal"]
theorem holomorphic_conformal {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z)
    (hf' : deriv f z ≠ 0) : ConformalAt f z :=
  h.conformalAt hf'

/-- A conformal map of `U` onto `V` is a holomorphic bijection `f : U → V` with `f' ≠ 0` on
`U`. -/
@[book "def:conf-equivalent"]
def IsConformalOntoBook (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ BijOn f U V ∧ ∀ z ∈ U, deriv f z ≠ 0

/-- Two regions `U` and `V` are conformally equivalent when there is a conformal map of `U` onto
`V`. -/
@[book "def:conf-equivalent"]
def ConformallyEquivalentBook (U V : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, IsConformalOntoBook f U V

/-! ### Möbius maps and the cross-ratio -/

/-- The Möbius map `T(z) = (az + b)/(cz + d)` with `ad - bc ≠ 0`, at the points `z ∈ ℂ` with
`cz + d ≠ 0`. The values at `-d/c` and at `∞` are not part of this definition. -/
@[book "def:conf-mobius"]
noncomputable def mobiusBook (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- The cross-ratio `(z, z₁, z₂, z₃) = (z - z₁)/(z - z₃) : (z₂ - z₁)/(z₂ - z₃)` for points of
`ℂ`. -/
@[book "def:conf-cross-ratio"]
noncomputable def crossRatioBook (z z₁ z₂ z₃ : ℂ) : ℂ :=
  (z - z₁) / (z - z₃) / ((z₂ - z₁) / (z₂ - z₃))

/-- Two points `z` and `z*` are symmetric with respect to the circle through `z₁, z₂, z₃` when
`(z*, z₁, z₂, z₃)` is the conjugate of `(z, z₁, z₂, z₃)`. -/
@[book "def:conf-symmetric-points"]
def AreSymmetricBook (z zs z₁ z₂ z₃ : ℂ) : Prop :=
  crossRatioBook zs z₁ z₂ z₃ = conj (crossRatioBook z z₁ z₂ z₃)

/-! ### The Cayley transform and the maps `φ_a` -/

/-- The Cayley transform `C(z) = (z - i)/(z + i)`. -/
@[book "def:conf-cayley"]
noncomputable def cayleyBook (z : ℂ) : ℂ :=
  (z - I) / (z + I)

/-- **Proposition (the half plane onto the disc), in part.** The Cayley transform maps the upper
half plane into the unit disc, with `C(i) = 0`, `C(0) = -1` and `C(1) = -i`.

That the map is onto, and the image of the real axis, are not stated here. -/
@[book "prop:conf-cayley"]
theorem cayley_upper_half_plane {z : ℂ} (hz : 0 < z.im) :
    ‖cayleyBook z‖ < 1 ∧ cayleyBook I = 0 ∧ cayleyBook 0 = -1 ∧ cayleyBook 1 = -I := by
  have hI : (0 : ℂ) + I ≠ 0 := by rw [zero_add]; exact I_ne_zero
  have h1 : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hpos : 0 < ‖z + I‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith
  have hsq : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  refine ⟨?_, by rw [cayleyBook, sub_self, zero_div], ?_, ?_⟩
  · rw [cayleyBook, norm_div, div_lt_one hpos]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  · rw [cayleyBook, div_eq_iff hI]
    ring
  · rw [cayleyBook, div_eq_iff h1]
    linear_combination I_sq

/-- **Proposition (the maps `φ_a`), in part.** For `a` in the unit disc, the map
`φ_a(z) = (z - a)/(1 - āz)` maps the unit disc into itself, and `φ_a(a) = 0`.

The key identity is `|1 - āz|² - |z - a|² = (1 - |a|²)(1 - |z|²)`. That `φ_a` is onto, its
inverse `φ_{-a}`, and its derivatives are not stated here. -/
@[book "prop:conf-phi"]
theorem disc_map_mapsTo {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - conj a * z)‖ < 1 ∧ (a - a) / (1 - conj a * a) = 0 := by
  refine ⟨?_, by rw [sub_self, zero_div]⟩
  have key : normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
    ring
  have ha2 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have hz2 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hz2)]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
  exact hlt

/-- An automorphism of the disc is a conformal map of the unit disc onto itself. -/
@[book "def:conf-disc-automorphism"]
def IsDiscAutomorphismBook (f : ℂ → ℂ) : Prop :=
  IsConformalOntoBook f (ball 0 1) (ball 0 1)

/-! ### The Schwarz lemma -/

/-- **Theorem (Schwarz lemma).** Let `f` be holomorphic on the unit disc, with values in the
closed unit disc, and with `f(0) = 0`. Then `|f(z)| ≤ |z|` on the disc, and `|f'(0)| ≤ 1`.

In Lean: Mathlib's `Complex.norm_le_norm_of_mapsTo_ball` and
`Complex.norm_deriv_le_one_of_mapsTo_ball`. The case of equality is not stated here. -/
@[book "thm:conf-schwarz-lemma"]
theorem schwarz_lemma {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h_maps : MapsTo f (ball 0 1) (closedBall 0 1)) (h₀ : f 0 = 0) :
    (∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 :=
  ⟨fun _ hz => Complex.norm_le_norm_of_mapsTo_ball hd h_maps h₀ hz,
    Complex.norm_deriv_le_one_of_mapsTo_ball hd (by rwa [h₀]) one_pos⟩

/-- The pseudo-hyperbolic distance `ρ(z, w) = |(z - w)/(1 - w̄z)|` on the unit disc. -/
@[book "def:conf-hyperbolic-distance"]
noncomputable def pseudoHyperbolicBook (z w : ℂ) : ℝ :=
  ‖(z - w) / (1 - conj w * z)‖

/-- The hyperbolic distance `d(z, w) = log ((1 + ρ)/(1 - ρ))` on the unit disc, with the
pseudo-hyperbolic distance `ρ`. -/
@[book "def:conf-hyperbolic-distance"]
noncomputable def hyperbolicDistBook (z w : ℂ) : ℝ :=
  Real.log ((1 + pseudoHyperbolicBook z w) / (1 - pseudoHyperbolicBook z w))

/-! ### The Joukowski map -/

/-- The Joukowski map `J(z) = z + 1/z`. -/
noncomputable def joukowskiBook (z : ℂ) : ℂ :=
  z + 1 / z

/-- **Proposition (Joukowski map), part 1.** For `z, w ≠ 0`, `J(z) = J(w)` exactly when `z = w`
or `zw = 1`.

Parts 2 to 4 are not stated here. -/
@[book "prop:conf-joukowski"]
theorem joukowski_eq_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    joukowskiBook z = joukowskiBook w ↔ z = w ∨ z * w = 1 := by
  have e1 : z * (1 / z) = 1 := mul_one_div_cancel hz
  have e2 : w * (1 / w) = 1 := mul_one_div_cancel hw
  have key : (z - w) * (z * w - 1) = z * w * (joukowskiBook z - joukowskiBook w) := by
    rw [joukowskiBook, joukowskiBook]
    linear_combination (-w) * e1 + z * e2
  constructor
  · intro h
    rw [h, sub_self, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at key
    exact key
  · rintro (rfl | h)
    · rfl
    · rw [eq_inv_of_mul_eq_one_right h, joukowskiBook, joukowskiBook, one_div, one_div, inv_inv,
        add_comm]

end Math3.N5
