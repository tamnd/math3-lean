/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# N5 Chapter 1: Complex Numbers and Holomorphic Functions

The statements of Chapter 1 of N5 Complex Analysis. The field `ℂ`, its conjugation `conj` and its
norm `‖z‖` (the modulus) are the ones of Mathlib. The principal argument is `Complex.arg`, the
extended plane is the one-point compactification `OnePoint ℂ`, the complex derivative is
`HasDerivAt` over `ℂ`, and a holomorphic function on a set is `DifferentiableOn ℂ`.

These statements are not stated here: the polygonal paths in a region
`prop:hol-region-polygonal`, the images of circles and lines on the sphere
`thm:hol-stereographic-circles`, the sufficient condition with continuous partial derivatives
`thm:hol-cr-sufficient`, the functions with a constant modulus or real part
`prop:hol-modulus-constant`, the harmonic parts `cor:hol-harmonic-parts`, and the orthogonal level
curves `cor:hol-orthogonal-levels`.
-/

namespace Math3.N5

open Set Filter Topology ComplexConjugate

/-! ### The field of complex numbers -/

/-- The field of complex numbers is `ℝ^2` with the sum `(a, b) + (c, d) = (a + c, b + d)` and the
product `(a, b)(c, d) = (ac - bd, ad + bc)`.

In Lean: Mathlib's type `ℂ`, a structure with the real part `re` and the imaginary part `im`. The
product has the parts of the book, see `complex_mul_re_im`. -/
@[book "def:hol-complex-field"]
abbrev ComplexBook : Type := ℂ

/-- The parts of a product of complex numbers. -/
theorem complex_mul_re_im (z w : ℂ) :
    (z * w).re = z.re * w.re - z.im * w.im ∧ (z * w).im = z.re * w.im + z.im * w.re :=
  ⟨Complex.mul_re z w, Complex.mul_im z w⟩

/-- **Theorem (the complex numbers form a field).** `ℂ` is a field that contains `ℝ` as a subfield,
`i^2 = -1`, and each `z ≠ 0` has the inverse `z̄ / (a^2 + b^2)`.

In Lean: the field structure is Mathlib's instance on `ℂ`. The statement gives `i^2 = -1`, the
injective map `ℝ → ℂ` that respects the sum and the product, and the inverse, with the sum of
squares `Complex.normSq z`. -/
@[book "thm:hol-field"]
theorem complex_field :
    Complex.I ^ 2 = -1 ∧ Function.Injective ((↑) : ℝ → ℂ) ∧
      (∀ x y : ℝ, ((x + y : ℝ) : ℂ) = x + y ∧ ((x * y : ℝ) : ℂ) = x * y) ∧
      ∀ z : ℂ, z ≠ 0 → z⁻¹ = conj z / (Complex.normSq z : ℂ) :=
  ⟨Complex.I_sq, Complex.ofReal_injective,
    fun x y => ⟨Complex.ofReal_add x y, Complex.ofReal_mul x y⟩,
    fun z _ => by rw [Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv]⟩

/-- For `z = a + bi`, the conjugate of `z` is `z̄ = a - bi`.

In Lean: Mathlib's `conj z`, see `conjBook_eq`. -/
@[book "def:hol-conjugate"]
abbrev conjBook (z : ℂ) : ℂ := conj z

/-- The conjugate has the parts `a` and `-b`. -/
theorem conjBook_eq (z : ℂ) : conjBook z = ⟨z.re, -z.im⟩ :=
  Complex.ext (Complex.conj_re z) (Complex.conj_im z)

/-- The modulus of `z = a + bi` is `|z| = √(a^2 + b^2)`.

In Lean: it is the norm `‖z‖` of Mathlib, see `modulusBook_eq_norm`. -/
@[book "def:hol-modulus"]
noncomputable def modulusBook (z : ℂ) : ℝ := √(z.re ^ 2 + z.im ^ 2)

/-- The modulus is the norm of Mathlib. -/
theorem modulusBook_eq_norm (z : ℂ) : modulusBook z = ‖z‖ :=
  (Complex.norm_eq_sqrt_sq_add_sq z).symm

/-- **Theorem (rules of the modulus).** `|z| ≥ 0` with equality only for `z = 0`, `|z̄| = |z|`,
`|zw| = |z| |w|`, `|Re z| ≤ |z|`, `|Im z| ≤ |z|`, `|z + w| ≤ |z| + |w|` and
`||z| - |w|| ≤ |z - w|`. -/
@[book "thm:hol-triangle"]
theorem modulus_rules (z w : ℂ) :
    (0 ≤ ‖z‖ ∧ (‖z‖ = 0 ↔ z = 0) ∧ ‖conj z‖ = ‖z‖) ∧ ‖z * w‖ = ‖z‖ * ‖w‖ ∧
      (|z.re| ≤ ‖z‖ ∧ |z.im| ≤ ‖z‖) ∧ (‖z + w‖ ≤ ‖z‖ + ‖w‖ ∧ |‖z‖ - ‖w‖| ≤ ‖z - w‖) :=
  ⟨⟨norm_nonneg z, norm_eq_zero, Complex.norm_conj z⟩, norm_mul z w,
    ⟨Complex.abs_re_le_norm z, Complex.abs_im_le_norm z⟩, norm_add_le z w, abs_norm_sub_norm_le z w⟩

/-- **Proposition (the complex numbers have no order).** No order on `ℂ` makes it an ordered field.

In Lean: no linear order on `ℂ` makes `ℂ`, with its ring structure, an ordered ring. -/
@[book "prop:hol-no-order"]
theorem complex_no_order : ¬∃ _ : LinearOrder ℂ, IsOrderedRing ℂ := by
  rintro ⟨_, _⟩
  have h1 : (0 : ℂ) ≤ Complex.I * Complex.I := mul_self_nonneg _
  rw [Complex.I_mul_I] at h1
  have h2 : (0 : ℂ) < 1 := zero_lt_one
  exact lt_irrefl _ (h2.trans_le (neg_nonneg.mp h1))

/-! ### Polar form and the extended plane -/

/-- Let `z ≠ 0`. A real number `θ` with `z = |z| (cos θ + i sin θ)` is an argument of `z`.

In Lean: the equation of the polar form, with the complex cosine and sine at the real number `θ`.
For `z = 0` each `θ` satisfies it. -/
@[book "def:hol-argument"]
def IsArgumentBook (z : ℂ) (θ : ℝ) : Prop :=
  z = ‖z‖ * (Complex.cos θ + Complex.sin θ * Complex.I)

/-- The principal argument of `z ≠ 0` is the argument of `z` in `(-π, π]`.

In Lean: Mathlib's `Complex.arg`, see `principalArgBook_spec`. -/
@[book "def:hol-principal-arg"]
noncomputable abbrev principalArgBook (z : ℂ) : ℝ := Complex.arg z

/-- The principal argument is in `(-π, π]` and is an argument. -/
theorem principalArgBook_spec (z : ℂ) :
    principalArgBook z ∈ Ioc (-Real.pi) Real.pi ∧ IsArgumentBook z (principalArgBook z) :=
  ⟨⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, (Complex.norm_mul_cos_add_sin_mul_I z).symm⟩

/-- **Proposition (products in polar form).** If `θ` is an argument of `z` and `φ` is an argument
of `w`, then `θ + φ` is an argument of `zw`.

In Lean: the first part. The equality of the sets of arguments is not stated. -/
@[book "prop:hol-polar-product"]
theorem isArgument_mul {z w : ℂ} {θ φ : ℝ} (hz : IsArgumentBook z θ) (hw : IsArgumentBook w φ) :
    IsArgumentBook (z * w) (θ + φ) := by
  unfold IsArgumentBook at *
  calc z * w = (‖z‖ * (Complex.cos θ + Complex.sin θ * Complex.I)) *
        (‖w‖ * (Complex.cos φ + Complex.sin φ * Complex.I)) := by rw [← hz, ← hw]
    _ = _ := by
      rw [norm_mul]
      push_cast
      rw [Complex.cos_add, Complex.sin_add]
      linear_combination (↑‖z‖ * ↑‖w‖ * Complex.sin θ * Complex.sin φ) * Complex.I_sq

/-- **Proposition (n-th roots).** Let `w = |w| (cos φ + i sin φ)` and `n ≥ 1`. The numbers
`z_k = |w|^{1/n} (cos ((φ + 2πk)/n) + i sin ((φ + 2πk)/n))` are solutions of `z^n = w`.

In Lean: each `z_k` is a solution. That there are exactly `n` solutions is not stated. -/
@[book "prop:hol-roots"]
theorem root_pow_eq {w : ℂ} {φ : ℝ} (hw : IsArgumentBook w φ) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.cos ((φ + 2 * Real.pi * k) / n : ℝ) +
      Complex.sin ((φ + 2 * Real.pi * k) / n : ℝ) * Complex.I)) ^ n = w := by
  rw [mul_pow, Complex.cos_add_sin_mul_I_pow]
  have h1 : ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) ^ n = ‖w‖ := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg w) hn]
  have h2 : (n : ℂ) * (((φ + 2 * Real.pi * k) / n : ℝ) : ℂ) = φ + k * (2 * Real.pi) := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    rw [mul_comm, div_mul_cancel₀ _ hn']
    ring
  rw [h1, h2, Complex.cos_add_nat_mul_two_pi, Complex.sin_add_nat_mul_two_pi]
  exact hw.symm

/-- **Proposition (where the principal argument is continuous).** `Arg` is continuous on
`ℂ \ (-∞, 0]`.

In Lean: the first part, on Mathlib's slit plane `Complex.slitPlane`. The parts on the
discontinuity are not stated. -/
@[book "prop:hol-arg-continuous"]
theorem arg_continuousOn : ContinuousOn Complex.arg Complex.slitPlane :=
  fun _ hz => (Complex.continuousAt_arg hz).continuousWithinAt

/-- A region is a nonempty open connected set `U ⊆ ℂ`.

In Lean: Mathlib's `IsConnected` contains the condition that the set is nonempty. -/
@[book "def:hol-region"]
def IsRegionBook (U : Set ℂ) : Prop := IsOpen U ∧ IsConnected U

/-- The extended plane is `ℂ ∪ {∞}`.

In Lean: Mathlib's one-point compactification `OnePoint ℂ`, with the point `∞`. -/
@[book "def:hol-extended-plane"]
abbrev ExtendedPlaneBook : Type := OnePoint ℂ

/-- The stereographic projection sends `∞` to the north pole `N = (0, 0, 1)` and `z = x + iy` to
`(2x, 2y, |z|^2 - 1) / (|z|^2 + 1)`.

In Lean: a map to `ℝ × ℝ × ℝ`. -/
@[book "def:hol-stereographic"]
noncomputable def stereographicBook (z : OnePoint ℂ) : ℝ × ℝ × ℝ :=
  OnePoint.elim z (0, 0, 1) fun z =>
    (2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1))

/-- The chordal distance `χ(z, w)` is the Euclidean distance of the images on the sphere.

In Lean: the distance as a function, with the Euclidean norm of `ℝ^3` written out. -/
@[book "def:hol-riemann-sphere"]
noncomputable def chordalBook (z w : OnePoint ℂ) : ℝ :=
  let p := stereographicBook z
  let q := stereographicBook w
  √((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- **Proposition (the Riemann sphere is compact).**

In Lean: the extended plane is compact for the topology of the one-point compactification. That
this topology is the one of the chordal distance is not stated. -/
@[book "prop:hol-sphere-compact"]
theorem extendedPlane_compact : CompactSpace (OnePoint ℂ) := inferInstance

/-! ### The complex derivative -/

/-- The function `f` is complex differentiable at `a` with the derivative `c` when the difference
quotient `(f(a + h) - f(a)) / h` tends to `c` as `h → 0`.

In Lean: Mathlib's `HasDerivAt f c a` over `ℂ`, see `hasComplexDerivBook_iff`. -/
@[book "def:hol-complex-differentiable"]
abbrev HasComplexDerivBook (f : ℂ → ℂ) (c a : ℂ) : Prop := HasDerivAt f c a

/-- The complex derivative is the limit of the difference quotient. -/
theorem hasComplexDerivBook_iff {f : ℂ → ℂ} {c a : ℂ} :
    HasComplexDerivBook f c a ↔ Tendsto (fun h => h⁻¹ • (f (a + h) - f a)) (𝓝[≠] 0) (𝓝 c) :=
  hasDerivAt_iff_tendsto_slope_zero

/-- **Proposition (differentiability by a linear approximation).** `f'(a) = c` exactly when
`f(a + h) = f(a) + ch + r(h)h` with `r(h) → 0`, and then `f` is continuous at `a`.

In Lean: the remainder `f(a + h) - f(a) - hc` is `o(h)` as `h → 0`. -/
@[book "prop:hol-linear-approximation"]
theorem hasDerivAt_iff_linear {f : ℂ → ℂ} {c a : ℂ} :
    (HasDerivAt f c a ↔ (fun h => f (a + h) - f a - h * c) =o[𝓝 0] fun h => h) ∧
      (HasDerivAt f c a → ContinuousAt f a) :=
  ⟨hasDerivAt_iff_isLittleO_nhds_zero, fun h => h.continuousAt⟩

/-- **Proposition (rules of complex differentiation).** The sum, the product and the quotient. -/
@[book "prop:hol-rules"]
theorem complex_deriv_rules {f g : ℂ → ℂ} {f' g' a : ℂ} (hf : HasDerivAt f f' a)
    (hg : HasDerivAt g g' a) :
    HasDerivAt (fun z => f z + g z) (f' + g') a ∧
      HasDerivAt (fun z => f z * g z) (f' * g a + f a * g') a ∧
      (g a ≠ 0 → HasDerivAt (fun z => f z / g z) ((f' * g a - f a * g') / g a ^ 2) a) :=
  ⟨hf.add hg, hf.mul hg, fun h => hf.div hg h⟩

/-- **Proposition (rules of complex differentiation).** The chain rule. -/
@[book "prop:hol-rules"]
theorem complex_deriv_comp {f g : ℂ → ℂ} {f' g' a : ℂ} (hf : HasDerivAt f f' a)
    (hg : HasDerivAt g g' (f a)) : HasDerivAt (g ∘ f) (g' * f') a :=
  hg.comp a hf

/-- **Proposition (conjugation has no complex derivative).** `z ↦ z̄` is not complex
differentiable at any point. -/
@[book "prop:hol-conjugate-nowhere"]
theorem conj_not_differentiableAt (a : ℂ) : ¬DifferentiableAt ℂ (fun z => conj z) a := by
  intro h
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun z => conj z) d a := ⟨_, h.hasDerivAt⟩
  have h3 := hd.complexToReal_fderiv.unique (Complex.conjCLE.hasFDerivAt (x := a))
  have e1 : d = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  have eI : d * Complex.I = -Complex.I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h3
  rw [e1, one_mul] at eI
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination eI
  simp at h2

/-- **Theorem (the Cauchy-Riemann equations).** `f = u + iv` is complex differentiable at `a`
exactly when it has a total derivative at `a` with `u_x = v_y` and `u_y = -v_x`. Then
`f'(a) = u_x + i v_x`.

In Lean: the total derivative is a real linear map `L : ℂ →L[ℝ] ℂ`. Its values `L 1 = f_x` and
`L i = f_y` are the partial derivatives, and the two equations of the book are the one equation
`f_y = i f_x`. The part on the Jacobian determinant is not stated. -/
@[book "thm:hol-cauchy-riemann"]
theorem cauchy_riemann {f : ℂ → ℂ} {c a : ℂ} :
    HasDerivAt f c a ↔
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L a ∧ L 1 = c ∧ L Complex.I = Complex.I * L 1 := by
  constructor
  · intro h
    exact ⟨c • 1, h.complexToReal_fderiv, by simp, by simp [mul_comm]⟩
  · rintro ⟨L, hL, h1, hI⟩
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hasFDerivAt_of_restrictScalars ℝ hL (ContinuousLinearMap.ext fun z => ?_)
    have hz : L z = (z.re : ℂ) * c + (z.im : ℂ) * (Complex.I * c) := by
      have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, hI, h1, Complex.real_smul, Complex.real_smul]
    rw [hz, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    linear_combination c * (Complex.re_add_im z).symm

/-- The Wirtinger derivative `∂f/∂z = (f_x - i f_y) / 2`.

In Lean: the partial derivatives are the values at `1` and at `i` of the real derivative. -/
@[book "def:hol-wirtinger"]
noncomputable def wirtingerZBook (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f a 1 - Complex.I * fderiv ℝ f a Complex.I)

/-- The Wirtinger derivative `∂f/∂z̄ = (f_x + i f_y) / 2`. -/
@[book "def:hol-wirtinger"]
noncomputable def wirtingerZbarBook (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f a 1 + Complex.I * fderiv ℝ f a Complex.I)

/-- At a point where `f` is complex differentiable, `∂f/∂z = f'` and `∂f/∂z̄ = 0`. -/
theorem wirtinger_of_hasDerivAt {f : ℂ → ℂ} {a c : ℂ} (h : HasDerivAt f c a) :
    wirtingerZBook f a = c ∧ wirtingerZbarBook f a = 0 := by
  simp only [wirtingerZBook, wirtingerZbarBook, h.complexToReal_fderiv.fderiv,
    smul_apply, one_apply_eq_self, smul_eq_mul]
  constructor
  · linear_combination (-(1 / 2) * c) * Complex.I_sq
  · linear_combination (1 / 2 * c) * Complex.I_sq

/-! ### Holomorphic functions -/

/-- A function is holomorphic on an open set `U` when it is complex differentiable at each point
of `U`.

In Lean: Mathlib's `DifferentiableOn ℂ f U`. For an open set it is the condition at each point,
see `isHolomorphicBook_iff`. -/
@[book "def:hol-holomorphic"]
abbrev IsHolomorphicBook (f : ℂ → ℂ) (U : Set ℂ) : Prop := DifferentiableOn ℂ f U

/-- On an open set, holomorphic means complex differentiable at each point. -/
theorem isHolomorphicBook_iff {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsHolomorphicBook f U ↔ ∀ a ∈ U, DifferentiableAt ℂ f a :=
  ⟨fun h _ ha => h.differentiableAt (hU.mem_nhds ha), fun h a ha => (h a ha).differentiableWithinAt⟩

/-- An entire function is holomorphic on all of `ℂ`.

In Lean: Mathlib's `Differentiable ℂ f`. -/
@[book "def:hol-entire"]
abbrev IsEntireBook (f : ℂ → ℂ) : Prop := Differentiable ℂ f

/-- **Theorem (zero derivative on a region).** If `f` is holomorphic on a region `U` with `f' = 0`
on `U`, then `f` is constant on `U`. -/
@[book "thm:hol-zero-derivative"]
theorem eq_const_of_deriv_eq_zero {U : Set ℂ} (hU : IsRegionBook U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, deriv f z = 0) : ∃ a, ∀ z ∈ U, f z = a :=
  hU.1.exists_is_const_of_deriv_eq_zero hU.2.isPreconnected hf h0

end Math3.N5
