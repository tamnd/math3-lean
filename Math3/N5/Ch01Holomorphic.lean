/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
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
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Math3.Core

/-!
# N5 Chapter 1: Complex Numbers and Holomorphic Functions

The statements of Chapter 1 of N5 Complex Analysis. The field `ℂ`, its conjugation `conj` and its
norm `‖z‖` (the modulus) are the ones of Mathlib. The principal argument is `Complex.arg`, the
extended plane is the one-point compactification `OnePoint ℂ`, the complex derivative is
`HasDerivAt` over `ℂ`, and a holomorphic function on a set is `DifferentiableOn ℂ`.

Only a part of `thm:hol-stereographic-circles` is stated: the image of a circle or a line lies on
a circle of the sphere. That it is all of this circle, and that each circle of the sphere arises
so, are not stated.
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

In Lean: the first part.

Partial: The equality `arg(zw) = arg z + arg w` as sets is left out. -/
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

/-- Let `w = |w| (cos φ + i sin φ)` and `n ≥ 1`. Each number
`z_k = |w|^{1/n} (cos ((φ + 2πk)/n) + i sin ((φ + 2πk)/n))` is a solution of `z^n = w`. -/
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

/-- **Proposition (n-th roots).** Let `w = |w| (cos φ + i sin φ) ≠ 0` and `n ≥ 1`. The equation
`z^n = w` has exactly `n` solutions, the numbers
`z_k = |w|^{1/n} (cos ((φ + 2πk)/n) + i sin ((φ + 2πk)/n))` for `k = 0, 1, ..., n - 1`.

In Lean: `z^n = w` holds exactly when `z` is one of the `z_k` with `k < n`, and these `z_k` are
distinct. -/
@[book "prop:hol-roots"]
theorem root_pow_iff {w : ℂ} (h0 : w ≠ 0) {φ : ℝ} (hw : IsArgumentBook w φ) {n : ℕ}
    (hn : n ≠ 0) :
    (∀ z : ℂ, z ^ n = w ↔ ∃ k < n, z = ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) *
      (Complex.cos ((φ + 2 * Real.pi * k) / n : ℝ) +
        Complex.sin ((φ + 2 * Real.pi * k) / n : ℝ) * Complex.I)) ∧
      InjOn (fun k : ℕ => ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.cos ((φ + 2 * Real.pi * k) / n : ℝ) +
          Complex.sin ((φ + 2 * Real.pi * k) / n : ℝ) * Complex.I)) (Iio n) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hp : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  set r : ℂ := ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((φ / n : ℝ) * Complex.I) with hr
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : ∀ k : ℕ, ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ) *
      (Complex.cos ((φ + 2 * Real.pi * k) / n : ℝ) +
        Complex.sin ((φ + 2 * Real.pi * k) / n : ℝ) * Complex.I) = r * ζ ^ k := by
    intro k
    rw [← Complex.exp_mul_I, hr, hζ, ← Complex.exp_nat_mul,
      mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
  have hrn : r ^ n = w := by
    have h := root_pow_eq hw hn 0
    rw [e 0, pow_zero, mul_one] at h
    exact h
  have hr0 : r ≠ 0 := fun h => h0 (by rw [← hrn, h, zero_pow hn])
  simp only [e]
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, fun i hi j hj hij => ?_⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨i, hi, h⟩ := hp.eq_pow_of_pow_eq_one (ξ := z / r)
      (by rw [div_pow, hz, hrn, div_self h0])
    exact ⟨i, hi, by rw [h, mul_div_cancel₀ _ hr0]⟩
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, hrn, ← pow_mul, mul_comm k n, pow_mul, hp.pow_eq_one, one_pow, mul_one]
  · exact hp.pow_inj hi hj (mul_left_cancel₀ hr0 hij)

/-- **Proposition (where the principal argument is continuous).** `Arg` is continuous on
`ℂ \ (-∞, 0]`.

In Lean: the first part, on Mathlib's slit plane `Complex.slitPlane`.

Partial: That `Arg` is not continuous at any point of `(-∞, 0)`, and that `ℂ \ {0}` has no
continuous choice of the argument, are left out. -/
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

In Lean: the extended plane is compact for the topology of the one-point compactification.

Partial: That the chordal distance `χ` gives this topology is left out. -/
@[book "prop:hol-sphere-compact"]
theorem extendedPlane_compact : CompactSpace (OnePoint ℂ) := inferInstance

/-- The image of `z ∈ ℂ` under the stereographic projection lies on the plane `α x₁ + β x₂ + γ
x₃ = δ` exactly when `(γ - δ) |z|² + 2α Re z + 2β Im z = γ + δ`. -/
theorem stereographic_plane (α β γ δ : ℝ) (z : ℂ) :
    α * (stereographicBook z).1 + β * (stereographicBook z).2.1 +
        γ * (stereographicBook z).2.2 = δ ↔
      (γ - δ) * ‖z‖ ^ 2 + 2 * α * z.re + 2 * β * z.im = γ + δ := by
  have hs : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [stereographicBook, OnePoint.elim_some]
  rw [show α * (2 * z.re / (‖z‖ ^ 2 + 1)) + β * (2 * z.im / (‖z‖ ^ 2 + 1)) +
      γ * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) =
      (2 * α * z.re + 2 * β * z.im + γ * (‖z‖ ^ 2 - 1)) / (‖z‖ ^ 2 + 1) by
    field_simp, div_eq_iff hs]
  constructor <;> intro h <;> linarith

/-- **Theorem (circles and lines go to circles).** The stereographic projection maps each circle
of `ℂ` onto a circle on `S` that misses `N`, and each line of `ℂ`, with `∞`, onto a circle on
`S` through `N`. Each circle on `S` arises in one of these ways.

In Lean: the circles of `ℂ`. A point `z` lies on the circle `|z - c| = r` exactly when its image
lies on a plane, which does not pass through `N = (0, 0, 1)`; a plane meets `S` in a circle. The
lines are in `stereographic_line`. -/
@[book "thm:hol-stereographic-circles"]
theorem stereographic_circle {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖z - c‖ = r ↔
      -c.re * (stereographicBook z).1 - c.im * (stereographicBook z).2.1 +
        (1 + r ^ 2 - ‖c‖ ^ 2) / 2 * (stereographicBook z).2.2 = (r ^ 2 - ‖c‖ ^ 2 - 1) / 2 := by
  have hzc : ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z.re * c.re + z.im * c.im) + ‖c‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, hzc, show ∀ x y w : ℝ,
    -c.re * x - c.im * y + w = -c.re * x + -c.im * y + w from fun x y w => by ring,
    stereographic_plane]
  constructor <;> intro h <;> linarith

/-- **Theorem (circles and lines go to circles).** The stereographic projection maps each circle
of `ℂ` onto a circle on `S` that misses `N`, and each line of `ℂ`, with `∞`, onto a circle on
`S` through `N`. Each circle on `S` arises in one of these ways.

In Lean: the lines of `ℂ`. A point `z` lies on the line `b₁ x + b₂ y = t` exactly when its image
lies on a plane, which passes through `N`, the image of `∞` (see `stereographic_line_infty`).

Partial: That the image of a circle or a line is all of the circle on `S`, and that each circle on
`S` arises in one of these ways, are left out. -/
@[book "thm:hol-stereographic-circles"]
theorem stereographic_line {b : ℂ} {t : ℝ} (z : ℂ) :
    b.re * z.re + b.im * z.im = t ↔
      b.re * (stereographicBook z).1 + b.im * (stereographicBook z).2.1 +
        t * (stereographicBook z).2.2 = t := by
  rw [stereographic_plane]
  constructor <;> intro h <;> linarith

/-- The point `∞` goes to `N = (0, 0, 1)`, which lies on each plane of `stereographic_line`. -/
theorem stereographic_line_infty (b : ℂ) (t : ℝ) :
    b.re * (stereographicBook OnePoint.infty).1 + b.im * (stereographicBook OnePoint.infty).2.1 +
      t * (stereographicBook OnePoint.infty).2.2 = t := by
  simp [stereographicBook]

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
`f_y = i f_x`.

Partial: The Jacobian determinant `|f'(a)|²` is left out. -/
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

/-- **Theorem (continuous partial derivatives and the equations).** Let `f = u + iv` on the open
set `U`. Suppose that `u_x`, `u_y`, `v_x` and `v_y` exist and are continuous on `U`, and that
the Cauchy-Riemann equations hold at each point of `U`. Then `f` is complex differentiable at
each point of `U`, and `f' = u_x + i v_x` is continuous.

In Lean: the partial derivatives are taken together as `fx = u_x + i v_x` and `fy = u_y + i
v_y`, and the Cauchy-Riemann equations are `fy = i fx`. -/
@[book "thm:hol-cr-sufficient"]
theorem cr_sufficient {f fx fy : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hx : ∀ z ∈ U, HasDerivAt (fun t : ℝ => f (t + z.im * Complex.I)) (fx z) z.re)
    (hy : ∀ z ∈ U, HasDerivAt (fun t : ℝ => f (z.re + t * Complex.I)) (fy z) z.im)
    (hcx : ContinuousOn fx U) (hcy : ContinuousOn fy U)
    (hcr : ∀ z ∈ U, fy z = Complex.I * fx z) :
    (∀ z ∈ U, HasDerivAt f (fx z) z) ∧ ContinuousOn (deriv f) U := by
  have key : ∀ z ∈ U, HasDerivAt f (fx z) z := by
    intro z hz
    let E := Complex.equivRealProdCLM
    have hEz : E.symm (E z) = z := E.symm_apply_apply z
    have hev : ∀ᶠ v in 𝓝 (E z), E.symm v ∈ U :=
      E.symm.continuous.continuousAt.preimage_mem_nhds (by rw [hEz]; exact hU.mem_nhds hz)
    have hre : ∀ v : ℝ × ℝ, (E.symm v).re = v.1 := fun v => by simp [E]
    have him : ∀ v : ℝ × ℝ, (E.symm v).im = v.2 := fun v => by simp [E]
    have df₁ : ∀ᶠ v in 𝓝 (E z), HasFDerivAt (fun x : ℝ => f (x + v.2 * Complex.I))
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fx (E.symm (v.1, v.2)))) v.1 := by
      filter_upwards [hev] with v hv
      have h1 := hx _ hv
      rw [hre, him] at h1
      exact h1.hasFDerivAt
    have df₂ : ∀ᶠ v in 𝓝 (E z), HasFDerivAt (fun y : ℝ => f (v.1 + y * Complex.I))
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fy (E.symm (v.1, v.2)))) v.2 := by
      filter_upwards [hev] with v hv
      have h1 := hy _ hv
      rw [hre, him] at h1
      exact h1.hasFDerivAt
    have cf₁ : ContinuousAt (fun v : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fx (E.symm (v.1, v.2)))) (E z) :=
      ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt.comp
        ((hcx.continuousAt (hU.mem_nhds hz)).comp_of_eq E.symm.continuous.continuousAt hEz)
    have cf₂ : ContinuousAt (fun v : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fy (E.symm (v.1, v.2)))) (E z) :=
      ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt.comp
        ((hcy.continuousAt (hU.mem_nhds hz)).comp_of_eq E.symm.continuous.continuousAt hEz)
    have hS := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := E z)
      (f := fun x y : ℝ => f (x + y * Complex.I))
      (f₁ := fun x y => ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fx (E.symm (x, y))))
      (f₂ := fun x y => ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fy (E.symm (x, y))))
      df₁ df₂ cf₁ cf₂
    have hS' : HasStrictFDerivAt (fun p : ℝ × ℝ => f (p.1 + p.2 * Complex.I))
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fx (E.symm (E z)))).coprod
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (fy (E.symm (E z))))) (E z) := hS
    have hF := hS'.hasFDerivAt.comp z E.hasFDerivAt
    have hfun : (fun p : ℝ × ℝ => f (p.1 + p.2 * Complex.I)) ∘ E = f := by
      funext w
      simp [E, Complex.re_add_im]
    rw [hfun, hEz] at hF
    refine cauchy_riemann.mpr ⟨_, hF, ?_, ?_⟩
    · simp [E]
    · simpa [E] using hcr z hz
  exact ⟨key, hcx.congr fun z hz => (key z hz).deriv⟩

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

/-- **Corollary (real and imaginary parts are harmonic).** Let `f = u + iv` be holomorphic on
`U`, and suppose that `u` and `v` have continuous second partial derivatives. Then `u` and `v`
are harmonic on `U`.

In Lean: `U` is open, and harmonic is Mathlib's `InnerProductSpace.HarmonicAt` at each point.
The hypothesis on the second partial derivatives is not needed, since a holomorphic function is
analytic. -/
@[book "cor:hol-harmonic-parts"]
theorem harmonic_parts {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    (∀ z ∈ U, InnerProductSpace.HarmonicAt (fun w => (f w).re) z) ∧
      ∀ z ∈ U, InnerProductSpace.HarmonicAt (fun w => (f w).im) z := by
  constructor <;> intro z hz
  · exact (hf.analyticAt (hU.mem_nhds hz)).harmonicAt_re
  · exact (hf.analyticAt (hU.mem_nhds hz)).harmonicAt_im

/-- **Proposition (constant modulus or real part).** Let `U` be a region and `f ∈ H(U)`. If `Re
f` is constant, or `Im f` is constant, or `|f|` is constant on `U`, then `f` is constant. -/
@[book "prop:hol-modulus-constant"]
theorem modulus_constant {f : ℂ → ℂ} {U : Set ℂ} (hU : IsRegionBook U)
    (hf : DifferentiableOn ℂ f U)
    (h : (∃ c : ℝ, ∀ z ∈ U, (f z).re = c) ∨ (∃ c : ℝ, ∀ z ∈ U, (f z).im = c) ∨
      ∃ c : ℝ, ∀ z ∈ U, ‖f z‖ = c) :
    ∃ w, ∀ z ∈ U, f z = w := by
  rcases (hf.analyticOnNhd hU.1).is_constant_or_isOpen hU.2.isPreconnected with hc | ho
  · exact hc
  exfalso
  have hopen : IsOpen (f '' U) := ho U subset_rfl hU.1
  obtain ⟨z0, hz0⟩ := hU.2.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (f z0) ⟨z0, hz0, rfl⟩
  have key : ∀ q, dist q (f z0) < ε → ∃ z ∈ U, f z = q :=
    fun q hq => hball (Metric.mem_ball.mpr hq)
  have he2 : |ε / 2| = ε / 2 := abs_of_pos (half_pos hε)
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨z, hz, hfz⟩ := key (f z0 + ((ε / 2 : ℝ) : ℂ)) (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, he2]
      linarith)
    have h1 := hc z hz
    have h2 := hc z0 hz0
    rw [hfz, Complex.add_re, Complex.ofReal_re] at h1
    linarith
  · obtain ⟨z, hz, hfz⟩ := key (f z0 + ((ε / 2 : ℝ) : ℂ) * Complex.I) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, he2]
      linarith)
    have h1 := hc z hz
    have h2 := hc z0 hz0
    rw [hfz] at h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at h1
    linarith
  · have h2 := hc z0 hz0
    by_cases hp0 : f z0 = 0
    · obtain ⟨z, hz, hfz⟩ := key ((ε / 2 : ℝ) : ℂ) (by
        rw [hp0, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, he2]
        linarith)
      have h1 := hc z hz
      rw [hfz, Complex.norm_real, Real.norm_eq_abs, he2] at h1
      rw [hp0, norm_zero] at h2
      linarith
    · have hpn : 0 < ‖f z0‖ := norm_pos_iff.mpr hp0
      have hs0 : 0 < ε / 2 / ‖f z0‖ := div_pos (half_pos hε) hpn
      have hsp : ε / 2 / ‖f z0‖ * ‖f z0‖ = ε / 2 := div_mul_cancel₀ _ hpn.ne'
      obtain ⟨z, hz, hfz⟩ := key (((1 + ε / 2 / ‖f z0‖ : ℝ) : ℂ) * f z0) (by
        rw [dist_eq_norm]
        have e : ((1 + ε / 2 / ‖f z0‖ : ℝ) : ℂ) * f z0 - f z0 =
            ((ε / 2 / ‖f z0‖ : ℝ) : ℂ) * f z0 := by push_cast; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hsp]
        linarith)
      have h1 := hc z hz
      rw [hfz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + ε / 2 / ‖f z0‖)] at h1
      linarith

/-- **Corollary (level curves meet at right angles).** Let `f = u + iv` be holomorphic on `U`,
and let `a ∈ U` with `f'(a) ≠ 0`. Then the gradients of `u` and `v` at `a` are orthogonal,
nonzero and of the same length `|f'(a)|`. So the level curves of `u` and `v` through `a` meet at
a right angle.

In Lean: only the complex derivative `c` of `f` at `a` is assumed. The gradients are the derivatives
`Lu` and `Lv` of `u` and `v` at `a`, with the components `Lu 1, Lu i` and `Lv 1, Lv i`.

Partial: The last statement, that the level curves of `u` and `v` through `a` meet at a right angle,
is left out. -/
@[book "cor:hol-orthogonal-levels"]
theorem orthogonal_levels {f : ℂ → ℂ} {a c : ℂ} (h : HasDerivAt f c a) (hc : c ≠ 0)
    {Lu Lv : ℂ →L[ℝ] ℝ} (hu : HasFDerivAt (fun z => (f z).re) Lu a)
    (hv : HasFDerivAt (fun z => (f z).im) Lv a) :
    Lu 1 * Lv 1 + Lu Complex.I * Lv Complex.I = 0 ∧
      Lu 1 ^ 2 + Lu Complex.I ^ 2 = ‖c‖ ^ 2 ∧
      Lv 1 ^ 2 + Lv Complex.I ^ 2 = ‖c‖ ^ 2 ∧ 0 < ‖c‖ := by
  have hR := h.hasFDerivAt.restrictScalars ℝ
  have hu' : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)) a :=
    Complex.reCLM.hasFDerivAt.comp a hR
  have hv' : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)) a :=
    Complex.imCLM.hasFDerivAt.comp a hR
  rw [hu.unique hu', hv.unique hv']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, one_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  refine ⟨by ring, ?_, ?_, norm_pos_iff.mpr hc⟩ <;>
    rw [Complex.sq_norm, Complex.normSq_apply] <;> ring

/-- **Proposition (regions are connected by polygonal paths).** Any two points of a region `U`
are joined by a polygonal path in `U`. The segments of the path can be taken parallel to the
axes.

In Lean: a chain of points from `z` to `w`, written with `Relation.ReflTransGen`, in which two
consecutive points `p` and `q` have the same real part or the same imaginary part, and the
segment `[p, q]` lies in `U`. -/
@[book "prop:hol-region-polygonal"]
theorem region_polygonal {U : Set ℂ} (hU : IsRegionBook U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) :
    Relation.ReflTransGen
      (fun p q : ℂ => (p.re = q.re ∨ p.im = q.im) ∧ segment ℝ p q ⊆ U) z w := by
  have hsymm : ∀ p q : ℂ, (p.re = q.re ∨ p.im = q.im) ∧ segment ℝ p q ⊆ U →
      (q.re = p.re ∨ q.im = p.im) ∧ segment ℝ q p ⊆ U :=
    fun p q h => ⟨h.1.imp Eq.symm Eq.symm, segment_symm ℝ p q ▸ h.2⟩
  refine hU.2.isPreconnected.induction₂ (fun p q => Relation.ReflTransGen
      (fun p q : ℂ => (p.re = q.re ∨ p.im = q.im) ∧ segment ℝ p q ⊆ U) p q) ?_
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h => Relation.ReflTransGen.mono (fun a b h => hsymm b a h) _ _
      (Relation.reflTransGen_swap.mpr h)) hz hw
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.1 x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy
  have hm : (⟨y.re, x.im⟩ : ℂ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have e : (⟨y.re, x.im⟩ : ℂ) - x = (((y - x).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_lt hy
  have hs1 := ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hm).trans hball
  have hs2 := ((convex_ball x r).segment_subset hm hy).trans hball
  exact Relation.ReflTransGen.head (b := ⟨y.re, x.im⟩) ⟨Or.inr rfl, hs1⟩
    (Relation.ReflTransGen.single ⟨Or.inl rfl, hs2⟩)

end Math3.N5
