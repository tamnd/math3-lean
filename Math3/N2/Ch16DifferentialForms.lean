/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# N2 Chapter 16: a first look at differential forms

This module states and proves the results of Chapter 16 of the volume N2.

* Differential forms of degree `k` on `ℝ^n`, the 1-forms `a_1 dx_1 + ... + a_n dx_n` and the
  integral of a 1-form along a curve.
* The exterior derivative, from `extDeriv` of Mathlib, with `d (d ω) = 0`.
* Closed and exact forms. Each exact form is closed.
* The pullback of a form by a map, and the pullback commutes with `d`.
* Singular cubes and the integral of a form over a cube.

A `k`-form on `ℝ^n` is a map `ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ`, as in Mathlib: at
each point `x` it gives a continuous alternating map `ω x` of `k` vectors. The book writes a form
in coordinates as `∑_I a_I dx_I`. This is the same thing: `a_I x` is the value of `ω x` on the
basis vectors with the indices in `I`. Mathlib normalizes the exterior derivative so that
`dω(x; v_0, ..., v_k) = ∑ i, (-1)^i Dω(x; v_0, ..., v̂_i, ..., v_k) v_i`, which agrees with the
formula of the book.

Not stated here: the wedge product and its rules (`def:wedge-product`, `prop:df-wedge-rules`),
the product rule for `d` (`prop:df-d-product`), Stokes's theorem for cubes (`thm:stokes-cube`)
and the Poincaré lemma for `k`-forms (`thm:poincare-lemma-forms`). Mathlib has no wedge product
of continuous alternating maps and no boundary of a singular cube in this form.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open MeasureTheory Set ContinuousAlternatingMap
/-! ### Forms of degree `k` and 1-forms -/

/-- Differential form of degree k: let `k ≥ 1`. A differential form of degree `k` on `U` is an
expression `ω = ∑_I a_I dx_I`, where the sum runs over the increasing lists `I` of length `k`. At
a point `x` it takes `k` vectors to a number. A `0`-form is a function on `U`.

In Lean: a map from `ℝ^n` to the continuous alternating maps of `k` vectors of `ℝ^n`. -/
@[book "def:k-form"]
abbrev DfForm (n k : ℕ) : Type :=
  (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ

/-- The coordinate form `dx_i`, which takes a vector `v` to its coordinate `v i`. -/
def dfDx {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- Differential 1-form: a 1-form on `U` is an expression `ω = a_1 dx_1 + ... + a_n dx_n`, where
the coefficients `a_1, ..., a_n` are functions on `U`. At a point `x` the form takes a vector `v`
to the number `ω(x)(v) = a_1(x) v_1 + ... + a_n(x) v_n`.

In Lean: the 1-form with the coefficients `a i`; its value is `dfOneForm_apply`. -/
@[book "def:differential-1-form"]
noncomputable def dfOneForm {n : ℕ} (a : Fin n → (Fin n → ℝ) → ℝ) : DfForm n 1 :=
  fun x => ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1) (∑ i, a i x • dfDx i)

theorem dfOneForm_apply {n : ℕ} (a : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (v : Fin 1 → Fin n → ℝ) : dfOneForm a x v = ∑ i, a i x * v 0 i := by
  simp [dfOneForm, dfDx]

/-- Integral of a 1-form along a curve: let `ω` be a continuous 1-form on `U` and `γ : [a, b] → U`
a curve. The integral of `ω` along `γ` is `∫_γ ω = ∫_a^b ω(γ(t))(γ'(t)) dt`.

In Lean: the integral for a curve `γ : ℝ → ℝ^n`, with the derivative `deriv γ t`; for a smooth
curve this is the same. For a piecewise smooth curve the book sums over the pieces. -/
@[book "def:df-line-integral-form"]
noncomputable def dfLineIntegral {n : ℕ} (ω : DfForm n 1) (γ : ℝ → Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ω (γ t) (fun _ => deriv γ t)

/-- The integral of the 1-form `a_1 dx_1 + ... + a_n dx_n` along `γ` is
`∫_a^b ∑ i, a_i(γ(t)) γ_i'(t) dt`, the line integral of the field `(a_1, ..., a_n)`. -/
theorem dfLineIntegral_oneForm {n : ℕ} (c : Fin n → (Fin n → ℝ) → ℝ) (γ : ℝ → Fin n → ℝ)
    (a b : ℝ) :
    dfLineIntegral (dfOneForm c) γ a b = ∫ t in a..b, ∑ i, c i (γ t) * deriv γ t i := by
  simp [dfLineIntegral, dfOneForm_apply]

/-! ### The exterior derivative -/

/-- Exterior derivative: let `ω = ∑_I a_I dx_I` be a `k`-form of class `C^1` on `U`. Its exterior
derivative is the `(k + 1)`-form `dω = ∑_I da_I ∧ dx_I`. For `k = 0` this is the differential.

In Lean: `extDeriv` of Mathlib; its value is `dfD_apply`. -/
@[book "def:exterior-derivative"]
noncomputable def dfD {n k : ℕ} (ω : DfForm n k) : DfForm n (k + 1) :=
  extDeriv ω

/-- The value of `dω` on `k + 1` vectors, for a form `ω` that is differentiable at `x`. -/
theorem dfD_apply {n k : ℕ} {ω : DfForm n k} {x : Fin n → ℝ} (h : DifferentiableAt ℝ ω x)
    (v : Fin (k + 1) → Fin n → ℝ) :
    dfD ω x v = ∑ i, (-1) ^ i.val • fderiv ℝ (ω · (i.removeNth v)) x (v i) :=
  extDeriv_apply h v

/-- `d ∘ d = 0`: let `ω` be a `k`-form of class `C^2` on `U`. Then `d(dω) = 0`.

In Lean: `U` is an open set, and `d(dω)` is `0` at each point of `U`. -/
@[book "thm:d-squared-zero"]
theorem d_squared_zero {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {ω : DfForm n k}
    (hω : ContDiffOn ℝ 2 ω U) : ∀ x ∈ U, dfD (dfD ω) x = 0 := fun x hx =>
  extDeriv_extDeriv_apply (hω.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- Closed form: a `k`-form `ω` on `U` is a closed form if `dω = 0`. -/
@[book "def:closed-form"]
def DfClosed {n k : ℕ} (ω : DfForm n k) : Prop :=
  dfD ω = 0

/-- Exact form: let `k ≥ 1`. A `k`-form `ω` on `U` is an exact form if there is a `(k - 1)`-form
`η` on `U` with `dη = ω`.

In Lean: the form `η` is smooth, as are all the forms of the chapter when no class is named. -/
@[book "def:exact-form"]
def DfExact {n k : ℕ} (ω : DfForm n (k + 1)) : Prop :=
  ∃ η : DfForm n k, ContDiff ℝ (⊤ : ℕ∞) η ∧ dfD η = ω

/-- Each exact form is closed. -/
theorem DfExact.closed {n k : ℕ} {ω : DfForm n (k + 1)} (h : DfExact ω) : DfClosed ω := by
  obtain ⟨η, hη, rfl⟩ := h
  funext x
  exact d_squared_zero isOpen_univ (by simpa using (contDiff_infty.1 hη 2).contDiffOn) x
    (mem_univ x)

/-! ### The pullback -/

/-- Pullback of a form: the pullback of a `k`-form `ω = ∑_I a_I dy_I` on `V` by `φ` is the
`k`-form `φ^* ω = ∑_I (a_I ∘ φ) dφ_{i_1} ∧ ... ∧ dφ_{i_k}` on `U`.

In Lean: the form `x ↦ ω(φ(x))(Dφ(x) v_1, ..., Dφ(x) v_k)`, see `dfPullback_apply`. -/
@[book "def:pullback-form"]
noncomputable def dfPullback {m n k : ℕ} (φ : (Fin m → ℝ) → Fin n → ℝ) (ω : DfForm n k) :
    DfForm m k :=
  fun x => (ω (φ x)).compContinuousLinearMap (fderiv ℝ φ x)

theorem dfPullback_apply {m n k : ℕ} (φ : (Fin m → ℝ) → Fin n → ℝ) (ω : DfForm n k)
    (x : Fin m → ℝ) (v : Fin k → Fin m → ℝ) :
    dfPullback φ ω x v = ω (φ x) (fun i => fderiv ℝ φ x (v i)) :=
  rfl

/-- Pullback commutes with d: let `φ : U → V` be of class `C^2`, and let `ω` be a `k`-form of class
`C^1` on `V`. Then `φ^*(dω) = d(φ^* ω)`.

In Lean: `U` and `V` are open sets, `φ` maps `U` into `V`, and the equality holds at each point
of `U`. -/
@[book "thm:pullback-commutes-d"]
theorem pullback_commutes_d {m n k : ℕ} {U : Set (Fin m → ℝ)} {V : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) {φ : (Fin m → ℝ) → Fin n → ℝ} {ω : DfForm n k}
    (hφ : ContDiffOn ℝ 2 φ U) (hUV : MapsTo φ U V) (hω : ContDiffOn ℝ 1 ω V) :
    ∀ x ∈ U, dfPullback φ (dfD ω) x = dfD (dfPullback φ ω) x := fun x hx =>
  (extDeriv_pullback ((hω.differentiableOn one_ne_zero (φ x) (hUV hx)).differentiableAt
    (hV.mem_nhds (hUV hx))) (hφ.contDiffAt (hU.mem_nhds hx)) (by simp)).symm

/-! ### Cubes -/

/-- Singular cube: let `k ≥ 1`. A singular cube of dimension `k` in `U` is a smooth map
`c : [0, 1]^k → U`. Smooth means that `c` extends to a smooth map on an open set that contains
`[0, 1]^k`.

In Lean: a map `c` on `ℝ^k` that is smooth on an open set that contains `[0, 1]^k` and maps
`[0, 1]^k` into `U`. -/
@[book "def:singular-cube"]
def DfSingularCube {n k : ℕ} (U : Set (Fin n → ℝ)) (c : (Fin k → ℝ) → Fin n → ℝ) : Prop :=
  ∃ V : Set (Fin k → ℝ), IsOpen V ∧ Icc 0 1 ⊆ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) c V ∧
    MapsTo c (Icc 0 1) U

/-- Integral of a form over a cube: let `ω` be a continuous `k`-form on `U` and `c` a singular
`k`-cube in `U`. The integral of `ω` over `c` is `∫_c ω = ∫_{[0, 1]^k} c^* ω`.

In Lean: the integral over `[0, 1]^k` of the value of `c^* ω` on the basis vectors
`e_1, ..., e_k`, which is the coefficient of `c^* ω = f dx_1 ∧ ... ∧ dx_k`. -/
@[book "def:integral-form-cube"]
noncomputable def dfCubeIntegral {n k : ℕ} (ω : DfForm n k) (c : (Fin k → ℝ) → Fin n → ℝ) : ℝ :=
  ∫ x in Icc (0 : Fin k → ℝ) 1, dfPullback c ω x (fun i => Pi.single i 1)

end Math3.N2
