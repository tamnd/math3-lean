/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.N2.Ch04TotalDerivative

/-!
# N2 Chapter 6: higher derivatives

This module states and proves the results of Chapter 6 of the volume N2.

* The Hessian matrix `hderHessian`, its entries as values of the second derivative
  `fderiv ℝ (fderiv ℝ f)` of Mathlib, the symmetry of the second derivative (Schwarz), and the
  symmetry of the Hessian matrix of a function of class `C^2`.
* Functions of class `C^k` (`HderCk`, which is `ContDiffOn` of Mathlib) and the rules for sums,
  products, quotients and compositions.
* Multi-indices `HderMultiIndex`, with their order, factorial and powers.
* The Laplacian `hderLaplacian` as the trace of the Hessian matrix, and harmonic functions
  `HderHarmonic`.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and `e_i` is `EuclideanSpace.single i 1`. The maps
are defined on all of `ℝ^n`; an open set `U` of the book is a hypothesis where it is needed.

Not stated here: the independence of the order of higher partial derivatives
(`prop:hder-order-free`), Taylor's formula of order 2 and of higher order
(`thm:taylor-second-order-rn`, `thm:taylor-higher-order-rn`), the derivatives along a segment
(`lem:hder-derivatives-along-segment`), the five-point formula (`prop:hder-five-point`) and the
absence of an interior maximum when `Δu > 0` (`prop:hder-no-interior-max`).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Set

variable {n m p : ℕ}

/-! ### The Hessian matrix and the theorem of Schwarz -/

/-- Hessian matrix: let `U ⊆ ℝ^n` be open, let `f : U → ℝ` and `a ∈ U`. Suppose that the partial
derivatives `∂_i f` exist near `a` and that all the second partial derivatives `∂_j ∂_i f(a)`
exist. The Hessian matrix of `f` at `a` is the `n × n` matrix `H_f(a)` whose entry in row `i`
and column `j` is `∂_j ∂_i f(a)`.

In Lean: the partial derivatives are `totPartial`, so the entry is the partial derivative along
`e_j` at `a` of the map `x ↦ ∂_i f(x)`. -/
@[book "def:hessian"]
noncomputable def hderHessian (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => totPartial (fun x => totPartial f x i) a j

/-- Where `f` is differentiable near `a` and its derivative is differentiable at `a`, the entry
`∂_j ∂_i f(a)` of the Hessian matrix is `D²f(a)(e_j, e_i)`. -/
theorem hderHessian_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y) (h2 : DifferentiableAt ℝ (fderiv ℝ f) a)
    (i j : Fin n) :
    hderHessian f a i j =
      fderiv ℝ (fderiv ℝ f) a (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hG := h2.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) a)
  have heq : (fun y => totPartial f y i) =ᶠ[𝓝 a]
      fun y => fderiv ℝ f y (EuclideanSpace.single i 1) :=
    hf.mono fun y hy => hy.lineDeriv_eq_fderiv
  have h := ((hG.congr_of_eventuallyEq heq).hasLineDerivAt (EuclideanSpace.single j 1)).lineDeriv
  change lineDeriv ℝ (fun x => totPartial f x i) a (EuclideanSpace.single j 1) = _
  rw [h]
  simp

/-- Theorem of Schwarz: let `U ⊆ ℝ^2` be open, let `f : U → ℝ` and `(a, b) ∈ U`. Suppose that
`f_x`, `f_y`, `f_{xy}` and `f_{yx}` exist on `U` and that `f_{xy}` and `f_{yx}` are continuous at
`(a, b)`. Then `f_{xy}(a, b) = f_{yx}(a, b)`.

In Lean: the statement is for `ℝ^n` and any two indices `i` and `j`, with the hypotheses of
`second_derivative_symmetric_of_eventually` of Mathlib: `f` is differentiable near `a` and its
derivative is differentiable at `a`. The form of the book, with continuous mixed partial
derivatives, is not stated. -/
@[book "thm:schwarz"]
theorem schwarz {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y) (h2 : DifferentiableAt ℝ (fderiv ℝ f) a)
    (i j : Fin n) : hderHessian f a i j = hderHessian f a j i := by
  rw [hderHessian_apply hf h2, hderHessian_apply hf h2]
  exact second_derivative_symmetric_of_eventually (hf.mono fun y hy => hy.hasFDerivAt)
    h2.hasFDerivAt _ _

/-- The Hessian matrix is symmetric: let `U ⊆ ℝ^n` be open and let `f : U → ℝ` have continuous
second partial derivatives on `U`. Then `H_f(a)` is a symmetric matrix for each `a ∈ U`.

In Lean: `f` is of class `C^2` on `U` in the sense of `ContDiffOn` of Mathlib. -/
@[book "prop:hessian-symmetric"]
theorem hessian_symmetric {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) :
    (hderHessian f a).IsSymm := by
  have hfa : ContDiffAt ℝ 2 f a := hf.contDiffAt (hU.mem_nhds ha)
  have hev : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y :=
    Filter.eventually_of_mem (hU.mem_nhds ha) fun y hy =>
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) a :=
    (hfa.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine Matrix.IsSymm.ext fun i j => schwarz hev h2 j i

/-! ### Functions of class `C^k` -/

/-- Functions of class `C^k`: let `U ⊆ ℝ^n` be open and let `k ≥ 0` be an integer. A function
`f : U → ℝ` is of class `C^k` on `U` when all its partial derivatives of order at most `k` exist
and are continuous on `U`. It is of class `C^∞`, or smooth, when it is of class `C^k` for each
`k`. A map `f : U → ℝ^m` is of class `C^k` when each of its components is.

In Lean: `k` is in `ℕ∞`, with `⊤` for `C^∞`, and the class is `ContDiffOn ℝ k f U` of Mathlib.
That this agrees with the definition by partial derivatives is not proved here; for `k = 1` it is
`totC1_of_contDiffOn` of Chapter 4. -/
@[book "def:class-ck-rn"]
def HderCk (k : ℕ∞) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContDiffOn ℝ k f U

/-- The rules for functions of class `C^k`: let `k ≥ 0` or `k = ∞`, and let `U ⊆ ℝ^n` be open.

1. If `f, g : U → ℝ` are of class `C^k`, then so are `f + g` and `fg`, and so is `f / g` where
   `g ≠ 0`.
2. If `f : U → ℝ^m` is of class `C^k`, `V ⊆ ℝ^m` is open with `f(U) ⊆ V`, and `g : V → ℝ^p` is of
   class `C^k`, then `g ∘ f` is of class `C^k`.

In Lean: the functions with values in `ℝ` use `ContDiffOn` directly, and the proof does not need
`U` and `V` to be open. -/
@[book "prop:hder-ck-rules"]
theorem hder_ck_rules (k : ℕ∞) :
    (∀ (U : Set (EuclideanSpace ℝ (Fin n))) (f g : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ k f U → ContDiffOn ℝ k g U →
          ContDiffOn ℝ k (f + g) U ∧ ContDiffOn ℝ k (f * g) U ∧
            ((∀ x ∈ U, g x ≠ 0) → ContDiffOn ℝ k (f / g) U)) ∧
      (∀ (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin m)))
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
        (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)),
        HderCk k U f → HderCk k V g → MapsTo f U V → HderCk k U (g ∘ f)) :=
  ⟨fun _ _ _ hf hg => ⟨hf.add hg, hf.mul hg, fun h0 => hf.div hg h0⟩,
    fun _ _ _ _ hf hg hUV => ContDiffOn.comp hg hf hUV⟩

/-! ### Multi-indices -/

/-- Multi-index: a multi-index of length `n` is a list `α = (α_1, ..., α_n)` of integers
`α_i ≥ 0`. Its order is `|α| = α_1 + ... + α_n`, and its factorial is `α! = α_1! ... α_n!`. For
`h ∈ ℝ^n` we write `h^α = h_1^{α_1} ... h_n^{α_n}`.

In Lean: a multi-index is a map `Fin n → ℕ`; its order is `HderMultiIndex.order`, its factorial
`HderMultiIndex.factorial` and its powers `HderMultiIndex.pow`. -/
@[book "def:multi-index"]
abbrev HderMultiIndex (n : ℕ) : Type := Fin n → ℕ

/-- The order `|α| = α_1 + ... + α_n` of a multi-index. -/
def HderMultiIndex.order (α : HderMultiIndex n) : ℕ := ∑ i, α i

/-- The factorial `α! = α_1! ... α_n!` of a multi-index. -/
def HderMultiIndex.factorial (α : HderMultiIndex n) : ℕ := ∏ i, (α i).factorial

/-- The power `h^α = h_1^{α_1} ... h_n^{α_n}` of a vector by a multi-index. -/
def HderMultiIndex.pow (α : HderMultiIndex n) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, h i ^ α i

/-! ### The Laplacian -/

/-- Laplacian: let `U ⊆ ℝ^n` be open and let `f : U → ℝ` be of class `C^2`. The Laplacian of `f`
is the function `Δf = ∂²f/∂x_1² + ... + ∂²f/∂x_n² = tr H_f`.

In Lean: `hderLaplacian f a` is the sum of the diagonal entries of the Hessian matrix at `a`, and
`hderLaplacian_eq_trace` says that it is the trace. -/
@[book "def:laplacian"]
noncomputable def hderLaplacian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, hderHessian f a i i

/-- The Laplacian is the trace of the Hessian matrix. -/
theorem hderLaplacian_eq_trace (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : hderLaplacian f a = (hderHessian f a).trace :=
  rfl

/-- Harmonic function: a function `u` of class `C^2` on an open set `U ⊆ ℝ^n` is harmonic on `U`
when `Δu = 0` on `U`. -/
@[book "def:harmonic"]
def HderHarmonic (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, hderLaplacian u x = 0

end Math3.N2
