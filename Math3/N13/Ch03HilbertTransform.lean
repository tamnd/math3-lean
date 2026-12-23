/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 3: The Hilbert transform

This file states the chapter on the Hilbert transform. It covers:

* the truncated singular integral with a kernel on `ℝⁿ`, the truncated Hilbert transform and the
  maximal Hilbert transform;
* the periodic conjugate function, given by its Fourier coefficients;
* the discrete Hilbert transform of a sequence.

Not stated here: the square of a Hilbert transform, the theorem of M. Riesz, the exponential
integrability, the values away from the support, the theorems of Kolmogorov and of Stein and
Weiss, Cotlar's inequality, the maximal bounds and the values at a point, the bounds of the
conjugate function, the convergence of the partial sums in `Lᵖ`, the maximum of the partial
sums, the Rademacher-Menshov theorem, the maximal principle, the characterization by symmetries,
and the norms of the discrete Hilbert transform on `ℓ²` and on `ℓᵖ`. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N13

open MeasureTheory
open scoped ENNReal

/-- **Truncated singular integral.** Let $K$ be a measurable function on
$\mathbb{R}^n \setminus \{0\}$ with $|K(x)| \le A |x|^{-n}$, let $\varepsilon > 0$, and let
$f \in L^p(\mathbb{R}^n)$ with $1 \le p < \infty$. The truncated singular integral of $f$ with the
kernel $K$ is $T_\varepsilon f(x) = \int_{|x - y| > \varepsilon} K(x - y) f(y) \, dy$.

In Lean: the integral for any `K` and `f`, with Lebesgue measure on `EuclideanSpace ℝ (Fin n)`.
The truncated Hilbert transform and the maximal Hilbert transform follow. -/
@[book "def:hht-truncation"]
noncomputable def truncatedIntegral {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y in {y | ε < dist x y}, K (x - y) * f y

/-- The truncated Hilbert transform `H_ε f(x) = ∫_{|x - y| > ε} f(y) / (π (x - y)) dy` on the
line. -/
noncomputable def hilbertTrunc (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in {y | ε < |x - y|}, f y / (Real.pi * (x - y))

/-- The maximal Hilbert transform `H^* f(x) = sup_{ε > 0} |H_ε f(x)|`, with values in `ℝ≥0∞`. -/
noncomputable def maximalHilbert (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ‖hilbertTrunc ε f x‖ₑ

/-- **Periodic conjugate function.** The periodic conjugate function of $f \in L^2(\mathbb{T})$
is the function $\tilde f \in L^2(\mathbb{T})$ with
$c_k(\tilde f) = -i \operatorname{sgn}(k) \, c_k(f)$ for $k \in \mathbb{Z}$.

In Lean: the predicate that `g` is a periodic conjugate function of `f`, on the circle
`AddCircle T` of any period `T > 0` (the book takes `T = 1`). -/
@[book "def:hht-conjugate"]
def IsPeriodicConjugate {T : ℝ} [Fact (0 < T)] (f g : AddCircle T → ℂ) : Prop :=
  MemLp f 2 AddCircle.haarAddCircle ∧ MemLp g 2 AddCircle.haarAddCircle ∧
    ∀ k : ℤ, fourierCoeff g k = -Complex.I * (Int.sign k : ℂ) * fourierCoeff f k

/-- **Discrete Hilbert transform.** Let $1 \le p < \infty$. The discrete Hilbert transform of
$a \in \ell^p(\mathbb{Z})$ is the sequence $(H_d a)_n = \sum_{m \ne n} \frac{a_m}{n - m}$.

In Lean: the sum is Mathlib's `tsum`, which is `0` when the series does not converge
unconditionally. For `a ∈ ℓᵖ` with `p < ∞` the series converges absolutely. -/
@[book "def:hht-discrete"]
noncomputable def discreteHilbert (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, if m = n then 0 else a m / ((n - m : ℤ) : ℂ)

end Math3.N13
