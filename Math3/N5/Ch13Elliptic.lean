/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.N5.Ch12GammaZeta

/-!
# N5 Chapter 13: Elliptic Functions

The statements of Chapter 13 of N5 Complex Analysis. A lattice is given in Mathlib by a
`PeriodPair` `L`: two complex numbers `L.ω₁` and `L.ω₂` that are linearly independent over `ℝ`.
The lattice is `L.lattice`, and `L.weierstrassP`, `L.derivWeierstrassP`, `L.G`, `L.g₂` and `L.g₃`
are `℘`, `℘'`, the Eisenstein series and the invariants. Mathlib sums `℘` and `G_k` over the whole
lattice, and the term of `0` is `1/z²` and `0`, as in the book.

These statements are not stated here: the lattice bound `lem:ell-lattice-bound`, the order of an
elliptic function `def:ell-order`, the theorems of Liouville `thm:ell-residue-sum` and
`thm:ell-zeros-poles` with their corollaries, `prop:ell-fundamental-domain`,
`lem:ell-opposite-sides`, the Laurent series `prop:ell-wp-laurent`, `thm:ell-rational-in-wp`,
`thm:ell-addition`, `prop:ell-torus-curve`, `prop:ell-similar-lattices`, `thm:ell-abel`,
`thm:ell-uniformization` and `thm:ell-agm-period`.
-/

namespace Math3.N5

open Set Filter Topology Metric

/-! ### Lattices and elliptic functions -/

/-- The lattice `Λ = ℤω₁ + ℤω₂` of a pair of periods, Mathlib's `PeriodPair.lattice`. -/
@[book "def:ell-lattice"]
abbrev latticeBook (L : PeriodPair) : Submodule ℤ ℂ :=
  L.lattice

/-- The points of the lattice are the sums `mω₁ + nω₂` with integers `m` and `n`. -/
theorem mem_latticeBook {L : PeriodPair} {x : ℂ} :
    x ∈ latticeBook L ↔ ∃ m n : ℤ, m * L.ω₁ + n * L.ω₂ = x :=
  PeriodPair.mem_lattice

/-- The fundamental parallelogram `P_a = {a + sω₁ + tω₂ : 0 ≤ s < 1, 0 ≤ t < 1}`. -/
@[book "def:ell-fundamental-parallelogram"]
def fundamentalParallelogramBook (L : PeriodPair) (a : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 ∧ z = a + s * L.ω₁ + t * L.ω₂}

/-- **Proposition (convergence of lattice sums).** For `s > 2` the sum `∑ |ω|^{-s}` over the
lattice converges.

In Lean: Mathlib's `ZLattice.summable_norm_rpow`, with the rank `2` of the lattice. In Lean the
term of `ω = 0` is `0`. The divergence for `s ≤ 2` and the bound of the tail are not stated
here. -/
@[book "prop:ell-lattice-sum"]
theorem lattice_sum (L : PeriodPair) {s : ℝ} (hs : 2 < s) :
    Summable fun l : L.lattice => ‖(l : ℂ)‖ ^ (-s) :=
  ZLattice.summable_norm_rpow L.lattice (-s) (by
    first
      | (rw [ZLattice.rank ℝ L.lattice, Complex.finrank_real_complex]; push_cast; linarith)
      | (simp; linarith))

/-- An elliptic function for `Λ`: a meromorphic function `f` on `ℂ` with `f(z + ω) = f(z)` for
all `z` and all `ω ∈ Λ`. -/
@[book "def:ell-elliptic-function"]
def IsEllipticBook (L : PeriodPair) (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z

/-- **Theorem (Liouville's first theorem).** An elliptic function without poles is constant.

In Lean: `f` is entire and has the periods of `L`. Each value of `f` is a value on the closure of a
fundamental domain, which is compact, so `f` is bounded, and Liouville's theorem
`Differentiable.apply_eq_apply_of_bounded` applies. -/
@[book "thm:ell-liouville-constant"]
theorem elliptic_entire_const (L : PeriodPair) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) : ∃ c, ∀ z, f z = c := by
  have hK : IsCompact (closure (ZSpan.fundamentalDomain L.basis)) :=
    (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
  have hb : Bornology.IsBounded (range f) := by
    refine (hK.image hf.continuous).isBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨ZSpan.fract L.basis x, subset_closure (ZSpan.fract_mem_fundamentalDomain _ x), ?_⟩
    have hfl : (ZSpan.floor L.basis x : ℂ) ∈ L.lattice := by
      rw [L.lattice_eq_span_range_basis]
      exact (ZSpan.floor L.basis x).2
    have h := hp (ZSpan.fract L.basis x) _ hfl
    rw [ZSpan.fract_apply, sub_add_cancel] at h
    rw [ZSpan.fract_apply]
    exact h.symm
  exact ⟨f 0, fun z => hf.apply_eq_apply_of_bounded hb z 0⟩

/-- The complex torus `ℂ/Λ`. -/
@[book "def:ell-torus"]
abbrev torusBook (L : PeriodPair) : Type :=
  ℂ ⧸ L.lattice.toAddSubgroup

/-! ### The Weierstrass function -/

/-- The Weierstrass function `℘(z) = 1/z² + ∑' (1/(z - ω)² - 1/ω²)`, Mathlib's
`PeriodPair.weierstrassP`. -/
@[book "def:ell-wp"]
noncomputable abbrev weierstrassPBook (L : PeriodPair) : ℂ → ℂ :=
  L.weierstrassP

/-- **Theorem (`℘` is elliptic).** `℘` is even, has the periods of `Λ`, is meromorphic, and has a
pole of order `2` at each lattice point. `℘'` is odd and has the periods of `Λ`.

In Lean: Mathlib's `PeriodPair.weierstrassP_neg`, `weierstrassP_add_coe`,
`meromorphic_weierstrassP`, `order_weierstrassP`, `derivWeierstrassP_neg` and
`derivWeierstrassP_add_coe`. The order of `℘` as an elliptic function, the number of poles in a
fundamental parallelogram, is not stated here. -/
@[book "thm:ell-wp-elliptic"]
theorem weierstrassP_elliptic (L : PeriodPair) :
    (∀ z, L.weierstrassP (-z) = L.weierstrassP z) ∧
      IsEllipticBook L L.weierstrassP ∧
      (∀ l ∈ L.lattice, meromorphicOrderAt L.weierstrassP l = -2) ∧
      (∀ z, L.derivWeierstrassP (-z) = -L.derivWeierstrassP z) ∧
      IsEllipticBook L L.derivWeierstrassP :=
  ⟨L.weierstrassP_neg,
    ⟨L.meromorphic_weierstrassP, fun z l hl => L.weierstrassP_add_coe z ⟨l, hl⟩⟩,
    L.order_weierstrassP, L.derivWeierstrassP_neg,
    ⟨L.meromorphic_derivWeierstrassP, fun z l hl => L.derivWeierstrassP_add_coe z ⟨l, hl⟩⟩⟩

/-- The Eisenstein series `G_k = ∑' 1/ω^k`, Mathlib's `PeriodPair.G`. The invariants are
`g₂ = 60 G_4` and `g₃ = 140 G_6`, Mathlib's `PeriodPair.g₂` and `PeriodPair.g₃`. -/
@[book "def:ell-eisenstein"]
noncomputable abbrev eisensteinBook (L : PeriodPair) (k : ℕ) : ℂ :=
  L.G k

/-- **Theorem (the differential equation of `℘`).** For `z ∉ Λ`,
`℘'(z)² = 4℘(z)³ - g₂℘(z) - g₃`.

In Lean: Mathlib's `PeriodPair.derivWeierstrassP_sq`. -/
@[book "thm:ell-differential-equation"]
theorem weierstrassP_differential_equation (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 =
      4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃ :=
  L.derivWeierstrassP_sq z hz

/-- **Proposition (the half periods), first part.** `℘'` is `0` at each half period `ω/2`,
`ω ∈ Λ`: since `℘'` is odd and has the period `ω`, `℘'(ω/2) = ℘'(-ω/2) = -℘'(ω/2)`. The simple
zeros, the distinct values `e₁, e₂, e₃` and the factorization of the cubic are not stated here. -/
@[book "prop:ell-distinct-roots"]
theorem derivWeierstrassP_half_period (L : PeriodPair) (l : L.lattice) :
    L.derivWeierstrassP ((l : ℂ) / 2) = 0 := by
  have h := L.derivWeierstrassP_add_coe (-((l : ℂ) / 2)) l
  rw [show -((l : ℂ) / 2) + l = l / 2 by ring, L.derivWeierstrassP_neg] at h
  linear_combination h / 2

/-! ### Curves, integrals and the modular group -/

/-- The elliptic curve `y² = 4x³ - g₂x - g₃` with its point at infinity. The point at infinity is
`none`, and the point `(x, y)` is `some (x, y)`. The book asks `g₂³ - 27g₃² ≠ 0`. -/
@[book "def:ell-elliptic-curve"]
def ellipticCurveBook (g₂ g₃ : ℂ) : Set (Option (ℂ × ℂ)) :=
  {none} ∪ some '' {p | p.2 ^ 2 = 4 * p.1 ^ 3 - g₂ * p.1 - g₃}

/-- The `j`-invariant `j(Λ) = 1728 g₂³ / (g₂³ - 27g₃²)`. -/
@[book "def:ell-j-invariant"]
noncomputable def jInvariantBook (L : PeriodPair) : ℂ :=
  1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

/-- The pairs `(a_n, b_n)` of the arithmetic-geometric mean: `a_{n+1} = (a_n + b_n)/2` and
`b_{n+1} = √(a_n b_n)`. -/
@[book "def:ell-agm"]
noncomputable def agmSeqBook (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => ((agmSeqBook a b n).1 / 2 + (agmSeqBook a b n).2 / 2,
      Real.sqrt ((agmSeqBook a b n).1 * (agmSeqBook a b n).2))

/-- The arithmetic-geometric mean `M(a, b)`, the limit of `a_n`. -/
@[book "def:ell-agm"]
noncomputable def agmBook (a b : ℝ) : ℝ :=
  limUnder atTop fun n => (agmSeqBook a b n).1

/-- The complete elliptic integral of the first kind,
`K(k) = ∫_0^{π/2} dφ / √(1 - k² sin² φ)`, an example of an elliptic integral. -/
@[book "def:ell-elliptic-integral"]
noncomputable def ellipticKBook (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)

/-- The complete elliptic integral of the second kind,
`E(k) = ∫_0^{π/2} √(1 - k² sin² φ) dφ`. -/
@[book "def:ell-elliptic-integral"]
noncomputable def ellipticEBook (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)

/-- The modular group `SL₂(ℤ)`, Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℤ`. Mathlib's action
on the upper half plane is in `Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction`. -/
@[book "def:ell-modular-group"]
abbrev modularGroupBook : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ

end Math3.N5
