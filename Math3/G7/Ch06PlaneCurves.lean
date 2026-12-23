/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Math3.G7.Ch02Projective

/-!
# G7 Chapter 6: Plane curves

The statements of Chapter 6 of G7 Algebraic Varieties. A plane curve is a form in
`k[x, y, z] = MvPolynomial (Fin 3) k`, up to a constant factor. The local invariants are computed
for a polynomial `f ∈ k[x, y] = MvPolynomial (Fin 2) k` at a point `p ∈ 𝔸²`: `f` is moved to the
origin by `x ↦ x + p₀, y ↦ y + p₁`, and its terms are sorted by degree with
`MvPolynomial.homogeneousComponent`. The formal power series ring `k[[x, y]]` is
`MvPowerSeries (Fin 2) k`. The normal form of cubics uses `WeierstrassCurve`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial

variable {k : Type*} [Field k]

/-- A plane curve of degree `d`: a nonzero form `F` of degree `d` in `k[x, y, z]`, where `F` and
`cF` with `c ≠ 0` are the same curve. Its points are `V(F) ⊆ ℙ²`, see `pcrvPoints`.

In Lean: the bound `d ≥ 1` is not part of the definition.

Partial: The components of the curve, their multiplicities and the repeated components are left
out. -/
@[book "def:pcrv-curve"]
def PcrvCurve (d : ℕ) : Type _ :=
  Quot fun F G : {F : MvPolynomial (Fin 3) k // F ≠ 0 ∧ F.IsHomogeneous d} =>
    ∃ c : k, c ≠ 0 ∧ G.1 = C c * F.1

/-- The points `V(F) ⊆ ℙ²` of the curve given by the form `F`. -/
def pcrvPoints (F : MvPolynomial (Fin 3) k) : Set (PvarSpace k 2) :=
  pvarZero {F}

/-- The polynomial `f(a + x, b + y)` of `f` moved by `p = (a, b)` to the origin. -/
noncomputable def pcrvShift (p : Fin 2 → k) (f : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k :=
  aeval (fun i => X i + C (p i)) f

/-- The multiplicity `m_p(f)` of the point `p` on the curve `f = 0`: the least `m` with
`f_m ≠ 0` in `f(a + x, b + y) = f_m + f_{m+1} + ⋯`. The lowest part `f_m` is `pcrvLowest`, a
tangent line is a linear form `ℓ` that divides `f_m` (`PcrvTangentLine`, the line
`ℓ(x - a, y - b) = 0`), and its multiplicity is `pcrvTangentMult`.

In Lean: for `f ∈ k[x, y]` at a point of `𝔸²`.

Partial: The multiplicity and the tangent lines of a form `F` at a point of `ℙ²`, which come from an
affine part, are left out. -/
@[book "def:pcrv-multiplicity"]
noncomputable def pcrvMult (p : Fin 2 → k) (f : MvPolynomial (Fin 2) k) : ℕ :=
  sInf {j | homogeneousComponent j (pcrvShift p f) ≠ 0}

/-- The lowest part `f_m` of `f` at `p`, with `m = m_p(f)`. -/
noncomputable def pcrvLowest (p : Fin 2 → k) (f : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k :=
  homogeneousComponent (pcrvMult p f) (pcrvShift p f)

/-- The linear form `ℓ` gives a tangent line of `f = 0` at `p`: it divides the lowest part. -/
def PcrvTangentLine (p : Fin 2 → k) (f ℓ : MvPolynomial (Fin 2) k) : Prop :=
  ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ ℓ ∣ pcrvLowest p f

/-- The multiplicity of the tangent line `ℓ`: the number of the factors of `f_m` that are
multiples of `ℓ`. -/
noncomputable def pcrvTangentMult (p : Fin 2 → k) (f ℓ : MvPolynomial (Fin 2) k) : ℕ∞ :=
  emultiplicity ℓ (pcrvLowest p f)

/-- The point `p` is an ordinary multiple point of `f`: `m = m_p(f) ≥ 2`, and the lowest part is
a product of `m` linear forms, no two of them proportional, so that `f` has `m` different tangent
lines at `p`.

In Lean: for `f ∈ k[x, y]` at a point of `𝔸²`. -/
@[book "def:pcrv-ordinary"]
def PcrvOrdinary (p : Fin 2 → k) (f : MvPolynomial (Fin 2) k) : Prop :=
  2 ≤ pcrvMult p f ∧ ∃ ℓ : Fin (pcrvMult p f) → MvPolynomial (Fin 2) k,
    (∀ i, (ℓ i).IsHomogeneous 1) ∧ pcrvLowest p f = ∏ i, ℓ i ∧
      Pairwise fun i j => ¬Associated (ℓ i) (ℓ j)

/-- The point `p` of `f` and the point `q` of `g` are formally equivalent singularities: after
both are moved to the origin, there are a formal change of coordinates `φ` of `k[[x, y]]` and a
unit `u` with `φ(f) = u g`. Here `φ` substitutes power series `P₀, P₁` without constant term
whose linear parts are linearly independent.

In Lean: `f(p) = 0` and `g(q) = 0` are part of the definition. -/
@[book "def:pcrv-equivalent"]
def PcrvEquivalent (f : MvPolynomial (Fin 2) k) (p : Fin 2 → k) (g : MvPolynomial (Fin 2) k)
    (q : Fin 2 → k) : Prop :=
  eval p f = 0 ∧ eval q g = 0 ∧ ∃ P : Fin 2 → MvPowerSeries (Fin 2) k,
    (∀ i, MvPowerSeries.constantCoeff (P i) = 0) ∧
    (Matrix.of fun i j : Fin 2 => MvPowerSeries.coeff (Finsupp.single j 1) (P i)).det ≠ 0 ∧
    ∃ u : (MvPowerSeries (Fin 2) k)ˣ,
      MvPowerSeries.subst P (pcrvShift p f : MvPowerSeries (Fin 2) k) =
        u * (pcrvShift q g : MvPowerSeries (Fin 2) k)

/-- The point `p` of `f` is a double point of type `A_m` (`m ≥ 1`): it is formally equivalent to
the origin on `y² = x^{m+1}`. A cusp is a point of type `A₂`, a tacnode one of type `A₃`.

In Lean: the hypothesis of the first case of the theorem, that no repeated factor of `f` vanishes
at `p`, is not part of the definition. -/
@[book "def:pcrv-type"]
def PcrvTypeA (f : MvPolynomial (Fin 2) k) (p : Fin 2 → k) (m : ℕ) : Prop :=
  1 ≤ m ∧ PcrvEquivalent f p (X 1 ^ 2 - X 0 ^ (m + 1)) 0

/-- The Hessian `h_F = det (∂²F/∂xᵢ∂xⱼ)` of a form `F ∈ k[x, y, z]`. If it is not constant, it
defines the Hessian curve of `F`.

In Lean: the polynomial `h_F`, for any polynomial `F`.

Partial: The claim that `h_F` is `0` or a form of degree `3(d - 2)` is left out. -/
@[book "def:pcrv-hessian"]
noncomputable def pcrvHessian (F : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  (Matrix.of fun i j : Fin 3 => pderiv i (pderiv j F)).det

/-- A linear system of plane curves of degree `d`: a nonzero subspace `W` of the forms of degree
`d`. Its dimension is `dim W - 1`, a pencil is a system of dimension `1`, and its base points are
`pcrvBasePoints W`. -/
@[book "def:pcrv-system"]
def PcrvSystem (d : ℕ) (W : Submodule k (MvPolynomial (Fin 3) k)) : Prop :=
  W ≤ homogeneousSubmodule (Fin 3) k d ∧ W ≠ ⊥

/-- The base points of a linear system `W`, the points on all its curves. -/
def pcrvBasePoints (W : Submodule k (MvPolynomial (Fin 3) k)) : Set (PvarSpace k 2) :=
  {p | ∀ F ∈ W, eval p.rep F = 0}

/-- The cubic `y²z = x³ + axz² + bz³` with `4a³ + 27b² ≠ 0` is smooth: if `2 ≠ 0` in `k`, then each
point `(x, y)` of the affine part `y² = x³ + ax + b` is a nonsingular point.

In Lean: one direction of the smoothness criterion in part 2, for the affine part `z ≠ 0`.

Partial: Part 1 (the normal form), the irreducibility, the converse of the smoothness criterion and
part 3 (nodes and cusps) are left out. -/
theorem pcrv_cubics_smooth (h2 : (2 : k) ≠ 0) {a b : k} (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {x y : k} (hxy : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Equation x y) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Nonsingular x y := by
  have hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).Δ = -(2 ^ 4) * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hne : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2)) h
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hne).mp hxy

end Math3.G7
