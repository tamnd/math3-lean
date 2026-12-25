/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.LinearAlgebra.Dual.Defs
import Math3.G7.Ch05Tangent

/-!
# G7 Chapter 8: Curves and divisors

The statements of Chapter 8 of G7 Algebraic Varieties. A smooth projective curve is stated with
the projective varieties of Chapter 2 and the smooth points of Chapter 5. For divisors, the
spaces `L(D)`, the genus and the repartitions, a curve is given by the set `P` of its points, its
function field `K ⊇ k` and the orders `ord_p : K → ℤ ∪ {∞}`, written as additive valuations
`ord : P → AddValuation K (WithTop ℤ)`. A divisor is a finitely supported function `P →₀ ℤ`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open Topology

section Curve

variable {k : Type*} [Field k] {n : ℕ}

/-- A smooth projective curve in `ℙⁿ`: a projective variety that is irreducible, smooth at each
of its points, and of dimension `1`. -/
@[book "def:cdiv-curve"]
def CdivCurve (C : Set (PvarSpace k n)) : Prop :=
  PvarVariety C ∧ @IsIrreducible _ (pvarZariski k n) C ∧ (∀ p ∈ C, TspcSmoothProj C p) ∧
    vdimDim C = 1

end Curve

section Order

/-- The order of `f ≠ 0` at a point with the discrete valuation ring `R = 𝒪_{C,p}` and the
function field `K`: `ord_p f = n` when `f = u tⁿ` with a unit `u` of `R` and a uniformizer `t`,
an irreducible element of `R`.

In Lean: `R` is any discrete valuation ring with field of fractions `K`, and the order is the
relation `CdivOrder R K f n`.

Partial: The convention `ord_p 0 = ∞` and the words zero and pole are left out. -/
@[book "def:cdiv-order"]
def CdivOrder (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (f : K) (m : ℤ) : Prop :=
  ∃ t : R, Irreducible t ∧ ∃ u : Rˣ, f = algebraMap R K u * algebraMap R K t ^ m

end Order

section Divisors

variable {k K P : Type*} [Field k] [Field K] [Algebra k K] (ord : P → AddValuation K (WithTop ℤ))

/-- A divisor on a curve with the set of points `P`: a finite formal sum `D = ∑ n_p p`, a
finitely supported function `P →₀ ℤ`. Its degree is `cdivDeg D = ∑ n_p`, it is effective if
`0 ≤ D`, and `D ≥ E` is the order of `P →₀ ℤ`. The divisor `div f` of `f ≠ 0` is the `D` with
`ord_p f = n_p` for all `p` (`CdivDivisorOf`).

In Lean: the finiteness of the zeros and poles of `f` is not stated, so `div f` is a relation. -/
@[book "def:cdiv-divisor"]
abbrev CdivDivisor (P : Type*) : Type _ := P →₀ ℤ

/-- The degree `deg D = ∑ n_p` of a divisor. -/
def cdivDeg {P : Type*} (D : CdivDivisor P) : ℤ :=
  D.sum fun _ m => m

/-- `D` is the divisor of the function `f ≠ 0`. -/
def CdivDivisorOf (f : K) (D : CdivDivisor P) : Prop :=
  f ≠ 0 ∧ ∀ p, ord p f = D p

/-- The principal divisors, the divisors `div f` of the functions `f ≠ 0`. -/
def cdivPrincipal : AddSubgroup (CdivDivisor P) where
  carrier := {D | ∃ f : K, CdivDivisorOf ord f D}
  zero_mem' := ⟨1, one_ne_zero, fun p => by
    rw [AddValuation.map_one, Finsupp.coe_zero, Pi.zero_apply, WithTop.coe_zero]⟩
  add_mem' := by
    rintro D E ⟨f, hf, hD⟩ ⟨g, hg, hE⟩
    exact ⟨f * g, mul_ne_zero hf hg, fun p => by
      rw [AddValuation.map_mul, hD, hE, Finsupp.add_apply, WithTop.coe_add]⟩
  neg_mem' := by
    rintro D ⟨f, hf, hD⟩
    exact ⟨f⁻¹, inv_ne_zero hf, fun p => by
      rw [AddValuation.map_inv, hD, Finsupp.neg_apply, WithTop.LinearOrderedAddCommGroup.coe_neg]⟩

/-- The divisor class group `Cl(C)`: the divisors modulo the principal divisors. Two divisors `D`
and `E` are linearly equivalent if `D - E ∈ cdivPrincipal ord`, that is if they have the same
class.

In Lean: the quotient of the group of all divisors by the subgroup `cdivPrincipal ord`.

Partial: The subgroup `Cl⁰(C)` of the classes of degree `0` is left out. -/
@[book "def:cdiv-class-group"]
abbrev cdivClassGroup : Type _ := CdivDivisor P ⧸ cdivPrincipal ord

/-- The Riemann-Roch space `L(D) = {f : f = 0 or div f + D ≥ 0}`, that is
`ord_p f ≥ -n_p(D)` for all `p`. It is a `k`-subspace of `K` when the constants have order
`≥ 0`, and `l(D) = dim_k L(D)` is `cdivL`.

In Lean: `l(D)` is `Module.finrank`, which is the dimension when `L(D)` is finite-dimensional; the
finiteness (Proposition `prop:cdiv-bound`) is not stated. -/
@[book "def:cdiv-space"]
def cdivSpace (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (D : CdivDivisor P) :
    Submodule k K where
  carrier := {f | ∀ p, ((-D p : ℤ) : WithTop ℤ) ≤ ord p f}
  zero_mem' p := by
    rw [AddValuation.map_zero]
    exact le_top
  add_mem' {f g} hf hg p := le_trans (le_min (hf p) (hg p)) (AddValuation.map_add _ _ _)
  smul_mem' c f hf p := by
    rw [Algebra.smul_def, AddValuation.map_mul]
    calc ((-D p : ℤ) : WithTop ℤ) = 0 + ((-D p : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ _ := add_le_add (hk p c) (hf p)

theorem mem_cdivSpace (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (D : CdivDivisor P)
    (f : K) : f ∈ cdivSpace ord hk D ↔ ∀ p, ((-D p : ℤ) : WithTop ℤ) ≤ ord p f :=
  Iff.rfl

/-- The number `l(D) = dim_k L(D)`. -/
noncomputable def cdivL (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (D : CdivDivisor P) :
    ℕ :=
  Module.finrank k (cdivSpace ord hk D)

/-- One more point: `L(D) ⊆ L(D + p)`.

In Lean: the inclusion `L(D) ⊆ L(D + p)`.

Partial: The bounds `l(D) ≤ l(D + p) ≤ l(D) + 1` are left out. -/
theorem cdiv_one_step (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (D : CdivDivisor P)
    (p : P) : cdivSpace ord hk D ≤ cdivSpace ord hk (D + Finsupp.single p 1) := by
  classical
  intro f hf
  rw [mem_cdivSpace] at hf ⊢
  intro q
  refine le_trans ?_ (hf q)
  have h : 0 ≤ (Finsupp.single p (1 : ℤ)) q := by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  exact WithTop.coe_le_coe.mpr (by rw [Finsupp.add_apply]; omega)

/-- `g` is the genus of the curve: the least integer `g ≥ 0` with `l(D) ≥ deg D + 1 - g` for
every divisor `D`.

In Lean: the existence of `g`, part 1 of Riemann's theorem, is not stated. -/
@[book "def:cdiv-genus"]
def CdivGenus (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (g : ℕ) : Prop :=
  IsLeast {g : ℕ | ∀ D : CdivDivisor P, cdivDeg D + 1 - g ≤ cdivL ord hk D} g

/-- The index of speciality `i(D) = l(D) - deg D - 1 + g` of a divisor on a curve of genus `g`.

In Lean: `g` is an argument; that it is the genus is the hypothesis `CdivGenus ord hk g` of the
statements that use it. -/
@[book "def:cdiv-index"]
noncomputable def cdivIndex (hk : ∀ p (c : k), 0 ≤ ord p (algebraMap k K c)) (g : ℕ)
    (D : CdivDivisor P) : ℤ :=
  cdivL ord hk D - cdivDeg D - 1 + g

/-- A repartition: a family `r = (r_p)` of functions with `r_p ∈ 𝒪_{C,p}`, that is
`ord_p r_p ≥ 0`, for all but finitely many `p`. The space `𝓡(D)` is `cdivRepartitionSpace`. -/
@[book "def:cdiv-repartition"]
def CdivRepartition (r : P → K) : Prop :=
  {p | ord p (r p) < 0}.Finite

/-- The space `𝓡(D)` of the repartitions with `ord_p r_p ≥ -n_p(D)` for all `p`. -/
def cdivRepartitionSpace (D : CdivDivisor P) : Set (P → K) :=
  {r | CdivRepartition ord r ∧ ∀ p, ((-D p : ℤ) : WithTop ℤ) ≤ ord p (r p)}

end Divisors

section Differentials

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A rational differential is a `K`-linear map from the derivations of `K = k(C)` to `K`, an
element of `Module.Dual K (Derivation k K K)`. The differential `df` of `f` is `cdivD f`,
`δ ↦ δ(f)`. -/
@[book "def:cdiv-differential"]
abbrev CdivDifferential (k K : Type*) [Field k] [Field K] [Algebra k K] : Type _ :=
  Module.Dual K (Derivation k K K)

/-- The differential `df : δ ↦ δ(f)` of `f ∈ K`. -/
def cdivD (f : K) : CdivDifferential k K where
  toFun δ := δ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The residue `Res_p ω = a₋₁` of `ω = h dt`: the coefficient of `t⁻¹` in the Laurent series
`h = ∑ aₙtⁿ`.

In Lean: the residue is the coefficient of `t⁻¹` of a given Laurent series `h ∈ k((t))`.

Partial: The expansion of a rational function `h` at `p` as a Laurent series in a uniformizer `t` is
left out. -/
@[book "def:cdiv-residue"]
def cdivResidue (h : LaurentSeries k) : k :=
  h.coeff (-1)

end Differentials

end Math3.G7
