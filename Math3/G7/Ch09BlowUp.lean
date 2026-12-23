/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Math3.G7.Ch02Projective

/-!
# G7 Chapter 9: Blowing up

The statements of Chapter 9 of G7 Algebraic Varieties. The blow-up of the plane at the origin is
a subset of `𝔸² × ℙ¹`, with `ℙ¹ = ℙ k (Fin 2 → k)`. The tangent cone is read off the lowest
homogeneous parts of the polynomials of `I(X)`. The number `δ` compares a local ring with its
integral closure in the field of fractions.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

/-- The blow-up of `𝔸²` at the origin,
`B = {((x, y), [u : v]) ∈ 𝔸² × ℙ¹ : xv = yu}`, with the morphism `σ = Prod.fst : B → 𝔸²` and the
exceptional set `E = σ⁻¹(0)`. -/
@[book "def:blw-plane"]
def blwPlane : Set ((Fin 2 → k) × PvarSpace k 1) :=
  {z | z.1 0 * z.2.rep 1 = z.1 1 * z.2.rep 0}

/-- Over a point `a ≠ 0` of `𝔸²` the blow-up has only the point `(a, [a])`. -/
theorem blw_plane_unique {a : Fin 2 → k} (ha : a ≠ 0) {q : PvarSpace k 1}
    (hq : (a, q) ∈ blwPlane) : q = Projectivization.mk k a ha := by
  have hq' : a 0 * q.rep 1 = a 1 * q.rep 0 := hq
  rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff']
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := fun h1 => ha (funext fun i => by fin_cases i; exacts [h0, h1])
    have hr0 : q.rep 0 = 0 := by
      rw [h0, zero_mul] at hq'
      exact (mul_eq_zero.mp hq'.symm).resolve_left h1
    refine ⟨q.rep 1 / a 1, funext fun i => ?_⟩
    fin_cases i
    · change q.rep 1 / a 1 * a 0 = q.rep 0
      rw [h0, hr0, mul_zero]
    · change q.rep 1 / a 1 * a 1 = q.rep 1
      exact div_mul_cancel₀ _ h1
  · refine ⟨q.rep 0 / a 0, funext fun i => ?_⟩
    fin_cases i
    · change q.rep 0 / a 0 * a 0 = q.rep 0
      exact div_mul_cancel₀ _ h0
    · change q.rep 0 / a 0 * a 1 = q.rep 1
      rw [div_mul_eq_mul_div, div_eq_iff h0]
      linear_combination -hq'

/-- The blow-up of the plane: `σ : B → 𝔸²` is surjective, and over each point `a ≠ 0` it has
exactly one point, so that `σ` is a bijection of `B ∖ E` onto `𝔸² ∖ {0}`.

In Lean: `σ` is surjective, and each `a ≠ 0` has exactly one point above it.

Partial: Part 1 (`B` is a smooth irreducible surface), the isomorphism in part 2, whose inverse is a
morphism, and part 3 (`E ≅ ℙ¹` and `B` is the closure of `B ∖ E`) are left out. -/
theorem blw_plane (a : Fin 2 → k) :
    (∃ q : PvarSpace k 1, (a, q) ∈ blwPlane) ∧
      (a ≠ 0 → ∃! q : PvarSpace k 1, (a, q) ∈ blwPlane) := by
  have hmem : ∀ ha : a ≠ 0, (a, Projectivization.mk k a ha) ∈ blwPlane := fun ha => by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k a ha
    change a 0 * (Projectivization.mk k a ha).rep 1 = a 1 * (Projectivization.mk k a ha).rep 0
    rw [← hc, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨?_, fun ha => ⟨_, hmem ha, fun q hq => blw_plane_unique ha hq⟩⟩
  by_cases ha : a = 0
  · have h10 : (![1, 0] : Fin 2 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    refine ⟨Projectivization.mk k ![1, 0] h10, ?_⟩
    change a 0 * _ = a 1 * _
    rw [ha, Pi.zero_apply, Pi.zero_apply, zero_mul, zero_mul]
  · exact ⟨_, hmem ha⟩

/-- The total transform `σ⁻¹(C)` and the strict transform `C̃`, the closure of `σ⁻¹(C ∖ {p})`,
of `C` under the blow-up `σ : S̃ → S` at `p`. This is the strict transform.

In Lean: `σ` is any map to `S` from a topological space `S̃`; the hypothesis that `C` is closed of
pure dimension `1` is not part of the definition. -/
@[book "def:blw-transforms"]
def blwStrict {S S' : Type*} [TopologicalSpace S'] (σ : S' → S) (C : Set S) (p : S) : Set S' :=
  closure (σ ⁻¹' (C \ {p}))

/-- The lowest part `f_*` of a polynomial `f`: its nonzero homogeneous component of least
degree. -/
noncomputable def blwLowest (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  homogeneousComponent (sInf {j | homogeneousComponent j f ≠ 0}) f

/-- The tangent cone `C₀X = {v : f_*(v) = 0 for all f ∈ I(X), f ≠ 0}` of `X ⊆ 𝔸ⁿ` at `0`.

In Lean: the tangent cone at the origin.

Partial: The tangent cone at another point `p`, which is first moved to the origin, is left out. -/
@[book "def:blw-tangent-cone"]
def blwTangentCone (X : Set (Fin n → k)) : Set (Fin n → k) :=
  {v | ∀ f ∈ vanishingIdeal k X, f ≠ 0 → eval v (blwLowest f) = 0}

/-- The number `δ = dim_k 𝒪'/𝒪`, where `𝒪'` is the integral closure of the local ring `𝒪` in its
field of fractions. Both are `k`-subspaces of the field of fractions, and the quotient is
`𝒪' / (𝒪' ∩ 𝒪) = 𝒪'/𝒪`.

In Lean: `𝒪` is any domain that is a `k`-algebra.

Partial: The local rings that are not domains, as at a point where two components of the curve meet,
are left out. -/
@[book "def:blw-delta"]
noncomputable def blwDelta (O : Type*) [CommRing O] [IsDomain O] [Algebra k O] : ℕ∞ :=
  let O' : Submodule k (FractionRing O) :=
    (Subalgebra.toSubmodule (integralClosure O (FractionRing O))).restrictScalars k
  let O₀ : Submodule k (FractionRing O) :=
    (Subalgebra.toSubmodule (⊥ : Subalgebra O (FractionRing O))).restrictScalars k
  Cardinal.toENat (Module.rank k (O' ⧸ O₀.comap O'.subtype))

end Math3.G7
