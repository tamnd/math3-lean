/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Algebra.Subalgebra.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# G7 Chapter 12: Spaces with functions

The statements of Chapter 12 of G7 Algebraic Varieties. A space with functions is a topological
space with a subalgebra `𝒪_X(U)` of the functions `U → k` for each open set `U`. The transition
functions of the line bundle `𝒪(d)` on `ℙⁿ` are written as elements of the field of fractions
`k(x₀, …, xₙ)` of the polynomial ring.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial TopologicalSpace

/-- A space with functions: a topological space `X` with a `k`-algebra `𝒪_X(U)` of functions
`U → k` for each open set `U`, which contains the constants, with three conditions.
1. Restriction: if `f ∈ 𝒪_X(U)` and `V ⊆ U` is open, then `f|_V ∈ 𝒪_X(V)`.
2. Local pieces: if the open sets `V ∈ S` cover `U` and `f|_V ∈ 𝒪_X(V)` for all `V ∈ S`, then
   `f ∈ 𝒪_X(U)`.
3. Inverses: if `f ∈ 𝒪_X(U)`, then `D(f) = {p ∈ U | f(p) ≠ 0}` is open and `1/f ∈ 𝒪_X(D(f))`. -/
@[book "def:vspc-space"]
structure VspcSpace (k : Type*) [Field k] (X : Type*) [TopologicalSpace X] where
  /-- The regular functions `𝒪_X(U)` on an open set `U`. -/
  fn : (U : Opens X) → Subalgebra k (U → k)
  /-- The restriction of a regular function to a smaller open set is regular. -/
  restrict {U V : Opens X} (h : V ≤ U) {f : U → k} :
    f ∈ fn U → (fun p : V => f ⟨p, h p.2⟩) ∈ fn V
  /-- A function that is regular on the sets of an open cover is regular. -/
  glue {U : Opens X} (S : Set (Opens X)) (hS : ∀ V ∈ S, V ≤ U) (hU : U ≤ sSup S) {f : U → k} :
    (∀ V (hV : V ∈ S), (fun p : V => f ⟨p, hS V hV p.2⟩) ∈ fn V) → f ∈ fn U
  /-- The set `D(f)` is open, and `1/f` is regular on it. -/
  inv {U : Opens X} {f : U → k} : f ∈ fn U →
    ∃ D : Opens X, (D : Set X) = {p | ∃ h : p ∈ U, f ⟨p, h⟩ ≠ 0} ∧
      ∃ hD : D ≤ U, (fun p : D => (f ⟨p, hD p.2⟩)⁻¹) ∈ fn D

section Twist

variable {k : Type*} [Field k]

/-- The variable `xᵢ` in the field `k(x₀, …, xₙ)`. -/
noncomputable abbrev vspcX (n : ℕ) (i : Fin (n + 1)) :
    FractionRing (MvPolynomial (Fin (n + 1)) k) :=
  algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X i)

theorem vspcX_ne_zero (n : ℕ) (i : Fin (n + 1)) : vspcX (k := k) n i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)

/-- The line bundle `𝒪(d)` on `ℙⁿ`, given by the cover by the sets `Uᵢ = {xᵢ ≠ 0}` and the
transition functions `g_ij = (x_j/x_i)^d`.

In Lean: the bundle is given by its transition functions, as elements of `k(x₀, …, xₙ)`. That they
satisfy the cocycle conditions is `vspcTwist_self` and `vspcTwist_mul`. The bundle as a variety
`𝓛 → ℙⁿ` is not stated. -/
@[book "def:vspc-twist"]
noncomputable def vspcTwist (n : ℕ) (d : ℤ) (i j : Fin (n + 1)) :
    FractionRing (MvPolynomial (Fin (n + 1)) k) :=
  (vspcX n j / vspcX n i) ^ d

theorem vspcTwist_self (n : ℕ) (d : ℤ) (i : Fin (n + 1)) : vspcTwist (k := k) n d i i = 1 := by
  rw [vspcTwist, div_self (vspcX_ne_zero n i), one_zpow]

theorem vspcTwist_mul (n : ℕ) (d : ℤ) (i j l : Fin (n + 1)) :
    vspcTwist (k := k) n d i j * vspcTwist n d j l = vspcTwist n d i l := by
  rw [vspcTwist, vspcTwist, vspcTwist, ← mul_zpow, div_mul_div_comm, mul_comm (vspcX n j),
    mul_div_mul_right _ _ (vspcX_ne_zero n j)]

/-- Sections are forms: for a form `F` of degree `d` the functions `sᵢ = F/xᵢ^d` are a section of
`𝒪(d)` on `ℙⁿ`, that is `sᵢ = g_ij s_j`.

In Lean: only that the `sᵢ` satisfy the rule `sᵢ = g_ij s_j` of a section, for `d ≥ 0`; this
identity holds for every polynomial `F`. That this gives an isomorphism from `S_d` to the space of
the sections, and that `𝒪(d)` has no section except `0` for `d < 0`, are not stated. -/
@[book "prop:vspc-sections"]
theorem vspc_sections (n d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (i j : Fin (n + 1)) :
    algebraMap _ _ F / vspcX n i ^ d =
      vspcTwist n d i j * (algebraMap _ (FractionRing (MvPolynomial (Fin (n + 1)) k)) F /
        vspcX n j ^ d) := by
  have hi := vspcX_ne_zero (k := k) n i
  have hj := vspcX_ne_zero (k := k) n j
  rw [vspcTwist, zpow_natCast, div_pow]
  field_simp

end Twist

end Math3.G7
