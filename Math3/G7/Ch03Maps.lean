/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FinCases
import Math3.G7.Ch02Projective

/-!
# G7 Chapter 3: Morphisms and rational maps

The statements of Chapter 3 of G7 Algebraic Varieties, for the subsets of `ℙⁿ`. The open subsets
of a set `X ⊆ ℙⁿ` are the sets `X \ W` for a projective variety `W`, and a closed subset is a set
`X ∩ W`. The value `G(p)/H(p)` of a quotient of two forms of the same degree is computed with the
homogeneous coordinates `p.rep`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial

variable {k : Type*} [Field k] {n m : ℕ}

/-- A quasi-projective variety is an open subset `Z \ W` of a projective variety `Z ⊆ ℙⁿ`, for a
projective variety `W`. Its topology is the topology as a subset of `ℙⁿ`. -/
@[book "def:mrat-quasi-projective"]
def MratQuasiProjective (X : Set (PvarSpace k n)) : Prop :=
  ∃ Z W : Set (PvarSpace k n), PvarVariety Z ∧ PvarVariety W ∧ X = Z \ W

/-- A function `f` on a subset `X` of `ℙⁿ` is regular if each `p ∈ X` has an open neighbourhood
`U = X \ W` in `X` and forms `G`, `H` of one degree such that `H` has no zero on `U` and
`f = G/H` on `U`.

In Lean: `f` is a function on `ℙⁿ` whose values outside `X` play no role, and the set
`𝒪_X(U)` of the regular functions on `U` is the set of the `f` with `MratRegular U f`. -/
@[book "def:mrat-regular"]
def MratRegular (X : Set (PvarSpace k n)) (f : PvarSpace k n → k) : Prop :=
  ∀ p ∈ X, ∃ W : Set (PvarSpace k n), PvarVariety W ∧ p ∉ W ∧
    ∃ (d : ℕ) (G H : MvPolynomial (Fin (n + 1)) k), G.IsHomogeneous d ∧ H.IsHomogeneous d ∧
      ∀ q ∈ X \ W, eval q.rep H ≠ 0 ∧ f q = eval q.rep G / eval q.rep H

/-- A morphism `φ : X → Y` of subsets `X ⊆ ℙⁿ` and `Y ⊆ ℙᵐ`: it maps `X` into `Y`, it is
continuous (the preimage of a closed set `Y ∩ W'` is a closed set `X ∩ W`), and for each open
`V = Y \ W'` and each regular function `f` on `V` the pullback `f ∘ φ` is regular on `φ⁻¹(V)`.

In Lean: isomorphisms are not defined. -/
@[book "def:mrat-morphism"]
def MratMorphism (X : Set (PvarSpace k n)) (Y : Set (PvarSpace k m))
    (φ : PvarSpace k n → PvarSpace k m) : Prop :=
  Set.MapsTo φ X Y ∧
    (∀ W' : Set (PvarSpace k m), PvarVariety W' →
      ∃ W : Set (PvarSpace k n), PvarVariety W ∧ X ∩ φ ⁻¹' W' = X ∩ W) ∧
    ∀ W' : Set (PvarSpace k m), PvarVariety W' → ∀ f : PvarSpace k m → k,
      MratRegular (Y \ W') f → MratRegular (X ∩ φ ⁻¹' (Y \ W')) (f ∘ φ)

/-- The quadratic Cremona transformation `κ([x : y : z]) = [yz : xz : xy]` on coordinates
satisfies `κ(κ(v)) = (xyz) v`, so `κ ∘ κ = id` where `xyz ≠ 0`.

In Lean: the identity of the coordinate vectors.

Partial: The rational map `κ`, the claim that it is birational, and its domain of definition are
left out. -/
theorem mrat_cremona (x y z : k) :
    (fun v : Fin 3 → k => ![v 1 * v 2, v 0 * v 2, v 0 * v 1])
        ((fun v : Fin 3 → k => ![v 1 * v 2, v 0 * v 2, v 0 * v 1]) ![x, y, z]) =
      (x * y * z) • ![x, y, z] := by
  ext i
  fin_cases i
  · change x * z * (x * y) = x * y * z * x
    ring
  · change y * z * (x * y) = x * y * z * y
    ring
  · change y * z * (x * z) = x * y * z * z
    ring

end Math3.G7
