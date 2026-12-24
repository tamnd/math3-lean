/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Basic
import Math3.Core

/-!
# G2 Chapter 8: The real projective plane

The statements of Chapter 8 of G2 Classical Geometry. A plane is given by a type `P` of points
and a set `lines` of subsets of `P`, as in Chapter 1. The projective space of a vector space `V`
over `F` is Mathlib's `ℙ F V`. An abstract projective plane is Mathlib's
`Configuration.ProjectivePlane P L`: a type `P` of points, a type `L` of lines and a relation
`p ∈ l`. Its axiom of nondegeneracy asks for three points and three lines in general position,
which is the same as the four points of P3. Its order is `Configuration.ProjectivePlane.order`,
and the dual plane is `Configuration.Dual`. Three points are collinear, `Collinear3 L a b c`,
when one line holds them.

Not stated: the join and the meet by the cross product (`thm:rpp-join-meet`), the determinant
test for collinear points (`thm:rpp-collinear-det`), the Fano plane (`prop:rpp-fano`), the
completion of an affine plane (`thm:rpp-affine-completion`), the theorem of Desargues and its
form in space and its converse (`thm:rpp-desargues`, `prop:rpp-desargues-space`,
`cor:rpp-dual-desargues`), the Moulton plane (`thm:rpp-moulton`), the theorem of Pappus
(`thm:rpp-pappus`), the theorem of Hessenberg (`thm:rpp-hessenberg`), Pappus and the
commutative law (`thm:rpp-pappus-commutative`), and the fact that a line does not separate the
real projective plane (`prop:rpp-line-not-separating`). They need the coordinates of `ℙ² F`, the
classification of the planes of order `2`, the construction of the extended plane, and the
topology of `ℙ² ℝ`, and they are left for a later pass.
-/

namespace Math3.G2

open Module Configuration Configuration.ProjectivePlane
open scoped LinearAlgebra.Projectivization

/-! ### Points at infinity -/

/-- The point at infinity of the line `ℓ` in a plane with the set of lines `lines`: the class of
the lines that are equal or parallel to `ℓ`. -/
@[book "def:rpp-point-at-infinity"]
def pointAtInfinity {P : Type*} (lines : Set (Set P)) (ℓ : Set P) : Set (Set P) :=
  {m | m ∈ lines ∧ (m = ℓ ∨ Disjoint m ℓ)}

/-- The line at infinity: the set of all the points at infinity. -/
def lineAtInfinity {P : Type*} (lines : Set (Set P)) : Set (Set (Set P)) :=
  {c | ∃ ℓ ∈ lines, c = pointAtInfinity lines ℓ}

/-! ### Projective spaces -/

/-- The projective space `P(V)`: the subspaces of dimension `1` of `V`, given as Mathlib's
`ℙ F V`. -/
@[book "def:rpp-projective-space"]
abbrev ProjSpace (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] : Type _ :=
  ℙ F V

namespace ProjSpace

variable (F : Type*) {V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The lines of `P(V)`: the subspaces of dimension `2` of `V`. -/
def lines : Set (Submodule F V) := {W | finrank F W = 2}

variable {F}

/-- The point `p` lies on the line `W` when the subspace `p` is contained in `W`. -/
def LiesOn (p : ProjSpace F V) (W : Submodule F V) : Prop := p.submodule ≤ W

end ProjSpace

/-- The affine chart `z ≠ 0` of `ℙ² F`: the map `(x, y) ↦ [x : y : 1]`. -/
@[book "def:rpp-affine-chart"]
def affChart {F : Type*} [Field F] (x y : F) : ℙ F (Fin 3 → F) :=
  Projectivization.mk F ![x, y, 1] (fun h => by simpa using congrFun h 2)

/-! ### Abstract projective planes -/

section Plane

variable (P L : Type*) [Membership P L]

/-- A projective plane with the points `P`, the lines `L` and the incidence `p ∈ l`: Mathlib's
`Configuration.ProjectivePlane`. -/
@[book "def:rpp-projective-plane"]
abbrev ProjPlane : Type _ := ProjectivePlane P L

/-- In a finite projective plane of order `n`, each line has `n + 1` points, each point lies on
`n + 1` lines, `n ≥ 2`, and there are `n² + n + 1` points and `n² + n + 1` lines.

Partial: The plane is finite here. That all lines of an infinite projective plane have the same
number of points is left out. -/
@[book "thm:rpp-counts"]
theorem counts [ProjectivePlane P L] [Fintype P] [Fintype L] :
    (∀ l : L, pointCount P l = order P L + 1) ∧ (∀ p : P, lineCount L p = order P L + 1) ∧
      2 ≤ order P L ∧ Fintype.card P = order P L ^ 2 + order P L + 1 ∧
      Fintype.card L = order P L ^ 2 + order P L + 1 :=
  ⟨pointCount_eq P, lineCount_eq L, one_lt_order P L, card_points P L, card_lines P L⟩

/-- The order of a finite projective plane: one less than the number of points on a line. -/
@[book "def:rpp-order"]
noncomputable abbrev projOrder [ProjectivePlane P L] : ℕ := order P L

/-- The dual plane: its points are the lines `Dual L` and its lines are the points `Dual P`. -/
@[book "def:rpp-dual-plane"]
abbrev DualPlane (Q : Type*) : Type _ := Dual Q

/-- The dual of a projective plane is a projective plane.

Partial: The principle that the dual of each statement that follows from P1, P2 and P3 also
follows from them is a statement about proofs, and it is left out. -/
@[book "thm:rpp-duality"]
theorem duality [ProjectivePlane P L] : Nonempty (ProjectivePlane (Dual L) (Dual P)) :=
  ⟨inferInstance⟩

variable {P}

/-- Three points are collinear when one line holds them. -/
def Collinear3 (a b c : P) : Prop := ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l

variable (P)

/-- A plane is Desarguesian if Desargues's theorem holds in it: let `ABC` and `A'B'C'` be
triangles in perspective from `O`, with the lines `AA'`, `BB'`, `CC'` distinct and `O` different
from the six vertices. If `X` is on `AB` and `A'B'`, `Y` on `BC` and `B'C'`, and `Z` on `CA` and
`C'A'`, then `X`, `Y`, `Z` are collinear. -/
@[book "def:rpp-desarguesian"]
def IsDesarguesian : Prop :=
  ∀ O A B C A' B' C' X Y Z : P,
    ¬ Collinear3 L O A B → ¬ Collinear3 L O B C → ¬ Collinear3 L O C A →
    O ≠ A → O ≠ B → O ≠ C → O ≠ A' → O ≠ B' → O ≠ C' → A ≠ A' → B ≠ B' → C ≠ C' →
    Collinear3 L O A A' → Collinear3 L O B B' → Collinear3 L O C C' →
    Collinear3 L A B X → Collinear3 L A' B' X → Collinear3 L B C Y → Collinear3 L B' C' Y →
    Collinear3 L C A Z → Collinear3 L C' A' Z → Collinear3 L X Y Z

/-- A plane is Pappian if Pappus's theorem holds in it: let `ℓ ≠ m` be lines that meet at `O`,
`A₁, A₂, A₃` distinct points of `ℓ` and `B₁, B₂, B₃` distinct points of `m`, all different from
`O`. If `C i j` is on `A i B j` and on `A j B i` for `i ≠ j`, then `C 0 1`, `C 0 2`, `C 1 2` are
collinear. -/
@[book "def:rpp-pappian"]
def IsPappian : Prop :=
  ∀ (ℓ m : L) (O : P) (A B : Fin 3 → P) (C : Fin 3 → Fin 3 → P),
    ℓ ≠ m → O ∈ ℓ → O ∈ m → (∀ i, A i ∈ ℓ) → (∀ i, B i ∈ m) →
    Function.Injective A → Function.Injective B → (∀ i, A i ≠ O) → (∀ i, B i ≠ O) →
    (∀ i j, i ≠ j → Collinear3 L (A i) (B j) (C i j) ∧ Collinear3 L (A j) (B i) (C i j)) →
    Collinear3 L (C 0 1) (C 0 2) (C 1 2)

end Plane

end Math3.G2
