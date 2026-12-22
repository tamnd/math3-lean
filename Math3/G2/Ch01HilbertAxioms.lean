/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Disjoint
import Math3.Core

/-!
# G2 Chapter 1: Hilbert's axioms

The statements of Chapter 1 of G2 Classical Geometry. A line is a set of points, and "lies on"
is the membership of a point in a line. An incidence geometry on a type `P` is
`IncidenceGeometry P`: a set of lines with the axioms I1 to I3. The betweenness relation is a
relation `Bet A B C`, read "`B` is between `A` and `C`". Congruence of segments is a relation
`CongS A B C D`, read `AB ≅ CD`, and congruence of angles is a relation `CongA A B C D E F`,
read `∠ABC ≅ ∠DEF`, with the vertex in the middle place. So an angle is given by three points,
and two axioms of `CongruenceAxioms` say that its congruence class depends only on its two rays.

The finite models of the chapter are geometries on `Fin n` whose lines are given by lists, and
their properties are checked by `decide`.

Not stated: the lemma that a line meets no side or exactly two sides of a triangle
(`lem:hax-pasch-two-sides`), plane separation (`thm:hax-plane-separation`), the crossbar
theorem (`thm:hax-crossbar`), the congruence tests ASA and SSS (`thm:hax-asa`, `thm:hax-sss`),
the exterior angle theorem (`thm:hax-exterior-angle`), alternate angles
(`prop:hax-alternate-angles`), the two angles of a triangle (`prop:hax-two-angles`), the
halving lemma and the theorem of Saccheri and Legendre (`lem:hax-legendre-halving`,
`thm:hax-saccheri-legendre`), the equivalents of Playfair's axiom
(`thm:hax-parallel-equivalents`), the Cartesian model and its uniqueness
(`thm:hax-cartesian-model`, `thm:hax-categorical`), the taxicab plane (`prop:hax-taxicab-sas`),
and the counts in finite affine planes (`prop:hax-plane-over-field`,
`prop:hax-finite-affine-counts`). These need the theory of the order axioms, a degree measure or
a model of all the axioms, and they are left for a later pass.
-/

namespace Math3.G2

universe u

variable {P : Type u}

/-! ### Models and incidence -/

/-- A model of an axiom system is a choice of a meaning for each undefined term such that
each axiom becomes a true statement.

In Lean: a meaning of the undefined terms is an element `M` of a type `σ`, an axiom is a
predicate on `σ`, and `M` is a model of the set `axioms` when each of them holds at `M`. The
incidence axioms are `incidenceAxioms P`, and `isModel_incidenceAxioms_iff` unfolds them. -/
@[book "def:hax-model"]
def IsModel {σ : Type*} (axioms : Set (σ → Prop)) (M : σ) : Prop := ∀ φ ∈ axioms, φ M

/-- The axiom I1 for a set `L` of lines: two distinct points lie on exactly one line. -/
def AxiomI1 (L : Set (Set P)) : Prop := ∀ A B : P, A ≠ B → ∃! l, l ∈ L ∧ A ∈ l ∧ B ∈ l

/-- The axiom I2 for a set `L` of lines: each line holds two distinct points. -/
def AxiomI2 (L : Set (Set P)) : Prop := ∀ l ∈ L, ∃ A B : P, A ≠ B ∧ A ∈ l ∧ B ∈ l

/-- The axiom I3 for a set `L` of lines: there are three distinct points on no common line. -/
def AxiomI3 (L : Set (Set P)) : Prop :=
  ∃ A B C : P, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ∀ l ∈ L, ¬ (A ∈ l ∧ B ∈ l ∧ C ∈ l)

/-- The incidence axioms I1, I2 and I3, as predicates on a set of lines. -/
def incidenceAxioms (P : Type u) : Set (Set (Set P) → Prop) := {AxiomI1, AxiomI2, AxiomI3}

/-- A set of lines is a model of the incidence axioms exactly when it satisfies I1, I2 and I3. -/
theorem isModel_incidenceAxioms_iff (L : Set (Set P)) :
    IsModel (incidenceAxioms P) L ↔ AxiomI1 L ∧ AxiomI2 L ∧ AxiomI3 L := by
  simp [IsModel, incidenceAxioms]

/-- An incidence geometry is a set whose elements are called points, with a family of subsets
called lines, such that I1 two distinct points lie on exactly one line, I2 each line holds two
points, and I3 there are three points that are not collinear. -/
@[book "def:hax-incidence-geometry"]
structure IncidenceGeometry (P : Type u) where
  /-- The lines, sets of points. -/
  lines : Set (Set P)
  /-- I1: two distinct points lie on exactly one line. -/
  i1 : AxiomI1 lines
  /-- I2: each line holds two distinct points. -/
  i2 : AxiomI2 lines
  /-- I3: there are three distinct points that are not collinear. -/
  i3 : AxiomI3 lines

namespace IncidenceGeometry

variable (G : IncidenceGeometry P)

/-- The lines of an incidence geometry are a model of the incidence axioms. -/
theorem isModel : IsModel (incidenceAxioms P) G.lines :=
  (isModel_incidenceAxioms_iff _).2 ⟨G.i1, G.i2, G.i3⟩

/-- A set of points is collinear when one line holds it. -/
def Collinear (S : Set P) : Prop := ∃ l ∈ G.lines, S ⊆ l

/-- The line `AB`: the points of the lines that hold `A` and `B`. For `A ≠ B` this is the one
line through `A` and `B`. -/
def line (A B : P) : Set P := {X | ∃ l ∈ G.lines, A ∈ l ∧ B ∈ l ∧ X ∈ l}

/-- Two lines are parallel when they have no common point. -/
def Parallel (l m : Set P) : Prop := l ∈ G.lines ∧ m ∈ G.lines ∧ Disjoint l m

/-- Playfair's axiom: for each line `l` and each point `A` not on `l`, there is at most one line
through `A` that is parallel to `l`. -/
@[book "def:hax-playfair"]
def Playfair : Prop :=
  ∀ l ∈ G.lines, ∀ A ∉ l, ∀ m m' : Set P, A ∈ m → A ∈ m' → G.Parallel l m → G.Parallel l m' →
    m = m'

/-- There are no parallels: no two lines are parallel. -/
def NoParallels : Prop := ∀ l m : Set P, ¬ G.Parallel l m

/-- Through a point off a line there is exactly one parallel. -/
def UniqueParallels : Prop := ∀ l ∈ G.lines, ∀ A ∉ l, ∃! m : Set P, A ∈ m ∧ G.Parallel l m

/-- Through some point off some line there are at least two parallels. -/
def TwoParallels : Prop :=
  ∃ l ∈ G.lines, ∃ A ∉ l, ∃ m m' : Set P, m ≠ m' ∧ A ∈ m ∧ A ∈ m' ∧ G.Parallel l m ∧
    G.Parallel l m'

/-- An affine plane is an incidence geometry in which, for each line and each point not on it,
exactly one line through the point is parallel to the line. -/
def IsAffinePlane : Prop := G.UniqueParallels

/-- A finite affine plane is an affine plane with finitely many points. -/
@[book "def:hax-affine-plane"]
def IsFiniteAffinePlane : Prop := G.IsAffinePlane ∧ Finite P

/-- Each incidence geometry has a line and a point that is not on it. -/
theorem exists_line_not_mem : ∃ l ∈ G.lines, ∃ A, A ∉ l := by
  obtain ⟨A, B, C, hAB, -, -, h⟩ := G.i3
  obtain ⟨l, ⟨hl, hA, hB⟩, -⟩ := G.i1 A B hAB
  exact ⟨l, hl, C, fun hC => h l hl ⟨hA, hB, hC⟩⟩

theorem not_noParallels_of_uniqueParallels (h : G.UniqueParallels) : ¬ G.NoParallels := by
  obtain ⟨l, hl, A, hA⟩ := G.exists_line_not_mem
  obtain ⟨m, ⟨-, hm⟩, -⟩ := h l hl A hA
  exact fun h' => h' l m hm

theorem not_twoParallels_of_uniqueParallels (h : G.UniqueParallels) : ¬ G.TwoParallels := by
  rintro ⟨l, hl, A, hA, m, m', hne, hm, hm', hp, hp'⟩
  exact hne ((h l hl A hA).unique ⟨hm, hp⟩ ⟨hm', hp'⟩)

theorem not_noParallels_of_twoParallels (h : G.TwoParallels) : ¬ G.NoParallels := by
  obtain ⟨l, -, -, -, m, -, -, -, -, hp, -⟩ := h
  exact fun h' => h' l m hp

end IncidenceGeometry

/-! ### Finite models -/

section ListModels

variable {n k : ℕ}

/-- The lines on `Fin n` given by the lists `L i`. -/
def listLines (L : Fin k → List (Fin n)) : Set (Set (Fin n)) := Set.range fun i => {x | x ∈ L i}

/-- The incidence geometry on `Fin n` with the lines `L i`, from checks of I1, I2 and I3. -/
def listGeometry (L : Fin k → List (Fin n))
    (h₁ : ∀ A B : Fin n, A ≠ B → ∃ i, A ∈ L i ∧ B ∈ L i)
    (h₂ : ∀ (A B : Fin n) i j, A ≠ B → A ∈ L i → B ∈ L i → A ∈ L j → B ∈ L j → i = j)
    (h₃ : ∀ i, ∃ A B : Fin n, A ≠ B ∧ A ∈ L i ∧ B ∈ L i)
    (h₄ : ∃ A B C : Fin n, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ∀ i, ¬ (A ∈ L i ∧ B ∈ L i ∧ C ∈ L i)) :
    IncidenceGeometry (Fin n) where
  lines := listLines L
  i1 := by
    intro A B hAB
    obtain ⟨i, hA, hB⟩ := h₁ A B hAB
    refine ⟨{x | x ∈ L i}, ⟨⟨i, rfl⟩, hA, hB⟩, ?_⟩
    rintro l ⟨⟨j, rfl⟩, hA', hB'⟩
    rw [h₂ A B j i hAB hA' hB' hA hB]
  i2 := by
    rintro l ⟨i, rfl⟩
    exact h₃ i
  i3 := by
    obtain ⟨A, B, C, hAB, hAC, hBC, h⟩ := h₄
    refine ⟨A, B, C, hAB, hAC, hBC, ?_⟩
    rintro l ⟨i, rfl⟩
    exact h i

variable {L : Fin k → List (Fin n)}

theorem noParallels_of_lines_eq (G : IncidenceGeometry (Fin n)) (hG : G.lines = listLines L)
    (h : ∀ i j, ∃ x, x ∈ L i ∧ x ∈ L j) : G.NoParallels := by
  rintro l m ⟨hl, hm, hd⟩
  rw [hG] at hl hm
  obtain ⟨i, rfl⟩ := hl
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨x, hi, hj⟩ := h i j
  exact Set.disjoint_left.1 hd hi hj

theorem uniqueParallels_of_lines_eq (G : IncidenceGeometry (Fin n))
    (hG : G.lines = listLines L)
    (h : ∀ i (A : Fin n), A ∉ L i → ∃ j, A ∈ L j ∧ (∀ x, ¬ (x ∈ L i ∧ x ∈ L j)) ∧
      ∀ j' x, A ∈ L j' → (∀ y, ¬ (y ∈ L i ∧ y ∈ L j')) → (x ∈ L j' ↔ x ∈ L j)) :
    G.UniqueParallels := by
  have hmem : ∀ t, {x | x ∈ L t} ∈ G.lines := fun t => by
    rw [hG]
    exact ⟨t, rfl⟩
  intro l hl A hA
  rw [hG] at hl
  obtain ⟨i, rfl⟩ := hl
  obtain ⟨j, hAj, hd, hu⟩ := h i A hA
  refine ⟨{x | x ∈ L j}, ⟨hAj, hmem i, hmem j,
    Set.disjoint_left.2 fun ⦃y⦄ hi hj => hd y ⟨hi, hj⟩⟩, ?_⟩
  rintro m ⟨hAm, -, hm, hd'⟩
  rw [hG] at hm
  obtain ⟨j', rfl⟩ := hm
  ext x
  exact hu j' x hAm (fun y hy => Set.disjoint_left.1 hd' hy.1 hy.2)

theorem twoParallels_of_lines_eq (G : IncidenceGeometry (Fin n)) (hG : G.lines = listLines L)
    (h : ∃ (i j j' : Fin k) (A : Fin n), A ∉ L i ∧ A ∈ L j ∧ A ∈ L j' ∧ (∃ x, x ∈ L j ∧ x ∉ L j') ∧
      (∀ x, ¬ (x ∈ L i ∧ x ∈ L j)) ∧ ∀ x, ¬ (x ∈ L i ∧ x ∈ L j')) :
    G.TwoParallels := by
  have hmem : ∀ t, {x | x ∈ L t} ∈ G.lines := fun t => by
    rw [hG]
    exact ⟨t, rfl⟩
  obtain ⟨i, j, j', A, hA, hj, hj', ⟨x, hx, hx'⟩, hd, hd'⟩ := h
  refine ⟨{x | x ∈ L i}, hmem i, A, hA, {x | x ∈ L j}, {x | x ∈ L j'}, fun he => hx' ?_, hj, hj',
    ⟨hmem i, hmem j, Set.disjoint_left.2 fun ⦃y⦄ hi hj => hd y ⟨hi, hj⟩⟩,
    ⟨hmem i, hmem j', Set.disjoint_left.2 fun ⦃y⦄ hi hj => hd' y ⟨hi, hj⟩⟩⟩
  have hx₂ : x ∈ {x | x ∈ L j} := hx
  rw [he] at hx₂
  exact hx₂

end ListModels

/-- The seven lines of the Fano plane. -/
def fanoLine : Fin 7 → List (Fin 7) :=
  ![[0, 1, 4], [0, 2, 5], [0, 3, 6], [1, 2, 6], [2, 3, 4], [1, 3, 5], [4, 5, 6]]

set_option synthInstance.maxSize 2048 in
/-- The Fano plane: the points `0, …, 6` and the seven lines `fanoLine i`. -/
def fanoPlane : IncidenceGeometry (Fin 7) :=
  listGeometry fanoLine (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨0, 1, 2, by decide +kernel⟩

/-- **Proposition (the Fano plane has no parallels).** In the Fano plane any two lines meet. -/
@[book "prop:hax-fano-no-parallels"]
theorem fano_lines_meet : ∀ l ∈ fanoPlane.lines, ∀ m ∈ fanoPlane.lines, (l ∩ m).Nonempty := by
  have h : ∀ i j : Fin 7, ∃ x, x ∈ fanoLine i ∧ x ∈ fanoLine j := by decide +kernel
  rintro l ⟨i, rfl⟩ m ⟨j, rfl⟩
  obtain ⟨x, hi, hj⟩ := h i j
  exact ⟨x, hi, hj⟩

theorem fanoPlane_noParallels : fanoPlane.NoParallels :=
  noParallels_of_lines_eq (L := fanoLine) _ rfl (by decide +kernel)

/-- The six lines of the four-point model: all pairs of points. -/
def fourPointLine : Fin 6 → List (Fin 4) := ![[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]

set_option synthInstance.maxSize 2048 in
/-- The four-point model: four points, and each pair of points is a line. -/
def fourPoint : IncidenceGeometry (Fin 4) :=
  listGeometry fourPointLine (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨0, 1, 2, by decide +kernel⟩

set_option synthInstance.maxSize 2048 in
theorem fourPoint_uniqueParallels : fourPoint.UniqueParallels :=
  uniqueParallels_of_lines_eq (L := fourPointLine) _ rfl (by decide +kernel)

/-- The ten lines of the five-point model: all pairs of points. -/
def fivePointLine : Fin 10 → List (Fin 5) :=
  ![[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]

set_option synthInstance.maxSize 2048 in
/-- The five-point model: five points, and each pair of points is a line. -/
def fivePoint : IncidenceGeometry (Fin 5) :=
  listGeometry fivePointLine (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨0, 1, 2, by decide +kernel⟩

theorem fivePoint_twoParallels : fivePoint.TwoParallels :=
  twoParallels_of_lines_eq (L := fivePointLine) _ rfl ⟨0, 7, 8, 2, by decide +kernel⟩

/-- **Proposition (parallels and the incidence axioms).** Each of the three statements (a) there
are no parallels, (b) through a point off a line there is exactly one parallel, and (c) through
some point off some line there are at least two parallels, is independent of I1, I2 and I3: it
holds in some incidence geometry and fails in another one. The Fano plane, the four-point model
and the five-point model are the witnesses. -/
@[book "prop:hax-parallels-independent"]
theorem hax_parallels_independent :
    ((∃ (P : Type) (G : IncidenceGeometry P), G.NoParallels) ∧
        ∃ (P : Type) (G : IncidenceGeometry P), ¬ G.NoParallels) ∧
      ((∃ (P : Type) (G : IncidenceGeometry P), G.UniqueParallels) ∧
        ∃ (P : Type) (G : IncidenceGeometry P), ¬ G.UniqueParallels) ∧
      ((∃ (P : Type) (G : IncidenceGeometry P), G.TwoParallels) ∧
        ∃ (P : Type) (G : IncidenceGeometry P), ¬ G.TwoParallels) :=
  ⟨⟨⟨_, _, fanoPlane_noParallels⟩,
      ⟨_, _, fourPoint.not_noParallels_of_uniqueParallels fourPoint_uniqueParallels⟩⟩,
    ⟨⟨_, _, fourPoint_uniqueParallels⟩,
      ⟨_, _, fun h => fanoPlane.not_noParallels_of_uniqueParallels h fanoPlane_noParallels⟩⟩,
    ⟨⟨_, _, fivePoint_twoParallels⟩,
      ⟨_, _, fun h => fanoPlane.not_noParallels_of_twoParallels h fanoPlane_noParallels⟩⟩⟩

/-! ### Order -/

/-- The segment `AB`: the set that holds `A`, `B` and all points between `A` and `B`. The ray
from `A` through `B` is `IncidenceGeometry.Ray`. -/
@[book "def:hax-segment"]
def Seg (Bet : P → P → P → Prop) (A B : P) : Set P := {X | X = A ∨ X = B ∨ Bet A X B}

/-- Two points are on the same side of `l` when neither is on `l` and the segment between them
does not meet `l`. -/
def SameSide (Bet : P → P → P → Prop) (l : Set P) (A B : P) : Prop :=
  A ∉ l ∧ B ∉ l ∧ Disjoint (Seg Bet A B) l

/-- Two points are on opposite sides of `l` when neither is on `l` and the segment between them
meets `l`. -/
def OppositeSides (Bet : P → P → P → Prop) (l : Set P) (A B : P) : Prop :=
  A ∉ l ∧ B ∉ l ∧ (Seg Bet A B ∩ l).Nonempty

/-- The side of the line `l` that holds the point `A`: the points on the same side of `l` as `A`.
The two sides of `l` are the sides of two points on opposite sides of `l`. -/
@[book "def:hax-side"]
def Side (Bet : P → P → P → Prop) (l : Set P) (A : P) : Set P := {B | SameSide Bet l A B}

namespace IncidenceGeometry

variable (G : IncidenceGeometry P)

/-- The ray from `A` through `B`: the points `X` of the line `AB` such that `A` is not between
`X` and `B`. Its vertex is `A`. -/
def Ray (Bet : P → P → P → Prop) (A B : P) : Set P := {X | X ∈ G.line A B ∧ ¬ Bet X A B}

/-- Pasch's axiom B4: let `ABC` be a triangle and `l` a line that passes through none of `A`,
`B`, `C`. If `l` meets the segment `AB`, then `l` also meets the segment `AC` or the segment
`BC`. As `l` misses the corners, to meet a side is to hold a point between its ends. -/
@[book "def:hax-pasch"]
def Pasch (Bet : P → P → P → Prop) : Prop :=
  ∀ A B C : P, ¬ G.Collinear {A, B, C} → ∀ l ∈ G.lines, A ∉ l → B ∉ l → C ∉ l →
    (∃ D ∈ l, Bet A D B) → (∃ D ∈ l, Bet A D C) ∨ ∃ D ∈ l, Bet B D C

/-- The axioms of order for a relation `Bet A B C`, "`B` is between `A` and `C`". B1: then `A`,
`B`, `C` are three distinct collinear points, and `B` is also between `C` and `A`. B2: for two
distinct points `A`, `B` there is a point `C` with `B` between `A` and `C`. B3: of three distinct
points of one line, exactly one is between the other two. B4: Pasch's axiom. -/
@[book "def:hax-betweenness"]
structure OrderAxioms (Bet : P → P → P → Prop) : Prop where
  b1 : ∀ A B C, Bet A B C → A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ G.Collinear {A, B, C} ∧ Bet C B A
  b2 : ∀ A B, A ≠ B → ∃ C, Bet A B C
  b3 : ∀ A B C, A ≠ B → A ≠ C → B ≠ C → G.Collinear {A, B, C} →
    (Bet B A C ∨ Bet A B C ∨ Bet A C B) ∧ ¬ (Bet B A C ∧ Bet A B C) ∧
      ¬ (Bet B A C ∧ Bet A C B) ∧ ¬ (Bet A B C ∧ Bet A C B)
  b4 : G.Pasch Bet

/-! ### Congruence -/

/-- The axioms of congruence for a betweenness `Bet`, a congruence of segments `CongS A B C D`
(`AB ≅ CD`) and a congruence of angles `CongA A B C D E F` (`∠ABC ≅ ∠DEF`).

- C1: for each segment `AB` and each ray from `C` through `E`, there is exactly one point
  `D ≠ C` on the ray with `AB ≅ CD`.
- C2: congruence of segments is an equivalence relation.
- C3: if `B` is between `A` and `C`, `E` between `D` and `F`, `AB ≅ DE` and `BC ≅ EF`, then
  `AC ≅ DF`.
- C4: for an angle `∠BAC`, the ray from `D` through `E` and the side of the line `DE` that holds
  a point `X`, there is exactly one ray from `D` on that side, through a point `F`, with
  `∠EDF ≅ ∠BAC`.
- C5: congruence of angles is an equivalence relation.
- C6 (SAS): if `AB ≅ DE`, `AC ≅ DF` and `∠BAC ≅ ∠EDF`, then `BC ≅ EF`, `∠ABC ≅ ∠DEF` and
  `∠ACB ≅ ∠DFE`.

An angle of the book is a pair of rays, and here it is given by three points. The two fields
`angle_swap` and `angle_ray` say that `∠BAC` is the same angle as `∠CAB` and as `∠B'AC'` for
other points `B'`, `C'` of its rays. -/
@[book "def:hax-congruence"]
structure CongruenceAxioms (Bet : P → P → P → Prop) (CongS : P → P → P → P → Prop)
    (CongA : P → P → P → P → P → P → Prop) : Prop where
  c1 : ∀ A B C E, A ≠ B → C ≠ E → ∃! D, D ≠ C ∧ D ∈ G.Ray Bet C E ∧ CongS A B C D
  c2 : Equivalence fun s t : P × P => CongS s.1 s.2 t.1 t.2
  c3 : ∀ A B C D E F, Bet A B C → Bet D E F → CongS A B D E → CongS B C E F → CongS A C D F
  c4 : ∀ A B C D E X, ¬ G.Collinear {B, A, C} → D ≠ E → X ∉ G.line D E →
    ∃ F ∈ Side Bet (G.line D E) X, CongA E D F B A C ∧
      ∀ F' ∈ Side Bet (G.line D E) X, CongA E D F' B A C → G.Ray Bet D F' = G.Ray Bet D F
  c5 : Equivalence fun s t : P × P × P => CongA s.1 s.2.1 s.2.2 t.1 t.2.1 t.2.2
  c6 : ∀ A B C D E F, ¬ G.Collinear {A, B, C} → ¬ G.Collinear {D, E, F} → CongS A B D E →
    CongS A C D F → CongA B A C E D F → CongS B C E F ∧ CongA A B C D E F ∧ CongA A C B D F E
  angle_swap : ∀ A B C, CongA B A C C A B
  angle_ray : ∀ A B C B' C', B ≠ A → C ≠ A → B' ≠ A → C' ≠ A → B' ∈ G.Ray Bet A B →
    C' ∈ G.Ray Bet A C → CongA B A C B' A C'

end IncidenceGeometry

/-- A Hilbert plane is an incidence geometry with a relation of betweenness and two relations of
congruence that satisfy the axioms I1 to I3, B1 to B4 and C1 to C6. -/
@[book "def:hax-hilbert-plane"]
structure HilbertPlane (P : Type u) extends IncidenceGeometry P where
  /-- `Bet A B C`: the point `B` is between `A` and `C`. -/
  Bet : P → P → P → Prop
  /-- `CongS A B C D`: the segments `AB` and `CD` are congruent. -/
  CongS : P → P → P → P → Prop
  /-- `CongA A B C D E F`: the angles `∠ABC` and `∠DEF` are congruent. -/
  CongA : P → P → P → P → P → P → Prop
  /-- The axioms of order B1 to B4. -/
  order : IncidenceGeometry.OrderAxioms ⟨lines, i1, i2, i3⟩ Bet
  /-- The axioms of congruence C1 to C6. -/
  congr : IncidenceGeometry.CongruenceAxioms ⟨lines, i1, i2, i3⟩ Bet CongS CongA

namespace HilbertPlane

variable (H : HilbertPlane P)

/-- **Theorem (isosceles triangles).** In a triangle `ABC` with `AB ≅ AC`, the angles at `B` and
`C` are congruent. -/
@[book "thm:hax-isosceles"]
theorem isosceles {A B C : P} (h : ¬ H.Collinear {A, B, C}) (hAB : H.CongS A B A C) :
    H.CongA A B C A C B := by
  have h' : ¬ H.Collinear {A, C, B} := by rwa [Set.pair_comm C B]
  have hAC : H.CongS A C A B := H.congr.c2.symm (x := (A, B)) (y := (A, C)) hAB
  exact (H.congr.c6 A B C A C B h h' hAB hAC (H.congr.angle_swap A B C)).2.1

/-- The angle `∠ABC` is a right angle: it is the angle of a triangle, and it is congruent to its
supplement `∠CBD`, where `B` is between `A` and `D`. -/
def RightAngle (A B C : P) : Prop :=
  ¬ H.Collinear {A, B, C} ∧ ∃ D, H.Bet A B D ∧ H.CongA A B C C B D

/-- The axiom of Archimedes: for two segments `AB` and `CD`, there is a natural number `n` such
that `n` segments congruent to `CD`, laid off one after another on the ray from `A` through `B`,
end at a point beyond `B`. The segments are `X i X (i + 1)` with `X 0 = A`. -/
@[book "def:hax-archimedes"]
def Archimedes : Prop :=
  ∀ A B C D : P, A ≠ B → C ≠ D → ∃ (n : ℕ) (X : ℕ → P), X 0 = A ∧
    (∀ i < n, X (i + 1) ≠ A ∧ X (i + 1) ∈ H.Ray H.Bet A B ∧ H.CongS (X i) (X (i + 1)) C D) ∧
    (∀ i, i + 1 < n → H.Bet (X i) (X (i + 1)) (X (i + 2))) ∧ H.Bet A B (X n)

/-- A Saccheri quadrilateral `ABCD`: the angles `∠DAB` and `∠ABC` are right angles, `AD ≅ BC`,
and `C` and `D` are on the same side of the line `AB`. The base is `AB` and the summit is
`CD`. -/
@[book "def:hax-saccheri"]
def Saccheri (A B C D : P) : Prop :=
  H.RightAngle D A B ∧ H.RightAngle A B C ∧ H.CongS A D B C ∧ SameSide H.Bet (H.line A B) C D

end HilbertPlane

end Math3.G2
