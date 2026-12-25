/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Logic.Equiv.Fintype
import Math3.G7.Ch02Projective

/-!
# G7 Chapter 11: Cubic surfaces

The statements of Chapter 11 of G7 Algebraic Varieties. A cubic surface is given by its form `F`
in four variables. A line of `ℙ³` is a subspace of dimension `2` of `k⁴` and a plane is one of
dimension `3`, and a subspace lies in the surface if `F` vanishes on it.

For the configuration of the 27 lines, the lines are numbered by `Fin 27` in the notation of
Schläfli: the number `i` is `a_{i+1}`, the number `6 + i` is `b_{i+1}`, and the number `12 + m` is
`c_ij` for the `m`-th pair `i < j` of `{0, …, 5}` in the lexicographic order. The table of
meetings is the one of the book, and the statements here are the finite checks about it. That it
is the table of the lines of a smooth cubic surface is not stated.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial

section Surface

variable {k : Type*} [Field k]

/-- A cubic surface `V(F) ⊆ ℙ³`, given by a form `F ≠ 0` of degree `3` in four variables. It is a
smooth cubic surface if `F` and its four partial derivatives have no common zero in `ℙ³`; this is
`CubsSmooth F`. -/
@[book "def:cubs-surface"]
def CubsSurface (F : MvPolynomial (Fin 4) k) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 3

/-- A smooth cubic surface: `F` and its partial derivatives have no common zero `v ≠ 0`. -/
def CubsSmooth (F : MvPolynomial (Fin 4) k) : Prop :=
  CubsSurface F ∧ ∀ v : Fin 4 → k, v ≠ 0 → eval v F = 0 → ∃ i, eval v (pderiv i F) ≠ 0

/-- The subspace `L` of `k⁴` lies in the surface `V(F)`. -/
def CubsIn (F : MvPolynomial (Fin 4) k) (L : Submodule k (Fin 4 → k)) : Prop :=
  ∀ v ∈ L, eval v F = 0

/-- An Eckardt point of a smooth cubic surface `S = V(F)`: a point through which three lines of
`S` pass.

In Lean: the lines are three different subspaces of dimension `2` of `k⁴` that contain `p` and lie
in `S`. -/
@[book "def:cubs-eckardt"]
def CubsEckardt (F : MvPolynomial (Fin 4) k) (p : PvarSpace k 3) : Prop :=
  ∃ L : Fin 3 → Submodule k (Fin 4 → k), Function.Injective L ∧
    ∀ i, Module.finrank k (L i) = 2 ∧ p.rep ∈ L i ∧ CubsIn F (L i)

/-- A tritangent plane of a smooth cubic surface `S = V(F)`: a plane that cuts `S` in three lines.

In Lean: the plane `H` is a subspace of dimension `3` of `k⁴`, and the points of `H` on `S` are the
points of three different lines in `H`. -/
@[book "def:cubs-tritangent"]
def CubsTritangent (F : MvPolynomial (Fin 4) k) (H : Submodule k (Fin 4 → k)) : Prop :=
  Module.finrank k H = 3 ∧ ∃ L : Fin 3 → Submodule k (Fin 4 → k), Function.Injective L ∧
    (∀ i, Module.finrank k (L i) = 2 ∧ L i ≤ H) ∧ ∀ v ∈ H, eval v F = 0 ↔ ∃ i, v ∈ L i

/-- Six points in general position for cubics: no three of them lie on a line, and not all six
lie on a conic.

In Lean: no three on a line is `PvarGeneralPosition`, which also makes the points different, and a
conic is the zero set of a nonzero form of degree `2`. -/
@[book "def:cubs-general"]
def CubsGeneral (p : Fin 6 → PvarSpace k 2) : Prop :=
  PvarGeneralPosition p ∧
    ¬ ∃ Q : MvPolynomial (Fin 3) k, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧ ∀ i, eval (p i).rep Q = 0

/-- The Clebsch diagonal surface in `ℙ⁴`: the points with `x₀ + ⋯ + x₄ = 0` and
`x₀³ + ⋯ + x₄³ = 0`.

In Lean: the condition `char k ≠ 3, 5` is not part of the definition. -/
@[book "def:cubs-clebsch"]
def cubsClebsch : Set (PvarSpace k 4) :=
  {p | ∑ i, p.rep i = 0 ∧ ∑ i, p.rep i ^ 3 = 0}

end Surface

/-- The three kinds of lines `a_i`, `b_i` and `c_ij`, with the numbers `0, …, 5` for `1, …, 6`. -/
inductive CubsKind
  | a (i : Fin 6)
  | b (i : Fin 6)
  | c (i j : Fin 6)

/-- The pair `i < j` of the line `c_ij` with the number `12 + m`. -/
def cubsPair (m : Fin 15) : Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)] m

/-- The name of the line with the number `x`. -/
def cubsKind (x : Fin 27) : CubsKind :=
  if h : x.val < 6 then .a ⟨x, h⟩
  else if h' : x.val < 12 then .b ⟨x.val - 6, by omega⟩
  else
    have hx := x.isLt
    .c (cubsPair ⟨x.val - 12, by omega⟩).1 (cubsPair ⟨x.val - 12, by omega⟩).2

/-- The line `a_i`. -/
def cubsA (i : Fin 6) : Fin 27 := ⟨i.val, by have := i.isLt; omega⟩

/-- The line `b_i`. -/
def cubsB (i : Fin 6) : Fin 27 := ⟨6 + i.val, by have := i.isLt; omega⟩

/-- The table of meetings of the names: `a_i` and `b_j` meet for `i ≠ j`, `a_i` and `c_jk` meet
for `i ∈ {j, k}`, and so do `b_i` and `c_jk`, and `c_ij` and `c_kl` meet if `i, j, k, l` are four
different numbers. -/
def cubsMeetKind : CubsKind → CubsKind → Bool
  | .a i, .b j => i ≠ j
  | .b j, .a i => i ≠ j
  | .a i, .c j l => i = j || i = l
  | .c j l, .a i => i = j || i = l
  | .b i, .c j l => i = j || i = l
  | .c j l, .b i => i = j || i = l
  | .c i j, .c k l => i ≠ k && i ≠ l && j ≠ k && j ≠ l
  | _, _ => false

/-- The configuration of the 27 lines: `cubsMeet x y` says that the lines `x` and `y` meet. -/
def cubsMeet (x y : Fin 27) : Bool :=
  cubsMeetKind (cubsKind x) (cubsKind y)

/-- The class `(d; m₁, …, m₆)` of a line: `a_i = (0; -e_i)`, `b_j = (2; e - e_j)` and
`c_ij = (1; e_i + e_j)`. -/
def cubsClass (x : Fin 27) : ℤ × (Fin 6 → ℤ) :=
  match cubsKind x with
  | .a i => (0, fun t => if t = i then -1 else 0)
  | .b j => (2, fun t => if t = j then 0 else 1)
  | .c i j => (1, fun t => if t = i ∨ t = j then 1 else 0)

/-- The product `(d; m) · (d'; m') = d d' - ∑ mᵢ m'ᵢ` of two classes. -/
def cubsDot (v w : ℤ × (Fin 6 → ℤ)) : ℤ :=
  v.1 * w.1 - ∑ t, v.2 t * w.2 t

/-- Which lines meet: two different lines meet exactly in the cases of the table `cubsMeet`.

In Lean: the computation of the proof, that the products of the classes are `1` in the cases of the
table and `0` in the other cases.

Partial: The claims that these are the classes of the lines of a smooth cubic surface, and that two
lines meet exactly when the product is `1`, are left out. -/
theorem cubs_meeting : ∀ x y : Fin 27, x ≠ y →
    (cubsMeet x y = true → cubsDot (cubsClass x) (cubsClass y) = 1) ∧
      (cubsMeet x y = false → cubsDot (cubsClass x) (cubsClass y) = 0) := by
  decide +kernel

/-- The numbers of the configuration: there are `45` tritangent planes and `216` pairs of skew
lines.

In Lean: for the configuration `cubsMeet`, a tritangent plane is counted as a set `x < y < z` of
three lines that meet each other, and a pair of skew lines as a pair `x < y` of lines that do not
meet.

Partial: The claim that these are the tritangent planes and the pairs of skew lines of a smooth
cubic surface, and the `72` sets of six skew lines, are left out. -/
theorem cubs_numbers :
    ((Finset.univ : Finset (Fin 27 × Fin 27 × Fin 27)).filter fun z =>
        z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ cubsMeet z.1 z.2.1 = true ∧ cubsMeet z.1 z.2.2 = true ∧
          cubsMeet z.2.1 z.2.2 = true).card = 45 ∧
      ((Finset.univ : Finset (Fin 27 × Fin 27)).filter fun z =>
        z.1 < z.2 ∧ cubsMeet z.1 z.2 = false).card = 216 := by
  decide +kernel

/-- A symmetry of the configuration: a permutation of the 27 lines that sends lines that meet to
lines that meet, and skew lines to skew lines. -/
def CubsSymmetry (σ : Equiv.Perm (Fin 27)) : Prop :=
  ∀ x y, cubsMeet (σ x) (σ y) = cubsMeet x y

/-- The map `s` on the classes: with `t = d - m₁ - m₂ - m₃`,
`s(d; m) = (d + t; m₁ + t, m₂ + t, m₃ + t, m₄, m₅, m₆)`. -/
def cubsReflect (v : ℤ × (Fin 6 → ℤ)) : ℤ × (Fin 6 → ℤ) :=
  let t := v.1 - v.2 0 - v.2 1 - v.2 2
  (v.1 + t, fun i => if i.val < 3 then v.2 i + t else v.2 i)

/-- The symmetry `s`, which exchanges the lines of the six pairs `a₁, c₂₃`, `a₂, c₁₃`, `a₃, c₁₂`,
`b₄, c₅₆`, `b₅, c₄₆` and `b₆, c₄₅` and fixes the other `15` lines. -/
def cubsS : Equiv.Perm (Fin 27) :=
  Equiv.swap 0 17 * Equiv.swap 1 13 * Equiv.swap 2 12 * Equiv.swap 9 26 * Equiv.swap 10 25 *
    Equiv.swap 11 24

theorem cubsS_class : ∀ x : Fin 27, cubsClass (cubsS x) = cubsReflect (cubsClass x) := by
  decide +kernel

theorem cubsS_symmetry : CubsSymmetry cubsS := by
  unfold CubsSymmetry
  decide +kernel

/-- A line that is not an `a_i` is determined by the lines `a_i` that it meets. -/
theorem cubs_eq_of_meet_a : ∀ x y : Fin 27,
    (∀ i : Fin 6, cubsMeet (cubsA i) x = cubsMeet (cubsA i) y) →
      x = y ∨ (x.val < 6 ∧ y.val < 6) := by
  decide +kernel

/-- The symmetries of the 27 lines.
1. The map `s` gives a symmetry, which exchanges the lines of six pairs and fixes the other `15`
   lines.
2. For two sixes with an order of their lines, at most one symmetry sends the first to the second.

In Lean: part 1 is `cubsS_symmetry`, with `cubsS_class` for its action `s` on the classes. Part 2 is
the uniqueness for the first six `a₁, …, a₆`.

Partial: The existence in part 2, the uniqueness for the other sixes, and part 3 (the `51840`
symmetries and the `72` sixes) are left out. -/
theorem cubs_group : CubsSymmetry cubsS ∧
    ∀ σ τ : Equiv.Perm (Fin 27), CubsSymmetry σ → CubsSymmetry τ →
      (∀ i, σ (cubsA i) = τ (cubsA i)) → σ = τ := by
  refine ⟨cubsS_symmetry, fun σ τ hσ hτ h => ?_⟩
  have hρ : ∀ i, (τ.symm * σ) (cubsA i) = cubsA i := fun i => by
    rw [Equiv.Perm.mul_apply, h i, Equiv.symm_apply_apply]
  have hρs : CubsSymmetry (τ.symm * σ) := fun x y => by
    have := hτ (τ.symm (σ x)) (τ.symm (σ y))
    simp only [Equiv.apply_symm_apply] at this
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← this, hσ]
  suffices hid : ∀ x, (τ.symm * σ) x = x by
    ext x
    have := hid x
    rw [Equiv.Perm.mul_apply, Equiv.symm_apply_eq] at this
    rw [this]
  intro x
  by_cases hx : x.val < 6
  · have e : cubsA ⟨x.val, hx⟩ = x := Fin.ext rfl
    have := hρ ⟨x.val, hx⟩
    rwa [e] at this
  · have hm : ∀ i, cubsMeet (cubsA i) ((τ.symm * σ) x) = cubsMeet (cubsA i) x := fun i => by
      have := hρs (cubsA i) x
      rwa [hρ i] at this
    rcases cubs_eq_of_meet_a _ _ hm with h' | h'
    · exact h'
    · exact absurd h'.2 hx

/-- A set of lines that are skew to each other, given by an injective map `Fin 6 → Fin 27`. -/
def CubsSix (l : Fin 6 → Fin 27) : Prop :=
  Function.Injective l ∧ ∀ i j, i ≠ j → cubsMeet (l i) (l j) = false

/-- A double-six: a pair of sixes `l₁, …, l₆` and `l'₁, …, l'₆` such that `lᵢ` meets `l'_j`
exactly for `i ≠ j`.

In Lean: for the configuration `cubsMeet`, with the lines of the two sixes in an order. -/
@[book "def:cubs-double-six"]
def CubsDoubleSix (l l' : Fin 6 → Fin 27) : Prop :=
  CubsSix l ∧ CubsSix l' ∧ ∀ i j, cubsMeet (l i) (l' j) = true ↔ i ≠ j

theorem cubs_doubleSix_ab : CubsDoubleSix cubsA cubsB := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> decide +kernel

end Math3.G7
