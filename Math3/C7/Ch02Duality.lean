/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F4.Ch07Automation
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch05LinearProgramming
import Math3.C7.Ch02Polyhedra
import Math3.Core

/-!
# C7 Chapter 2: The theorem of Farkas and linear programming duality

This module states and proves the duality results of Chapter 2 of the volume C7.

* The three forms of the theorem of Farkas over any ordered field, and the rational forms with
  a rational solution or an integer certificate.
* The duality theorem for a linear program with rows `≤`, `=`, `≥` and unknowns that are
  nonnegative, free or nonpositive: weak duality, equal optima that are both attained, and
  infeasibility of the other program if one is unbounded.
* Complementary slackness.
* The valid inequalities of a nonempty polyhedron.

The theorem of Farkas is reduced to `Math3.F4.farkas`. The polyhedron `{x : Ax ≤ b}` is
`Math3.C4.Cvxs.polyhedron` and the kinds of rows are `Math3.C4.Lpsx.Rel`.

Not stated here:
* `thm:pldy-faces`, `cor:pldy-optimal-face`, `lem:pldy-dimension` and `thm:pldy-facets`: the
  description of the faces as the sets where some rows hold with equality, the dimension
  formula and the facet theorem need the theory of implicit equalities, which is not in
  Mathlib and is not built here.
* `lem:pldy-integer-farkas`: the proof by induction on the number of equations is not written
  in Lean yet.
* `thm:pldy-edmonds-giles` and `thm:pldy-tdi`: they rest on the minimal faces of
  `thm:pldy-faces` and on `lem:pldy-integer-farkas`, which are not proved here.
* `prop:pldy-tdi-cones`: it needs integer generators of the cones of the minimal faces, which
  are not built here.
* `lem:pldy-ellipsoid-step`: the containment of the half ellipsoid and the formula for the
  volume are not written in Lean yet.
* `thm:pldy-ellipsoid`: it rests on `lem:pldy-ellipsoid-step`, which is not proved here.
* `thm:pldy-gls`: it is a claim about running time, and the library has no model of algorithms
  and their cost.
* `prop:pldy-loop-correct`: it speaks about the program `alg:pldy-cutting-loop`, and the
  program is checked by the Go tests.
* `alg:pldy-ellipsoid-method` and `alg:pldy-cutting-loop`: they are programs, not
  statements.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C7

open Set
open scoped Matrix

section Farkas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
  {n : ℕ}

/-- Weak duality for `Ax ≤ b`: for `y ≥ 0`, `(yA) x ≤ yb`. -/
theorem pldy_weak_le (A : Matrix ι (Fin n) K) (b : ι → K) {x : Fin n → K} {y : ι → K}
    (hx : A *ᵥ x ≤ b) (hy : 0 ≤ y) : (y ᵥ* A) ⬝ᵥ x ≤ y ⬝ᵥ b := by
  rw [← Matrix.dotProduct_mulVec]
  simp only [dotProduct]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy i)

/-- **Theorem (Farkas), form 2.** "Let `A` be a real matrix and `b` a real column. `Ax ≤ b`
has a solution `x` if and only if `yb ≥ 0` for each `y ≥ 0` with `yA = 0`."

In Lean: over any ordered field `K`, so in particular over `ℝ` as in the book, with rows
indexed by any finite type.

Partial: Forms 1 and 3 and the statement for rational data are left out here; they are
`pldy_farkas_eq`, `pldy_farkas_le_nonneg`, `pldy_farkas_eq_rat`, `pldy_farkas_le_rat` and
`pldy_farkas_le_nonneg_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_le (A : Matrix ι (Fin n) K) (b : ι → K) :
    (∃ x, A *ᵥ x ≤ b) ↔ ∀ y : ι → K, 0 ≤ y → y ᵥ* A = 0 → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx⟩ y hy hyA
    have h := pldy_weak_le A b hx hy
    rwa [hyA, zero_dotProduct] at h
  · intro h
    by_contra hne
    obtain ⟨l, hl0, hl1, hl2⟩ := (F4.farkas (fun i => A i) b ∅).1 (by
      rintro ⟨x, hx⟩
      exact hne ⟨x, fun i => (hx i).1⟩)
    have hlA : l ᵥ* A = 0 := by
      rw [Matrix.vecMul_eq_sum]
      exact hl1
    have hy := h l hl0 hlA
    rcases hl2 with hl2 | ⟨-, i, hi, -⟩
    · simp only [dotProduct] at hy
      linarith
    · exact (Set.notMem_empty i hi).elim

/-- **Theorem (Farkas), form 3.** "Let `A` be a real matrix and `b` a real column. `Ax ≤ b`
has a solution `x ≥ 0` if and only if `yb ≥ 0` for each `y ≥ 0` with `yA ≥ 0`."

In Lean: over any ordered field `K`, with rows indexed by any finite type.

Partial: Forms 1 and 2 and the statement for rational data are left out here; they are
`pldy_farkas_eq`, `pldy_farkas_le`, `pldy_farkas_eq_rat`, `pldy_farkas_le_rat` and
`pldy_farkas_le_nonneg_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_le_nonneg (A : Matrix ι (Fin n) K) (b : ι → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔ ∀ y : ι → K, 0 ≤ y → 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx0, hx⟩ y hy hyA
    have h1 := pldy_weak_le A b hx hy
    have h2 : 0 ≤ (y ᵥ* A) ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hyA j) (hx0 j)
    linarith
  · intro h
    by_contra hne
    obtain ⟨l, hl0, hl1, hl2⟩ := (F4.farkas
      (Sum.elim (fun i => A i) (fun j => -Pi.single j (1 : K))) (Sum.elim b 0) ∅).1 (by
        rintro ⟨x, hx⟩
        refine hne ⟨x, fun j => ?_, fun i => (hx (Sum.inl i)).1⟩
        have h1 := (hx (Sum.inr j)).1
        simp only [Sum.elim_inr, neg_dotProduct, single_dotProduct, one_mul,
          Pi.zero_apply] at h1
        change 0 ≤ x j
        linarith)
    have hcol : ∀ j, (l ∘ Sum.inl ᵥ* A) j = l (Sum.inr j) := by
      intro j
      have h1 := congrFun hl1 j
      simp [Fintype.sum_sum_type, Pi.single_apply, Finset.sum_apply] at h1
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply]
      linarith
    have hy := h (l ∘ Sum.inl) (fun i => hl0 _) (fun j => by rw [hcol j]; exact hl0 _)
    rcases hl2 with hl2 | ⟨-, i, hi, -⟩
    · simp [Fintype.sum_sum_type] at hl2
      simp only [dotProduct, Function.comp_apply] at hy
      linarith
    · exact (Set.notMem_empty i hi).elim

end Farkas

/-- The matrix `A` stacked over `-A`. -/
def pldyStack {K : Type*} [Neg K] {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) K) :
    Matrix (ι ⊕ ι) (Fin n) K :=
  Matrix.of fun r j => Sum.elim (fun i => A i j) (fun i => -A i j) r

section Farkas1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
  {n : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private lemma pldyStack_mulVec_inl (A : Matrix ι (Fin n) K) (x : Fin n → K) (i : ι) :
    (pldyStack A *ᵥ x) (Sum.inl i) = (A *ᵥ x) i :=
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private lemma pldyStack_mulVec_inr (A : Matrix ι (Fin n) K) (x : Fin n → K) (i : ι) :
    (pldyStack A *ᵥ x) (Sum.inr i) = -(A *ᵥ x) i := by
  simp only [pldyStack, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma pldyStack_vecMul (A : Matrix ι (Fin n) K) (u v : ι → K) :
    Sum.elim u v ᵥ* pldyStack A = (u - v) ᵥ* A := by
  ext j
  simp only [pldyStack, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Matrix.of_apply, Pi.sub_apply, sub_mul, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma pldy_elim_dot_elim_neg (u v b : ι → K) :
    Sum.elim u v ⬝ᵥ Sum.elim b (-b) = (u - v) ⬝ᵥ b := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Pi.sub_apply, sub_mul, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- **Theorem (Farkas), form 1.** "Let `A` be a real matrix and `b` a real column. `Ax = b`
has a solution `x ≥ 0` if and only if `yb ≥ 0` for each `y` with `yA ≥ 0`."

In Lean: over any ordered field `K`, with rows indexed by any finite type.

Partial: Forms 2 and 3 and the statement for rational data are left out here; they are
`pldy_farkas_le`, `pldy_farkas_le_nonneg`, `pldy_farkas_eq_rat`, `pldy_farkas_le_rat` and
`pldy_farkas_le_nonneg_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_eq (A : Matrix ι (Fin n) K) (b : ι → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∀ y : ι → K, 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx0, rfl⟩ y hyA
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hyA j) (hx0 j)
  · intro h
    obtain ⟨x, hx0, hx⟩ := (pldy_farkas_le_nonneg (pldyStack A) (Sum.elim b (-b))).2 (by
      intro y _ hyA
      obtain ⟨u, v, rfl⟩ : ∃ u v, y = Sum.elim u v :=
        ⟨_, _, (Sum.elim_comp_inl_inr y).symm⟩
      rw [pldyStack_vecMul] at hyA
      rw [pldy_elim_dot_elim_neg]
      exact h (u - v) hyA)
    refine ⟨x, hx0, funext fun i => le_antisymm ?_ ?_⟩
    · have h1 := hx (Sum.inl i)
      rw [pldyStack_mulVec_inl, Sum.elim_inl] at h1
      exact h1
    · have h1 := hx (Sum.inr i)
      rw [pldyStack_mulVec_inr, Sum.elim_inr, Pi.neg_apply] at h1
      linarith

end Farkas1

section Rational

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private lemma pldy_cast_mulVec (A : Matrix ι (Fin n) ℚ) (x : Fin n → ℚ) :
    A.map ((↑) : ℚ → ℝ) *ᵥ (fun j => (x j : ℝ)) = fun i => ((A *ᵥ x) i : ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma pldy_cast_vecMul (A : Matrix ι (Fin n) ℚ) (y : ι → ℚ) :
    (fun i => (y i : ℝ)) ᵥ* A.map ((↑) : ℚ → ℝ) = fun j => ((y ᵥ* A) j : ℝ) := by
  ext j
  simp [Matrix.vecMul, dotProduct]

private lemma pldy_cast_dot (y b : ι → ℚ) :
    (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) = ((y ⬝ᵥ b : ℚ) : ℝ) := by
  simp [dotProduct]

omit [Fintype ι] in
/-- A rational vector has a positive multiple with integer entries. -/
private lemma pldy_int_scale [Finite ι] (y : ι → ℚ) :
    ∃ D : ℚ, 0 < D ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = D * y i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ k, ((y k).den : ℚ), Finset.prod_pos fun k _ => Nat.cast_pos.2 (y k).den_pos,
    fun i => (y i).num * ∏ k ∈ Finset.univ.erase i, ((y k).den : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ((y k).den : ℚ)) (Finset.mem_univ i)]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private lemma pldy_scale_vecMul (A : Matrix ι (Fin n) ℚ) {y : ι → ℚ} {D : ℚ} {z : ι → ℤ}
    (hz : ∀ i, (z i : ℚ) = D * y i) (j : Fin n) :
    ((fun i => (z i : ℚ)) ᵥ* A) j = D * (y ᵥ* A) j := by
  simp only [Matrix.vecMul, dotProduct, hz, mul_assoc, Finset.mul_sum]

private lemma pldy_scale_dot (b : ι → ℚ) {y : ι → ℚ} {D : ℚ} {z : ι → ℤ}
    (hz : ∀ i, (z i : ℚ) = D * y i) :
    (fun i => (z i : ℚ)) ⬝ᵥ b = D * (y ⬝ᵥ b) := by
  simp only [dotProduct, hz, mul_assoc, Finset.mul_sum]

/-- **Theorem (Farkas), rational data, form 2.** "If `A` and `b` are rational and the system has
a solution, then it has a rational one. If it has no solution, then there is an integer vector
`y` that satisfies the conditions of its form and has `yb < 0`."

In Lean: for `Ax ≤ b` with rational `A` and `b`, a real solution gives a rational solution,
and if there is no real solution there is an integer `y ≥ 0` with `yA = 0` and `yb < 0`.

Partial: The three forms for real data and the rational data of forms 1 and 3 are left out here;
they are `pldy_farkas_eq`, `pldy_farkas_le`, `pldy_farkas_le_nonneg`, `pldy_farkas_eq_rat` and
`pldy_farkas_le_nonneg_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_le_rat (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    ((∃ x : Fin n → ℝ, A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) →
      ∃ x : Fin n → ℚ, A *ᵥ x ≤ b) ∧
    ((¬∃ x : Fin n → ℝ, A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) →
      ∃ y : ι → ℤ, 0 ≤ y ∧ (fun i => (y i : ℚ)) ᵥ* A = 0 ∧
        (fun i => (y i : ℚ)) ⬝ᵥ b < 0) := by
  constructor
  · intro hR
    refine (pldy_farkas_le A b).2 fun y hy hyA => ?_
    have h := (pldy_farkas_le _ _).1 hR (fun i => (y i : ℝ))
      (fun i => Rat.cast_nonneg.2 (hy i)) (by rw [pldy_cast_vecMul, hyA]; ext j; simp)
    rw [pldy_cast_dot] at h
    exact_mod_cast h
  · intro hR
    have hQ : ¬∃ x : Fin n → ℚ, A *ᵥ x ≤ b := by
      rintro ⟨x, hx⟩
      refine hR ⟨fun j => (x j : ℝ), ?_⟩
      rw [pldy_cast_mulVec]
      exact fun i => Rat.cast_le.2 (hx i)
    rw [pldy_farkas_le] at hQ
    push Not at hQ
    obtain ⟨y, hy0, hyA, hyb⟩ := hQ
    obtain ⟨D, hD, z, hz⟩ := pldy_int_scale y
    refine ⟨z, fun i => ?_, funext fun j => ?_, ?_⟩
    · have h1 : (0 : ℚ) ≤ z i := by rw [hz i]; exact mul_nonneg hD.le (hy0 i)
      exact_mod_cast h1
    · rw [pldy_scale_vecMul A hz j, hyA]
      simp
    · rw [pldy_scale_dot b hz]
      exact mul_neg_of_pos_of_neg hD hyb

/-- **Theorem (Farkas), rational data, form 3.** The rational form of form 3.

In Lean: for `Ax ≤ b`, `x ≥ 0` with rational `A` and `b`, a real solution gives a rational
solution, and if there is no real solution there is an integer `y ≥ 0` with `yA ≥ 0` and
`yb < 0`.

Partial: The three forms for real data and the rational data of forms 1 and 2 are left out here;
they are `pldy_farkas_eq`, `pldy_farkas_le`, `pldy_farkas_le_nonneg`, `pldy_farkas_eq_rat` and
`pldy_farkas_le_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_le_nonneg_rat (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    ((∃ x : Fin n → ℝ, 0 ≤ x ∧ A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) →
      ∃ x : Fin n → ℚ, 0 ≤ x ∧ A *ᵥ x ≤ b) ∧
    ((¬∃ x : Fin n → ℝ, 0 ≤ x ∧ A.map ((↑) : ℚ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) →
      ∃ y : ι → ℤ, 0 ≤ y ∧ 0 ≤ (fun i => (y i : ℚ)) ᵥ* A ∧
        (fun i => (y i : ℚ)) ⬝ᵥ b < 0) := by
  constructor
  · intro hR
    refine (pldy_farkas_le_nonneg A b).2 fun y hy hyA => ?_
    have h := (pldy_farkas_le_nonneg _ _).1 hR (fun i => (y i : ℝ))
      (fun i => Rat.cast_nonneg.2 (hy i))
      (by rw [pldy_cast_vecMul]; exact fun j => Rat.cast_nonneg.2 (hyA j))
    rw [pldy_cast_dot] at h
    exact_mod_cast h
  · intro hR
    have hQ : ¬∃ x : Fin n → ℚ, 0 ≤ x ∧ A *ᵥ x ≤ b := by
      rintro ⟨x, hx0, hx⟩
      refine hR ⟨fun j => (x j : ℝ), fun j => Rat.cast_nonneg.2 (hx0 j), ?_⟩
      rw [pldy_cast_mulVec]
      exact fun i => Rat.cast_le.2 (hx i)
    rw [pldy_farkas_le_nonneg] at hQ
    push Not at hQ
    obtain ⟨y, hy0, hyA, hyb⟩ := hQ
    obtain ⟨D, hD, z, hz⟩ := pldy_int_scale y
    refine ⟨z, fun i => ?_, fun j => ?_, ?_⟩
    · have h1 : (0 : ℚ) ≤ z i := by rw [hz i]; exact mul_nonneg hD.le (hy0 i)
      exact_mod_cast h1
    · rw [Pi.zero_apply, pldy_scale_vecMul A hz j]
      exact mul_nonneg hD.le (hyA j)
    · rw [pldy_scale_dot b hz]
      exact mul_neg_of_pos_of_neg hD hyb

/-- **Theorem (Farkas), rational data, form 1.** The rational form of form 1.

In Lean: for `Ax = b`, `x ≥ 0` with rational `A` and `b`, a real solution gives a rational
solution, and if there is no real solution there is an integer `y` with `yA ≥ 0` and
`yb < 0`.

Partial: The three forms for real data and the rational data of forms 2 and 3 are left out here;
they are `pldy_farkas_eq`, `pldy_farkas_le`, `pldy_farkas_le_nonneg`, `pldy_farkas_le_rat` and
`pldy_farkas_le_nonneg_rat`. -/
@[book "thm:pldy-farkas"]
theorem pldy_farkas_eq_rat (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    ((∃ x : Fin n → ℝ, 0 ≤ x ∧ A.map ((↑) : ℚ → ℝ) *ᵥ x = fun i => (b i : ℝ)) →
      ∃ x : Fin n → ℚ, 0 ≤ x ∧ A *ᵥ x = b) ∧
    ((¬∃ x : Fin n → ℝ, 0 ≤ x ∧ A.map ((↑) : ℚ → ℝ) *ᵥ x = fun i => (b i : ℝ)) →
      ∃ y : ι → ℤ, 0 ≤ (fun i => (y i : ℚ)) ᵥ* A ∧ (fun i => (y i : ℚ)) ⬝ᵥ b < 0) := by
  constructor
  · intro hR
    refine (pldy_farkas_eq A b).2 fun y hyA => ?_
    have h := (pldy_farkas_eq _ _).1 hR (fun i => (y i : ℝ))
      (by rw [pldy_cast_vecMul]; exact fun j => Rat.cast_nonneg.2 (hyA j))
    rw [pldy_cast_dot] at h
    exact_mod_cast h
  · intro hR
    have hQ : ¬∃ x : Fin n → ℚ, 0 ≤ x ∧ A *ᵥ x = b := by
      rintro ⟨x, hx0, hx⟩
      refine hR ⟨fun j => (x j : ℝ), fun j => Rat.cast_nonneg.2 (hx0 j), ?_⟩
      rw [pldy_cast_mulVec, hx]
    rw [pldy_farkas_eq] at hQ
    push Not at hQ
    obtain ⟨y, hyA, hyb⟩ := hQ
    obtain ⟨D, hD, z, hz⟩ := pldy_int_scale y
    refine ⟨z, fun j => ?_, ?_⟩
    · rw [Pi.zero_apply, pldy_scale_vecMul A hz j]
      exact mul_nonneg hD.le (hyA j)
    · rw [pldy_scale_dot b hz]
      exact mul_neg_of_pos_of_neg hD hyb

end Rational

section InequalityForm

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- If `cx ≤ γ` on the nonempty set `{x : Mx ≤ d}`, then some `l ≥ 0` has `lM = c` and
`ld ≤ γ`. -/
private lemma pldy_cert (M : Matrix ι (Fin n) ℝ) (d : ι → ℝ) (c : Fin n → ℝ) (γ : ℝ)
    (hne : ∃ x, M *ᵥ x ≤ d) (hval : ∀ x, M *ᵥ x ≤ d → c ⬝ᵥ x ≤ γ) :
    ∃ l : ι → ℝ, 0 ≤ l ∧ l ᵥ* M = c ∧ l ⬝ᵥ d ≤ γ := by
  obtain ⟨l, hl0, hl1, hl2⟩ := (F4.farkas (fun o : Option ι => Option.elim o (-c) fun i => M i)
      (fun o => Option.elim o (-γ) d) {none}).1 (by
    rintro ⟨x, hx⟩
    have h0 := (hx none).2 (Set.mem_singleton none)
    simp only [Option.elim_none, neg_dotProduct] at h0
    have h1 : M *ᵥ x ≤ d := fun i => by
      have h2 := (hx (some i)).1
      simp only [Option.elim_some] at h2
      exact h2
    linarith [hval x h1])
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_neg] at hl1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hl2
  have hlM : (fun i => l (some i)) ᵥ* M = l none • c := by
    rw [Matrix.vecMul_eq_sum]
    exact (neg_add_eq_zero.1 hl1).symm
  have hl0' : (0 : ι → ℝ) ≤ fun i => l (some i) := fun i => hl0 (some i)
  rcases (hl0 none).lt_or_eq with ht | ht
  · refine ⟨(l none)⁻¹ • fun i => l (some i), fun i => ?_, ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.2 ht.le) (hl0 (some i))
    · rw [Matrix.smul_vecMul, hlM, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    · have hS : (fun i => l (some i)) ⬝ᵥ d ≤ l none * γ := by
        simp only [dotProduct]
        rcases hl2 with h | ⟨h, -⟩ <;> linarith
      rw [smul_dotProduct, smul_eq_mul]
      calc (l none)⁻¹ * ((fun i => l (some i)) ⬝ᵥ d) ≤ (l none)⁻¹ * (l none * γ) :=
            mul_le_mul_of_nonneg_left hS (inv_nonneg.2 ht.le)
        _ = γ := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hne
    have hw := pldy_weak_le M d hx₀ hl0'
    rw [hlM, ← ht, zero_smul, zero_dotProduct] at hw
    simp only [dotProduct] at hw
    rcases hl2 with h | ⟨-, o, ho, hpos⟩
    · rw [← ht] at h
      linarith
    · rw [Set.mem_singleton_iff] at ho
      subst ho
      linarith

/-- If the nonempty set `{x : Mx ≤ d}` has no point with `cx ≥ γ`, some `l ≥ 0` with `lM = c`
has `ld < γ`. Stated as: if each such `l` has `γ ≤ ld`, a point with `γ ≤ cx` exists. -/
private lemma pldy_attain (M : Matrix ι (Fin n) ℝ) (d : ι → ℝ) (c : Fin n → ℝ) (γ : ℝ)
    (hne : ∃ x, M *ᵥ x ≤ d) (hγ : ∀ l : ι → ℝ, 0 ≤ l → l ᵥ* M = c → γ ≤ l ⬝ᵥ d) :
    ∃ x, M *ᵥ x ≤ d ∧ γ ≤ c ⬝ᵥ x := by
  by_contra hno
  obtain ⟨l, hl0, hl1, hl2⟩ := (F4.farkas (fun o : Option ι => Option.elim o (-c) fun i => M i)
      (fun o => Option.elim o (-γ) d) ∅).1 (by
    rintro ⟨x, hx⟩
    have h0 := (hx none).1
    simp only [Option.elim_none, neg_dotProduct] at h0
    have h1 : M *ᵥ x ≤ d := fun i => by
      have h2 := (hx (some i)).1
      simp only [Option.elim_some] at h2
      exact h2
    exact hno ⟨x, h1, by linarith⟩)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_neg] at hl1
  have hlM : (fun i => l (some i)) ᵥ* M = l none • c := by
    rw [Matrix.vecMul_eq_sum]
    exact (neg_add_eq_zero.1 hl1).symm
  have hl0' : (0 : ι → ℝ) ≤ fun i => l (some i) := fun i => hl0 (some i)
  rcases hl2 with hl2 | ⟨-, o, ho, -⟩
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hl2
    rcases (hl0 none).lt_or_eq with ht | ht
    · have h := hγ ((l none)⁻¹ • fun i => l (some i))
        (fun i => mul_nonneg (inv_nonneg.2 ht.le) (hl0 (some i)))
        (by rw [Matrix.smul_vecMul, hlM, smul_smul, inv_mul_cancel₀ ht.ne', one_smul])
      rw [smul_dotProduct, smul_eq_mul] at h
      have h3 : l none * γ ≤ (fun i => l (some i)) ⬝ᵥ d := by
        have h4 := mul_le_mul_of_nonneg_left h ht.le
        rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h4
      simp only [dotProduct] at h3
      linarith
    · obtain ⟨x₀, hx₀⟩ := hne
      have hw := pldy_weak_le M d hx₀ hl0'
      rw [hlM, ← ht, zero_smul, zero_dotProduct] at hw
      simp only [dotProduct] at hw
      rw [← ht] at hl2
      linarith
  · exact (Set.notMem_empty o ho).elim

/-- Strong duality for `max {cx : Mx ≤ d}` when the set is nonempty and `c` is bounded above
on it: some feasible `x` and some `l ≥ 0` with `lM = c` have `cx = ld`. -/
private lemma pldy_strong_ineq (M : Matrix ι (Fin n) ℝ) (d : ι → ℝ) (c : Fin n → ℝ)
    (hne : ∃ x, M *ᵥ x ≤ d) (hbdd : BddAbove ((c ⬝ᵥ ·) '' {x | M *ᵥ x ≤ d})) :
    ∃ x, M *ᵥ x ≤ d ∧ ∃ l : ι → ℝ, 0 ≤ l ∧ l ᵥ* M = c ∧ c ⬝ᵥ x = l ⬝ᵥ d := by
  have hval : ∀ x, M *ᵥ x ≤ d → c ⬝ᵥ x ≤ sSup ((c ⬝ᵥ ·) '' {x | M *ᵥ x ≤ d}) :=
    fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  obtain ⟨l, hl0, hlM, hld⟩ := pldy_cert M d c _ hne hval
  have hγ : ∀ l' : ι → ℝ, 0 ≤ l' → l' ᵥ* M = c →
      sSup ((c ⬝ᵥ ·) '' {x | M *ᵥ x ≤ d}) ≤ l' ⬝ᵥ d := by
    intro l' hl' hl'M
    obtain ⟨x₀, hx₀⟩ := hne
    refine csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := pldy_weak_le M d hx hl'
    rwa [hl'M] at h
  obtain ⟨x, hx, hcx⟩ := pldy_attain M d c _ hne hγ
  refine ⟨x, hx, l, hl0, hlM, le_antisymm ?_ ?_⟩
  · have h := pldy_weak_le M d hx hl0
    rwa [hlM] at h
  · linarith

end InequalityForm

section Duality

/-- The sign condition on an unknown of a linear program: nonnegative, free or
nonpositive. -/
inductive PldySign
  | nonneg
  | free
  | nonpos

/-- The condition `0 ≤ t`, no condition, or `t ≤ 0`. -/
def PldySign.Holds : PldySign → ℝ → Prop
  | .nonneg, t => 0 ≤ t
  | .free, _ => True
  | .nonpos, t => t ≤ 0

/-- The sign of the dual unknown of a row: nonnegative for `≤`, free for `=`, nonpositive for
`≥`. -/
def pldyRowSign : C4.Lpsx.Rel → PldySign
  | .le => .nonneg
  | .eq => .free
  | .ge => .nonpos

/-- The kind of the dual row of an unknown: `≥` for `x_j ≥ 0`, `=` for a free `x_j`, `≤` for
`x_j ≤ 0`. -/
def pldyColRel : PldySign → C4.Lpsx.Rel
  | .nonneg => .ge
  | .free => .eq
  | .nonpos => .le

variable {m n : ℕ}

/-- The primal program of `prop:pldy-duality`. "Let the primal program be to
maximize `cx`, where each row `i` is one of `a_i x ≤ b_i`, `a_i x = b_i`, `a_i x ≥ b_i`, and
each unknown `x_j` is nonnegative, free or nonpositive."

In Lean: `PldyPrimal A b r s` is the feasible set, with the kind `r i` of row `i` and the sign
`s j` of the unknown `j`. -/
def PldyPrimal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) : Set (Fin n → ℝ) :=
  {x | (∀ i, (r i).Holds ((A *ᵥ x) i) (b i)) ∧ ∀ j, (s j).Holds (x j)}

/-- The dual program of `prop:pldy-duality`. "Let the dual program be to minimize
`yb` with these rules: the unknown `y_i` is nonnegative if row `i` has `≤`, free if it has `=`,
and nonpositive if it has `≥`; the dual has the constraint `yA_j ≥ c_j` if `x_j ≥ 0`, the
constraint `yA_j = c_j` if `x_j` is free, and `yA_j ≤ c_j` if `x_j ≤ 0`."

In Lean: `PldyDual A c r s` is the feasible set of the dual program. -/
def PldyDual (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) : Set (Fin m → ℝ) :=
  {y | (∀ i, (pldyRowSign (r i)).Holds (y i)) ∧ ∀ j, (pldyColRel (s j)).Holds ((y ᵥ* A) j) (c j)}

theorem pldy_mem_primal {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {r : Fin m → C4.Lpsx.Rel}
    {s : Fin n → PldySign} {x : Fin n → ℝ} :
    x ∈ PldyPrimal A b r s ↔ (∀ i, (r i).Holds ((A *ᵥ x) i) (b i)) ∧ ∀ j, (s j).Holds (x j) :=
  Iff.rfl

theorem pldy_mem_dual {A : Matrix (Fin m) (Fin n) ℝ} {c : Fin n → ℝ} {r : Fin m → C4.Lpsx.Rel}
    {s : Fin n → PldySign} {y : Fin m → ℝ} :
    y ∈ PldyDual A c r s ↔
      (∀ i, (pldyRowSign (r i)).Holds (y i)) ∧ ∀ j, (pldyColRel (s j)).Holds ((y ᵥ* A) j) (c j) :=
  Iff.rfl

private lemma pldy_gap (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    y ⬝ᵥ b - c ⬝ᵥ x = ∑ i, y i * (b i - (A *ᵥ x) i) + ∑ j, ((y ᵥ* A) j - c j) * x j := by
  have h := Matrix.dotProduct_mulVec y A x
  simp only [dotProduct, mul_sub, sub_mul, Finset.sum_sub_distrib] at h ⊢
  linarith

private lemma pldy_row_term {R : C4.Lpsx.Rel} {t u v : ℝ} (ht : (pldyRowSign R).Holds t)
    (h : R.Holds u v) : 0 ≤ t * (v - u) := by
  cases R with
  | le =>
    simp only [pldyRowSign, PldySign.Holds, C4.Lpsx.Rel.Holds] at ht h
    exact mul_nonneg ht (sub_nonneg.2 h)
  | ge =>
    simp only [pldyRowSign, PldySign.Holds, C4.Lpsx.Rel.Holds] at ht h
    nlinarith [mul_nonneg (neg_nonneg.2 ht) (sub_nonneg.2 h)]
  | eq =>
    simp only [C4.Lpsx.Rel.Holds] at h
    simp [h]

private lemma pldy_col_term {S : PldySign} {t u v : ℝ} (hx : S.Holds t)
    (h : (pldyColRel S).Holds u v) : 0 ≤ (u - v) * t := by
  cases S with
  | nonneg =>
    simp only [pldyColRel, PldySign.Holds, C4.Lpsx.Rel.Holds] at hx h
    exact mul_nonneg (sub_nonneg.2 h) hx
  | free =>
    simp only [pldyColRel, C4.Lpsx.Rel.Holds] at h
    simp [h]
  | nonpos =>
    simp only [pldyColRel, PldySign.Holds, C4.Lpsx.Rel.Holds] at hx h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hx)]

/-- Weak duality for the general pair: `cx ≤ yb`. -/
theorem pldy_weak_duality {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {r : Fin m → C4.Lpsx.Rel} {s : Fin n → PldySign} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ PldyPrimal A b r s) (hy : y ∈ PldyDual A c r s) : c ⬝ᵥ x ≤ y ⬝ᵥ b := by
  have h := pldy_gap A b c x y
  have h1 : 0 ≤ ∑ i, y i * (b i - (A *ᵥ x) i) :=
    Finset.sum_nonneg fun i _ => pldy_row_term (hy.1 i) (hx.1 i)
  have h2 : 0 ≤ ∑ j, ((y ᵥ* A) j - c j) * x j :=
    Finset.sum_nonneg fun j _ => pldy_col_term (hx.2 j) (hy.2 j)
  linarith

/-- The coefficient of the `≤` copy of a row. -/
private def pldyRowP : C4.Lpsx.Rel → ℝ
  | .le => 1
  | .ge => 0
  | .eq => 1

/-- The coefficient of the `≥` copy of a row. -/
private def pldyRowN : C4.Lpsx.Rel → ℝ
  | .le => 0
  | .ge => 1
  | .eq => 1

/-- The coefficient of the sign row `±x_j ≤ 0`. -/
private def pldySgn : PldySign → ℝ
  | .nonneg => -1
  | .free => 0
  | .nonpos => 1

/-- The primal program as one system `Mx ≤ d`. -/
private def pldyMat (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) : Matrix ((Fin m ⊕ Fin m) ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => Sum.elim (Sum.elim (fun i => pldyRowP (r i) * A i j)
    (fun i => -(pldyRowN (r i) * A i j))) (fun j' => if j' = j then pldySgn (s j') else 0) k

/-- The right side of the system `Mx ≤ d`. -/
private def pldyRhs (b : Fin m → ℝ) (r : Fin m → C4.Lpsx.Rel) :
    (Fin m ⊕ Fin m) ⊕ Fin n → ℝ :=
  Sum.elim (Sum.elim (fun i => pldyRowP (r i) * b i) (fun i => -(pldyRowN (r i) * b i)))
    fun _ => 0

/-- The dual vector of a multiplier of the system `Mx ≤ d`. -/
private def pldyY (r : Fin m → C4.Lpsx.Rel) (l : (Fin m ⊕ Fin m) ⊕ Fin n → ℝ) : Fin m → ℝ :=
  fun i => pldyRowP (r i) * l (Sum.inl (Sum.inl i)) - pldyRowN (r i) * l (Sum.inl (Sum.inr i))

private lemma pldyMat_P (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) (x : Fin n → ℝ) (i : Fin m) :
    (pldyMat A r s *ᵥ x) (Sum.inl (Sum.inl i)) = pldyRowP (r i) * (A *ᵥ x) i := by
  simp only [pldyMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, mul_assoc,
    Finset.mul_sum]

private lemma pldyMat_N (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) (x : Fin n → ℝ) (i : Fin m) :
    (pldyMat A r s *ᵥ x) (Sum.inl (Sum.inr i)) = -(pldyRowN (r i) * (A *ᵥ x) i) := by
  simp only [pldyMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    neg_mul, mul_assoc, Finset.sum_neg_distrib, Finset.mul_sum]

private lemma pldyMat_S (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) (x : Fin n → ℝ) (j : Fin n) :
    (pldyMat A r s *ᵥ x) (Sum.inr j) = pldySgn (s j) * x j := by
  simp only [pldyMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma pldy_rowCond (R : C4.Lpsx.Rel) (u v : ℝ) :
    R.Holds u v ↔ pldyRowP R * u ≤ pldyRowP R * v ∧ -(pldyRowN R * u) ≤ -(pldyRowN R * v) := by
  cases R <;> simp [C4.Lpsx.Rel.Holds, pldyRowP, pldyRowN, le_antisymm_iff]

private lemma pldy_sgnCond (S : PldySign) (t : ℝ) : S.Holds t ↔ pldySgn S * t ≤ 0 := by
  cases S <;> simp [PldySign.Holds, pldySgn]

private lemma pldy_primal_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (r : Fin m → C4.Lpsx.Rel) (s : Fin n → PldySign) (x : Fin n → ℝ) :
    x ∈ PldyPrimal A b r s ↔ pldyMat A r s *ᵥ x ≤ pldyRhs b r := by
  simp only [pldy_mem_primal, Pi.le_def, Sum.forall, pldyMat_P, pldyMat_N, pldyMat_S, pldyRhs,
    Sum.elim_inl, Sum.elim_inr, pldy_rowCond, pldy_sgnCond, forall_and]

private lemma pldyMat_vecMul (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → C4.Lpsx.Rel)
    (s : Fin n → PldySign) (l : (Fin m ⊕ Fin m) ⊕ Fin n → ℝ) (j : Fin n) :
    (l ᵥ* pldyMat A r s) j = (pldyY r l ᵥ* A) j + pldySgn (s j) * l (Sum.inr j) := by
  have e : (pldyY r l ᵥ* A) j = ∑ i, l (Sum.inl (Sum.inl i)) * (pldyRowP (r i) * A i j) +
      ∑ i, l (Sum.inl (Sum.inr i)) * -(pldyRowN (r i) * A i j) := by
    simp only [Matrix.vecMul, dotProduct, pldyY, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, pldyMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma pldyY_dot (b : Fin m → ℝ) (r : Fin m → C4.Lpsx.Rel)
    (l : (Fin m ⊕ Fin m) ⊕ Fin n → ℝ) : pldyY r l ⬝ᵥ b = l ⬝ᵥ pldyRhs b r := by
  simp only [dotProduct, Fintype.sum_sum_type, pldyRhs, pldyY, Sum.elim_inl, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma pldyY_mem (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (r : Fin m → C4.Lpsx.Rel) (s : Fin n → PldySign) {l : (Fin m ⊕ Fin m) ⊕ Fin n → ℝ}
    (hl : 0 ≤ l) (hlM : l ᵥ* pldyMat A r s = c) : pldyY r l ∈ PldyDual A c r s := by
  refine pldy_mem_dual.2 ⟨fun i => ?_, fun j => ?_⟩
  · have hP : 0 ≤ l (Sum.inl (Sum.inl i)) := hl _
    have hN : 0 ≤ l (Sum.inl (Sum.inr i)) := hl _
    simp only [pldyY]
    cases r i with
    | le =>
      simp only [pldyRowSign, PldySign.Holds, pldyRowP, pldyRowN]
      linarith
    | ge =>
      simp only [pldyRowSign, PldySign.Holds, pldyRowP, pldyRowN]
      linarith
    | eq => simp only [pldyRowSign, PldySign.Holds]
  · have hw : 0 ≤ l (Sum.inr j) := hl _
    have he := pldyMat_vecMul A r s l j
    rw [hlM] at he
    cases hs : s j with
    | nonneg =>
      simp only [hs, pldySgn] at he
      simp only [pldyColRel, C4.Lpsx.Rel.Holds]
      linarith
    | free =>
      simp only [hs, pldySgn] at he
      simp only [pldyColRel, C4.Lpsx.Rel.Holds]
      linarith
    | nonpos =>
      simp only [hs, pldySgn] at he
      simp only [pldyColRel, C4.Lpsx.Rel.Holds]
      linarith

private lemma pldy_sign_add {S : PldySign} {u v k : ℝ} (hk : 0 ≤ k) (hu : S.Holds u)
    (hv : S.Holds v) : S.Holds (u + k * v) := by
  cases S with
  | nonneg =>
    simp only [PldySign.Holds] at hu hv ⊢
    nlinarith [mul_nonneg hk hv]
  | free => simp only [PldySign.Holds]
  | nonpos =>
    simp only [PldySign.Holds] at hu hv ⊢
    nlinarith [mul_nonneg hk (neg_nonneg.2 hv)]

private lemma pldy_col_add {S : PldySign} {u v k w : ℝ} (hk : 0 ≤ k)
    (hu : (pldyColRel S).Holds u w) (hv : (pldyColRel S).Holds v 0) :
    (pldyColRel S).Holds (u + k * v) w := by
  cases S with
  | nonneg =>
    simp only [pldyColRel, C4.Lpsx.Rel.Holds] at hu hv ⊢
    nlinarith [mul_nonneg hk hv]
  | free =>
    simp only [pldyColRel, C4.Lpsx.Rel.Holds] at hu hv ⊢
    rw [hv, mul_zero, add_zero, hu]
  | nonpos =>
    simp only [pldyColRel, C4.Lpsx.Rel.Holds] at hu hv ⊢
    nlinarith [mul_nonneg hk (neg_nonneg.2 hv)]

private lemma pldy_dual_add (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (r : Fin m → C4.Lpsx.Rel) (s : Fin n → PldySign) {y z : Fin m → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hy : y ∈ PldyDual A c r s) (hz : z ∈ PldyDual A 0 r s) :
    y + k • z ∈ PldyDual A c r s := by
  refine pldy_mem_dual.2 ⟨fun i => ?_, fun j => ?_⟩
  · have h := pldy_sign_add hk (hy.1 i) (hz.1 i)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  · have h := pldy_col_add hk (hy.2 j) (hz.2 j)
    simpa only [Matrix.add_vecMul, Matrix.smul_vecMul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using h

/-- **Proposition (duality).** "Then `cx ≤ yb` for all feasible `x` and `y`. If one of the two
programs has a finite optimum, then so has the other one, both optima are attained, and they
are equal. If one of them is unbounded, then the other one is infeasible."

In Lean: the four parts of the conjunction. A finite optimum is a nonempty feasible set on
which the objective is bounded; the conclusion gives feasible `x` and `y` that are optimal,
with `cx = yb`. Unbounded means that the objective is not bounded on the feasible set. -/
@[book "prop:pldy-duality"]
theorem pldy_duality (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (r : Fin m → C4.Lpsx.Rel) (s : Fin n → PldySign) :
    (∀ x ∈ PldyPrimal A b r s, ∀ y ∈ PldyDual A c r s, c ⬝ᵥ x ≤ y ⬝ᵥ b) ∧
    (((PldyPrimal A b r s).Nonempty ∧ BddAbove ((c ⬝ᵥ ·) '' PldyPrimal A b r s)) ∨
      ((PldyDual A c r s).Nonempty ∧ BddBelow ((· ⬝ᵥ b) '' PldyDual A c r s)) →
      ∃ x ∈ PldyPrimal A b r s, ∃ y ∈ PldyDual A c r s,
        IsGreatest ((c ⬝ᵥ ·) '' PldyPrimal A b r s) (c ⬝ᵥ x) ∧
        IsLeast ((· ⬝ᵥ b) '' PldyDual A c r s) (y ⬝ᵥ b) ∧ c ⬝ᵥ x = y ⬝ᵥ b) ∧
    (¬BddAbove ((c ⬝ᵥ ·) '' PldyPrimal A b r s) → PldyDual A c r s = ∅) ∧
    (¬BddBelow ((· ⬝ᵥ b) '' PldyDual A c r s) → PldyPrimal A b r s = ∅) := by
  have weak : ∀ x ∈ PldyPrimal A b r s, ∀ y ∈ PldyDual A c r s, c ⬝ᵥ x ≤ y ⬝ᵥ b :=
    fun x hx y hy => pldy_weak_duality hx hy
  have hP : ∀ x, x ∈ PldyPrimal A b r s ↔ x ∈ {x | pldyMat A r s *ᵥ x ≤ pldyRhs b r} :=
    fun x => pldy_primal_iff A b r s x
  have hPset : PldyPrimal A b r s = {x | pldyMat A r s *ᵥ x ≤ pldyRhs b r} := Set.ext hP
  have main : (PldyPrimal A b r s).Nonempty → BddAbove ((c ⬝ᵥ ·) '' PldyPrimal A b r s) →
      ∃ x ∈ PldyPrimal A b r s, ∃ y ∈ PldyDual A c r s,
        IsGreatest ((c ⬝ᵥ ·) '' PldyPrimal A b r s) (c ⬝ᵥ x) ∧
        IsLeast ((· ⬝ᵥ b) '' PldyDual A c r s) (y ⬝ᵥ b) ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
    intro hne hbdd
    rw [hPset] at hne hbdd
    obtain ⟨x, hx, l, hl0, hlM, hcx⟩ := pldy_strong_ineq _ _ c hne hbdd
    have hxP : x ∈ PldyPrimal A b r s := (hP x).2 hx
    have hyD := pldyY_mem A c r s hl0 hlM
    have hyb : pldyY r l ⬝ᵥ b = c ⬝ᵥ x := by rw [pldyY_dot, hcx]
    refine ⟨x, hxP, pldyY r l, hyD, ⟨⟨x, hxP, rfl⟩, ?_⟩, ⟨⟨_, hyD, rfl⟩, ?_⟩, hyb.symm⟩
    · rintro _ ⟨x', hx', rfl⟩
      rw [← hyb]
      exact weak x' hx' _ hyD
    · rintro _ ⟨y', hy', rfl⟩
      rw [hyb]
      exact weak x hxP y' hy'
  refine ⟨weak, ?_, ?_, ?_⟩
  · rintro (⟨hne, hbdd⟩ | ⟨⟨y₀, hy₀⟩, β, hβ⟩)
    · exact main hne hbdd
    · have hne : (PldyPrimal A b r s).Nonempty := by
        by_contra hemp
        have hno : ¬∃ x, pldyMat A r s *ᵥ x ≤ pldyRhs b r := by
          rintro ⟨x, hx⟩
          exact hemp ⟨x, (hP x).2 hx⟩
        rw [pldy_farkas_le] at hno
        push Not at hno
        obtain ⟨l, hl0, hlM, hld⟩ := hno
        have hz := pldyY_mem A 0 r s hl0 hlM
        have hzb : pldyY r l ⬝ᵥ b < 0 := by rwa [pldyY_dot]
        set B := |y₀ ⬝ᵥ b - β| + 1 with hB
        have hinv : (-(pldyY r l ⬝ᵥ b))⁻¹ * (-(pldyY r l ⬝ᵥ b)) = 1 :=
          inv_mul_cancel₀ (by linarith)
        have hk : 0 ≤ B * (-(pldyY r l ⬝ᵥ b))⁻¹ :=
          mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
        have hkz : B * (-(pldyY r l ⬝ᵥ b))⁻¹ * (pldyY r l ⬝ᵥ b) = -B := by
          linear_combination (-B) * hinv
        have hmem := pldy_dual_add A c r s hk hy₀ hz
        have hval := hβ ⟨_, hmem, rfl⟩
        beta_reduce at hval
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hkz] at hval
        have habs := le_abs_self (y₀ ⬝ᵥ b - β)
        linarith
      refine main hne ⟨y₀ ⬝ᵥ b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact weak x hx y₀ hy₀
  · intro h
    refine eq_empty_of_forall_notMem fun y hy => h ⟨y ⬝ᵥ b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact weak x hx y hy
  · intro h
    refine eq_empty_of_forall_notMem fun x hx => h ⟨c ⬝ᵥ x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact weak x hx y hy

/-- **Proposition (complementary slackness).** "Let `x` and `y` be feasible for the primal and
the dual program of `prop:pldy-duality`. Both are optimal if and only if for each row `i`,
`y_i = 0` or `a_i x = b_i`; for each unknown `j`, `x_j = 0` or `yA_j = c_j`."

In Lean: optimal means the greatest value of `cx` on the primal set and the least value of
`yb` on the dual set. -/
@[book "prop:pldy-slackness"]
theorem pldy_slackness (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (r : Fin m → C4.Lpsx.Rel) (s : Fin n → PldySign) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ PldyPrimal A b r s) (hy : y ∈ PldyDual A c r s) :
    (IsGreatest ((c ⬝ᵥ ·) '' PldyPrimal A b r s) (c ⬝ᵥ x) ∧
        IsLeast ((· ⬝ᵥ b) '' PldyDual A c r s) (y ⬝ᵥ b)) ↔
      (∀ i, y i = 0 ∨ (A *ᵥ x) i = b i) ∧ ∀ j, x j = 0 ∨ (y ᵥ* A) j = c j := by
  have h := pldy_gap A b c x y
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ y i * (b i - (A *ᵥ x) i) :=
    fun i _ => pldy_row_term (hy.1 i) (hx.1 i)
  have h2 : ∀ j ∈ Finset.univ, 0 ≤ ((y ᵥ* A) j - c j) * x j :=
    fun j _ => pldy_col_term (hx.2 j) (hy.2 j)
  have hs1 := Finset.sum_nonneg h1
  have hs2 := Finset.sum_nonneg h2
  constructor
  · rintro ⟨hxo, hyo⟩
    obtain ⟨x', hx', y', hy', -, -, hxy'⟩ :=
      (pldy_duality A b c r s).2.1 (Or.inl ⟨⟨x, hx⟩, ⟨_, hxo.2⟩⟩)
    have e1 := hxo.2 ⟨x', hx', rfl⟩
    have e2 := hyo.2 ⟨y', hy', rfl⟩
    have e3 := pldy_weak_duality hx hy
    have hz : ∑ i, y i * (b i - (A *ᵥ x) i) + ∑ j, ((y ᵥ* A) j - c j) * x j = 0 := by
      simp only at e1 e2
      linarith
    obtain ⟨hz1, hz2⟩ := (add_eq_zero_iff_of_nonneg hs1 hs2).1 hz
    rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hz1
    rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hz2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rcases mul_eq_zero.1 (hz1 i (Finset.mem_univ i)) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h0).symm
    · rcases mul_eq_zero.1 (hz2 j (Finset.mem_univ j)) with h0 | h0
      · exact Or.inr (sub_eq_zero.1 h0)
      · exact Or.inl h0
  · rintro ⟨hc1, hc2⟩
    have hz1 : ∑ i, y i * (b i - (A *ᵥ x) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases hc1 i with h0 | h0
      · rw [h0, zero_mul]
      · rw [h0, sub_self, mul_zero]
    have hz2 : ∑ j, ((y ᵥ* A) j - c j) * x j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases hc2 j with h0 | h0
      · rw [h0, mul_zero]
      · rw [h0, sub_self, zero_mul]
    have heq : c ⬝ᵥ x = y ⬝ᵥ b := by linarith
    refine ⟨⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨y, hy, rfl⟩, ?_⟩⟩
    · rintro _ ⟨x', hx', rfl⟩
      rw [heq]
      exact pldy_weak_duality hx' hy
    · rintro _ ⟨y', hy', rfl⟩
      rw [← heq]
      exact pldy_weak_duality hx hy'

end Duality

/-- **Corollary (valid inequalities).** "Let `P = {x : Ax ≤ b}` be nonempty. Then `cx ≤ δ`
is valid for `P` if and only if there is `y ≥ 0` with `yA = c` and `yb ≤ δ`."

In Lean: with the polyhedron `Math3.C4.Cvxs.polyhedron A b` and `PldyValid`. -/
@[book "cor:pldy-valid"]
theorem pldy_valid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (δ : ℝ) (hP : (C4.Cvxs.polyhedron A b).Nonempty) :
    PldyValid (C4.Cvxs.polyhedron A b) c δ ↔
      ∃ y : Fin m → ℝ, 0 ≤ y ∧ y ᵥ* A = c ∧ y ⬝ᵥ b ≤ δ := by
  constructor
  · intro h
    exact pldy_cert A b c δ hP fun x hx => h x hx
  · rintro ⟨y, hy0, hyA, hyb⟩ x hx
    have h := pldy_weak_le A b hx hy0
    rw [hyA] at h
    linarith

end Math3.C7
