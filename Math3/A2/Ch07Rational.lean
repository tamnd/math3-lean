/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

/-!
# A2 Chapter 7: the rational canonical form

This module states and proves the results of Chapter 7 of the volume A2.

* The module `V_T` of an operator, and the dictionary between modules and operators: the
  submodules are the invariant subspaces, the module maps are the maps that commute with the
  operators, the polynomials that kill `V_T` are the multiples of `m_T`, and the submodule of a
  vector is its cyclic subspace.
* Cyclic subspaces, cyclic operators and companion matrices.
* The Smith form, the invariant factors, the rational canonical form and the elementary divisors.
* Similar matrices have equivalent characteristic matrices and the same invariant factors.
* The invariant factors do not change when the field gets larger.

The basis of a cyclic subspace and its companion matrix, the characteristic polynomial of a
companion matrix, the gcds of the minors, the existence and the uniqueness of the Smith form,
the Smith form of a companion matrix, the presentation of `V_A`, the existence and the uniqueness
of the rational canonical form, the similarity test, the test for a cyclic operator, the
elementary divisor form and the Jordan form from the elementary divisors are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### The module of an operator -/

/-- The module of the operator `T` is the space `V` with the multiplication of a vector by a
polynomial `p · v = p(T) v` for `p ∈ F[x]` and `v ∈ V`. We write it `V_T`.

In Lean: this is Mathlib's `Module.AEval' T`. Its vectors are the `Module.AEval'.of T v`, and by
`rcfModule_smul` a polynomial `p` acts on them as `p(T)`. -/
@[book "def:rcf-module-of-operator"]
abbrev RcfModule (T : Module.End F V) : Type _ :=
  Module.AEval' T

/-- A polynomial `p` acts on `V_T` as `p(T)`. -/
theorem rcfModule_smul (T : Module.End F V) (p : F[X]) (v : V) :
    p • Module.AEval'.of T v = Module.AEval'.of T (aeval T p v) :=
  (Module.AEval.of_aeval_smul T p v).symm

/-! ### Cyclic subspaces and companion matrices -/

/-- The cyclic subspace of `v` under `T` is `Z(v) = {p(T)v : p ∈ F[x]} = span(v, Tv, T^2 v, ...)`.

In Lean: `rcfCyclic T v` is the span of the `T^k v`. By `mem_rcfCyclic`, its vectors are the
`p(T) v`. -/
@[book "def:rcf-cyclic-subspace"]
def rcfCyclic (T : Module.End F V) (v : V) : Submodule F V :=
  Submodule.span F (Set.range fun k : ℕ => (T ^ k) v)

/-- The operator `T` is cyclic if `Z(v) = V` for some `v`, and such a `v` is a cyclic vector of
`T`. -/
@[book "def:rcf-cyclic-subspace"]
def RcfCyclicOperator (T : Module.End F V) : Prop :=
  ∃ v : V, rcfCyclic T v = ⊤

/-- The vectors of `Z(v)` are the `p(T) v`. -/
theorem mem_rcfCyclic (T : Module.End F V) (v w : V) :
    w ∈ rcfCyclic T v ↔ ∃ p : F[X], aeval T p v = w := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨X ^ k, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, by simp⟩
    | smul a x _ hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ⟨C a * p, by simp⟩
  · rintro ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)

/-- Let `p = x^d + a_{d-1} x^{d-1} + ... + a_1 x + a_0` be monic of degree `d ≥ 1`. The companion
matrix `C(p)` of `p` is the `d × d` matrix with `1` just below the diagonal, the entries
`-a_0, ..., -a_{d-1}` in the last column, and `0` elsewhere.

In Lean: `rcfCompanion p` has the size `p.natDegree`, and its entry `(i, j)` is `-a_i` in the
last column, `1` when `i = j + 1` in the other columns, and `0` elsewhere. -/
@[book "def:rcf-companion"]
def rcfCompanion (p : F[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) F :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = p.natDegree then -p.coeff i else if (i : ℕ) = j + 1 then 1 else 0

/-! ### The dictionary -/

/-- Let `T` act on `V` and `T'` act on `V'`, both over `F`.

1. A subspace `W` of `V` is a submodule of `V_T` exactly when it is invariant under `T`.
2. A linear map `S : V → V'` is a module map `V_T → V'_{T'}` exactly when `S T = T' S`.
4. The polynomials `p` with `p · v = 0` for each `v` in `V` are the multiples of `m_T`.
5. The smallest submodule that contains `v` is `{p(T)v : p ∈ F[x]}`, the span of
   `v, Tv, T^2 v, ...`

In Lean: a submodule of `V_T` is a subspace closed under each `p(T)`, and a module map is a linear
map `S` with `S (p(T) v) = p(T') (S v)`.

Partial: Part 3, that `V_T` and `V_T'` are isomorphic exactly when `T` and `T'` are similar, is left
out. -/
@[book "prop:rcf-dictionary"]
theorem rcf_dictionary {V' : Type*} [AddCommGroup V'] [Module F V']
    (T : Module.End F V) (T' : Module.End F V') :
    (∀ W : Submodule F V,
      (∀ w ∈ W, T w ∈ W) ↔ ∀ p : F[X], ∀ w ∈ W, aeval T p w ∈ W) ∧
    (∀ S : V →ₗ[F] V',
      S ∘ₗ T = T' ∘ₗ S ↔ ∀ (p : F[X]) (v : V), S (aeval T p v) = aeval T' p (S v)) ∧
    (∀ p : F[X], (∀ v : V, aeval T p v = 0) ↔ minpoly F T ∣ p) ∧
    (∀ v w : V, w ∈ rcfCyclic T v ↔ ∃ p : F[X], aeval T p v = w) := by
  refine ⟨fun W => ⟨fun h p w hw => ?_, fun h w hw => ?_⟩,
    fun S => ⟨fun h p v => ?_, fun h => ?_⟩, fun p => ?_, mem_rcfCyclic T⟩
  · exact Polynomial.aeval_apply_smul_mem_of_le_comap hw p T (fun x hx => h x hx)
  · simpa using h X w hw
  · have hpow : ∀ (n : ℕ) (u : V), S ((T ^ n) u) = (T' ^ n) (S u) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        exact LinearMap.congr_fun h _
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, hpow]
  · ext v
    simpa using h X v
  · rw [minpoly.dvd_iff, LinearMap.ext_iff]
    rfl

/-! ### The Smith form and the invariant factors -/

/-- An `m × k` matrix over `F[x]` is in Smith form if it is diagonal,
`diag(d_1, d_2, ..., d_r, 0, ..., 0)`, with each `d_i` monic and `d_1 ∣ d_2 ∣ ... ∣ d_r`. The
trailing zeros may be absent.

In Lean: the entries off the diagonal are `0`, each entry on the diagonal is `0` or monic, and
each entry on the diagonal divides the entries on the diagonal after it. Since only `0` is a
multiple of `0`, the zeros come last. -/
@[book "def:rcf-smith-form"]
def RcfSmithForm {m k : ℕ} (M : Matrix (Fin m) (Fin k) F[X]) : Prop :=
  (∀ (i : Fin m) (j : Fin k), (i : ℕ) ≠ j → M i j = 0) ∧
  (∀ (i : Fin m) (j : Fin k), (i : ℕ) = j → M i j = 0 ∨ (M i j).Monic) ∧
  (∀ (i : Fin m) (j : Fin k) (i' : Fin m) (j' : Fin k),
    (i : ℕ) = j → (i' : ℕ) = j' → (i : ℕ) ≤ i' → M i j ∣ M i' j')

/-- Let `A` be an `n × n` matrix over `F`, and let `diag(1, ..., 1, d_1, ..., d_s)` be the Smith
form of `xI - A`, with `deg d_i ≥ 1`. The polynomials `d_1 ∣ d_2 ∣ ... ∣ d_s` are the invariant
factors of `A`.

In Lean: `RcfInvariantFactors A d` says that `P (xI - A) Q` is in Smith form for some matrices
`P` and `Q` over `F[x]` with unit determinants, and that `d` is the list of its diagonal entries
of degree at least `1`. Here `xI - A` is Mathlib's `A.charmatrix`. -/
@[book "def:rcf-invariant-factors"]
def RcfInvariantFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (d : List F[X]) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) F[X], IsUnit P.det ∧ IsUnit Q.det ∧
    RcfSmithForm (P * A.charmatrix * Q) ∧
    d = (List.ofFn fun i => (P * A.charmatrix * Q) i i).filter fun q => 1 ≤ q.natDegree

/-- If `B = S A S⁻¹` with `S` invertible over `F`, then `xI - B ≈ xI - A`. So `A` and `B` have the
same invariant factors.

In Lean: `xI - B = P (xI - A) Q` for the matrices `P = S` and `Q = S⁻¹` over `F[x]`, whose
determinants are units. -/
@[book "prop:rcf-similar-same"]
theorem rcf_similar_same {n : ℕ} (A S : Matrix (Fin n) (Fin n) F) (hS : IsUnit S.det) :
    (∃ P Q : Matrix (Fin n) (Fin n) F[X], IsUnit P.det ∧ IsUnit Q.det ∧
      (S * A * S⁻¹).charmatrix = P * A.charmatrix * Q) ∧
    ∀ d : List F[X], RcfInvariantFactors A d → RcfInvariantFactors (S * A * S⁻¹) d := by
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hcomm : (S * A * S⁻¹) * S = S * A := by rw [Matrix.mul_assoc, hSS', Matrix.mul_one]
  have h1 := Matrix.charmatrix_mul_map_C_of_mul_eq_mul hcomm
  have hP : S.map C * S⁻¹.map C = 1 := by
    rw [← Matrix.map_mul, hSS, Matrix.map_one _ (map_zero C) (map_one C)]
  have hP' : S⁻¹.map C * S.map C = 1 := by
    rw [← Matrix.map_mul, hSS', Matrix.map_one _ (map_zero C) (map_one C)]
  have hB : (S * A * S⁻¹).charmatrix = S.map C * A.charmatrix * S⁻¹.map C := by
    rw [← h1, Matrix.mul_assoc _ (S.map C) (S⁻¹.map C), hP, Matrix.mul_one]
  have hdet : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det → IsUnit (M.map C).det := by
    intro M hM
    have h := hM.map C
    rw [RingHom.map_det] at h
    exact h
  have hSi : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det S hS
  refine ⟨⟨_, _, hdet S hS, hdet _ hSi, hB⟩, ?_⟩
  rintro d ⟨P, Q, hPd, hQd, hsm, rfl⟩
  have key : P * S⁻¹.map C * (S * A * S⁻¹).charmatrix * (S.map C * Q) =
      P * A.charmatrix * Q := by
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S⁻¹.map C) (S.map C), hP', Matrix.one_mul,
      ← Matrix.mul_assoc (S⁻¹.map C) (S.map C), hP', Matrix.one_mul]
  refine ⟨P * S⁻¹.map C, S.map C * Q, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hPd.mul (hdet _ hSi)
  · rw [Matrix.det_mul]
    exact (hdet S hS).mul hQd
  · rw [key]
    exact hsm
  · rw [key]

/-! ### The rational canonical form and the elementary divisors -/

/-- A matrix is in rational canonical form if it is `C(d_1) ⊕ C(d_2) ⊕ ... ⊕ C(d_s)`, with
`d_1, ..., d_s` monic of degree at least `1` and `d_1 ∣ d_2 ∣ ... ∣ d_s`.

In Lean: the matrix is the block diagonal matrix of the companion matrices `C(d_i)`, after a
change of the names of the rows and the columns by one bijection `e`. -/
@[book "def:rcf-rational-form"]
def RcfRationalForm {ι : Type*} (M : Matrix ι ι F) : Prop :=
  ∃ (s : ℕ) (d : Fin s → F[X]) (e : ι ≃ Σ i : Fin s, Fin (d i).natDegree),
    (∀ i, (d i).Monic ∧ 1 ≤ (d i).natDegree) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    M = (Matrix.blockDiagonal' fun i => rcfCompanion (d i)).submatrix e e

section Elementary

variable [DecidableEq F]

/-- Let `A` have the invariant factors `d_1, ..., d_s`. Write each `d_i` as a product of powers
`q^e` of distinct monic irreducible polynomials `q`, with `e ≥ 1`. The list of all these powers,
one entry for each pair `(i, q)`, is the list of elementary divisors of `A`.

In Lean: the list is a multiset. The monic irreducible factors of `d_i` are Mathlib's
`normalizedFactors (d i)`, and `q` comes with the power `q ^ e` where `e` is the number of times
that `q` occurs in it. -/
@[book "def:rcf-elementary-divisors"]
def RcfElementaryDivisors {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (e : Multiset F[X]) : Prop :=
  ∃ d : List F[X], RcfInvariantFactors A d ∧
    e = (d : Multiset F[X]).bind fun p =>
      (UniqueFactorizationMonoid.normalizedFactors p).toFinset.val.map fun q =>
        q ^ (UniqueFactorizationMonoid.normalizedFactors p).count q

end Elementary

/-! ### A larger field -/

/-- Let `F ⊆ K` be fields, and let `A` and `B` be `n × n` matrices over `F`.

1. The invariant factors of `A` over `K` are its invariant factors over `F`.

In Lean: `F ⊆ K` is a ring map `f : F →+* K`. If `d` is the list of the invariant factors of `A`
over `F`, then the list of the images of `d` is the list of the invariant factors of `A` over
`K`. Parts 2 and 3 are not stated here. -/
@[book "thm:rcf-field-independent"]
theorem rcf_field_independent {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (d : List F[X]) (h : RcfInvariantFactors A d) :
    RcfInvariantFactors (A.map f) (d.map (Polynomial.map f)) := by
  obtain ⟨P, Q, hP, hQ, ⟨h0, hm, hd⟩, rfl⟩ := h
  set g : F[X] →+* K[X] := Polynomial.mapRingHom f
  have key : P.map g * (A.map f).charmatrix * Q.map g = (P * A.charmatrix * Q).map g := by
    rw [Matrix.charmatrix_map, Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨P.map g, Q.map g, ?_, ?_, ?_, ?_⟩
  · have h := hP.map g
    rw [RingHom.map_det] at h
    exact h
  · have h := hQ.map g
    rw [RingHom.map_det] at h
    exact h
  · rw [key]
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j i' j' hij hij' hii' => ?_⟩
    · simp [h0 i j hij, g]
    · rcases hm i j hij with h | h
      · left
        simp [h, g]
      · right
        exact h.map f
    · exact Polynomial.map_dvd f (hd i j i' j' hij hij' hii')
  · rw [key]
    have hfun : (fun i => (P * A.charmatrix * Q).map g i i) =
        g ∘ fun i => (P * A.charmatrix * Q) i i := rfl
    have hpr : ((fun q : K[X] => decide (1 ≤ q.natDegree)) ∘ g) =
        fun q => decide (1 ≤ q.natDegree) := by
      funext q
      simp [g, Polynomial.natDegree_map]
    rw [hfun, ← List.map_ofFn, List.filter_map, hpr]
    rfl

end Math3.A2
