/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot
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
* The invariant factors, the similarity of two matrices and the minimal polynomial do not change
  when the field gets larger.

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

/-- The rank of a matrix does not change when the field gets larger. -/
theorem rcf_rank_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (M.map f).rank = M.rank := by
  classical
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hP := Matrix.TransvectionStruct.det_toMatrix_prod L
  have hQ := Matrix.TransvectionStruct.det_toMatrix_prod L'
  set P := (L.map Matrix.TransvectionStruct.toMatrix).prod
  set Q := (L'.map Matrix.TransvectionStruct.toMatrix).prod
  have hdet : ∀ N : Matrix (Fin n) (Fin n) F, N.det = 1 → IsUnit (N.map f).det := by
    intro N hN
    have h1 : (N.map f).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hN, map_one]
    rw [h1]
    exact isUnit_one
  rw [h, Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hdet Q hQ),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hdet P hP),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ ▸ isUnit_one),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP ▸ isUnit_one),
    Matrix.diagonal_map (map_zero f), Matrix.rank_diagonal, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- The value of a polynomial at a matrix does not change when the field gets larger. -/
theorem rcf_aeval_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p : F[X]) : aeval (A.map f) (p.map f) = (aeval A p).map f := by
  have hc : (algebraMap K (Matrix (Fin n) (Fin n) K)).comp f =
      f.mapMatrix.comp (algebraMap F (Matrix (Fin n) (Fin n) F)) := by
    refine RingHom.ext fun a => Matrix.ext fun i j => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have h := Polynomial.map_aeval_eq_aeval_map hc p A
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
  exact h.symm

/-- Let `V_T` be the product of the `F[x] / I_i`. Then the rank of `r(T)` is `dim V` minus the sum
of the dimensions of the `F[x] / (I_i + (r))`. -/
theorem rcf_finrank_range [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Fintype ι]
    (I : ι → Ideal F[X]) (φ : RcfModule T ≃ₗ[F[X]] ∀ i, F[X] ⧸ I i) (r : F[X]) :
    Module.finrank F (LinearMap.range (aeval T r)) +
      ∑ i, Module.finrank F (F[X] ⧸ (I i ⊔ Ideal.span {r})) = Module.finrank F V := by
  let g : V →ₗ[F] ∀ i, F[X] ⧸ (I i ⊔ Ideal.span {r}) :=
    (LinearMap.pi fun i => (Ideal.Quotient.factorₐ F
      (le_sup_left : I i ≤ I i ⊔ Ideal.span {r})).toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
      (φ.restrictScalars F).toLinearMap ∘ₗ (Module.AEval'.of T).toLinearMap
  have hg : ∀ v i, g v i = Ideal.Quotient.factor
      (le_sup_left : I i ≤ I i ⊔ Ideal.span {r}) (φ (Module.AEval'.of T v) i) := fun _ _ => rfl
  have hφ : ∀ v, φ (Module.AEval'.of T (aeval T r v)) = r • φ (Module.AEval'.of T v) := by
    intro v
    rw [← rcfModule_smul, map_smul]
  have hsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    choose a ha using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨(Module.AEval'.of T).symm (φ.symm fun i => Ideal.Quotient.mk (I i) (a i)), ?_⟩
    funext i
    rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Ideal.Quotient.factor_mk,
      ha]
  have hker : LinearMap.ker g = LinearMap.range (aeval T r) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hc : ∀ i, ∃ c : F[X],
          φ (Module.AEval'.of T x) i = Ideal.Quotient.mk (I i) (r * c) := by
        intro i
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ (Module.AEval'.of T x) i)
        have h0 := congrFun hx i
        rw [hg, ← ha, Ideal.Quotient.factor_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
          Submodule.mem_sup] at h0
        obtain ⟨u, hu, w, hw, rfl⟩ := h0
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw
        refine ⟨c, ?_⟩
        rw [← ha, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, mul_comm]
      choose c hc using hc
      refine ⟨(Module.AEval'.of T).symm (φ.symm fun i => Ideal.Quotient.mk (I i) (c i)), ?_⟩
      apply (Module.AEval'.of T).injective
      apply φ.injective
      rw [hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      funext i
      rw [hc]
      rfl
    · rintro ⟨v, rfl⟩
      funext i
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (φ (Module.AEval'.of T v) i)
      rw [hg, hφ, Pi.smul_apply, ← hc]
      change Ideal.Quotient.mk _ (r * c) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self r)))
  have hfin : ∀ i, Module.Finite F (F[X] ⧸ (I i ⊔ Ideal.span {r})) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj i ∘ₗ g)
      ((Function.surjective_eval i).comp (LinearMap.range_eq_top.mp hsurj))
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top, hker, Module.finrank_pi_fintype] at h
  rw [add_comm]
  exact h

/-- The dimension of `F[x] / (p^e, q^j)` for irreducible `p` and `q`. -/
theorem rcf_finrank_sup {p q : F[X]} (hp : Irreducible p) (hq : Irreducible q) (e j : ℕ)
    [Decidable (Associated p q)] :
    Module.finrank F (F[X] ⧸ (Ideal.span {p ^ e} ⊔ Ideal.span {q ^ j})) =
      if Associated p q then min e j * q.natDegree else 0 := by
  split_ifs with h
  · rw [Ideal.span_singleton_eq_span_singleton.mpr (h.pow_pow (n := e))]
    rcases le_total e j with hej | hej
    · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow q hej)),
        finrank_quotient_span_eq_natDegree, natDegree_pow, min_eq_left hej]
    · rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow q hej)),
        finrank_quotient_span_eq_natDegree, natDegree_pow, min_eq_right hej]
  · have hc : IsCoprime (p ^ e) (q ^ j) :=
      (hp.coprime_iff_not_dvd.mpr fun hd => h (hp.associated_of_dvd hq hd)).pow
    rw [Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hc)]
    have : Subsingleton (F[X] ⧸ (⊤ : Ideal F[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton

/-- Let `V_T` be the product of the `F[x] / (p_i^{e_i})` with irreducible `p_i`. The number of the
factors `F[x] / (q^{k+1})` follows from the ranks of `q^k(T)`, `q^{k+1}(T)` and `q^{k+2}(T)`. -/
theorem rcf_card_factors [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Finite ι]
    (p : ι → F[X]) (hp : ∀ i, Irreducible (p i)) (e : ι → ℕ)
    (φ : RcfModule T ≃ₗ[F[X]] ∀ i, F[X] ⧸ Ideal.span {p i ^ e i}) {q : F[X]} (hq : Irreducible q)
    (k : ℕ) :
    (Nat.card {i // Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)}} : ℤ) * q.natDegree =
      Module.finrank F (LinearMap.range (aeval T (q ^ k))) +
        Module.finrank F (LinearMap.range (aeval T (q ^ (k + 2)))) -
        2 * Module.finrank F (LinearMap.range (aeval T (q ^ (k + 1)))) := by
  classical
  have := Fintype.ofFinite ι
  have hr : ∀ j, (Module.finrank F (LinearMap.range (aeval T (q ^ j))) : ℤ) =
      Module.finrank F V -
        ∑ i, ((if Associated (p i) q then min (e i) j * q.natDegree else 0 : ℕ) : ℤ) := by
    intro j
    rw [← rcf_finrank_range T _ φ (q ^ j), Nat.cast_add, Nat.cast_sum, eq_sub_iff_add_eq]
    simp only [rcf_finrank_sup (hp _) hq]
  have hiff : ∀ i, Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)} ↔
      Associated (p i) q ∧ e i = k + 1 := by
    intro i
    rw [Ideal.span_singleton_eq_span_singleton]
    constructor
    · intro h
      have hpq := h.of_pow_associated_of_prime' (hp i).prime hq.prime k.succ_pos
      have h2 : Associated (q ^ e i) (q ^ (k + 1)) := (hpq.pow_pow (n := e i)).symm.trans h
      exact ⟨hpq, le_antisymm ((pow_dvd_pow_iff hq.ne_zero hq.not_isUnit).mp h2.dvd)
        ((pow_dvd_pow_iff hq.ne_zero hq.not_isUnit).mp h2.symm.dvd)⟩
    · rintro ⟨h, he⟩
      rw [he]
      exact h.pow_pow
  rw [hr, hr, hr, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  have hterm : ∀ i, (((if Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)} then 1 else 0 : ℕ) : ℤ)
      * q.natDegree) =
      2 * ((if Associated (p i) q then min (e i) (k + 1) * q.natDegree else 0 : ℕ) : ℤ) -
        ((if Associated (p i) q then min (e i) k * q.natDegree else 0 : ℕ) : ℤ) -
        ((if Associated (p i) q then min (e i) (k + 2) * q.natDegree else 0 : ℕ) : ℤ) := by
    intro i
    simp only [hiff]
    by_cases h : Associated (p i) q
    · simp only [h, true_and, ite_true, Nat.cast_mul]
      have h3 : (((if e i = k + 1 then 1 else 0 : ℕ) : ℤ)) =
          2 * (min (e i) (k + 1) : ℕ) - (min (e i) k : ℕ) - (min (e i) (k + 2) : ℕ) := by
        split_ifs <;> omega
      rw [h3]
      ring
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- A product of quotients `R / I_i` is given up to isomorphism by the number of times that each
proper ideal occurs in it. -/
theorem rcf_pi_equiv {R : Type*} [CommRing R] {ι κ : Type*} [Finite ι] [Finite κ]
    (I : ι → Ideal R) (J : κ → Ideal R)
    (h : ∀ a : Ideal R, a ≠ ⊤ → Nat.card {i // I i = a} = Nat.card {j // J j = a}) :
    Nonempty ((∀ i, R ⧸ I i) ≃ₗ[R] ∀ j, R ⧸ J j) := by
  classical
  have hdrop : ∀ {μ : Type _} (I : μ → Ideal R),
      Nonempty ((∀ i, R ⧸ I i) ≃ₗ[R] ∀ i : {i // I i ≠ ⊤}, R ⧸ I i) := by
    intro μ I
    refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun i : {i // I i ≠ ⊤} => LinearMap.proj i.1)
      ⟨fun x y hxy => funext fun i => ?_, fun y => ?_⟩⟩
    · by_cases hi : I i = ⊤
      · have : Subsingleton (R ⧸ I i) := Ideal.Quotient.subsingleton_iff.mpr hi
        exact Subsingleton.elim _ _
      · exact congrFun hxy ⟨i, hi⟩
    · refine ⟨fun i => if hi : I i ≠ ⊤ then y ⟨i, hi⟩ else 0, funext fun i => ?_⟩
      exact dite_eq_left i.2
  have hdrop' : Nonempty ((∀ j, R ⧸ J j) ≃ₗ[R] ∀ j : {j // J j ≠ ⊤}, R ⧸ J j) := by
    refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun i : {i // J i ≠ ⊤} => LinearMap.proj i.1)
      ⟨fun x y hxy => funext fun i => ?_, fun y => ?_⟩⟩
    · by_cases hi : J i = ⊤
      · have : Subsingleton (R ⧸ J i) := Ideal.Quotient.subsingleton_iff.mpr hi
        exact Subsingleton.elim _ _
      · exact congrFun hxy ⟨i, hi⟩
    · refine ⟨fun i => if hi : J i ≠ ⊤ then y ⟨i, hi⟩ else 0, funext fun i => ?_⟩
      exact dite_eq_left i.2
  have hfib : ∀ a : Ideal R, Nonempty ({i : {i // I i ≠ ⊤} // I i = a} ≃
      {j : {j // J j ≠ ⊤} // J j = a}) := by
    intro a
    by_cases ha : a = ⊤
    · have h1 : IsEmpty {i : {i // I i ≠ ⊤} // I i = a} := ⟨fun x => x.1.2 (x.2.trans ha)⟩
      have h2 : IsEmpty {j : {j // J j ≠ ⊤} // J j = a} := ⟨fun x => x.1.2 (x.2.trans ha)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · obtain ⟨σ⟩ := Finite.card_eq.mp (h a ha)
      exact ⟨(Equiv.subtypeSubtypeEquivSubtype fun hx => hx ▸ ha).trans
        (σ.trans (Equiv.subtypeSubtypeEquivSubtype fun hx => hx ▸ ha).symm)⟩
  let σ : {i // I i ≠ ⊤} ≃ {j // J j ≠ ⊤} := Equiv.ofFiberEquiv fun a => (hfib a).some
  have hσ : ∀ i, J (σ i) = I i := fun i => Equiv.ofFiberEquiv_map (fun a => (hfib a).some) i
  obtain ⟨α⟩ := hdrop I
  obtain ⟨β⟩ := hdrop'
  exact ⟨α.trans (((LinearEquiv.piCongrRight fun i =>
    Submodule.quotEquivOfEq _ _ (hσ i).symm).trans
      (LinearEquiv.piCongrLeft R (fun j : {j // J j ≠ ⊤} => R ⧸ J j) σ)).trans β.symm)⟩

/-- If `r(A)` and `r(B)` have the same rank for each polynomial `r`, then `A` and `B` are
similar. -/
theorem rcf_similar_of_rank {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : ∀ r : F[X], (aeval A r).rank = (aeval B r).rank) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * B * P⁻¹ := by
  classical
  have hrank : ∀ (M : Matrix (Fin n) (Fin n) F) (r : F[X]),
      Module.finrank F (LinearMap.range (aeval (Matrix.toLin' M) r)) = (aeval M r).rank := by
    intro M r
    have h1 : aeval (Matrix.toLin' M) r = Matrix.toLin' (aeval M r) :=
      aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)) M r
    rw [h1, Matrix.toLin'_apply', Matrix.rank]
  have hdec : ∀ M : Matrix (Fin n) (Fin n) F, ∃ (ι : Type _) (_ : Fintype ι) (p : ι → F[X])
      (_ : ∀ i, Irreducible (p i)) (e : ι → ℕ),
      Nonempty (RcfModule (Matrix.toLin' M) ≃ₗ[F[X]] ∀ i, F[X] ⧸ Ideal.span {p i ^ e i}) := by
    intro M
    obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion
      (Module.AEval.isTorsion_of_finiteDimensional F (Fin n → F) (Matrix.toLin' M))
    exact ⟨ι, hι, p, hp, e, ⟨φ.trans (DirectSum.linearEquivFunOnFintype F[X] ι _)⟩⟩
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := hdec A
  obtain ⟨κ, _, q, hq, d, ⟨ψ⟩⟩ := hdec B
  have hcount : ∀ r : F[X], Irreducible r → ∀ k,
      Nat.card {i // Ideal.span {p i ^ e i} = Ideal.span {r ^ (k + 1)}} =
        Nat.card {j // Ideal.span {q j ^ d j} = Ideal.span {r ^ (k + 1)}} := by
    intro r hr k
    have h1 := rcf_card_factors _ p hp e φ hr k
    have h2 := rcf_card_factors _ q hq d ψ hr k
    simp only [hrank, h] at h1 h2
    have h3 : (r.natDegree : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.natDegree_pos.ne'
    exact Nat.cast_injective (R := ℤ) (mul_right_cancel₀ h3 (h1.trans h2.symm))
  have hexp : ∀ (r : F[X]) (k : ℕ), Ideal.span {r ^ k} ≠ ⊤ → ∃ m, k = m + 1 := by
    intro r k hk
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    exact hk (by rw [pow_zero, Ideal.span_singleton_one])
  obtain ⟨ω⟩ := rcf_pi_equiv (fun i => Ideal.span {p i ^ e i}) (fun j => Ideal.span {q j ^ d j}) (by
    intro a ha
    by_cases h1 : ∃ i, Ideal.span {p i ^ e i} = a
    · obtain ⟨i, rfl⟩ := h1
      obtain ⟨m, hm⟩ := hexp _ _ ha
      rw [hm]
      exact hcount _ (hp i) m
    by_cases h2 : ∃ j, Ideal.span {q j ^ d j} = a
    · obtain ⟨j, rfl⟩ := h2
      obtain ⟨m, hm⟩ := hexp _ _ ha
      rw [hm]
      exact hcount _ (hq j) m
    have h3 : IsEmpty {i // Ideal.span {p i ^ e i} = a} := ⟨fun x => h1 ⟨x.1, x.2⟩⟩
    have h4 : IsEmpty {j // Ideal.span {q j ^ d j} = a} := ⟨fun x => h2 ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty])
  let χ : RcfModule (Matrix.toLin' A) ≃ₗ[F[X]] RcfModule (Matrix.toLin' B) :=
    φ.trans (ω.trans ψ.symm)
  let ε : (Fin n → F) ≃ₗ[F] (Fin n → F) := (Module.AEval'.of (Matrix.toLin' A)).trans
    ((χ.restrictScalars F).trans (Module.AEval'.of (Matrix.toLin' B)).symm)
  have hε' : ∀ v, Module.AEval'.of (Matrix.toLin' B) (ε v) =
      χ (Module.AEval'.of (Matrix.toLin' A) v) := fun v => LinearEquiv.apply_symm_apply _ _
  have hε : ∀ v, ε (Matrix.toLin' A v) = Matrix.toLin' B (ε v) := by
    intro v
    apply (Module.AEval'.of (Matrix.toLin' B)).injective
    rw [hε', ← Module.AEval'.X_smul_of, ← Module.AEval'.X_smul_of, map_smul, hε']
  have hcomm : ε.toLinearMap ∘ₗ Matrix.toLin' A = Matrix.toLin' B ∘ₗ ε.toLinearMap :=
    LinearMap.ext hε
  have hm := congrArg LinearMap.toMatrix' hcomm
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin'] at hm
  have hPQ : LinearMap.toMatrix' ε.symm.toLinearMap * LinearMap.toMatrix' ε.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have hu := Matrix.isUnit_det_of_right_inverse hPQ
  refine ⟨_, hu, ?_⟩
  rw [Matrix.inv_eq_right_inv hPQ, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]

/-- The minimal polynomial of a matrix does not change when the field gets larger. -/
theorem rcf_minpoly_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : minpoly K (A.map f) = (minpoly F A).map f := by
  let _ := f.toAlgebra
  have hf : ∀ (a : F) (c : K), a • c = c * f a := fun a c => mul_comm _ _
  have hA : IsIntegral F A := Algebra.IsIntegral.isIntegral A
  have hAK : IsIntegral K (A.map f) := Algebra.IsIntegral.isIntegral _
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K)
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hl1 : l 1 = 1 := by
    have h := LinearMap.congr_fun hl (1 : F)
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at h
  set g := minpoly K (A.map f) with hg
  have hgm : g.Monic := minpoly.monic hAK
  let h : F[X] := ∑ i ∈ Finset.range (g.natDegree + 1), monomial i (l (g.coeff i))
  have hdeg : h.natDegree ≤ g.natDegree := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hcoeff : h.coeff g.natDegree = 1 := by
    have h1 : h.coeff g.natDegree =
        ∑ i ∈ Finset.range (g.natDegree + 1), (monomial i (l (g.coeff i))).coeff g.natDegree :=
      finsetSum_coeff _ _ _
    rw [h1, Finset.sum_eq_single g.natDegree, coeff_monomial_same, hgm.coeff_natDegree, hl1]
    · intro i _ hi
      simp [coeff_monomial, hi]
    · intro hi
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hi
  have hmonic : h.Monic := monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff
  have hzero : aeval A h = 0 := by
    ext a b
    have h0 : aeval (A.map f) g = 0 := minpoly.aeval K (A.map f)
    have hpow : ∀ i : ℕ, A.map f ^ i = (A ^ i).map f := fun i => (map_pow f.mapMatrix A i).symm
    rw [aeval_eq_sum_range] at h0
    have h1 := congrArg l (congrFun (congrFun h0 a) b)
    rw [Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero] at h1
    simp only [h, map_sum, aeval_monomial, Matrix.sum_apply, Matrix.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpow, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← hf, map_smul,
      ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hle : (minpoly F A).natDegree ≤ g.natDegree :=
    (natDegree_le_natDegree (minpoly.min F A hmonic hzero)).trans hdeg
  have hdvd : g ∣ (minpoly F A).map f := minpoly.dvd _ _ (by
    rw [rcf_aeval_map, minpoly.aeval]
    exact Matrix.map_zero _ (map_zero f))
  exact (eq_of_monic_of_dvd_of_natDegree_le hgm ((minpoly.monic hA).map f) hdvd
    (by rwa [natDegree_map])).symm

/-- Part 1 of `rcf_field_independent`: the invariant factors do not change when the field gets
larger. -/
theorem rcf_invariantFactors_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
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

/-- Let `F ⊆ K` be fields, and let `A` and `B` be `n × n` matrices over `F`.

1. The invariant factors of `A` over `K` are its invariant factors over `F`.
2. If `A` and `B` are similar over `K`, then they are similar over `F`.
3. The minimal polynomial of `A` is the same over `F` and over `K`.

In Lean: `F ⊆ K` is a ring map `f : F →+* K`, and `A` over `K` is `A.map f`. If `d` is the list of
the invariant factors of `A` over `F`, then the list of the images of `d` is the list of the
invariant factors of `A` over `K`. The proof of part 2 finds the number of the factors
`F[x] / (q^k)` of `V_A` from the ranks of the `q^j(A)`, which do not depend on the field. -/
@[book "thm:rcf-field-independent"]
theorem rcf_field_independent {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    (∀ d : List F[X], RcfInvariantFactors A d →
      RcfInvariantFactors (A.map f) (d.map (Polynomial.map f))) ∧
    ((∃ S : Matrix (Fin n) (Fin n) K, IsUnit S.det ∧ A.map f = S * B.map f * S⁻¹) →
      ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * B * P⁻¹) ∧
    minpoly K (A.map f) = (minpoly F A).map f := by
  refine ⟨rcf_invariantFactors_map f A, ?_, rcf_minpoly_map f A⟩
  rintro ⟨S, hS, hAB⟩
  refine rcf_similar_of_rank A B fun r => ?_
  have hs : SemiconjBy S (B.map f) (A.map f) := by
    rw [SemiconjBy, hAB, Matrix.mul_assoc _ S⁻¹ S, Matrix.nonsing_inv_mul S hS, Matrix.mul_one]
  have hr : ∀ p : K[X], S * aeval (B.map f) p = aeval (A.map f) p * S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial m a =>
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.mul_smul,
        Matrix.smul_mul, (hs.pow_right m).eq]
  rw [← rcf_rank_map f (aeval A r), ← rcf_rank_map f (aeval B r), ← rcf_aeval_map, ← rcf_aeval_map,
    ← Matrix.rank_mul_eq_left_of_isUnit_det S _ hS, ← hr,
    Matrix.rank_mul_eq_right_of_isUnit_det S _ hS]

end Math3.A2
