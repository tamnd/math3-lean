/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# A6 Chapter 4: Modules over a principal ideal domain

This module states and proves results of Chapter 4 of the volume A6.

* The Hermite normal form of an integer matrix.
* Linear systems: the change of variables by invertible matrices `P` and `Q`.
* Chip firing on a graph and the critical group.
* A module killed by a product of pairwise coprime polynomials splits into its parts.
* Linear recurrences: the space of solutions splits along the factors of the polynomial.
* In the ideal `(x, y)` of `k[x, y]` any two elements are linearly dependent.

Not stated here: parts 2 and 3 of `thm:pidm-integer-systems` (the solutions from the Smith
normal form), parts 2 and 3 of `thm:pidm-recurrence`, the facts that `(x, y)` is not free, is
indecomposable and is not a direct sum of cyclic modules, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function Polynomial
open scoped Matrix

section Systems

/-- **Definition (Hermite normal form).** An `m × n` integer matrix `H` is in Hermite normal
form when, for some `r ≥ 0`: 1. the rows `1, ..., r` are nonzero and the rows `r + 1, ..., m`
are zero; 2. the first nonzero entry of row `i`, its pivot, lies in column `j_i`, with
`j_1 < j_2 < ... < j_r`; 3. each pivot is positive; 4. above each pivot the entries are
reduced: `0 ≤ h_{k j_i} < h_{i j_i}` for `k < i`.

In Lean: rows and pivots are indexed from `0`. The map `j` gives the pivot columns of the first
`r` rows. A row with a positive pivot is nonzero, so condition 1 needs only the zero rows. -/
@[book "def:pidm-hermite-form"]
def IsHermiteFormBook {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (r : ℕ) (hr : r ≤ m) (j : Fin r → Fin n), StrictMono j ∧
    (∀ i : Fin m, r ≤ i.val → H i = 0) ∧
    (∀ i : Fin r, 0 < H (Fin.castLE hr i) (j i) ∧
      ∀ c, c < j i → H (Fin.castLE hr i) c = 0) ∧
    ∀ i k : Fin r, k < i →
      0 ≤ H (Fin.castLE hr k) (j i) ∧ H (Fin.castLE hr k) (j i) < H (Fin.castLE hr i) (j i)

/-- **Theorem (linear systems over a principal ideal domain).** Let `D = P A Q` be the Smith
normal form of `A`, with nonzero diagonal entries `d_1, ..., d_r`, and let `c = P b`. 1. The
system `A x = b` has a solution in `R^n` exactly when `d_i ∣ c_i` for `i ≤ r` and `c_i = 0` for
`r < i ≤ m`. 2. In that case the solutions are `x = Q y`, with `y = (c_1/d_1, ..., c_r/d_r,
t_{r+1}, ..., t_n)` and `t_{r+1}, ..., t_n ∈ R` arbitrary, so they form
`x_0 + R q_{r+1} + ... + R q_n`. 3. These columns form a basis of `{x ∈ R^n : A x = 0}`.

In Lean: partial, the reduction step only. For invertible `P` and `Q` the system `A x = b` has
a solution exactly when `(P A Q) y = P b` has one, and then `x = Q y` solves `A x = b`. -/
@[book "thm:pidm-integer-systems"]
theorem integer_systems_book {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (P : Matrix (Fin m) (Fin m) R)
    (Q : Matrix (Fin n) (Fin n) R) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    ((∃ x, A *ᵥ x = b) ↔ ∃ y, (P * A * Q) *ᵥ y = P *ᵥ b) ∧
      ∀ y, (P * A * Q) *ᵥ y = P *ᵥ b → A *ᵥ (Q *ᵥ y) = b := by
  have key : ∀ y, (P * A * Q) *ᵥ y = P *ᵥ b → A *ᵥ (Q *ᵥ y) = b := by
    intro y hy
    have h := congrArg (P⁻¹ *ᵥ ·) hy
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
      Matrix.one_mul, Matrix.one_mulVec] at h
    rw [Matrix.mulVec_mulVec]
    exact h
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨Q⁻¹ *ᵥ x, ?_⟩, fun ⟨y, hy⟩ => ⟨Q *ᵥ y, key y hy⟩⟩, key⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hx]

end Systems

section Chips

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Definition (chip firing).** To fire a vertex `v` of `G` is to move one chip from `v`
along each edge at `v`: `v` loses `deg v` chips, and each neighbour of `v` gains one. On
configurations, firing `v` is the map `c ↦ c - L e_v`. A process of repeated firing is called
chip firing.

In Lean: `FireBook G v c = c - L e_v` with `L` the Laplacian matrix `SimpleGraph.lapMatrix`.
The process of firing the vertices of a list in order is `FireListBook`. -/
@[book "def:pidm-chip-firing"]
noncomputable def FireBook (v : V) (c : V → ℤ) : V → ℤ :=
  c - G.lapMatrix ℤ *ᵥ Pi.single v 1

/-- Chip firing: fire the vertices of the list `l` in order. -/
noncomputable def FireListBook (l : List V) (c : V → ℤ) : V → ℤ :=
  l.foldl (fun d v => FireBook G v d) c

/-- **Definition (critical group).** The critical group of `G` is
`K(G) = Z^{n-1} / L_q Z^{n-1}`.

In Lean: `L_q` is the Laplacian with the row and the column of the vertex `q` removed, as a
matrix on the other vertices, and `K(G)` is the quotient of `Z^{V - q}` by the range of
`L_q`. -/
@[book "def:pidm-critical-group"]
abbrev CriticalGroupBook (q : V) : Type _ :=
  ({v // v ≠ q} → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix
    (fun v : {v // v ≠ q} => v.1) (fun v : {v // v ≠ q} => v.1)).mulVecLin

end Chips

section Torsion

/-- **Lemma (splitting a module killed by a product).** Let `F` be a field, `M` an
`F[x]`-module, and `f = f_1 f_2 ⋯ f_s` with `f_1, ..., f_s ∈ F[x]` pairwise coprime. If
`f M = 0`, then `M = M_1 ⊕ ... ⊕ M_s` with `M_i = {m ∈ M : f_i m = 0}`.

In Lean: Mathlib's `Submodule.torsionBy_isInternal`. The `M_i` are the submodules
`Submodule.torsionBy F[X] M (f i)`, and `M` is their internal direct sum. -/
@[book "lem:pidm-primary"]
theorem primary_book {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F[X] M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F[X])
    (hf : (s : Set ι).Pairwise fun i j => IsCoprime (f i) (f j))
    (hM : Module.IsTorsionBy F[X] M (∏ i ∈ s, f i)) :
    DirectSum.IsInternal fun i : s => Submodule.torsionBy F[X] M (f i) :=
  Submodule.torsionBy_isInternal hf hM

/-- The shift `(s_n) ↦ (s_{n+1})` of sequences in `k`. -/
def shiftBook (k : Type*) [Field k] : Module.End k (ℕ → k) where
  toFun s n := s (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The space `S_f` of the sequences `s` with `f(shift) s = 0`. The variable `x` of `k[x]`
acts on sequences by the shift. -/
noncomputable abbrev SolSpaceBook (k : Type*) [Field k] (f : k[X]) :
    Submodule k[X] (Module.AEval' (shiftBook k)) :=
  Submodule.torsionBy k[X] (Module.AEval' (shiftBook k)) f

/-- For distinct `λ_i`, the powers `(x - λ_i)^{m_i}` are pairwise coprime. -/
theorem coprime_pow_book {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (lam : ι → k)
    (hlam : Set.InjOn lam s) (m : ι → ℕ) :
    (s : Set ι).Pairwise fun i j => IsCoprime ((X - C (lam i)) ^ m i) ((X - C (lam j)) ^ m j) := by
  intro i hi j hj hij
  exact (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr fun h => hij (hlam hi hj h)).isUnit).pow

/-- **Theorem (linear recurrences).** Let `k` be a field of characteristic `0`, and let
`f = (x - λ_1)^{m_1} ⋯ (x - λ_s)^{m_s}` with distinct nonzero `λ_i ∈ k`.
1. `S_f = S_{(x - λ_1)^{m_1}} ⊕ ... ⊕ S_{(x - λ_s)^{m_s}}`. 2. For `λ ≠ 0` and `m ≥ 1`,
`S_{(x - λ)^m} = {(p(n) λ^n)_{n ≥ 0} : p ∈ k[t], deg p < m}`. 3. The sequences
`(n^j λ_i^n)_n` with `1 ≤ i ≤ s` and `0 ≤ j < m_i` form a basis of `S_f`.

In Lean: partial, part 1 only, for any field and any `k[x]`-module `M`, with `S_f` the part
of `M` killed by `f`. For the sequences, with `x` acting by the shift, this `S_f` is
`SolSpaceBook k f`. The part of `S_f` killed by `(x - λ_i)^{m_i}` is `S_{(x - λ_i)^{m_i}}`, and
`S_f` is the internal direct sum of these parts. -/
@[book "thm:pidm-recurrence"]
theorem recurrence_book {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k[X] M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → k) (hlam : Set.InjOn lam s)
    (m : ι → ℕ) :
    DirectSum.IsInternal fun i : s => Submodule.torsionBy k[X]
      (Submodule.torsionBy k[X] M (∏ j ∈ s, (X - C (lam j)) ^ m j)) ((X - C (lam i)) ^ m i) := by
  exact primary_book s (fun j => (X - C (lam j)) ^ m j) (coprime_pow_book s lam hlam m)
    (Submodule.torsionBy_isTorsionBy _)

end Torsion

section Ideal

/-- **Proposition (the ideal `(x, y)`).** Let `R = k[x, y]` and `𝔪 = (x, y)`. 1. Any two
elements of `𝔪` are linearly dependent over `R`, and `𝔪` is not free. 2. `𝔪` is
indecomposable: if `𝔪 = N_1 ⊕ N_2`, then `N_1 = 0` or `N_2 = 0`. 3. `𝔪` is not a direct sum of
cyclic modules.

In Lean: partial, the first claim of part 1 only. For `a, b ∈ 𝔪` the relation
`b a - a b = 0` shows that `a, b` are not linearly independent. -/
@[book "prop:pidm-xy-not-free"]
theorem xy_dependent_book {k : Type*} [Field k]
    (a b : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 2) k))) :
    ¬ LinearIndependent (MvPolynomial (Fin 2) k) ![a, b] := by
  intro h
  have h2 := LinearIndependent.pair_iff.mp h
  by_cases ha : a = 0
  · exact one_ne_zero (h2 1 0 (by simp [ha])).1
  · refine ha (Subtype.ext (neg_eq_zero.mp (h2 (b : MvPolynomial (Fin 2) k)
      (-(a : MvPolynomial (Fin 2) k)) ?_).2))
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero]
    ring

end Ideal

end Math3.A6
