/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Math3.A4.Ch08Modules

/-!
# A4 Chapter 9: Modules over a Principal Ideal Domain

The statements of Chapter 9 of A4 Rings. A submodule of `R^n` over a principal ideal domain is
free by `Submodule.nonempty_basis_of_pid`, and a finitely generated torsion-free module is free by
`Module.free_of_finite_type_torsion_free'`. The splitting `R/(d) ≅ ⊕ R/(p_i^{e_i})` comes from the
Chinese remainder theorem `Ideal.quotientInfRingEquivPiQuotient`.

The existence of the Smith normal form with the divisibility chain, the invariant factor form of
the structure theorem, the uniqueness statements and the counts are not stated here: Mathlib does
not have the Smith normal form of a matrix with `d_1 ∣ d_2 ∣ ⋯`. These are `thm:snf-smith`,
`prop:snf-minors`, `prop:snf-stacked`, `cor:snf-quotient-of-stacked`, `thm:snf-structure`,
`prop:snf-annihilator`, `def:snf-elementary-divisors`, `thm:snf-elementary`,
`thm:snf-uniqueness`, `cor:snf-torsion-split`, `prop:snf-generators`, `cor:snf-cyclic-test`,
`cor:snf-abelian-groups` and `prop:snf-sublattice-count`.
-/

namespace Math3.A4

open Function

section Matrices

variable {R : Type*} [CommRing R]

/-- Two `n × k` matrices are equivalent when `B = PAQ` for invertible `P` and `Q`. -/
@[book "def:snf-equivalent"]
def MatrixEquivalent {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin k) (Fin k) R), IsUnit P ∧ IsUnit Q ∧
    B = P * A * Q

/-- The diagonal entry `d_{ii}` of an `n × k` matrix, and `0` past the end of the diagonal. -/
def diagEntry {n k : ℕ} (D : Matrix (Fin n) (Fin k) R) (i : ℕ) : R :=
  if h : i < n ∧ i < k then D ⟨i, h.1⟩ ⟨i, h.2⟩ else 0

/-- A matrix is in Smith normal form when its entries off the diagonal are `0` and its diagonal
entries satisfy `d_1 ∣ d_2 ∣ ⋯ ∣ d_m` with `m = min(n, k)`. -/
@[book "def:snf-smith-form"]
def IsSmithForm {n k : ℕ} (D : Matrix (Fin n) (Fin k) R) : Prop :=
  (∀ (i : Fin n) (j : Fin k), (i : ℕ) ≠ j → D i j = 0) ∧
    ∀ i : ℕ, i + 1 < min n k → diagEntry D i ∣ diagEntry D (i + 1)

open Matrix in
/-- The Bézout step: if `g = sa + tb` and `a = g a'`, `b = g b'` with `g ≠ 0`, then
`U = [[s, t], [-b', a']]` has determinant `1` and sends `(a, b)` to `(g, 0)`. -/
@[book "lem:snf-bezout-step"]
theorem bezout_step [IsDomain R] {a b g s t a' b' : R} (hg : g ≠ 0) (hgst : g = s * a + t * b)
    (ha : a = g * a') (hb : b = g * b') :
    (!![s, t; -b', a'] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
      (!![s, t; -b', a'] : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0] := by
  have hdet : s * a' + t * b' = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one]
    linear_combination hgst.symm - s * ha - t * hb
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hdet
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hgst]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [ha, hb]
      ring

end Matrices

section PID

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain, a submodule of `R^n` is free of rank at most `n`. -/
@[book "thm:snf-submodule-free"]
theorem submodule_free (n : ℕ) (N : Submodule R (Fin n → R)) :
    ∃ k ≤ n, Nonempty (Module.Basis (Fin k) R N) := by
  obtain ⟨k, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (Fin n)) N
  refine ⟨k, ?_, ⟨b⟩⟩
  have h2 := Submodule.finrank_le N
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h2
  exact h2

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- The vectors of a basis of a submodule `K` span `K`. -/
theorem span_range_basis_coe {V ι : Type*} [AddCommGroup V] [Module R V] (K : Submodule R V)
    (b : Module.Basis ι R K) : Submodule.span R (Set.range fun i => (b i : V)) = K := by
  have : (fun i => (b i : V)) = K.subtype ∘ b := rfl
  rw [this, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Let `M` be spanned by `n` elements over a principal ideal domain. Every submodule of `M` is
spanned by at most `n` elements, and `M` has an `n × k` presentation matrix with `k ≤ n` and
independent columns. -/
@[book "prop:snf-presentation-exists"]
theorem presentation_exists {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ) (m : Fin n → M)
    (hm : Submodule.span R (Set.range m) = ⊤) :
    (∀ N : Submodule R M, ∃ k ≤ n, ∃ g : Fin k → M, Submodule.span R (Set.range g) = N) ∧
      ∃ k ≤ n, ∃ A : Matrix (Fin n) (Fin k) R, LinearIndependent R A.col ∧
        IsPresentationMatrix A M := by
  set π := (Pi.basisFun R (Fin n)).constr R m
  have hπ : Surjective π := (quotient_of_free (Pi.basisFun R (Fin n)) m hm).1
  refine ⟨fun N => ?_, ?_⟩
  · obtain ⟨k, hk, ⟨b⟩⟩ := submodule_free n (N.comap π)
    refine ⟨k, hk, π ∘ fun i => (b i : Fin n → R), ?_⟩
    rw [Set.range_comp, Submodule.span_image, span_range_basis_coe,
      Submodule.map_comap_eq_of_surjective hπ]
  · obtain ⟨k, hk, ⟨b⟩⟩ := submodule_free n (LinearMap.ker π)
    let A : Matrix (Fin n) (Fin k) R := fun i j => (b j : Fin n → R) i
    have hcol : A.col = fun j => (b j : Fin n → R) := rfl
    have hA : colSpan A = LinearMap.ker π := by
      rw [colSpan_eq, hcol, span_range_basis_coe]
    refine ⟨k, hk, A, ?_, ⟨(π.quotKerEquivOfSurjective hπ).symm.trans
      (Submodule.quotEquivOfEq _ _ hA.symm)⟩⟩
    rw [hcol]
    exact b.linearIndependent.map' (LinearMap.ker π).subtype (Submodule.ker_subtype _)

/-- A finitely generated torsion-free module over a principal ideal domain is free. -/
@[book "cor:snf-torsion-free"]
theorem torsion_free_free {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : IsTorsionFree R M) : Module.Free R M := by
  have : Module.IsTorsionFree R M := ⟨fun r hr x y hxy => by
    have h0 : r • (x - y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (h _ ⟨r, hr.ne_zero, h0⟩)⟩
  exact Module.free_of_finite_type_torsion_free'

/-- The rank `s` and the invariant factors `d_1 ∣ ⋯ ∣ d_t` of `M`: nonzero elements that are not
units, with `M ≅ R^s ⊕ R/(d_1) ⊕ ⋯ ⊕ R/(d_t)`. -/
@[book "def:snf-invariant-factors"]
def AreInvariantFactors (M : Type*) [AddCommGroup M] [Module R M] (s : ℕ) {t : ℕ}
    (d : Fin t → R) : Prop :=
  (∀ i, d i ≠ 0 ∧ ¬IsUnit (d i)) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    Nonempty (M ≃ₗ[R] (Fin s → R) × ∀ i, R ⧸ Ideal.span {d i})

omit [IsDomain R] in
/-- If `d = u p_1^{e_1} ⋯ p_k^{e_k}` with irreducible `p_i`, no two of them associates, then
`a + (d) ↦ (a + (p_i^{e_i}))_i` is an isomorphism `R/(d) ≅ R/(p_1^{e_1}) ⊕ ⋯ ⊕ R/(p_k^{e_k})`. -/
@[book "prop:snf-crt-split"]
theorem crt_split {k : ℕ} (u : Rˣ) (p : Fin k → R) (e : Fin k → ℕ) (hp : ∀ i, Irreducible (p i))
    (hpa : Pairwise fun i j => ¬Associated (p i) (p j)) (d : R) (hd : d = u * ∏ i, p i ^ e i) :
    ∃ φ : (R ⧸ Ideal.span {d}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {p i ^ e i},
      ∀ a : R, φ (Ideal.Quotient.mk _ a) = fun _ => Ideal.Quotient.mk _ a := by
  have hcop : ∀ i j, i ≠ j → IsCoprime (p i ^ e i) (p j ^ e j) := fun i j hij =>
    ((hp i).coprime_iff_not_dvd.mpr fun h => hpa hij ((hp i).associated_of_dvd (hp j) h)).pow
  have hI : Ideal.span {d} = ⨅ i, Ideal.span {p i ^ e i} := by
    rw [Ideal.iInf_span_singleton hcop, hd, Ideal.span_singleton_mul_left_unit u.isUnit]
  let φ := (Ideal.quotEquivOfEq hI).trans (Ideal.quotientInfRingEquivPiQuotient
    (fun i => Ideal.span {p i ^ e i})
    (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop i j hij)))
  exact ⟨(AlgEquiv.ofRingEquiv (f := φ) fun a => rfl).toLinearEquiv, fun a => rfl⟩

end PID

end Math3.A4
