/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.RCLike.Lemmas
import Math3.Core

/-!
# S23 Chapter 11: Every polynomial has a root

Polynomials with complex coefficients are `ℂ[X]`. A polynomial with real coefficients is a
`q : ℝ[X]`, and its value at a complex number `z` is `aeval z q`. The roots of `p`, each as often
as its multiplicity, are the multiset `p.roots`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate Polynomial

/-- `p(c) = 0` exactly when `p(z) = (z - c) q(z)` for a polynomial `q`. -/
@[book "thm:fta-factor"]
theorem fta_factor (p : ℂ[X]) (c : ℂ) : p.IsRoot c ↔ ∃ q : ℂ[X], p = (X - C c) * q :=
  dvd_iff_isRoot.symm

/-- Part of `thm:fta-factor`: if `p = (z - c) q`, then `q` has degree one less than `p` and the same
leading coefficient. -/
theorem fta_factor_degree {p q : ℂ[X]} (c : ℂ) (h : p = (X - C c) * q) :
    q.natDegree = p.natDegree - 1 ∧ q.leadingCoeff = p.leadingCoeff := by
  subst h
  refine ⟨?_, by rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]
    omega

/-- A polynomial `p ≠ 0` of degree `n` has at most `n` different roots. -/
@[book "cor:fta-at-most-n"]
theorem fta_at_most_n (p : ℂ[X]) (hp : p ≠ 0) (s : Finset ℂ) (hs : ∀ z ∈ s, p.IsRoot z) :
    s.card ≤ p.natDegree :=
  calc s.card ≤ p.roots.toFinset.card :=
        Finset.card_le_card fun z hz => by
          rw [Multiset.mem_toFinset, mem_roots hp]
          exact hs z hz
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- Every polynomial of degree `n ≥ 1` with complex coefficients has a
complex root. -/
@[book "thm:fta-fundamental"]
theorem fta_fundamental (p : ℂ[X]) (hp : 1 ≤ p.natDegree) : ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)

/-- `p` has `n` roots counted with multiplicity, and
`p(z) = aₙ (z - z₁) ⋯ (z - zₙ)`. -/
@[book "cor:fta-linear-factors"]
theorem fta_linear_factors (p : ℂ[X]) :
    Multiset.card p.roots = p.natDegree ∧
      C p.leadingCoeff * (p.roots.map fun z => X - C z).prod = p := by
  have h : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  exact ⟨h, C_leadingCoeff_mul_prod_multiset_X_sub_C h⟩

/-- If `c` is a root of a polynomial with real coefficients, so is
`c̄`. -/
@[book "thm:fta-conjugate-roots"]
theorem fta_conjugate_roots (q : ℝ[X]) (c : ℂ) (h : aeval c q = 0) : aeval (conj c) q = 0 := by
  rw [Polynomial.aeval_conj, h, map_zero]

/-- With `n = deg p`, `aₙ₋ₖ = aₙ (-1)ᵏ eₖ`, where `eₖ` is the sum of the
products of `k` of the roots. -/
@[book "thm:fta-vieta"]
theorem fta_vieta (p : ℂ[X]) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.coeff (p.natDegree - k) = p.leadingCoeff * (-1) ^ k * p.roots.esymm k := by
  have h := coeff_eq_esymm_roots_of_card (fta_linear_factors p).1 (Nat.sub_le p.natDegree k)
  rwa [Nat.sub_sub_self hk] at h

end Math3.S23
