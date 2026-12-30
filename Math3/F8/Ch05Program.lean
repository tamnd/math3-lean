/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Splits
import Math3.F8.Ch05Elimination

/-!
# F8 Chapter 5: the program that eliminates one quantifier

This module gives the program of Chapter 5 of the volume F8 that eliminates one quantifier in an
algebraically closed field, and proves that it is correct.

* Pseudo-division of polynomials over a commutative ring.
* The program, as a recursive function from lists of polynomials to formulas.
* The output is quantifier-free, and it is correct in each algebraically closed field.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Polynomial

universe u v w

/-! ### Pseudo-division -/

section PseudoDivision

variable {R : Type u} [CommRing R]

/-- The number `1 + deg p`, and `0` for `p = 0`. -/
noncomputable def acfmSize (p : R[X]) : ℕ :=
  open Classical in if p = 0 then 0 else p.natDegree + 1

theorem acfm_size_zero : acfmSize (0 : R[X]) = 0 := by
  rw [acfmSize]
  exact ite_eq_left rfl

theorem acfm_size_of_ne {p : R[X]} (h : p ≠ 0) : acfmSize p = p.natDegree + 1 := by
  exact ite_eq_right h

theorem acfm_size_lt {p : R[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) : acfmSize p < n + 1 := by
  by_cases h0 : p = 0
  · rw [h0, acfm_size_zero]
    exact n.succ_pos
  · rw [acfm_size_of_ne h0]
    exact Nat.succ_lt_succ (h.resolve_left h0)

/-- The polynomial `g' = c g - b x^(e - d) p` of one step of the pseudo-division, where `c` and `b`
are the leading coefficients of `p` and `g`, and `d` and `e` are their degrees. -/
noncomputable def acfmStep (p g : R[X]) : R[X] :=
  C p.leadingCoeff * g - C g.leadingCoeff * X ^ (g.natDegree - p.natDegree) * p

theorem acfm_step_degree {p g : R[X]} (h : p.natDegree ≤ g.natDegree) :
    acfmStep p g = 0 ∨ (acfmStep p g).natDegree < g.natDegree := by
  have h1 : (acfmStep p g).natDegree ≤ g.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _)
      (natDegree_mul_le.trans ?_))
    refine (Nat.add_le_add_right (natDegree_C_mul_X_pow_le _ _) _).trans_eq ?_
    exact Nat.sub_add_cancel h
  have h2 : (acfmStep p g).coeff g.natDegree = 0 := by
    have h3 : (C g.leadingCoeff * X ^ (g.natDegree - p.natDegree) * p).coeff g.natDegree =
        g.leadingCoeff * p.leadingCoeff := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le _ _),
        Nat.sub_sub_self h]
      rfl
    rw [acfmStep, coeff_sub, h3, coeff_C_mul, mul_comm]
    exact sub_self _
  by_cases h0 : acfmStep p g = 0
  · exact Or.inl h0
  · refine Or.inr (h1.lt_of_ne fun h3 => h0 (leadingCoeff_eq_zero.1 ?_))
    rw [leadingCoeff, h3, h2]

theorem acfm_step_size {p g : R[X]} (h : ¬ (g = 0 ∨ g.natDegree < p.natDegree)) :
    acfmSize (acfmStep p g) < acfmSize g := by
  rw [not_or, not_lt] at h
  rw [acfm_size_of_ne h.1]
  exact acfm_size_lt (acfm_step_degree h.2)

/-- The pseudo-remainder `prem(g, p)`, computed by the steps of the proof of the pseudo-division. If
`g = 0` or `deg g < deg p`, it is `g`. Otherwise let `r'` be the pseudo-remainder of
`g' = c g - b x^(e - d) p` and `k' = max(e' - d + 1, 0)`. Then it is `c^(e - d - k') r'`. -/
noncomputable def acfmPrem (p g : R[X]) : R[X] :=
  open Classical in
  if _h : g = 0 ∨ g.natDegree < p.natDegree then g
  else C (p.leadingCoeff ^ (g.natDegree - p.natDegree -
    ((acfmStep p g).natDegree + 1 - p.natDegree))) * acfmPrem p (acfmStep p g)
termination_by acfmSize g
decreasing_by exact acfm_step_size _h

theorem acfm_prem_spec (p g : R[X]) :
    (∃ s : R[X], C (p.leadingCoeff ^ (g.natDegree + 1 - p.natDegree)) * g =
      s * p + acfmPrem p g) ∧
      (acfmPrem p g = 0 ∨ (acfmPrem p g).natDegree < p.natDegree) := by
  classical
  induction hn : acfmSize g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases h : g = 0 ∨ g.natDegree < p.natDegree
    · have h1 : acfmPrem p g = g := by rw [acfmPrem, dite_eq_left h]
      rw [h1]
      refine ⟨?_, h⟩
      obtain rfl | h := h
      · exact ⟨0, by rw [mul_zero, zero_mul, zero_add]⟩
      · refine ⟨0, ?_⟩
        rw [Nat.sub_eq_zero_of_le h, pow_zero, C_1, one_mul, zero_mul, zero_add]
    · have h1 : acfmPrem p g = C (p.leadingCoeff ^ (g.natDegree - p.natDegree -
          ((acfmStep p g).natDegree + 1 - p.natDegree))) * acfmPrem p (acfmStep p g) := by
        rw [acfmPrem, dite_eq_right h]
      obtain ⟨⟨s, hs⟩, h2⟩ := ih _ (hn ▸ acfm_step_size h) (acfmStep p g) rfl
      have h3 : p.natDegree ≤ g.natDegree := not_lt.1 fun h3 => h (Or.inr h3)
      rw [h1]
      constructor
      · obtain h4 | h4 := acfm_step_degree h3
        · refine ⟨C (p.leadingCoeff ^ (g.natDegree - p.natDegree)) *
            (C g.leadingCoeff * X ^ (g.natDegree - p.natDegree)), ?_⟩
          have h5 : acfmPrem p (acfmStep p g) = 0 := by
            rw [h4, acfmPrem, dite_eq_left (Or.inl rfl)]
          rw [h5, mul_zero, add_zero, Nat.succ_sub h3, pow_succ, C_mul, mul_assoc, mul_assoc]
          exact congrArg _ (sub_eq_zero.1 h4)
        · set k := (acfmStep p g).natDegree + 1 - p.natDegree with hk
          have h5 : g.natDegree - p.natDegree = g.natDegree - p.natDegree - k + k :=
            (Nat.sub_add_cancel (by omega)).symm
          refine ⟨C (p.leadingCoeff ^ (g.natDegree - p.natDegree - k)) * s +
            C (p.leadingCoeff ^ (g.natDegree - p.natDegree)) *
              (C g.leadingCoeff * X ^ (g.natDegree - p.natDegree)), ?_⟩
          have h6 : C p.leadingCoeff * g = acfmStep p g +
              C g.leadingCoeff * X ^ (g.natDegree - p.natDegree) * p := (sub_add_cancel _ _).symm
          have h7 : (C (p.leadingCoeff ^ (g.natDegree - p.natDegree)) : R[X]) =
              C (p.leadingCoeff ^ (g.natDegree - p.natDegree - k)) * C (p.leadingCoeff ^ k) := by
            rw [← C_mul, ← pow_add, ← h5]
          rw [Nat.succ_sub h3, pow_succ, C_mul, mul_assoc, h6, mul_add]
          have h8 : C (p.leadingCoeff ^ (g.natDegree - p.natDegree)) * acfmStep p g =
              C (p.leadingCoeff ^ (g.natDegree - p.natDegree - k)) * (s * p +
                acfmPrem p (acfmStep p g)) := by
            rw [h7, mul_assoc, hs]
          rw [h8]
          ring
      · by_cases h5 : C (p.leadingCoeff ^ (g.natDegree - p.natDegree -
            ((acfmStep p g).natDegree + 1 - p.natDegree))) * acfmPrem p (acfmStep p g) = 0
        · exact Or.inl h5
        · refine Or.inr ((natDegree_C_mul_le _ _).trans_lt (h2.resolve_left fun h6 => h5 ?_))
          rw [h6, mul_zero]

/-- **Lemma (Pseudo-division).** Let `R` be a commutative ring, let `p ∈ R[x]` have degree `d` and
leading coefficient `c`, and let `g ∈ R[x]` have degree `e`. Put `k = max(e - d + 1, 0)`. Then there
are `s, r ∈ R[x]` with `c^k g = s p + r` and `r = 0` or `deg r < d`.

In Lean: `k` is the difference `e + 1 - d` of natural numbers, which is `0` for `e < d`. -/
@[book "lem:acfm-pseudo-division"]
theorem acfm_pseudo_division (p g : R[X]) :
    ∃ s r : R[X], C (p.leadingCoeff ^ (g.natDegree + 1 - p.natDegree)) * g = s * p + r ∧
      (r = 0 ∨ r.natDegree < p.natDegree) := by
  obtain ⟨⟨s, hs⟩, h⟩ := acfm_prem_spec p g
  exact ⟨s, acfmPrem p g, hs, h⟩

end PseudoDivision

/-! ### The three steps over a field -/

section Steps

variable {R : Type u} [CommRing R] {K : Type w} [Field K] (φ : R →+* K)

theorem acfm_exists_coeff (f : R[X]) :
    (∃ i ∈ f.support, φ (f.coeff i) ≠ 0) ↔ f.map φ ≠ 0 := by
  constructor
  · rintro ⟨i, -, h⟩ h0
    rw [← coeff_map, h0, coeff_zero] at h
    exact h rfl
  · intro h
    have hi : (f.map φ).coeff (f.map φ).natDegree ≠ 0 := leadingCoeff_ne_zero.2 h
    rw [coeff_map] at hi
    exact ⟨_, mem_support_iff.2 fun h0 => hi (h0 ▸ map_zero φ), hi⟩

/-- Step 2: some `x` has `q(x) ≠ 0` if and only if some coefficient of `q` is not `0`. -/
theorem acfm_step_two [Infinite K] (q : R[X]) :
    (∃ x : K, (q.map φ).eval x ≠ 0) ↔ ∃ i ∈ q.support, φ (q.coeff i) ≠ 0 := by
  rw [acfm_exists_coeff]
  constructor
  · rintro ⟨x, hx⟩ h
    exact hx (h ▸ eval_zero)
  · intro h
    by_contra h1
    exact h (Polynomial.funext fun x => (not_not.1 (not_exists.1 h1 x)).trans eval_zero.symm)

theorem acfm_prem_eval (p g : R[X]) {x : K} (hx : (p.map φ).eval x = 0) :
    φ p.leadingCoeff ^ (g.natDegree + 1 - p.natDegree) * (g.map φ).eval x =
      ((acfmPrem p g).map φ).eval x := by
  obtain ⟨⟨s, hs⟩, -⟩ := acfm_prem_spec p g
  have h := congrArg (fun f => (f.map φ).eval x) hs
  simpa only [Polynomial.map_mul, Polynomial.map_add, map_C, eval_mul, eval_add, eval_C, C_pow,
    Polynomial.map_pow, eval_pow, hx, mul_zero, zero_add] using h

/-- Step 5: at a root of `p` the polynomial `g` and its pseudo-remainder are `0` together. -/
theorem acfm_step_five {p : R[X]} (hp : φ p.leadingCoeff ≠ 0) (g : R[X]) {x : K}
    (hx : (p.map φ).eval x = 0) :
    ((acfmPrem p g).map φ).eval x = 0 ↔ (g.map φ).eval x = 0 := by
  rw [← acfm_prem_eval φ p g hx, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hp)

theorem acfm_prod_dvd (f : K[X]) (s : Multiset K) (h : ∀ a ∈ s, f.eval a = 0) :
    (s.map fun a => X - C a).prod ∣ f ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => exact one_dvd _
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (dvd_iff_isRoot.2 (h a (Multiset.mem_cons_self a s)))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- Step 4: some root of `p` is not a root of `q` if and only if some coefficient of the
pseudo-remainder of `q ^ d` is not `0`, where `d` is the degree of `p`. -/
theorem acfm_step_four [IsAlgClosed K] {p : R[X]} (hp : φ p.leadingCoeff ≠ 0) (q : R[X]) :
    (∃ x : K, (p.map φ).eval x = 0 ∧ (q.map φ).eval x ≠ 0) ↔
      ∃ i ∈ (acfmPrem p (q ^ p.natDegree)).support,
        φ ((acfmPrem p (q ^ p.natDegree)).coeff i) ≠ 0 := by
  rw [acfm_exists_coeff]
  constructor
  · rintro ⟨x, hx, hq⟩ h
    have h1 := (acfm_step_five φ hp (q ^ p.natDegree) hx).1 (h ▸ eval_zero)
    rw [Polynomial.map_pow, eval_pow] at h1
    exact pow_ne_zero _ hq h1
  · intro h
    by_contra h1
    have h2 : ∀ x : K, (p.map φ).eval x = 0 → (q.map φ).eval x = 0 := fun x hx =>
      not_not.1 fun hq => h1 ⟨x, hx, hq⟩
    have hd : (p.map φ).natDegree = p.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hp
    have hp0 : p.map φ ≠ 0 := fun h0 => hp (by
      rw [← coeff_natDegree, ← coeff_map, h0, coeff_zero])
    have hs := IsAlgClosed.splits (p.map φ)
    have h3 : p.map φ ∣ (q.map φ) ^ p.natDegree := by
      rw [← hd, hs.natDegree_eq_card_roots]
      refine Dvd.dvd.trans ?_ (acfm_prod_dvd (q.map φ) (p.map φ).roots fun a ha =>
        h2 a (isRoot_of_mem_roots ha))
      have h4 : IsUnit (C (p.map φ).leadingCoeff) :=
        isUnit_C.2 (leadingCoeff_ne_zero.2 hp0).isUnit
      conv_lhs => rw [hs.eq_prod_roots]
      exact h4.mul_left_dvd.2 dvd_rfl
    obtain ⟨⟨s, h5⟩, h6⟩ := acfm_prem_spec p (q ^ p.natDegree)
    have h7 := congrArg (Polynomial.map φ) h5
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at h7
    have h8 : p.map φ ∣ (acfmPrem p (q ^ p.natDegree)).map φ :=
      (dvd_add_right (Dvd.intro_left _ rfl)).1 (h7 ▸ h3.mul_left _)
    obtain h6 | h6 := h6
    · exact h (by rw [h6, Polynomial.map_zero])
    · exact h (eq_zero_of_dvd_of_natDegree_lt h8 ((natDegree_map_le.trans_lt h6).trans_eq hd.symm))

end Steps

/-! ### The program -/

section Lists

variable {R : Type u} [CommRing R]

/-- The number `μ(P)`: the sum of the numbers `1 + deg p` over the polynomials `p ≠ 0` of `P`. -/
noncomputable def acfmMeasure (P : List R[X]) : ℕ := (P.map acfmSize).sum

theorem acfm_exists_least {P : List R[X]} (h : P ≠ []) :
    ∃ p ∈ P, ∀ p' ∈ P, p.natDegree ≤ p'.natDegree := by
  obtain ⟨p, hp, h1⟩ := (measure (natDegree : R[X] → ℕ)).wf.has_min {p | p ∈ P}
    ⟨_, List.head_mem h⟩
  exact ⟨p, hp, fun p' hp' => not_lt.1 (h1 p' hp')⟩

/-- The polynomials of `P` that are not `0`. -/
noncomputable def acfmNonzero (P : List R[X]) : List R[X] :=
  open Classical in P.filter (· ≠ 0)

theorem acfm_mem_nonzero {P : List R[X]} {p : R[X]} : p ∈ acfmNonzero P ↔ p ∈ P ∧ p ≠ 0 := by
  classical rw [acfmNonzero, List.mem_filter, decide_eq_true_iff]

/-- A polynomial of least degree in a list that is not empty. -/
noncomputable def acfmLeast (P : List R[X]) (h : P ≠ []) : R[X] := (acfm_exists_least h).choose

/-- The other polynomials of the list. -/
noncomputable def acfmOthers (P : List R[X]) (h : P ≠ []) : List R[X] :=
  open Classical in P.erase (acfmLeast P h)

theorem acfm_least_perm (P : List R[X]) (h : P ≠ []) :
    P.Perm (acfmLeast P h :: acfmOthers P h) := by
  classical exact List.perm_cons_erase (acfm_exists_least h).choose_spec.1

theorem acfm_measure_nonzero (P : List R[X]) : acfmMeasure (acfmNonzero P) = acfmMeasure P := by
  classical
  induction P with
  | nil => rfl
  | cons p P ih =>
    by_cases h : p = 0
    · have h1 : acfmNonzero (p :: P) = acfmNonzero P :=
        List.filter_cons_of_neg fun h2 => of_decide_eq_true h2 h
      rw [h1, ih, h]
      exact (Nat.zero_add _).symm.trans (congrArg (· + acfmMeasure P) acfm_size_zero.symm)
    · have h1 : acfmNonzero (p :: P) = p :: acfmNonzero P :=
        List.filter_cons_of_pos (decide_eq_true h)
      rw [h1]
      exact congrArg (acfmSize p + ·) ih

theorem acfm_measure_least (P : List R[X]) (h : acfmNonzero P ≠ []) :
    acfmMeasure P = acfmSize (acfmLeast _ h) + acfmMeasure (acfmOthers _ h) :=
  (acfm_measure_nonzero P).symm.trans ((acfm_least_perm _ h).map acfmSize).sum_eq

theorem acfm_least_ne (P : List R[X]) (h : acfmNonzero P ≠ []) : acfmLeast _ h ≠ 0 :=
  (acfm_mem_nonzero.1 (acfm_exists_least h).choose_spec.1).2

/-- The first call of the program has a smaller measure. -/
theorem acfm_measure_first (P : List R[X]) (h : acfmNonzero P ≠ []) :
    acfmMeasure ((acfmLeast _ h - C (acfmLeast _ h).leadingCoeff * X ^ (acfmLeast _ h).natDegree) ::
      acfmOthers _ h) < acfmMeasure P := by
  rw [acfm_measure_least P h, self_sub_C_mul_X_pow, acfm_size_of_ne (acfm_least_ne P h)]
  exact Nat.add_lt_add_right (acfm_size_lt (eraseLead_natDegree_lt_or_eraseLead_eq_zero _).symm) _

/-- The second call of the program has a smaller measure. -/
theorem acfm_measure_second (P : List R[X]) (h : acfmNonzero P ≠ [])
    (h1 : acfmOthers _ h ≠ []) :
    acfmMeasure (acfmLeast _ h :: (acfmOthers _ h).map (acfmPrem (acfmLeast _ h))) <
      acfmMeasure P := by
  rw [acfm_measure_least P h]
  refine Nat.add_lt_add_left ?_ (acfmSize (acfmLeast _ h))
  rw [acfmMeasure, List.map_map]
  refine List.sum_lt_sum_of_ne_nil h1 _ _ fun p hp => ?_
  have h2 : p ∈ acfmNonzero P :=
    (acfm_least_perm _ h).mem_iff.2 (List.mem_cons_of_mem _ hp)
  rw [acfm_size_of_ne (acfm_mem_nonzero.1 h2).2]
  exact (acfm_size_lt (acfm_prem_spec _ p).2).trans_le
    (Nat.succ_le_succ ((acfm_exists_least h).choose_spec.2 p h2))

end Lists

section Program

variable {σ : Type v}

/-- The disjunction of the formulas `a ≠ 0` over the coefficients `a` of `q`. -/
noncomputable def acfmSomeCoeff (q : (MvPolynomial σ ℤ)[X]) : Language.ring.Formula σ :=
  (q.support.toList.map fun i => Formula.not (acfmZero (q.coeff i))).foldr (· ⊔ ·) ⊥

/-- **Algorithm (Elimination of one quantifier).** Input: a finite set `P ⊆ ℤ[y][x]` and
`q ∈ ℤ[y][x]`. Output: a quantifier-free formula `E(P, q)` in `y`.

1. Remove the polynomials that are `0` from `P`.
2. If `P` is empty, return the disjunction of the formulas `a ≠ 0` over the coefficients `a` of `q`.
   If `q = 0`, this is `⊥`.
3. Otherwise take `p ∈ P` of least degree `d`, with leading coefficient `c ∈ ℤ[y]`. Let `P₀` be `P`
   with `p` replaced by `p - c x^d`.
4. If `P = {p}`, let `F` be the disjunction of the formulas `a ≠ 0` over the coefficients `a` of
   `prem(q^d, p)`.
5. If `P` has other elements, let `P₁` be `P` with each `p' ≠ p` replaced by `prem(p', p)`, and let
   `F = E(P₁, q)`.
6. Return `(c = 0 ∧ E(P₀, q)) ∨ (c ≠ 0 ∧ F)`.

In Lean: `P` is a list, and `acfmNonzero`, `acfmLeast` and `acfmOthers` are the nonzero polynomials
of the list, the polynomial `p` and the list without `p`. The variables `y` can be indexed by any
type `σ`. The recursion is on the number `μ(P)`, so Lean accepts the definition only with the proof
that the program stops. -/
@[book "alg:acfm-projection"]
noncomputable def acfmEliminate (P : List (MvPolynomial σ ℤ)[X]) (q : (MvPolynomial σ ℤ)[X]) :
    Language.ring.Formula σ :=
  open Classical in
  if h : acfmNonzero P = [] then acfmSomeCoeff q
  else
    (acfmZero (acfmLeast _ h).leadingCoeff ⊓
      acfmEliminate ((acfmLeast _ h - C (acfmLeast _ h).leadingCoeff *
        X ^ (acfmLeast _ h).natDegree) :: acfmOthers _ h) q) ⊔
    (Formula.not (acfmZero (acfmLeast _ h).leadingCoeff) ⊓
      if _h1 : acfmOthers _ h = [] then
        acfmSomeCoeff (acfmPrem (acfmLeast _ h) (q ^ (acfmLeast _ h).natDegree))
      else acfmEliminate (acfmLeast _ h :: (acfmOthers _ h).map (acfmPrem (acfmLeast _ h))) q)
termination_by acfmMeasure P
decreasing_by
  · exact acfm_measure_first P h
  · exact acfm_measure_second P h _h1

theorem acfm_someCoeff_isQF (q : (MvPolynomial σ ℤ)[X]) :
    BoundedFormula.IsQF (acfmSomeCoeff q) := by
  rw [acfmSomeCoeff]
  induction q.support.toList with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (acfm_zero_isQF _).not.sup ih

theorem acfm_realize_someCoeff {K : Type w} [Field K] [Ring.CompatibleRing K]
    (q : (MvPolynomial σ ℤ)[X]) (b : σ → K) :
    (acfmSomeCoeff q).Realize b ↔
      ∃ i ∈ q.support, (MvPolynomial.aeval b).toRingHom (q.coeff i) ≠ 0 := by
  refine (BoundedFormula.realize_foldr_sup _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨_, h, h1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨i, Finset.mem_toList.1 hi, fun h2 => h1 ((acfm_realize_zero _ b).2 h2)⟩
  · rintro ⟨i, hi, h1⟩
    exact ⟨_, List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩,
      fun h2 => h1 ((acfm_realize_zero _ b).1 h2)⟩

/-- **Proposition (The program is correct).** The program stops. For each algebraically closed field
`K` and each `b ∈ Kᵐ`, the output holds at `b` if and only if some `x ∈ K` has `p(x, b) = 0` for all
`p ∈ P` and `q(x, b) ≠ 0`.

In Lean: that the program stops is part of the definition of `acfmEliminate`, a function that is
defined for all inputs. The first statement here is that the output is quantifier-free, as the
algorithm says. The polynomial `p(x, b)` in `x` is the image of `p` under the homomorphism
`ℤ[y] → K` that puts `b` for `y`. -/
@[book "prop:acfm-projection-correct"]
theorem acfm_projection_correct (P : List (MvPolynomial σ ℤ)[X]) (q : (MvPolynomial σ ℤ)[X]) :
    BoundedFormula.IsQF (acfmEliminate P q) ∧
    ∀ (K : Type w) [Field K] [Ring.CompatibleRing K] [IsAlgClosed K] (b : σ → K),
      (acfmEliminate P q).Realize b ↔
        ∃ x : K, (∀ p ∈ P, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0) ∧
          (q.map (MvPolynomial.aeval b).toRingHom).eval x ≠ 0 := by
  classical
  induction hn : acfmMeasure P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have h0 : ∀ {K : Type w} [Field K] (b : σ → K) (x : K),
        (∀ p ∈ P, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0) ↔
          ∀ p ∈ acfmNonzero P, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0 := by
      intro K _ b x
      refine ⟨fun h p hp => h p (acfm_mem_nonzero.1 hp).1, fun h p hp => ?_⟩
      by_cases hp0 : p = 0
      · rw [hp0, Polynomial.map_zero, eval_zero]
      · exact h p (acfm_mem_nonzero.2 ⟨hp, hp0⟩)
    by_cases h : acfmNonzero P = []
    · have h1 : acfmEliminate P q = acfmSomeCoeff q := by rw [acfmEliminate, dite_eq_left h]
      rw [h1]
      refine ⟨acfm_someCoeff_isQF q, fun K _ _ _ b => ?_⟩
      have _ : Infinite K := IsAlgClosed.instInfinite
      rw [acfm_realize_someCoeff, ← acfm_step_two]
      refine exists_congr fun x => ⟨fun hx => ⟨(h0 b x).2 fun p hp => ?_, hx⟩, fun hx => hx.2⟩
      rw [h] at hp
      exact absurd hp List.not_mem_nil
    · have ih1 := ih _ (hn ▸ acfm_measure_first P h) _ rfl
      have hP : ∀ {K : Type w} [Field K] (b : σ → K) (x : K),
          (∀ p ∈ P, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0) ↔
            ((acfmLeast _ h).map (MvPolynomial.aeval b).toRingHom).eval x = 0 ∧
            ∀ p ∈ acfmOthers _ h, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0 := by
        intro K _ b x
        rw [h0 b x, ← List.forall_mem_cons (p := fun p : (MvPolynomial σ ℤ)[X] =>
          (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0)]
        exact forall_congr' fun p => imp_congr_left (acfm_least_perm _ h).mem_iff
      set p := acfmLeast _ h with hp
      set l := acfmOthers _ h with hl
      suffices hF : ∃ F : Language.ring.Formula σ, acfmEliminate P q =
          (acfmZero p.leadingCoeff ⊓
            acfmEliminate ((p - C p.leadingCoeff * X ^ p.natDegree) :: l) q) ⊔
              (Formula.not (acfmZero p.leadingCoeff) ⊓ F) ∧ BoundedFormula.IsQF F ∧
          ∀ (K : Type w) [Field K] [Ring.CompatibleRing K] [IsAlgClosed K] (b : σ → K),
            (MvPolynomial.aeval b).toRingHom p.leadingCoeff ≠ 0 → (F.Realize b ↔
              ∃ x : K, (∀ p ∈ P, (p.map (MvPolynomial.aeval b).toRingHom).eval x = 0) ∧
                (q.map (MvPolynomial.aeval b).toRingHom).eval x ≠ 0) by
        obtain ⟨F, hE, hF, h2⟩ := hF
        rw [hE]
        refine ⟨((acfm_zero_isQF _).inf ih1.1).sup ((acfm_zero_isQF _).not.inf hF),
          fun K _ _ _ b => ?_⟩
        rw [Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
          acfm_realize_zero, ih1.2 K b]
        by_cases hc : MvPolynomial.aeval b p.leadingCoeff = 0
        · refine (or_iff_left fun h3 => h3.1 hc).trans ((and_iff_right hc).trans ?_)
          have h4 : (p - C p.leadingCoeff * X ^ p.natDegree).map
              (MvPolynomial.aeval b).toRingHom = p.map (MvPolynomial.aeval b).toRingHom := by
            have h5 : (MvPolynomial.aeval b).toRingHom p.leadingCoeff = 0 := hc
            rw [Polynomial.map_sub, Polynomial.map_mul, map_C, h5, C_0, zero_mul, sub_zero]
          refine exists_congr fun x => and_congr_left' ?_
          rw [List.forall_mem_cons, h4, hP b x]
        · exact (or_iff_right fun h3 => hc h3.1).trans ((and_iff_right hc).trans (h2 K b hc))
      by_cases h1 : l = []
      · refine ⟨acfmSomeCoeff (acfmPrem p (q ^ p.natDegree)), ?_, acfm_someCoeff_isQF _,
          fun K _ _ _ b hc => ?_⟩
        · rw [acfmEliminate, dite_eq_right h, dite_eq_left h1]
        · rw [acfm_realize_someCoeff, ← acfm_step_four _ hc]
          refine exists_congr fun x => and_congr_left' ?_
          rw [hP b x, h1]
          exact (and_iff_left fun p hp => absurd hp List.not_mem_nil).symm
      · have ih2 := ih _ (hn ▸ acfm_measure_second P h h1) _ rfl
        refine ⟨acfmEliminate (p :: l.map (acfmPrem p)) q, ?_, ih2.1, fun K _ _ _ b hc => ?_⟩
        · rw [acfmEliminate, dite_eq_right h, dite_eq_right h1]
        · rw [ih2.2 K b]
          refine exists_congr fun x => and_congr_left' ?_
          rw [hP b x, List.forall_mem_cons]
          refine and_congr_right fun hx => ?_
          rw [List.forall_mem_map]
          exact forall_congr' fun g => imp_congr_right fun _ => acfm_step_five _ hc g hx

end Program

end Math3.F8
