/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch02Universal
import Math3.F8.Ch05Closures

/-!
# F8 Chapter 5: definable functions

This module contains the theorem that a definable function on a definable set in an algebraically
closed field is piecewise rational, up to a `p`-th power in characteristic `p`, from Chapter 5 of
the volume F8.

The proof uses compactness. If finitely many rational functions are not enough, then an
algebraically closed field `N` has a point where no rational function gives the value `b`. But `b`
is in the definable closure of the point, and the theorem on the closures gives a rational function
for a power of `b`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w'

section Functions

variable {α : Type w'}

/-- An element of the subfield that the values `x` generate is a quotient of two polynomials in
`x` with integer coefficients. -/
theorem acfm_closure_poly {K : Type w} [Field K] (x : α → K) {b : K}
    (hb : b ∈ Subfield.closure (Set.range x)) : ∃ P Q : MvPolynomial α ℤ,
      MvPolynomial.aeval x Q ≠ 0 ∧ MvPolynomial.aeval x Q * b = MvPolynomial.aeval x P := by
  have key : ∀ d ∈ Subring.closure (Set.range x),
      ∃ P : MvPolynomial α ℤ, MvPolynomial.aeval x P = d := fun d hd => by
    have h : Subring.closure (Set.range x) ≤
        (MvPolynomial.aeval x : MvPolynomial α ℤ →ₐ[ℤ] K).toRingHom.range :=
      Subring.closure_le.2 (Set.range_subset_iff.2 fun i =>
        ⟨MvPolynomial.X i, MvPolynomial.aeval_X x i⟩)
    exact h hd
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hb
  obtain ⟨P, hP⟩ := key y hy
  obtain ⟨Q, hQ⟩ := key z hz
  by_cases h0 : z = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · refine ⟨P, Q, by rwa [hQ], ?_⟩
    rw [hP, hQ]
    field_simp

/-- For a formula `γ(x, y)` and `t = (P, Q, e)`, the formula in `x` that says that `Q(x) ≠ 0` and
that some `y` with `γ(x, y)` has `Q(x) y ^ (q ^ e) = P(x)`. -/
noncomputable def acfmRational (q : ℕ) (γ : Language.ring.Formula (α ⊕ Fin 1))
    (t : MvPolynomial α ℤ × MvPolynomial α ℤ × ℕ) : Language.ring.Formula α :=
  (acfmZero t.2.1).not ⊓ Formula.iExs (Fin 1) (γ ⊓
    acfmZero (MvPolynomial.rename Sum.inl t.2.1 * MvPolynomial.X (Sum.inr 0) ^ q ^ t.2.2 -
      MvPolynomial.rename Sum.inl t.1))

theorem acfm_realize_rational {R : Type w} [CommRing R] [Ring.CompatibleRing R] (q : ℕ)
    (γ : Language.ring.Formula (α ⊕ Fin 1)) (t : MvPolynomial α ℤ × MvPolynomial α ℤ × ℕ)
    (z : α → R) :
    (acfmRational q γ t).Realize z ↔ MvPolynomial.aeval z t.2.1 ≠ 0 ∧
      ∃ b ∈ mstrSol γ z, MvPolynomial.aeval z t.2.1 * b ^ q ^ t.2.2 = MvPolynomial.aeval z t.1 := by
  have h : ∀ i : Fin 1 → R, MvPolynomial.aeval (Sum.elim z i)
      (MvPolynomial.rename Sum.inl t.2.1 * MvPolynomial.X (Sum.inr 0) ^ q ^ t.2.2 -
        MvPolynomial.rename Sum.inl t.1) = 0 ↔
      MvPolynomial.aeval z t.2.1 * i 0 ^ q ^ t.2.2 = MvPolynomial.aeval z t.1 := fun i => by
    rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_rename, Sum.elim_comp_inl, sub_eq_zero, Sum.elim_inr]
  rw [acfmRational, Formula.realize_inf, Formula.realize_not, acfm_realize_zero,
    Formula.realize_iExs]
  refine and_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ?_, fun ⟨b, hb, hb'⟩ => ⟨fun _ => b, ?_⟩⟩
  · rw [Formula.realize_inf, acfm_realize_zero, h] at hi
    refine ⟨i 0, mstr_mem_sol.2 ?_, hi.2⟩
    rw [show (fun _ : Fin 1 => i 0) = i from funext fun j => congrArg i (Subsingleton.elim 0 j)]
    exact hi.1
  · rw [Formula.realize_inf, acfm_realize_zero, h]
    exact ⟨hb, hb'⟩

/-- The compactness step. If `γ(z, y)` has exactly one solution for each `z` in `Z`, then finitely
many quotients of polynomials give a power of the solution at each `z` in `Z`. -/
theorem acfm_finitely_many {K : Type w'} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K]
    (γ : Language.ring.Formula (α ⊕ Fin 1)) (Z : Set (α → K))
    (hZ : ∀ z ∈ Z, ∃ b, mstrSol γ z = {b}) :
    ∃ F : Finset (MvPolynomial α ℤ × MvPolynomial α ℤ × ℕ),
      ∀ z ∈ Z, ∃ t ∈ F, (acfmRational (ringExpChar K) γ t).Realize z := by
  classical
  by_contra H
  push Not at H
  let ν := fun t => (acfmRational (ringExpChar K) γ t).not
  obtain ⟨N, _, _, x, hN, hx⟩ := cpct_compactness acfmACF
    ({ψ | ∀ z ∈ Z, ψ.Realize z} ∪ Set.range ν) fun Γ₀ h₀ hfin => by
      obtain ⟨z, hz, h⟩ := H (hfin.image (Function.invFun ν)).toFinset
      refine ⟨K, inferInstance, inferInstance, z, acfm_model_iff.2 inferInstance, fun ψ hψ => ?_⟩
      rcases h₀ hψ with h1 | h1
      · exact h1 z hz
      · have h2 := h (Function.invFun ν ψ)
          ((Set.Finite.mem_toFinset _).2 (Set.mem_image_of_mem _ hψ))
        rw [← Function.invFun_eq h1]
        exact Formula.realize_not.2 h2
  obtain ⟨_, _, rfl, _⟩ := acfm_closed_of_model hN
  have hchar : ∀ m : ℕ, (m : N) = 0 ↔ (m : K) = 0 := fun m => by
    have h1 : (acfmZero (m : MvPolynomial α ℤ)).Realize x ↔ (m : N) = 0 := by
      rw [acfm_realize_zero, map_natCast]
    have h2 : ∀ z : α → K, (acfmZero (m : MvPolynomial α ℤ)).Realize z ↔ (m : K) = 0 :=
      fun z => by rw [acfm_realize_zero, map_natCast]
    by_cases hm : (m : K) = 0
    · exact iff_of_true (h1.1 (hx _ (Or.inl fun z _ => (h2 z).2 hm))) hm
    · refine iff_of_false (fun h => ?_) hm
      exact Formula.realize_not.1 (hx (acfmZero (m : MvPolynomial α ℤ)).not
        (Or.inl fun z _ => Formula.realize_not.2 fun h3 => hm ((h2 z).1 h3))) (h1.2 h)
  have hq : ringExpChar N = ringExpChar K := by
    have _ : CharP N (ringChar K) := ⟨fun m => (hchar m).trans (ringChar.spec K m)⟩
    rw [ringExpChar, ringExpChar, ringChar.eq N (ringChar K)]
  have h2 : #(mstrSol γ x) ≤ (1 : ℕ) :=
    (mstr_realize_atMost γ 1 x).1 (hx _ (Or.inl fun z hz => (mstr_realize_atMost γ 1 z).2 (by
      obtain ⟨b, hb⟩ := hZ z hz
      rw [hb, mk_singleton, Nat.cast_one])))
  obtain ⟨i, hi⟩ := Formula.realize_iExs.1 (hx (Formula.iExs (Fin 1) γ) (Or.inl fun z hz => by
    obtain ⟨b, hb⟩ := hZ z hz
    exact Formula.realize_iExs.2 ⟨fun _ => b, mstr_mem_sol.1 (hb ▸ Set.mem_singleton b)⟩))
  have hb : i 0 ∈ mstrSol γ x := by
    refine mstr_mem_sol.2 ?_
    rwa [show (fun _ : Fin 1 => i 0) = i from funext fun j => congrArg i (Subsingleton.elim 0 j)]
  have hdcl : i 0 ∈ mstrDcl Language.ring (Set.range x) := by
    refine mstr_mem_dcl_range.2 ⟨γ, ?_⟩
    rw [Nat.cast_one] at h2
    exact (mk_le_one_iff_set_subsingleton.1 h2).eq_singleton_of_mem hb
  obtain ⟨e, he⟩ := ((acfm_closure (Set.range x)).2.1.1 (i 0)).1 hdcl
  rw [hq] at he
  obtain ⟨P, Q, hQ, hPQ⟩ := acfm_closure_poly x he
  exact Formula.realize_not.1 (hx _ (Or.inr ⟨(P, Q, e), rfl⟩))
    ((acfm_realize_rational _ γ _ x).2 ⟨hQ, i 0, hb, hPQ⟩)

/-- A polynomial with integer coefficients in `x` and in names for the elements of a subfield `k`
is a polynomial in `x` over `k`. -/
theorem acfm_poly_over {K : Type w} [Field K] (k : Subfield K) {σ : Type w'}
    (P : MvPolynomial (k ⊕ σ) ℤ) : ∃ p : MvPolynomial σ k,
      ∀ x : σ → K, MvPolynomial.aeval x p = MvPolynomial.aeval (Sum.elim (↑) x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C (a : k), fun x => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, fun x => by rw [map_add, map_add, hp, hq]⟩
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    rcases i with a | j
    · refine ⟨p * MvPolynomial.C a, fun x => ?_⟩
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      rfl
    · refine ⟨p * MvPolynomial.X j, fun x => ?_⟩
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rfl

/-- **Theorem (Definable functions are piecewise rational).** Let `K` be an algebraically closed
field, let `k` be a subfield of `K`, and let `X ⊆ Kⁿ` and `f : X → K` be definable over `k`. Then
there are a number `e ≥ 0`, sets `X₁, …, X_s` and polynomials `gᵢ, hᵢ ∈ k[x₁, …, xₙ]` with these
properties.

1. The sets `Xᵢ` are disjoint, their union is `X`, and each `Xᵢ` is defined by a quantifier-free
   formula with parameters in `k`.
2. `hᵢ(a) ≠ 0` and `f(a) ^ (p ^ e) = gᵢ(a) / hᵢ(a)` for each `i` and each `a ∈ Xᵢ`.

In Lean: `f` is definable over `k` if its graph, a set of points of `Kⁿ⁺¹`, is definable over `k`;
then `X` is definable over `k` too. The number `ringExpChar K` is `p` in characteristic `p > 0` and
`1` in characteristic `0`, where the book reads `p ^ e` as `1`. -/
@[book "thm:acfm-functions"]
theorem acfm_functions {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K]
    (k : Subfield K) {n : ℕ} (X : Set (Fin n → K)) (f : X → K)
    (hf : (k : Set K).Definable Language.ring
      {z : Fin n ⊕ Fin 1 → K | ∃ h : z ∘ Sum.inl ∈ X, z (Sum.inr 0) = f ⟨z ∘ Sum.inl, h⟩}) :
    ∃ (e s : ℕ) (Y : Fin s → Set (Fin n → K)) (g h : Fin s → MvPolynomial (Fin n) k),
      ((∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧ ⋃ i, Y i = X ∧
        ∀ i, ∃ θ : Language.ring.Formula (k ⊕ Fin n), BoundedFormula.IsQF θ ∧
          ∀ a, a ∈ Y i ↔ θ.Realize (Sum.elim (↑) a)) ∧
      ∀ i (a : X), (a : Fin n → K) ∈ Y i → MvPolynomial.aeval (a : Fin n → K) (h i) ≠ 0 ∧
        f a ^ ringExpChar K ^ e = MvPolynomial.aeval (a : Fin n → K) (g i) /
          MvPolynomial.aeval (a : Fin n → K) (h i) := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := Set.definable_iff_exists_formula_sum.1 hf
  let γ : Language.ring.Formula ((k ⊕ Fin n) ⊕ Fin 1) := γ₀.relabel (Equiv.sumAssoc k _ _).symm
  let pt : (Fin n → K) → k ⊕ Fin n → K := fun a => Sum.elim (↑) a
  have hγ : ∀ (a : Fin n → K) (b : K), b ∈ mstrSol γ (pt a) ↔ ∃ h : a ∈ X, b = f ⟨a, h⟩ := by
    intro a b
    have h1 : (Sum.elim (pt a) fun _ : Fin 1 => b) ∘ (Equiv.sumAssoc k (Fin n) (Fin 1)).symm =
        Sum.elim (fun d : k => (d : K)) (Sum.elim a fun _ => b) := by
      funext i
      rcases i with i | i | i <;> rfl
    refine Iff.trans ?_ (Set.ext_iff.1 hγ₀ (Sum.elim a fun _ => b)).symm
    rw [mstr_mem_sol, Formula.realize_relabel, h1]
    exact Iff.rfl
  obtain ⟨F, hF⟩ := acfm_finitely_many γ (pt '' X) (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨f ⟨a, ha⟩, Set.ext fun b => (hγ a b).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨ha, h⟩⟩⟩)
  have hP : ∀ (t : MvPolynomial (k ⊕ Fin n) ℤ × MvPolynomial (k ⊕ Fin n) ℤ × ℕ) (a : X),
      (acfmRational (ringExpChar K) γ t).Realize (pt a) →
        MvPolynomial.aeval (pt a) t.2.1 ≠ 0 ∧ MvPolynomial.aeval (pt a) t.2.1 *
          f a ^ ringExpChar K ^ t.2.2 = MvPolynomial.aeval (pt a) t.1 := fun t a h => by
    obtain ⟨h1, b, hb, h2⟩ := (acfm_realize_rational _ γ t (pt a)).1 h
    obtain ⟨_, rfl⟩ := (hγ a b).1 hb
    exact ⟨h1, h2⟩
  let S : (MvPolynomial (k ⊕ Fin n) ℤ × MvPolynomial (k ⊕ Fin n) ℤ × ℕ) → Set (Fin n → K) :=
    fun t => {a | (acfmRational (ringExpChar K) γ t).Realize (pt a)}
  have hS : ∀ t, (k : Set K).Definable Language.ring (S t) := fun t =>
    Set.definable_iff_exists_formula_sum.2 ⟨acfmRational (ringExpChar K) γ t, rfl⟩
  have hSX : ∀ t, S t ⊆ X := fun t a ha => by
    obtain ⟨-, b, hb, -⟩ := (acfm_realize_rational _ γ t (pt a)).1 ha
    exact ((hγ a b).1 hb).1
  let t : Fin F.card → MvPolynomial (k ⊕ Fin n) ℤ × MvPolynomial (k ⊕ Fin n) ℤ × ℕ :=
    fun i => F.equivFin.symm i
  let e := F.sup fun t => t.2.2
  have he : ∀ i, (t i).2.2 ≤ e := fun i =>
    Finset.le_sup (f := fun t => t.2.2) (F.equivFin.symm i).2
  let Y : Fin F.card → Set (Fin n → K) := fun i => S (t i) ∩ ⋂ j ∈ Finset.Iio i, (S (t j))ᶜ
  have hY : ∀ i a, a ∈ Y i ↔ a ∈ S (t i) ∧ ∀ j < i, a ∉ S (t j) := fun i a => by
    simp only [Y, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Iio, Set.mem_compl_iff]
  choose G hG using fun i => acfm_poly_over k (t i).1
  choose H hH using fun i => acfm_poly_over k (t i).2.1
  refine ⟨e, F.card, Y, fun i => G i ^ ringExpChar K ^ (e - (t i).2.2),
    fun i => H i ^ ringExpChar K ^ (e - (t i).2.2), ⟨fun i j hij => ?_, ?_, fun i => ?_⟩,
    fun i a ha => ?_⟩
  · refine Set.disjoint_left.2 fun a hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((hY j a).1 hj).2 i h ((hY i a).1 hi).1
    · exact ((hY i a).1 hi).2 j h ((hY j a).1 hj).1
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i a ha => hSX _ ((hY i a).1 ha).1)
      fun a ha => ?_
    obtain ⟨t₀, ht₀, h₀⟩ := hF (pt a) (Set.mem_image_of_mem pt ha)
    have h1 : a ∈ S (t (F.equivFin ⟨t₀, ht₀⟩)) := by
      rw [show t (F.equivFin ⟨t₀, ht₀⟩) = t₀ from
        congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨t₀, ht₀⟩)]
      exact h₀
    obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := Fin F.card)).has_min
      {i | a ∈ S (t i)} ⟨F.equivFin ⟨t₀, ht₀⟩, h1⟩
    exact Set.mem_iUnion.2 ⟨i, (hY i a).2 ⟨hi, fun j hj hj' => hmin j hj' hj⟩⟩
  · obtain ⟨B, θ, hB, hθ, h⟩ := acfm_definable_qf ((hS (t i)).inter
      (Set.definable_biInter_finset (fun j => (hS (t j)).compl) (Finset.Iio i)))
    refine ⟨θ.relabel (Sum.map (fun b : {x // x ∈ B} => ⟨b, hB b.2⟩) id),
      qelm_isQF_relabel hθ _, fun a => ?_⟩
    refine (h a).trans ?_
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  · obtain ⟨h1, h2⟩ := hP (t i) a ((hY i a).1 ha).1
    have h3 : f a ^ ringExpChar K ^ (t i).2.2 =
        MvPolynomial.aeval (pt a) (t i).1 / MvPolynomial.aeval (pt a) (t i).2.1 := by
      rw [eq_div_iff h1, mul_comm, h2]
    refine ⟨?_, ?_⟩
    · rw [map_pow, hH]
      exact pow_ne_zero _ h1
    · rw [map_pow, map_pow, hG, hH, ← div_pow, ← h3, ← pow_mul, ← pow_add,
        Nat.add_sub_cancel' (he i)]

end Functions

end Math3.F8
