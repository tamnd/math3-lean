/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Theory
import Math3.F8.Ch05Elimination

/-!
# F8 Chapter 6: Tarski's theorem

* Terms of the language of the ordered rings are polynomials over `ℤ`, and conversely.
* `rcfm_breaks`: the truth of a quantifier-free formula with one free variable changes only at the
  roots of finitely many polynomials.
* `rcfm_common_closure`: two real closed fields over the same ordered domain have a common real
  closed subfield over it, with all elements algebraic over the domain.
* `rcfm_tarski`: the theory `RCF` eliminates quantifiers.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Polynomial

universe u v w w'

/-! ### Terms and polynomials -/

section Terms

variable {σ : Type v}

/-- Each term is a polynomial with integer coefficients. -/
theorem rcfm_term_poly (t : rcfmOR.Term σ) :
    ∃ p : MvPolynomial σ ℤ, ∀ (R : Type w) [CommRing R] [LT R] (x : σ → R),
      t.realize x = MvPolynomial.aeval x p := by
  induction t with
  | var i => exact ⟨MvPolynomial.X i, fun R _ _ x => (MvPolynomial.aeval_X x i).symm⟩
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | add =>
      refine ⟨p 0 + p 1, fun R _ _ x => ?_⟩
      rw [map_add, ← hp, ← hp]
      rfl
    | mul =>
      refine ⟨p 0 * p 1, fun R _ _ x => ?_⟩
      rw [map_mul, ← hp, ← hp]
      rfl
    | neg =>
      refine ⟨-p 0, fun R _ _ x => ?_⟩
      rw [map_neg, ← hp]
      rfl
    | zero =>
      refine ⟨0, fun R _ _ x => ?_⟩
      rw [map_zero]
      rfl
    | one =>
      refine ⟨1, fun R _ _ x => ?_⟩
      rw [map_one]
      rfl

/-- Each integer is the value of a term without variables. -/
theorem rcfm_int_term (m : ℤ) :
    ∃ t : rcfmOR.Term σ, ∀ (R : Type w) [CommRing R] [LT R] (x : σ → R), t.realize x = m := by
  induction m using Int.induction_on with
  | zero => exact ⟨0, fun R _ _ x => Int.cast_zero.symm⟩
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, fun R _ _ x => ?_⟩
    rw [rcfm_realize_add, ht, rcfm_realize_one, Int.cast_add, Int.cast_one]
  | pred i ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + -1, fun R _ _ x => ?_⟩
    rw [rcfm_realize_add, ht, rcfm_realize_neg, rcfm_realize_one, Int.cast_sub, Int.cast_one,
      sub_eq_add_neg]

/-- Each polynomial with integer coefficients is a term. -/
theorem rcfm_poly_term (p : MvPolynomial σ ℤ) :
    ∃ t : rcfmOR.Term σ, ∀ (R : Type w) [CommRing R] [LT R] (x : σ → R),
      t.realize x = MvPolynomial.aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    obtain ⟨t, ht⟩ := rcfm_int_term.{v, w} (σ := σ) m
    refine ⟨t, fun R _ _ x => ?_⟩
    rw [ht, MvPolynomial.aeval_C, eq_intCast]
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨s + t, fun R _ _ x => ?_⟩
    rw [rcfm_realize_add, hs, ht, map_add]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨t * Term.var i, fun R _ _ x => ?_⟩
    rw [rcfm_realize_mul, ht, map_mul, MvPolynomial.aeval_X]
    rfl

theorem rcfm_lt_isQF (s t : rcfmOR.Term σ) : BoundedFormula.IsQF (rcfmLtT s t) :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

end Terms

/-- A ring homomorphism that respects the orders is an embedding of structures. -/
def rcfmEmbedding {R : Type v} {S : Type w} [CommRing R] [LinearOrder R] [CommRing S]
    [LinearOrder S] (f : R →+* S) (hf : StrictMono f) : R ↪[rcfmOR] S where
  toFun := f
  inj' := hf.injective
  map_fun' {n} F x := by
    cases F with
    | zero => exact map_zero f
    | one => exact map_one f
    | neg => exact map_neg f _
    | add => exact map_add f _ _
    | mul => exact map_mul f _ _
  map_rel' {n} r x := by
    cases r with
    | lt => exact hf.lt_iff_lt

/-! ### Where the truth of a formula can change -/

/-- Let `θ` be a formula without quantifiers in the variables `α` and one more variable. Give the
variables `α` values from a ring `A` with a map into the real closed field `R`. Then there are
finitely many polynomials over `A`, not zero over `R`, such that the truth of `θ` is the same at the
two ends of each interval without a root of them. -/
theorem rcfm_breaks {α : Type w'} {θ : rcfmOR.Formula (α ⊕ Fin 1)} (hθ : BoundedFormula.IsQF θ)
    {A : Type u} [CommRing A] {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (f : A →+* R) (a : α → A) :
    ∃ s : Set A[X], s.Finite ∧ (∀ P ∈ s, P.map f ≠ 0) ∧ ∀ b d : R, b ≤ d →
      (∀ P ∈ s, ∀ c ∈ Set.Icc b d, (P.map f).eval c ≠ 0) →
        (θ.Realize (Sum.elim (f ∘ a) fun _ => b) ↔ θ.Realize (Sum.elim (f ∘ a) fun _ => d)) := by
  have hterm : ∀ t : rcfmOR.Term ((α ⊕ Fin 1) ⊕ Fin 0), ∃ P : A[X],
      ∀ (b : R) (y : Fin 0 → R),
        t.realize (Sum.elim (Sum.elim (f ∘ a) fun _ => b) y) = (P.map f).eval b := fun t => by
    obtain ⟨p, hp⟩ := rcfm_term_poly.{w', w} t
    let s : (α ⊕ Fin 1) ⊕ Fin 0 → A[X] :=
      Sum.elim (Sum.elim (fun i => C (a i)) fun _ => X) fun i => i.elim0
    refine ⟨MvPolynomial.aeval s p, fun b y => ?_⟩
    rw [eval_map]
    refine (hp R _).trans (Eq.trans ?_ (acfm_map_aeval (eval₂RingHom f b) s p).symm)
    refine congrArg (fun z => MvPolynomial.aeval z p) (funext fun i => ?_)
    rcases i with (i | i) | i
    · exact (eval₂_C f b).symm
    · exact (eval₂_X f b).symm
    · exact i.elim0
  have hsign : ∀ P : A[X], ∀ b d : R, b ≤ d →
      (∀ Q ∈ {Q : A[X] | Q = P ∧ Q.map f ≠ 0}, ∀ c ∈ Set.Icc b d, (Q.map f).eval c ≠ 0) →
        SignType.sign ((P.map f).eval b) = SignType.sign ((P.map f).eval d) := by
    intro P b d hbd h
    by_cases hP : P.map f = 0
    · rw [hP, eval_zero, eval_zero]
    · exact rcfm_sign_eq _ hbd (h P ⟨rfl, hP⟩)
  have hfin : ∀ P : A[X], {Q : A[X] | Q = P ∧ Q.map f ≠ 0}.Finite := fun P =>
    (Set.finite_singleton P).subset fun Q hQ => hQ.1
  induction hθ with
  | falsum =>
    exact ⟨∅, Set.finite_empty, fun P hP => absurd hP (Set.notMem_empty P),
      fun b d _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨P, hP⟩ := hterm t₁
      obtain ⟨Q, hQ⟩ := hterm t₂
      refine ⟨_, hfin (P - Q), fun _ h => h.2, fun b d hbd h => ?_⟩
      have h1 := hsign (P - Q) b d hbd h
      have key : ∀ c : R, BoundedFormula.Realize (t₁.bdEqual t₂)
          (Sum.elim (f ∘ a) fun _ : Fin 1 => c) default ↔
            SignType.sign (((P - Q).map f).eval c) = 0 := fun c => by
        rw [BoundedFormula.realize_bdEqual, hP, hQ, sign_eq_zero_iff, Polynomial.map_sub, eval_sub,
          sub_eq_zero]
      exact (key b).trans ((iff_of_eq (congrArg (· = 0) h1)).trans (key d).symm)
    | rel r ts =>
      cases r with
      | lt =>
        obtain ⟨P, hP⟩ := hterm (ts 0)
        obtain ⟨Q, hQ⟩ := hterm (ts 1)
        refine ⟨_, hfin (Q - P), fun _ h => h.2, fun b d hbd h => ?_⟩
        have h1 := hsign (Q - P) b d hbd h
        have key : ∀ c : R, BoundedFormula.Realize (Relations.boundedFormula rcfmLt ts)
            (Sum.elim (f ∘ a) fun _ : Fin 1 => c) default ↔
              SignType.sign (((Q - P).map f).eval c) = 1 := fun c => by
          rw [sign_eq_one_iff, Polynomial.map_sub, eval_sub, sub_pos, ← hP c default,
            ← hQ c default]
          exact BoundedFormula.realize_rel
        exact (key b).trans ((iff_of_eq (congrArg (· = 1) h1)).trans (key d).symm)
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁, n₁, e₁⟩ := ih₁
    obtain ⟨s₂, h₂, n₂, e₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, h₁.union h₂, fun P hP => hP.elim (n₁ P) (n₂ P), fun b d hbd h => ?_⟩
    exact imp_congr (e₁ b d hbd fun P hP => h P (Or.inl hP))
      (e₂ b d hbd fun P hP => h P (Or.inr hP))

/-! ### A common real closed field -/

/-- Let two real closed fields `M` and `N` contain the ordered domain `A`, with the same order on
`A`. Then the elements of `M` that are algebraic over `A` form a field that embeds into `N` over `A`
with its order. -/
theorem rcfm_common_closure {A : Type u} [CommRing A] [IsDomain A] {K : Type u} [Field K]
    [Algebra A K] [IsFractionRing A K] {M : Type v} [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [IsRealClosed M] {N : Type w} [Field N] [LinearOrder N]
    [IsStrictOrderedRing N] [IsRealClosed N] {f : A →+* M} {g : A →+* N}
    (hf : Function.Injective f) (hg : Function.Injective g) (hs : ∀ x, 0 < f x → 0 < g x) :
    ∃ (E : Subfield M) (τ : E →+* N), StrictMono τ ∧
      (∀ a, ∃ h : f a ∈ E, τ ⟨f a, h⟩ = g a) ∧
      ∀ c : M, (∃ P : A[X], P.map f ≠ 0 ∧ (P.map f).eval c = 0) → c ∈ E := by
  let i : K →+* M := IsFractionRing.lift hf
  let j : K →+* N := IsFractionRing.lift hg
  have hi : ∀ a, i (algebraMap A K a) = f a := IsFractionRing.lift_algebraMap hf
  have hj : ∀ a, j (algebraMap A K a) = g a := IsFractionRing.lift_algebraMap hg
  let _ : LinearOrder K := LinearOrder.lift' i i.injective
  have _ : IsStrictOrderedRing K := Function.Injective.isStrictOrderedRing i (map_zero i)
    (map_one i) (map_add i) (map_mul i) Iff.rfl Iff.rfl
  let _ : Algebra K M := i.toAlgebra
  let _ : Algebra K N := j.toAlgebra
  have hiM : StrictMono (algebraMap K M) := fun _ _ h => h
  have hjp : ∀ z, 0 < i z → 0 < j z := fun z hz => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [map_div₀, hi, hi] at hz
    rw [map_div₀, hj, hj]
    have h1 := mul_pos_iff.2 (div_pos_iff.1 hz)
    rw [← map_mul] at h1
    have h2 := hs _ h1
    rw [map_mul] at h2
    exact div_pos_iff.2 (mul_pos_iff.1 h2)
  have hjN : StrictMono (algebraMap K N) := fun x y h => by
    have h1 := hjp (y - x) (by rw [map_sub]; exact sub_pos.2 h)
    rw [map_sub] at h1
    exact sub_pos.1 h1
  obtain ⟨φ, hφ, -⟩ :=
    rcfm_closure_unique (rcfm_algebraic_part K M hiM) (rcfm_algebraic_part K N hjN)
  let E := algebraicClosure K M
  let τ : E.toSubfield →+* N :=
    { toFun := fun x => (φ ⟨x.1, x.2⟩ : algebraicClosure K N).1
      map_one' := congrArg Subtype.val (map_one φ)
      map_mul' := fun x y => congrArg Subtype.val (map_mul φ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
      map_zero' := congrArg Subtype.val (map_zero φ)
      map_add' := fun x y => congrArg Subtype.val (map_add φ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩) }
  refine ⟨E.toSubfield, τ, fun x y h => ?_, fun a => ?_, ?_⟩
  · have h1 : (⟨x.1, x.2⟩ : E) < ⟨y.1, y.2⟩ := h
    exact hφ h1
  · have h : f a ∈ E := by
      rw [← hi]
      exact E.algebraMap_mem _
    have h1 : (⟨f a, h⟩ : E) = algebraMap K E (algebraMap A K a) := Subtype.ext (hi a).symm
    exact ⟨h, (congrArg (fun z => (φ z : algebraicClosure K N).1) h1).trans
      ((congrArg Subtype.val (φ.commutes _)).trans (hj a))⟩
  · rintro c ⟨P, hP, hc⟩
    have h1 : (P.map (algebraMap A K)).map i = P.map f := by
      rw [Polynomial.map_map]
      exact congrArg (fun h => P.map h) (RingHom.ext hi)
    refine mem_algebraicClosure_iff.2 ⟨P.map (algebraMap A K), fun h2 => hP ?_, ?_⟩
    · rw [← h1, h2, Polynomial.map_zero]
    · rw [aeval_def, ← eval_map]
      change ((P.map (algebraMap A K)).map i).eval c = 0
      rw [h1]
      exact hc

/-- In the situation of `rcfm_common_closure`, a formula without quantifiers and with parameters
from `A` that has a solution in `M` has a solution in the common subfield. -/
theorem rcfm_solution {n : ℕ} {χ : rcfmOR.Formula (Fin n ⊕ Fin 1)} (hχ : BoundedFormula.IsQF χ)
    {A : Type u} [CommRing A] {M : Type v} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [IsRealClosed M] {f : A →+* M} (a : Fin n → A) (E : Subfield M)
    (hE : ∀ c : M, (∃ P : A[X], P.map f ≠ 0 ∧ (P.map f).eval c = 0) → c ∈ E) {d : M}
    (hd : χ.Realize (Sum.elim (f ∘ a) fun _ => d)) :
    ∃ m : E, χ.Realize (Sum.elim (f ∘ a) fun _ => (m : M)) := by
  classical
  by_cases hdE : d ∈ E
  · exact ⟨⟨d, hdE⟩, hd⟩
  obtain ⟨s, hs, hs0, hsb⟩ := rcfm_breaks hχ f a
  let Z : Set M := ⋃ P ∈ s, {c : M | (P.map f).eval c = 0}
  have hZ : Z.Finite := hs.biUnion fun P hP =>
    ((P.map f).roots.toFinset.finite_toSet).subset fun c hc =>
      Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots (hs0 P hP)).2 hc))
  have hmem : ∀ {P c}, P ∈ s → (P.map f).eval c = 0 → c ∈ Z := fun hP hc =>
    Set.mem_biUnion hP hc
  have hZE : ∀ {P c}, P ∈ s → (P.map f).eval c = 0 → c ∈ E := fun {P c} hP hc =>
    hE c ⟨P, hs0 P hP, hc⟩
  have hZ₀ : ((fun x : E => (x : M)) ⁻¹' Z).Finite := hZ.preimage Subtype.val_injective.injOn
  let lo : Finset E := hZ₀.toFinset.filter fun c => (c : M) < d
  let hi : Finset E := hZ₀.toFinset.filter fun c => d < (c : M)
  obtain ⟨m, hm1, hm2⟩ := Order.exists_between_finsets lo hi fun x hx y hy =>
    (show (x : M) < y from (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2)
  have low : ∀ {P c}, P ∈ s → (P.map f).eval c = 0 → c < d → c < m := fun {P c} hP hc h =>
    hm1 ⟨c, hZE hP hc⟩ (Finset.mem_filter.2 ⟨hZ₀.mem_toFinset.2 (hmem hP hc), h⟩)
  have high : ∀ {P c}, P ∈ s → (P.map f).eval c = 0 → d < c → (m : M) < c := fun {P c} hP hc h =>
    hm2 ⟨c, hZE hP hc⟩ (Finset.mem_filter.2 ⟨hZ₀.mem_toFinset.2 (hmem hP hc), h⟩)
  have hne : ∀ {P c}, P ∈ s → (P.map f).eval c = 0 → c ≠ d := fun hP hc h =>
    hdE (h ▸ hZE hP hc)
  refine ⟨m, ?_⟩
  rcases le_total (m : M) d with h | h
  · refine (hsb _ _ h fun P hP c hc h0 => ?_).2 hd
    exact absurd (low hP h0 (lt_of_le_of_ne hc.2 (hne hP h0))) (not_lt.2 hc.1)
  · refine (hsb _ _ h fun P hP c hc h0 => ?_).1 hd
    exact absurd (high hP h0 (lt_of_le_of_ne hc.1 (hne hP h0).symm)) (not_lt.2 hc.2)

/-! ### Tarski's theorem -/

/-- **Theorem (Tarski).** The theory `RCF` eliminates quantifiers in `L_or`.

In Lean: `L_or = {0, 1, +, -, ·, <}` is `rcfmOR`, and `rcfmRCF` is the set of the axioms of the
ordered fields, of the axiom `∀ a, ∃ x, (a ≤ 0 ∨ x² = a)`, and for each odd `n` of the axiom that
each monic polynomial of degree `n` has a root. The theorems `rcfm_model` and `rcfm_of_model` say
that the models are the real closed fields with their orders. -/
@[book "thm:rcfm-tarski"]
theorem rcfm_tarski : QelmEliminates rcfmRCF := by
  refine qelm_eliminates_of_test fun n χ hχ M N A _ _ _ _ _ hM hN f g a ⟨d, hd⟩ => ?_
  obtain ⟨_, _, _, _, rfl⟩ := rcfm_of_model hM
  obtain ⟨_, _, _, _, rfl⟩ := rcfm_of_model hN
  suffices h : ∃ e : N, χ.Realize (Sum.elim (g ∘ a) fun _ => e) by
    obtain ⟨e, he⟩ := h
    exact ⟨N, inferInstance, ElementaryEmbedding.refl _ N, e, he⟩
  let φM : MvPolynomial (Fin n) ℤ →+* M := (MvPolynomial.aeval (f ∘ a)).toRingHom
  let φN : MvPolynomial (Fin n) ℤ →+* N := (MvPolynomial.aeval (g ∘ a)).toRingHom
  have hpos : ∀ p, 0 < φM p ↔ 0 < φN p := fun p => by
    obtain ⟨t, ht⟩ := rcfm_poly_term.{0, 0} p
    have h1 := cpct_qf_iff (rcfm_lt_isQF 0 t) f a
    have h2 := cpct_qf_iff (rcfm_lt_isQF 0 t) g a
    rw [rcfm_realize_lt, ht, rcfm_realize_zero] at h1 h2
    exact h1.trans h2.symm
  have hker : ∀ p, φM p = 0 ↔ φN p = 0 := fun p => by
    have h1 := hpos p
    have h2 := hpos (-p)
    rw [map_neg, map_neg, neg_pos, neg_pos] at h2
    constructor <;> intro h
    · exact le_antisymm (not_lt.1 fun h3 => (h1.2 h3).ne' h) (not_lt.1 fun h3 => (h2.2 h3).ne h)
    · exact le_antisymm (not_lt.1 fun h3 => (h1.1 h3).ne' h) (not_lt.1 fun h3 => (h2.1 h3).ne h)
  have hprime : (RingHom.ker φM).IsPrime := RingHom.ker_isPrime φM
  let f' := RingHom.kerLift φM
  let g' := Ideal.Quotient.lift (RingHom.ker φM) φN fun p hp => (hker p).1 hp
  have hf' : Function.Injective f' := RingHom.kerLift_injective φM
  have hg' : Function.Injective g' :=
    RingHom.lift_injective_of_ker_le_ideal _ _ fun p hp => (hker p).2 hp
  let a' : Fin n → MvPolynomial (Fin n) ℤ ⧸ RingHom.ker φM :=
    fun i => Ideal.Quotient.mk _ (MvPolynomial.X i)
  have hfa : f' ∘ a' = f ∘ a := funext fun i => MvPolynomial.aeval_X (f ∘ a) i
  have hga : g' ∘ a' = g ∘ a := funext fun i => MvPolynomial.aeval_X (g ∘ a) i
  have hs : ∀ x, 0 < f' x → 0 < g' x := fun x hx => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hpos p).1 hx
  obtain ⟨E, τ, hτ, hτa, hE⟩ := rcfm_common_closure
    (K := FractionRing (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker φM)) hf' hg' hs
  rw [← hfa] at hd
  obtain ⟨m, hm⟩ := rcfm_solution hχ.isQF a' E hE hd
  let x : Fin n ⊕ Fin 1 → E := Sum.elim (fun i => ⟨f' (a' i), (hτa (a' i)).choose⟩) fun _ => m
  have hι : StrictMono E.subtype := fun _ _ h => h
  have h1 := cpct_qf_iff hχ.isQF (rcfmEmbedding E.subtype hι) x
  have h2 := cpct_qf_iff hχ.isQF (rcfmEmbedding τ hτ) x
  have e1 : (rcfmEmbedding E.subtype hι) ∘ x = Sum.elim (f' ∘ a') fun _ => (m : M) := by
    funext i
    cases i <;> rfl
  have e2 : (rcfmEmbedding τ hτ) ∘ x = Sum.elim (g ∘ a) fun _ => τ m := by
    funext i
    cases i with
    | inl i => exact (hτa (a' i)).choose_spec.trans (congrFun hga i)
    | inr i => rfl
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨τ m, h2.2 (h1.1 hm)⟩

end Math3.F8
