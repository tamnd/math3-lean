/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Orders
import Math3.F8.Ch05Elimination

/-!
# F8 Chapter 7: types in an algebraically closed field

The complete types over a subfield `k` of an algebraically closed field are the prime ideals of the
polynomial ring over `k`.

The formulas `f(x) = 0` with `f ∈ k[x]` come from polynomials `P` with integer coefficients in
names for the elements of `k` and in the variables `x`. The formula of `P` is `acfmZero P`, and
`mtypOver k n P` is the polynomial over `k`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

/-! ### Complete types are fixed by equations -/

theorem mtyp_sameQF_of_atomic {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'}
    [L.Structure N] {α : Type w₁} {a : α → M} {b : α → N}
    (h : ∀ φ : L.Formula α, BoundedFormula.IsAtomic φ → (φ.Realize a ↔ φ.Realize b)) :
    MtypSameQF L a b := by
  intro θ hθ
  induction hθ with
  | falsum => exact Iff.rfl
  | of_isAtomic hat => exact h _ hat
  | imp _ _ ih₁ ih₂ => exact Formula.realize_imp.trans ((imp_congr ih₁ ih₂).trans
      Formula.realize_imp.symm)

/-- Each atomic formula of the language of rings is an equation `P = 0`. -/
theorem mtyp_atomic_zero {σ : Type w₁} {φ : Language.ring.Formula σ}
    (h : BoundedFormula.IsAtomic φ) : ∃ P : MvPolynomial σ ℤ, ∀ (R : Type w) [CommRing R]
      [Ring.CompatibleRing R] (x : σ → R), φ.Realize x ↔ MvPolynomial.aeval x P = 0 := by
  cases h with
  | equal t₁ t₂ =>
    obtain ⟨p, hp⟩ := acfm_term_poly.{w} t₁
    obtain ⟨q, hq⟩ := acfm_term_poly.{w} t₂
    let g : σ ⊕ Fin 0 → σ := Sum.elim id Fin.elim0
    refine ⟨MvPolynomial.rename g (p - q), fun R _ _ x => ?_⟩
    have h1 : x ∘ g = Sum.elim x (default : Fin 0 → R) := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    rw [MvPolynomial.aeval_rename, h1, map_sub, sub_eq_zero, ← hp, ← hq]
    exact Iff.rfl
  | rel R ts => exact isEmptyElim R

/-- Two tuples in fields with the same equations have the same quantifier-free type. -/
theorem mtyp_field_sameQF {M : Type w} {N : Type w} [CommRing M] [CommRing N]
    [Ring.CompatibleRing M] [Ring.CompatibleRing N] {σ : Type w₁} {a : σ → M} {b : σ → N}
    (h : ∀ P : MvPolynomial σ ℤ, MvPolynomial.aeval a P = 0 ↔ MvPolynomial.aeval b P = 0) :
    MtypSameQF Language.ring a b := by
  refine mtyp_sameQF_of_atomic fun φ hφ => ?_
  obtain ⟨P, hP⟩ := mtyp_atomic_zero.{w} hφ
  exact (hP M a).trans ((h P).trans (hP N b).symm)

section Field

variable {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K] {P : Type w₁} {α : Type w₂}

/-- A complete type in an algebraically closed field is the type of a tuple in a larger one. -/
theorem mtyp_acf_realize {c : P → K} {p : Set (Language.ring.Formula (P ⊕ α))}
    (hp : MtypIsComplete c p) :
    ∃ (N : Type (max w w₂)) (_ : Field N) (_ : Ring.CompatibleRing N) (_ : IsAlgClosed N)
      (f : K ↪ₑ[Language.ring] N) (x : α → N), mtypTp Language.ring (f ∘ c) x = p := by
  obtain ⟨N, iN, f, hN⟩ := mtyp_realize_family (ι := Unit) (P := fun _ => P)
    (β := fun _ => α) (fun _ => c) (fun _ => p) fun _ => hp.1
  obtain ⟨x, hx⟩ := hN ()
  have h1 : N ⊨ acfmACF := (f.theory_model_iff _).1 (acfm_model_iff.2 inferInstance)
  obtain ⟨F, R, rfl, hcl⟩ := acfm_closed_of_model h1
  exact ⟨N, F, R, hcl, f, x, ((mtyp_complete_congr (fun φ => f.map_formula φ c) p).2
    hp).realizes_iff.1 hx⟩

/-- In an algebraically closed field the equations in a complete type fix the type. -/
theorem mtyp_acf_ext {c : P → K} {p q : Set (Language.ring.Formula (P ⊕ α))}
    (hp : MtypIsComplete c p) (hq : MtypIsComplete c q)
    (h : ∀ Q : MvPolynomial (P ⊕ α) ℤ, acfmZero Q ∈ p ↔ acfmZero Q ∈ q) : p = q := by
  obtain ⟨N, _, _, _, f, x, rfl⟩ := mtyp_acf_realize hp
  obtain ⟨N', _, _, _, g, y, rfl⟩ := mtyp_acf_realize hq
  have : N ⊨ acfmACF := acfm_model_iff.2 inferInstance
  have : N' ⊨ acfmACF := acfm_model_iff.2 inferInstance
  refine mtyp_same_iff_tp.1 (mtyp_same_of_qf acfm_elimination (mtyp_field_sameQF fun Q => ?_))
  exact (acfm_realize_zero Q _).symm.trans ((h Q).trans (acfm_realize_zero Q _))

end Field

/-! ### Prime ideals -/

/-- A map between rings that keeps the integer equations is a ring homomorphism. -/
theorem mtyp_ringHom {R : Type w₁} {S : Type w₂} [CommRing R] [CommRing S] (f : R → S)
    (h : ∀ P : MvPolynomial R ℤ, MvPolynomial.aeval id P = (0 : R) →
      MvPolynomial.aeval f P = (0 : S)) : ∃ g : R →+* S, ⇑g = f := by
  have hz : f 0 = 0 := by
    have h1 := h (MvPolynomial.X 0) (by rw [MvPolynomial.aeval_X]; rfl)
    rwa [MvPolynomial.aeval_X] at h1
  have ho : f 1 = 1 := by
    have h1 := h (MvPolynomial.X 1 - 1)
      (by rw [map_sub, map_one, MvPolynomial.aeval_X]; exact sub_self 1)
    rwa [map_sub, map_one, MvPolynomial.aeval_X, sub_eq_zero] at h1
  have ha : ∀ a b, f (a + b) = f a + f b := fun a b => by
    have h1 := h (MvPolynomial.X (a + b) - (MvPolynomial.X a + MvPolynomial.X b))
      (by rw [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          exact sub_self (a + b))
    rwa [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      sub_eq_zero] at h1
  have hm : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have h1 := h (MvPolynomial.X (a * b) - MvPolynomial.X a * MvPolynomial.X b)
      (by rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          exact sub_self (a * b))
    rwa [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      sub_eq_zero] at h1
  exact ⟨{ toFun := f, map_zero' := hz, map_one' := ho, map_add' := ha, map_mul' := hm }, rfl⟩

/-- The polynomial over `k` of an integer polynomial `P` in names for the elements of `k` and in
the variables `x₁, ..., xₙ`. The names become the elements. -/
noncomputable def mtypOver (k : Type w) [Field k] (n : ℕ) :
    MvPolynomial (k ⊕ Fin n) ℤ →+* MvPolynomial (Fin n) k :=
  (MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X)).toRingHom

theorem mtyp_over_surjective (k : Type w) [Field k] (n : ℕ) :
    Function.Surjective (mtypOver k n) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.X (Sum.inl a), ?_⟩
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl a)) = _
    rw [MvPolynomial.aeval_X]
    rfl
  | add f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    exact ⟨F + G, map_add _ _ _⟩
  | mul_X f i hf =>
    obtain ⟨F, rfl⟩ := hf
    refine ⟨F * MvPolynomial.X (Sum.inr i), ?_⟩
    rw [map_mul]
    refine congrArg _ ?_
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr i)) = _
    rw [MvPolynomial.aeval_X]
    rfl

/-- The value of an integer polynomial through a homomorphism from the polynomials over `k`. -/
theorem mtyp_over_hom {k : Type w} [Field k] {n : ℕ} {S : Type w'} [CommRing S]
    (g : MvPolynomial (Fin n) k →+* S) (Q : MvPolynomial (k ⊕ Fin n) ℤ) :
    MvPolynomial.aeval (Sum.elim (g ∘ MvPolynomial.C) (g ∘ MvPolynomial.X)) Q =
      g (mtypOver k n Q) := by
  have h1 : (Sum.elim (g ∘ MvPolynomial.C) (g ∘ MvPolynomial.X) : k ⊕ Fin n → S) =
      g ∘ Sum.elim MvPolynomial.C MvPolynomial.X := by
    funext i
    rcases i with i | i <;> rfl
  rw [h1]
  exact (acfm_map_aeval g _ Q).symm

section Prime

variable {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K]

/-- The ideal `I_p` of a complete type is a prime ideal. -/
theorem mtyp_ideal_exists {k : Subfield K} {n : ℕ} {p : Set (Language.ring.Formula (k ⊕ Fin n))}
    (hp : MtypIsComplete (Subtype.val : k → K) p) :
    ∃ I : PrimeSpectrum (MvPolynomial (Fin n) k),
      ∀ Q, mtypOver k n Q ∈ I.asIdeal ↔ acfmZero Q ∈ p := by
  obtain ⟨N, _, _, _, f, x, h2⟩ := mtyp_acf_realize hp
  obtain ⟨g, hg⟩ := mtyp_ringHom f fun Q hQ =>
    (acfm_realize_zero Q _).1 ((f.map_formula (acfmZero Q) id).2 ((acfm_realize_zero Q _).2 hQ))
  let G : MvPolynomial (Fin n) k →+* N := MvPolynomial.eval₂Hom (g.comp k.subtype) x
  have h3 : (Sum.elim (G ∘ MvPolynomial.C) (G ∘ MvPolynomial.X) : k ⊕ Fin n → N) =
      Sum.elim (f ∘ (Subtype.val : k → K)) x := by
    funext i
    rcases i with i | i
    · refine (MvPolynomial.eval₂Hom_C _ _ i).trans ?_
      exact congrFun hg (i : K)
    · exact MvPolynomial.eval₂Hom_X' _ _ i
  refine ⟨⟨RingHom.ker G, RingHom.ker_isPrime G⟩, fun Q => ?_⟩
  change G (mtypOver k n Q) = 0 ↔ _
  rw [← mtyp_over_hom, h3, ← h2]
  exact (acfm_realize_zero Q _).symm

/-- Each prime ideal is the ideal of a complete type. -/
theorem mtyp_ideal_onto (k : Subfield K) (n : ℕ) (I : PrimeSpectrum (MvPolynomial (Fin n) k)) :
    ∃ p : Set (Language.ring.Formula (k ⊕ Fin n)), MtypIsComplete (Subtype.val : k → K) p ∧
      ∀ Q, mtypOver k n Q ∈ I.asIdeal ↔ acfmZero Q ∈ p := by
  have hI : I.asIdeal.IsPrime := I.isPrime
  let D := MvPolynomial (Fin n) k ⧸ I.asIdeal
  let N := AlgebraicClosure (FractionRing D)
  let _ : Ring.CompatibleRing N := Ring.compatibleRingOfRing N
  let j : D →+* N := (algebraMap (FractionRing D) N).comp (algebraMap D (FractionRing D))
  have hj : Function.Injective j :=
    (algebraMap (FractionRing D) N).injective.comp (IsFractionRing.injective D (FractionRing D))
  let G : MvPolynomial (Fin n) k →+* N := j.comp (Ideal.Quotient.mk I.asIdeal)
  have hG : ∀ f, G f = 0 ↔ f ∈ I.asIdeal := fun f =>
    (map_eq_zero_iff j hj).trans Ideal.Quotient.eq_zero_iff_mem
  have h0 : K ⊨ acfmACF := acfm_model_iff.2 inferInstance
  have h1 : N ⊨ acfmACF := acfm_model_iff.2 inferInstance
  let h : k →+* N := G.comp MvPolynomial.C
  have h2 : MtypSame Language.ring (Subtype.val : k → K) (h : k → N) := by
    refine mtyp_same_of_qf acfm_elimination (mtyp_field_sameQF fun Q => ?_)
    have h3 := acfm_map_aeval k.subtype id Q
    have h4 := acfm_map_aeval h id Q
    refine Iff.trans (b := MvPolynomial.aeval (id : k → k) Q = 0) ?_ ?_
    · exact (Eq.congr_left h3.symm).trans (map_eq_zero _)
    · exact (map_eq_zero h).symm.trans (Eq.congr_left h4)
  refine ⟨mtypTp Language.ring (h : k → N) (G ∘ MvPolynomial.X),
    (mtyp_complete_congr h2 _).2 (mtyp_tp_complete _ _), fun Q => ?_⟩
  rw [← hG, ← mtyp_over_hom]
  exact (acfm_realize_zero Q _).symm

/-- **Types in an algebraically closed field.** "Let `𝔐` be an algebraically closed field, `k` a
subfield of `𝔐`, `n ≥ 1` and `x = (x₁, …, xₙ)`. For `p ∈ Sₙ(k)` let
`I_p = {f ∈ k[x] : (f(x) = 0) ∈ p}`. Then `p ↦ I_p` is a bijection from `Sₙ(k)` onto the set of the
prime ideals of `k[x]`."

In Lean: a polynomial `f ∈ k[x]` is `mtypOver k n Q` for an integer polynomial `Q` in names for the
elements of `k` and in the variables. Then `acfmZero Q` is a formula `f(x) = 0`. The bijection
`e` is `p ↦ I_p`, for each choice of `Q`. The set of the prime ideals is `PrimeSpectrum`. -/
@[book "prop:mtyp-prime-ideals"]
theorem mtyp_prime_ideals (k : Subfield K) (n : ℕ) :
    (∀ f : MvPolynomial (Fin n) k, ∃ Q, mtypOver k n Q = f) ∧
    ∃ e : MtypS Language.ring (Subtype.val : k → K) (Fin n) ≃
        PrimeSpectrum (MvPolynomial (Fin n) k),
      ∀ p Q, mtypOver k n Q ∈ (e p).asIdeal ↔ acfmZero Q ∈ p.1 := by
  refine ⟨mtyp_over_surjective k n, ?_⟩
  choose I hI using fun p : MtypS Language.ring (Subtype.val : k → K) (Fin n) =>
    mtyp_ideal_exists p.2
  refine ⟨Equiv.ofBijective I ⟨fun p q hpq => ?_, fun J => ?_⟩, hI⟩
  · refine Subtype.ext (mtyp_acf_ext p.2 q.2 fun Q => ?_)
    rw [← hI p Q, ← hI q Q, hpq]
  · obtain ⟨p, hp, h⟩ := mtyp_ideal_onto k n J
    refine ⟨⟨p, hp⟩, PrimeSpectrum.ext (Ideal.ext fun f => ?_)⟩
    obtain ⟨Q, rfl⟩ := mtyp_over_surjective k n f
    exact (hI ⟨p, hp⟩ Q).trans (h Q).symm

end Prime

end Math3.F8
