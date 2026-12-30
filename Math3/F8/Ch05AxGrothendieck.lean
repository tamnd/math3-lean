/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Math3.F2.Ch09Theories
import Math3.F8.Ch01Imaginaries
import Math3.F8.Ch03Pseudofinite
import Math3.F8.Ch05Functions

/-!
# F8 Chapter 5: one to one means onto

This module contains the Ax-Grothendieck theorem for definable maps, and the theorem that the
inverse of a one to one polynomial map in characteristic `0` is a polynomial map, from Chapter 5 of
the volume F8.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2

universe w w'

section AxGrothendieck

variable {P : Type w} [Finite P] {n : ℕ}

/-- The sentence `τ`: for all values of the parameters, if `ψ` is the graph of a one to one map of
the set of `φ` into itself, then the map is onto this set. -/
noncomputable def acfmTau (φ : Language.ring.Formula (P ⊕ Fin n))
    (ψ : Language.ring.Formula (P ⊕ (Fin n ⊕ Fin n))) : Language.ring.Sentence :=
  Formula.iAlls P (((ulprInside φ ψ ⊓ (ulprTotal φ ψ ⊓ (ulprFunctional ψ ⊓ ulprInjective ψ))).imp
    (ulprOnto φ ψ)).relabel Sum.inr)

theorem acfm_realize_tau {φ : Language.ring.Formula (P ⊕ Fin n)}
    {ψ : Language.ring.Formula (P ⊕ (Fin n ⊕ Fin n))} {N : Type w'} [Language.ring.Structure N] :
    N ⊨ acfmTau φ ψ ↔ ∀ b : P → N, (ulprInside φ ψ).Realize b → (ulprTotal φ ψ).Realize b →
      (ulprFunctional ψ).Realize b → (ulprInjective ψ).Realize b → (ulprOnto φ ψ).Realize b := by
  refine Formula.realize_iAlls.trans (forall_congr' fun b => ?_)
  rw [Formula.realize_relabel, Formula.realize_imp, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_inf]
  exact ⟨fun h h1 h2 h3 h4 => h ⟨h1, h2, h3, h4⟩, fun h h1 => h h1.1 h1.2.1 h1.2.2.1 h1.2.2.2⟩

/-- The sentence `τ` holds in an algebraic closure of the field with `p` elements. -/
theorem acfm_tau_closure (p : ℕ) [Fact p.Prime] (R : Type w') [Field R] [Algebra (ZMod p) R]
    [IsAlgClosure (ZMod p) R] [Ring.CompatibleRing R] (φ : Language.ring.Formula (P ⊕ Fin n))
    (ψ : Language.ring.Formula (P ⊕ (Fin n ⊕ Fin n))) : R ⊨ acfmTau φ ψ := by
  have _ : IsAlgClosed R := IsAlgClosure.isAlgClosed (ZMod p)
  have halg : Algebra.IsAlgebraic (ZMod p) R := IsAlgClosure.isAlgebraic
  refine acfm_realize_tau.2 fun c h1 h2 h3 h4 => ?_
  rw [ulpr_realize_inside] at h1
  rw [ulpr_realize_total] at h2
  rw [ulpr_realize_functional] at h3
  rw [ulpr_realize_injective] at h4
  rw [ulpr_realize_onto]
  intro y hy
  let F := IntermediateField.adjoin (ZMod p) (Set.range c ∪ Set.range y)
  have hFc : ∀ i, c i ∈ F := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self i))
  have hFy : ∀ i, y i ∈ F := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self i))
  have _ : FiniteDimensional (ZMod p) F := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (halg.isAlgebraic x).isIntegral
  have hfin : Finite F := Module.finite_of_finite (ZMod p)
  have hdcl : mstrDcl Language.ring (F.toSubfield : Set R) = F.toSubfield := by
    have h5 := (acfm_closure (F.toSubfield : Set R)).2.2.2
    rw [Subfield.closure_eq] at h5
    have _ : Finite F.toSubfield := hfin
    exact h5 inferInstance
  have hval : ∀ x z : Fin n → R, (∀ i, x i ∈ F) → ψ.Realize (Sum.elim c (Sum.elim x z)) →
      ∀ i, z i ∈ F := fun x z hx hz i => by
    have h6 : (F.toSubfield : Set R).Definable Language.ring {z' : Fin n → R | z' = z} := by
      refine Set.definable_iff_exists_formula_sum.2 ⟨ψ.relabel (Sum.elim
        (fun i => Sum.inl ⟨c i, hFc i⟩) (Sum.elim (fun i => Sum.inl ⟨x i, hx i⟩) Sum.inr)),
        Set.ext fun z' => ?_⟩
      refine Iff.trans ?_ (mstr_relabel_iff (y := Sum.elim c (Sum.elim x z')) ?_).symm
      · exact ⟨fun h => (show z' = z from h) ▸ hz, fun h => h3 x z' z h hz⟩
      · rintro (i | i | i) <;> rfl
    have h7 : z i ∈ mstrDcl Language.ring (F.toSubfield : Set R) := by
      have h8 := h6.image_comp fun _ : Fin 1 => i
      refine (congrArg (Set.Definable _ Language.ring) (Set.ext fun v => ⟨?_, ?_⟩)).mp h8
      · rintro ⟨_, rfl, rfl⟩
        exact rfl
      · intro hv
        exact ⟨z, rfl, funext fun j => (show v 0 = z i from hv).symm.trans
          (congrArg v (Subsingleton.elim 0 j))⟩
    rw [hdcl] at h7
    exact h7
  let S : (Fin n → F) → Prop := fun x => φ.Realize (Sum.elim c fun i => (x i : R))
  let G : (Fin n → F) → (Fin n → F) → Prop := fun x z =>
    ψ.Realize (Sum.elim c (Sum.elim (fun i => (x i : R)) fun i => (z i : R)))
  have hinj : Function.Injective fun (x : Fin n → F) i => (x i : R) :=
    Subtype.val_injective.comp_left
  obtain ⟨x, hx⟩ := (ulpr_finite_graph (S := S) (R := G) (fun x z h => h1 _ _ h)
    (fun x hx => by
      obtain ⟨z, hz⟩ := h2 _ hx
      exact ⟨fun i => ⟨z i, hval _ _ (fun i => (x i).2) hz i⟩, hz⟩)
    fun x z z' h h' => hinj (h3 _ _ _ h h')).1 (fun x x' z h h' => hinj (h4 _ _ _ h h'))
      (fun i => ⟨y i, hFy i⟩) hy
  exact ⟨_, hx⟩

/-- The sentence `τ` holds in each algebraically closed field. -/
theorem acfm_tau {K : Type w'} [Field K] [IsAlgClosed K] [Ring.CompatibleRing K]
    (φ : Language.ring.Formula (P ⊕ Fin n))
    (ψ : Language.ring.Formula (P ⊕ (Fin n ⊕ Fin n))) : K ⊨ acfmTau φ ψ := by
  have h1 : ∀ p : ℕ, p.Prime → Theory.ACF p ⊨ᵇ acfmTau φ ψ := fun p hp => by
    have _ : Fact p.Prime := ⟨hp⟩
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact ((Field.ACF_isComplete (Or.inl hp)).realize_sentence_iff _
      (AlgebraicClosure (ZMod p))).1 (acfm_tau_closure p _ φ ψ)
  have h2 := CharP.char_is_prime_or_zero K (ringChar K)
  refine ((Field.ACF_isComplete h2).realize_sentence_iff _ K).2 ?_
  rcases h2 with hp | h0
  · exact h1 _ hp
  · rw [h0, Field.ACF_zero_realize_iff_infinite_ACF_prime_realize]
    exact (Set.infinite_univ (α := Nat.Primes)).mono fun p _ => h1 p p.2

/-- **Theorem (The Ax-Grothendieck theorem).** Let `K` be an algebraically closed field, let
`X ⊆ Kⁿ` be definable, and let `f : X → X` be definable and one to one. Then `f` is onto `X`.

In Lean: the parameters come from the whole of `K`, and `f` is definable when the set of the pairs
`(x, f(x))` is a definable set in `K^(n+n)`. -/
@[book "thm:acfm-ax-grothendieck"]
theorem acfm_ax_grothendieck {K : Type w} [Field K] [IsAlgClosed K] [Ring.CompatibleRing K]
    (X : Set (Fin n → K)) (hX : (Set.univ : Set K).Definable Language.ring X) (f : X → X)
    (hf : (Set.univ : Set K).Definable Language.ring
      {z : Fin n ⊕ Fin n → K | ∃ x : X, z = Sum.elim (x : Fin n → K) (f x : Fin n → K)})
    (hinj : Function.Injective f) : Function.Surjective f := by
  classical
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hX
  obtain ⟨B, -, hB⟩ := Set.definable_iff_finitely_definable.1 hf
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1
    (hA.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := B))))
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.1
    (hB.mono (Finset.coe_subset.2 (Finset.subset_union_right (s₁ := A))))
  let b : ((A ∪ B : Finset K) : Set K) → K := fun p => p
  have hS : ∀ x : Fin n → K, φ.Realize (Sum.elim b x) ↔ x ∈ X := fun x =>
    (Set.ext_iff.1 hφ x).symm
  have hR : ∀ x y : Fin n → K, ψ.Realize (Sum.elim b (Sum.elim x y)) ↔
      ∃ x' : X, (x' : Fin n → K) = x ∧ (f x' : Fin n → K) = y := fun x y => by
    refine (Set.ext_iff.1 hψ (Sum.elim x y)).symm.trans (exists_congr fun x' => ?_)
    refine ⟨fun h => ⟨funext fun j => (congrFun h (Sum.inl j)).symm,
      funext fun j => (congrFun h (Sum.inr j)).symm⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl
  have h1 := acfm_realize_tau.1 (acfm_tau (K := K) φ ψ) b
    ((ulpr_realize_inside φ ψ b).2 fun x y h => by
      obtain ⟨x', rfl, rfl⟩ := (hR x y).1 h
      exact ⟨(hS _).2 x'.2, (hS _).2 (f x').2⟩)
    ((ulpr_realize_total φ ψ b).2 fun x h =>
      ⟨f ⟨x, (hS x).1 h⟩, (hR _ _).2 ⟨⟨x, (hS x).1 h⟩, rfl, rfl⟩⟩)
    ((ulpr_realize_functional ψ b).2 fun x y y' h h' => by
      obtain ⟨x₁, rfl, rfl⟩ := (hR _ _).1 h
      obtain ⟨x₂, hx, rfl⟩ := (hR _ _).1 h'
      rw [Subtype.ext hx])
    ((ulpr_realize_injective ψ b).2 fun x x' y hx hx' => by
      obtain ⟨x₁, rfl, rfl⟩ := (hR _ _).1 hx
      obtain ⟨x₂, rfl, h4⟩ := (hR _ _).1 hx'
      rw [hinj (Subtype.ext h4)])
  intro y
  obtain ⟨x, hx⟩ := (ulpr_realize_onto φ ψ b).1 h1 y ((hS _).2 y.2)
  obtain ⟨x', -, h4⟩ := (hR _ _).1 hx
  exact ⟨x', Subtype.ext h4⟩

end AxGrothendieck

section Inverse

open MvPolynomial

variable {K : Type w} [Field K] {n : ℕ}

/-- A constructible set contains a set `{h ≠ 0}` with `h ≠ 0`, or it lies in the zero set of a
polynomial that is not `0`. -/
theorem acfm_large_or_small {σ : Type w'} {X : Set (σ → K)} (hX : AcfmIsConstructible X) :
    (∃ h : MvPolynomial σ K, h ≠ 0 ∧ ∀ x, eval x h ≠ 0 → x ∈ X) ∨
      ∃ q : MvPolynomial σ K, q ≠ 0 ∧ ∀ x ∈ X, eval x q = 0 := by
  obtain ⟨S, hS⟩ := hX
  induction S generalizing X with
  | nil =>
    refine Or.inr ⟨1, one_ne_zero, fun x hx => ?_⟩
    obtain ⟨c, hc, -⟩ := (hS x).1 hx
    exact absurd hc List.not_mem_nil
  | cons c S ih =>
    by_cases h1 : (∀ f ∈ c.1, f = 0) ∧ c.2 ≠ 0
    · refine Or.inl ⟨c.2, h1.2, fun x hx => (hS x).2 ⟨c, List.mem_cons_self, fun f hf => ?_, hx⟩⟩
      rw [h1.1 f hf, map_zero]
    have h2 : ∃ q : MvPolynomial σ K, q ≠ 0 ∧ ∀ x, (∀ f ∈ c.1, eval x f = 0) →
        eval x c.2 ≠ 0 → eval x q = 0 := by
      rw [not_and_or] at h1
      rcases h1 with h1 | h1
      · push Not at h1
        obtain ⟨f, hf, hf0⟩ := h1
        exact ⟨f, hf0, fun x hx _ => hx f hf⟩
      · refine ⟨1, one_ne_zero, fun x _ hx => absurd ?_ hx⟩
        rw [not_not.1 h1, map_zero]
    obtain ⟨q, hq, hq'⟩ := h2
    rcases ih (X := {x | ∃ c ∈ S, (∀ f ∈ c.1, eval x f = 0) ∧ eval x c.2 ≠ 0})
      fun x => Iff.rfl with ⟨h, hh, hh'⟩ | ⟨q', hq0, hq1⟩
    · refine Or.inl ⟨h, hh, fun x hx => (hS x).2 ?_⟩
      obtain ⟨c', hc', h3⟩ := hh' x hx
      exact ⟨c', List.mem_cons_of_mem _ hc', h3⟩
    · refine Or.inr ⟨q * q', mul_ne_zero hq hq0, fun x hx => ?_⟩
      obtain ⟨c', hc', h3⟩ := (hS x).1 hx
      rw [map_mul]
      rcases List.mem_cons.1 hc' with rfl | hc'
      · rw [hq' x h3.1 h3.2, zero_mul]
      · rw [hq1 x ⟨c', hc', h3⟩, mul_zero]

/-- One coordinate of the inverse of a polynomial map in characteristic `0` that is one to one and
onto. -/
theorem acfm_inverse_coordinate [IsAlgClosed K] [CharZero K] (f : Fin n → MvPolynomial (Fin n) K)
    (g : (Fin n → K) → Fin n → K) (hg : ∀ x, g (fun i => eval x (f i)) = x)
    (hg' : ∀ y, (fun i => eval (g y) (f i)) = y) (j : Fin n) :
    ∃ p : MvPolynomial (Fin n) K, ∀ y, eval y p = g y j := by
  let _ := Ring.compatibleRingOfRing K
  have hgraph : ((⊤ : Subfield K) : Set K).Definable Language.ring
      {z : Fin n ⊕ Fin 1 → K | ∃ h : z ∘ Sum.inl ∈ (Set.univ : Set (Fin n → K)),
        z (Sum.inr 0) = g ((⟨z ∘ Sum.inl, h⟩ : (Set.univ : Set (Fin n → K))) : Fin n → K) j} := by
    choose p hp using fun i => acfm_poly_params (f i)
    have h1 : ((⊤ : Subfield K) : Set K).Definable Language.ring
        {z : Fin n ⊕ Fin n → K | ∀ i, z (Sum.inl i) = eval (z ∘ Sum.inr) (f i)} := by
      refine Set.definable_iff_exists_formula_sum.2 ⟨Formula.iInf fun i => (acfmZero
        (rename (Sum.map (fun a => (⟨a, trivial⟩ : ((⊤ : Subfield K) : Set K))) Sum.inr) (p i) -
          X (Sum.inr (Sum.inl i)))), Set.ext fun z => ?_⟩
      refine Iff.trans (forall_congr' fun i => ?_) Formula.realize_iInf.symm
      rw [acfm_realize_zero, map_sub, aeval_rename, aeval_X, sub_eq_zero]
      have h2 : aeval ((Sum.elim (↑) z : ((⊤ : Subfield K) : Set K) ⊕ (Fin n ⊕ Fin n) → K) ∘
          Sum.map (fun a => ⟨a, trivial⟩) Sum.inr) (p i) = eval (z ∘ Sum.inr) (f i) := by
        rw [← hp i]
        refine congrArg (fun v => aeval v (p i)) (funext ?_)
        rintro (a | a) <;> rfl
      rw [h2]
      exact eq_comm
    have h2 := h1.image_comp (Sum.elim Sum.inl fun _ => Sum.inr j : Fin n ⊕ Fin 1 → Fin n ⊕ Fin n)
    refine (congrArg (Set.Definable _ Language.ring) (Set.ext fun z => ⟨?_, ?_⟩)).mp h2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨trivial, ?_⟩
      have h3 : (z ∘ Sum.inl : Fin n → K) = fun i => eval (z ∘ Sum.inr) (f i) :=
        funext fun i => hz i
      have h4 : g (z ∘ Sum.inl) = z ∘ Sum.inr := by rw [h3, hg]
      exact (congrFun h4 j).symm
    · rintro ⟨_, hz⟩
      refine ⟨Sum.elim (z ∘ Sum.inl) (g (z ∘ Sum.inl)), fun i => ?_, funext ?_⟩
      · exact (congrFun (hg' (z ∘ Sum.inl)) i).symm
      · rintro (i | i)
        · rfl
        · exact hz.symm.trans (congrArg (fun i => z (Sum.inr i)) (Subsingleton.elim 0 i))
  obtain ⟨e, s, Y, P, Q, ⟨-, hY, hθ⟩, hPQ⟩ := acfm_functions (⊤ : Subfield K) Set.univ
    (fun y : (Set.univ : Set (Fin n → K)) => g y j) hgraph
  have hcon : ∀ i, AcfmIsConstructible (Y i) := fun i => by
    obtain ⟨θ, hq, h⟩ := hθ i
    have h1 := acfm_constructible_of_qf hq fun a : (⊤ : Subfield K) => (a : K)
    rwa [show {x : Fin n → K | θ.Realize (Sum.elim (fun a : (⊤ : Subfield K) => (a : K)) x)} = Y i
      from Set.ext fun a => (h a).symm] at h1
  obtain ⟨i, h, hh, hhY⟩ : ∃ i, ∃ h : MvPolynomial (Fin n) K, h ≠ 0 ∧
      ∀ x, eval x h ≠ 0 → x ∈ Y i := by
    by_contra hno
    have h1 : ∀ i, ∃ q : MvPolynomial (Fin n) K, q ≠ 0 ∧ ∀ x ∈ Y i, eval x q = 0 := fun i =>
      (acfm_large_or_small (hcon i)).resolve_left fun h => hno ⟨i, h⟩
    choose q hq hq' using h1
    refine Finset.prod_ne_zero_iff.2 (fun i _ => hq i) (MvPolynomial.funext fun x => ?_ :
      ∏ i, q i = 0)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hY.symm ▸ Set.mem_univ x : x ∈ ⋃ i, Y i)
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hq' i x hi)
  let ι := algebraMap (⊤ : Subfield K) K
  have hval : ∀ y, eval y h ≠ 0 → eval y (map ι (Q i)) ≠ 0 ∧
      g y j * eval y (map ι (Q i)) = eval y (map ι (P i)) := fun y hy => by
    obtain ⟨h1, h2⟩ := hPQ i ⟨y, trivial⟩ (hhY y hy)
    rw [ringExpChar.eq_one, one_pow, pow_one, eq_div_iff h1] at h2
    rw [eval_map, eval_map]
    exact ⟨h1, h2⟩
  let Φ := bind₁ f
  have hΦ : ∀ x p, eval x (Φ p) = eval (fun i => eval x (f i)) p := fun x p => by
    have h1 := aeval_bind₁ x f p
    rwa [aeval_eq_eval] at h1
  have hΦ0 : ∀ p, p ≠ 0 → Φ p ≠ 0 := fun p hp h0 => hp (MvPolynomial.funext fun y => by
    have h1 := hΦ (g y) p
    rw [h0, hg' y, map_zero] at h1
    rw [← h1, map_zero])
  have hid : X j * Φ (map ι (Q i)) = Φ (map ι (P i)) := by
    refine mul_right_cancel₀ (hΦ0 h hh) (MvPolynomial.funext fun x => ?_)
    rw [map_mul, map_mul, map_mul, eval_X, hΦ, hΦ, hΦ]
    by_cases h0 : eval (fun i => eval x (f i)) h = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := (hval _ h0).2
      rw [hg] at h1
      rw [h1]
  have hQ0 : map ι (Q i) ≠ 0 := fun h0 => by
    obtain ⟨y, hy⟩ : ∃ y, eval y h ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hh (MvPolynomial.funext fun y => by rw [hno y, map_zero])
    exact (hval y hy).1 (by rw [h0, map_zero])
  obtain ⟨Q', P', c, hrel, hQ, hP⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (map ι (Q i)) hQ0 (map ι (P i))
  have hc0 : c ≠ 0 := fun h0 => hQ0 (by rw [← hQ, h0, zero_mul])
  have hQ'0 : Q' ≠ 0 := fun h0 => hQ0 (by rw [← hQ, h0, mul_zero])
  have hid' : X j * Φ Q' = Φ P' := by
    refine mul_left_cancel₀ (hΦ0 c hc0) ?_
    rw [← hQ, ← hP, map_mul, map_mul] at hid
    rw [← hid]
    ring
  have hxP : ∀ y, eval y P' = g y j * eval y Q' := fun y => by
    have h1 := congrArg (eval (g y)) hid'
    rw [map_mul, eval_X, hΦ, hΦ, hg'] at h1
    exact h1.symm
  have hunit : IsUnit Q' := by
    by_contra hnu
    obtain ⟨π, hπ, hπQ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQ'0
    obtain ⟨m, -, hm⟩ := (acfm_nullstellensatz (Ideal.span {π})).2 P' fun y hy => by
      obtain ⟨q, hq⟩ := hπQ
      rw [hxP, hq, map_mul, hy π (Ideal.mem_span_singleton_self π), zero_mul, mul_zero]
    have h1 := hπ.prime.dvd_of_dvd_pow (Ideal.mem_span_singleton.1 hm)
    exact hπ.not_isUnit (hrel hπQ h1)
  obtain ⟨q, hq⟩ := hunit.exists_right_inv
  refine ⟨P' * q, fun y => ?_⟩
  rw [map_mul, hxP, mul_assoc, ← map_mul, hq, map_one, mul_one]

/-- **Theorem (The inverse of a polynomial bijection).** Let `K` be an algebraically closed field of
characteristic `0`, and let `f : Kⁿ → Kⁿ` be a one to one polynomial map. Then `f` is onto, and its
inverse is a polynomial map.

In Lean: the map is given by the polynomials `f i`, and the inverse by the polynomials `g i`. -/
@[book "thm:acfm-inverse"]
theorem acfm_inverse [IsAlgClosed K] [CharZero K] (f : Fin n → MvPolynomial (Fin n) K)
    (hf : Function.Injective fun (x : Fin n → K) i => eval x (f i)) :
    (Function.Surjective fun (x : Fin n → K) i => eval x (f i)) ∧
      ∃ g : Fin n → MvPolynomial (Fin n) K,
        Function.LeftInverse (fun (y : Fin n → K) i => eval y (g i)) (fun x i => eval x (f i)) ∧
        Function.RightInverse (fun (y : Fin n → K) i => eval y (g i)) fun x i => eval x (f i) := by
  have hs := ax_grothendieck_univ f hf
  let G := Function.surjInv hs
  have h1 : ∀ y, (fun i => eval (G y) (f i)) = y := Function.surjInv_eq hs
  have h2 : ∀ x, G (fun i => eval x (f i)) = x := fun x => hf (h1 _)
  choose g hg using acfm_inverse_coordinate f G h2 h1
  have h3 : (fun (y : Fin n → K) i => eval y (g i)) = G := funext fun y => funext fun i => hg i y
  refine ⟨hs, g, ?_, ?_⟩
  · rw [h3]
    exact h2
  · rw [h3]
    exact h1

end Inverse

end Math3.F8
