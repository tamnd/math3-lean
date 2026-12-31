/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Tarski
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# F8 Chapter 6: the theory `RCF` is complete, and semialgebraic sets

* `rcfm_decidable`: `RCF` is complete and model complete.
* `RcfmIsSemialgebraic`, `rcfm_tarski_seidenberg`: the semialgebraic sets are the definable sets,
  and their projections are semialgebraic.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w'

/-! ### Complete and model complete -/

theorem rcfm_isComplete : rcfmRCF.IsComplete := by
  have _ : ℝ ⊨ rcfmRCF := rcfm_model ℝ
  refine qelm_complete_of_embeds rcfm_tarski (Theory.Model.isSatisfiable ℝ) ℤ fun M => ?_
  have hM : (M : Type) ⊨ rcfmRCF := M.is_model
  obtain ⟨_, _, _, _, h⟩ := rcfm_of_model hM
  have e : ℤ ↪[rcfmOR] M := by
    rw [h]
    exact rcfmEmbedding (Int.castRingHom M) Int.cast_strictMono
  exact ⟨e⟩

/-- **Corollary (Complete, model complete and decidable).**

1. The theory `RCF` is complete. So a sentence of `L_or` holds in the ordered field `ℝ` if and only
   if it holds in each real closed field.
2. If `R ⊆ S` are real closed fields, then `R ≼ S`.
3. There is an algorithm that decides for each sentence of `L_or` if it holds in `ℝ`.

In Lean: in part 2 the inclusion `R ⊆ S` is a ring homomorphism `i`, and `R ≼ S` says that `i` is an
elementary embedding.

Partial: Lean proves parts 1 and 2. The algorithm of part 3 is not proved in Lean. -/
@[book "cor:rcfm-decidable"]
theorem rcfm_decidable :
    (rcfmRCF.IsComplete ∧ ∀ (σ : rcfmOR.Sentence) (R : Type w) [Field R] [LinearOrder R]
      [IsStrictOrderedRing R] [IsRealClosed R], ℝ ⊨ σ ↔ R ⊨ σ) ∧
    ∀ (R : Type w) (S : Type w') [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R] [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
      (i : R →+* S), ∃ e : R ↪ₑ[rcfmOR] S, ⇑e = i := by
  refine ⟨⟨rcfm_isComplete, fun σ R _ _ _ _ => ?_⟩, fun R S _ _ _ _ _ _ _ _ i => ?_⟩
  · have _ : ℝ ⊨ rcfmRCF := rcfm_model ℝ
    have _ : R ⊨ rcfmRCF := rcfm_model R
    exact (rcfm_isComplete.realize_sentence_iff σ ℝ).trans
      (rcfm_isComplete.realize_sentence_iff σ R).symm
  · have _ : R ⊨ rcfmRCF := rcfm_model R
    have _ : S ⊨ rcfmRCF := rcfm_model S
    exact (qelm_elementary.{0, 0, w, w', 0} rcfm_tarski).2 (rcfmEmbedding i (rcfm_strictMono i))

/-! ### Semialgebraic sets -/

/-- A set of points of `R^σ` is semialgebraic if it is a finite union of sets
`{x : f(x) = 0, g₁(x) > 0, …, gₘ(x) > 0}` with polynomials `f, g₁, …, gₘ` over `R`. The list `S` has
one pair `(f, [g₁, …, gₘ])` for each set of the union. -/
def RcfmIsSemialgebraic {σ : Type w'} {R : Type w} [Field R] [LinearOrder R] (X : Set (σ → R)) :
    Prop :=
  ∃ S : List (MvPolynomial σ R × List (MvPolynomial σ R)),
    ∀ x, x ∈ X ↔ ∃ c ∈ S, MvPolynomial.eval x c.1 = 0 ∧ ∀ g ∈ c.2, 0 < MvPolynomial.eval x g

section Semialgebraic

variable {σ : Type w'} {R : Type w} [Field R] [LinearOrder R]

theorem rcfm_semialg_empty : RcfmIsSemialgebraic (∅ : Set (σ → R)) :=
  ⟨[], fun x => iff_of_false (Set.notMem_empty x) fun ⟨_, h, _⟩ => List.not_mem_nil h⟩

theorem rcfm_semialg_univ : RcfmIsSemialgebraic (Set.univ : Set (σ → R)) := by
  refine ⟨[(0, [])], fun x => ?_⟩
  simp

theorem rcfm_semialg_zero (f : MvPolynomial σ R) :
    RcfmIsSemialgebraic {x : σ → R | MvPolynomial.eval x f = 0} := by
  refine ⟨[(f, [])], fun x => ?_⟩
  simp

theorem rcfm_semialg_pos (f : MvPolynomial σ R) :
    RcfmIsSemialgebraic {x : σ → R | 0 < MvPolynomial.eval x f} := by
  refine ⟨[(0, [f])], fun x => ?_⟩
  simp

theorem RcfmIsSemialgebraic.union {X Y : Set (σ → R)} (hX : RcfmIsSemialgebraic X)
    (hY : RcfmIsSemialgebraic Y) : RcfmIsSemialgebraic (X ∪ Y) := by
  obtain ⟨S, hS⟩ := hX
  obtain ⟨T, hT⟩ := hY
  refine ⟨S ++ T, fun x => ?_⟩
  rw [Set.mem_union, hS, hT]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · exact ⟨c, List.mem_append_right _ hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact (List.mem_append.1 hc).imp (fun hc => ⟨c, hc, h⟩) fun hc => ⟨c, hc, h⟩

theorem RcfmIsSemialgebraic.congr {X Y : Set (σ → R)} (hX : RcfmIsSemialgebraic X)
    (h : ∀ x, x ∈ Y ↔ x ∈ X) : RcfmIsSemialgebraic Y :=
  (Set.ext h : Y = X) ▸ hX

variable [IsStrictOrderedRing R]

theorem RcfmIsSemialgebraic.inter {X Y : Set (σ → R)} (hX : RcfmIsSemialgebraic X)
    (hY : RcfmIsSemialgebraic Y) : RcfmIsSemialgebraic (X ∩ Y) := by
  obtain ⟨S, hS⟩ := hX
  obtain ⟨T, hT⟩ := hY
  refine ⟨(S.product T).map fun c => (c.1.1 * c.1.1 + c.2.1 * c.2.1, c.1.2 ++ c.2.2),
    fun x => ?_⟩
  rw [Set.mem_inter_iff, hS, hT]
  constructor
  · rintro ⟨⟨c, hc, h1, h2⟩, ⟨d, hd, h3, h4⟩⟩
    refine ⟨_, List.mem_map.2 ⟨(c, d), List.mem_product.2 ⟨hc, hd⟩, rfl⟩, ?_, fun f hf => ?_⟩
    · rw [map_add, map_mul, map_mul]
      exact mul_self_add_mul_self_eq_zero.2 ⟨h1, h3⟩
    · exact (List.mem_append.1 hf).elim (h2 f) (h4 f)
  · rintro ⟨_, he, h1, h2⟩
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := List.mem_map.1 he
    obtain ⟨hc, hd⟩ := List.mem_product.1 hcd
    rw [map_add, map_mul, map_mul] at h1
    have h3 := mul_self_add_mul_self_eq_zero.1 h1
    exact ⟨⟨c, hc, h3.1, fun f hf => h2 f (List.mem_append_left _ hf)⟩,
      ⟨d, hd, h3.2, fun f hf => h2 f (List.mem_append_right _ hf)⟩⟩

theorem rcfm_semialg_ne (f : MvPolynomial σ R) :
    RcfmIsSemialgebraic {x : σ → R | ¬ MvPolynomial.eval x f = 0} := by
  refine ((rcfm_semialg_pos f).union (rcfm_semialg_pos (-f))).congr fun x => ?_
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_neg, neg_pos]
  exact ne_iff_lt_or_gt.trans or_comm

theorem rcfm_semialg_not_pos (f : MvPolynomial σ R) :
    RcfmIsSemialgebraic {x : σ → R | ¬ 0 < MvPolynomial.eval x f} := by
  refine ((rcfm_semialg_zero f).union (rcfm_semialg_pos (-f))).congr fun x => ?_
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_neg, neg_pos,
    not_lt]
  exact le_iff_eq_or_lt

theorem RcfmIsSemialgebraic.compl {X : Set (σ → R)} (hX : RcfmIsSemialgebraic X) :
    RcfmIsSemialgebraic Xᶜ := by
  have h1 : ∀ l : List (MvPolynomial σ R),
      RcfmIsSemialgebraic {x : σ → R | ¬ ∀ g ∈ l, 0 < MvPolynomial.eval x g} := by
    intro l
    induction l with
    | nil => exact rcfm_semialg_empty.congr fun x => by simp
    | cons f l ih =>
      refine ((rcfm_semialg_not_pos f).union ih).congr fun x => ?_
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        List.forall_mem_cons, not_and_or]
  have h2 : ∀ S : List (MvPolynomial σ R × List (MvPolynomial σ R)),
      RcfmIsSemialgebraic {x : σ → R | ¬ ∃ c ∈ S,
        MvPolynomial.eval x c.1 = 0 ∧ ∀ g ∈ c.2, 0 < MvPolynomial.eval x g} := by
    intro S
    induction S with
    | nil => exact rcfm_semialg_univ.congr fun x => by simp
    | cons c S ih =>
      refine (((rcfm_semialg_ne c.1).union (h1 c.2)).inter ih).congr fun x => ?_
      rw [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, List.exists_mem_cons_iff, not_or, not_and_or]
  obtain ⟨S, hS⟩ := hX
  exact (h2 S).congr fun x => (Set.mem_compl_iff _ _).trans (not_congr (hS x))

/-- A quantifier-free formula defines a semialgebraic set. -/
theorem rcfm_semialg_of_qf {α : Type v} {θ : rcfmOR.Formula (α ⊕ σ)}
    (hθ : BoundedFormula.IsQF θ) (a : α → R) :
    RcfmIsSemialgebraic {x : σ → R | θ.Realize (Sum.elim a x)} := by
  have hterm : ∀ t : rcfmOR.Term ((α ⊕ σ) ⊕ Fin 0), ∃ f : MvPolynomial σ R,
      ∀ (x : σ → R) (y : Fin 0 → R),
        t.realize (Sum.elim (Sum.elim a x) y) = MvPolynomial.eval x f := fun t => by
    obtain ⟨p, hp⟩ := rcfm_term_poly.{max v w', w} t
    refine ⟨MvPolynomial.aeval (Sum.elim (Sum.elim (fun i => MvPolynomial.C (a i))
      MvPolynomial.X) fun i => i.elim0) p, fun x y => ?_⟩
    refine (hp R _).trans (Eq.trans ?_ (acfm_map_aeval (MvPolynomial.eval x) _ p).symm)
    refine congrArg (fun z => MvPolynomial.aeval z p) (funext fun i => ?_)
    rcases i with (i | i) | i
    · exact (MvPolynomial.eval_C (a i)).symm
    · exact (MvPolynomial.eval_X i).symm
    · exact i.elim0
  induction hθ with
  | falsum => exact rcfm_semialg_empty.congr fun x => Iff.rfl
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨f, hf⟩ := hterm t₁
      obtain ⟨g, hg⟩ := hterm t₂
      refine (rcfm_semialg_zero (f - g)).congr fun x => ?_
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [hf, hg, Set.mem_ofPred_eq, map_sub, sub_eq_zero]
    | rel r ts =>
      cases r with
      | lt =>
        obtain ⟨f, hf⟩ := hterm (ts 0)
        obtain ⟨g, hg⟩ := hterm (ts 1)
        refine (rcfm_semialg_pos (g - f)).congr fun x => ?_
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sub, sub_pos, ← hf x default, ← hg x default]
        exact BoundedFormula.realize_rel
  | imp _ _ ih₁ ih₂ =>
    refine (ih₁.compl.union ih₂).congr fun x => ?_
    exact imp_iff_not_or

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The value of a polynomial over `R` in a ring over `R` is the value of a polynomial with integer
coefficients, in which the coefficients are variables. -/
theorem rcfm_poly_params (f : MvPolynomial σ R) : ∃ p : MvPolynomial (R ⊕ σ) ℤ,
    ∀ (S : Type v) [CommRing S] (i : R →+* S) (x : σ → S),
      MvPolynomial.aeval (Sum.elim i x) p = MvPolynomial.eval₂ i x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.X (Sum.inl c), fun S _ i x => ?_⟩
    rw [MvPolynomial.aeval_X, MvPolynomial.eval₂_C]
    rfl
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun S _ i x => by rw [map_add, MvPolynomial.eval₂_add, hp, hq]⟩
  | mul_X f j hf =>
    obtain ⟨p, hp⟩ := hf
    refine ⟨p * MvPolynomial.X (Sum.inr j), fun S _ i x => ?_⟩
    rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, MvPolynomial.aeval_X]
    rfl

omit [IsStrictOrderedRing R] in
/-- The value of a polynomial over `R` is the value of a term with parameters from `R`. -/
theorem rcfm_term_params (f : MvPolynomial σ R) : ∃ t : rcfmOR.Term (R ⊕ σ),
    ∀ x : σ → R, t.realize (Sum.elim id x) = MvPolynomial.eval x f := by
  obtain ⟨p, hp⟩ := rcfm_poly_params.{w, w, w'} f
  obtain ⟨t, ht⟩ := rcfm_poly_term.{max w w', w} p
  exact ⟨t, fun x => (ht R _).trans (hp R (RingHom.id R) x)⟩

omit [IsStrictOrderedRing R] in
/-- A semialgebraic set is defined by a quantifier-free formula with parameters. -/
theorem RcfmIsSemialgebraic.exists_qf {X : Set (σ → R)} (hX : RcfmIsSemialgebraic X) :
    ∃ θ : rcfmOR.Formula (R ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x, x ∈ X ↔ θ.Realize (Sum.elim id x) := by
  have h0 : ∀ f : MvPolynomial σ R, ∃ θ : rcfmOR.Formula (R ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x, MvPolynomial.eval x f = 0 ↔ θ.Realize (Sum.elim id x) := fun f => by
    obtain ⟨t, ht⟩ := rcfm_term_params f
    refine ⟨t.equal 0, (BoundedFormula.IsAtomic.equal _ _).isQF, fun x => ?_⟩
    rw [Formula.realize_equal, ht]
    exact Iff.rfl
  have h1 : ∀ f : MvPolynomial σ R, ∃ θ : rcfmOR.Formula (R ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x, 0 < MvPolynomial.eval x f ↔ θ.Realize (Sum.elim id x) := fun f => by
    obtain ⟨t, ht⟩ := rcfm_term_params f
    refine ⟨rcfmLtT 0 t, rcfm_lt_isQF _ _, fun x => ?_⟩
    rw [rcfm_realize_lt, ht]
    exact Iff.rfl
  have h2 : ∀ l : List (MvPolynomial σ R), ∃ θ : rcfmOR.Formula (R ⊕ σ),
      BoundedFormula.IsQF θ ∧
        ∀ x, (∀ g ∈ l, 0 < MvPolynomial.eval x g) ↔ θ.Realize (Sum.elim id x) := by
    intro l
    induction l with
    | nil =>
      exact ⟨⊤, BoundedFormula.IsQF.top, fun x =>
        iff_of_true (fun f hf => absurd hf List.not_mem_nil) (Formula.realize_top.2 trivial)⟩
    | cons f l ih =>
      obtain ⟨θ, hθ, h3⟩ := ih
      obtain ⟨χ, hχ, h4⟩ := h1 f
      refine ⟨χ ⊓ θ, hχ.inf hθ, fun x => ?_⟩
      rw [List.forall_mem_cons, h4, h3, Formula.realize_inf]
  obtain ⟨S, hS⟩ := hX
  suffices h : ∃ θ : rcfmOR.Formula (R ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x : σ → R, (∃ c ∈ S, MvPolynomial.eval x c.1 = 0 ∧
        ∀ g ∈ c.2, 0 < MvPolynomial.eval x g) ↔ θ.Realize (Sum.elim id x) by
    obtain ⟨θ, hθ, h3⟩ := h
    exact ⟨θ, hθ, fun x => (hS x).trans (h3 x)⟩
  clear hS
  induction S with
  | nil =>
    exact ⟨⊥, BoundedFormula.isQF_bot, fun x =>
      iff_of_false (fun ⟨_, h, _⟩ => List.not_mem_nil h) id⟩
  | cons c S ih =>
    obtain ⟨θ, hθ, h3⟩ := ih
    obtain ⟨χ, hχ, h4⟩ := h0 c.1
    obtain ⟨ψ, hψ, h5⟩ := h2 c.2
    refine ⟨(χ ⊓ ψ) ⊔ θ, (hχ.inf hψ).sup hθ, fun x => ?_⟩
    rw [List.exists_mem_cons_iff, Formula.realize_sup, Formula.realize_inf, h3, h4, h5]

omit [IsStrictOrderedRing R] in
theorem RcfmIsSemialgebraic.definable {X : Set (σ → R)} (hX : RcfmIsSemialgebraic X) :
    (Set.univ : Set R).Definable rcfmOR X := by
  obtain ⟨θ, -, h⟩ := hX.exists_qf
  refine Set.definable_iff_exists_formula_sum.2
    ⟨θ.relabel (Sum.map (fun c => ⟨c, Set.mem_univ c⟩) id), Set.ext fun x => (h x).trans ?_⟩
  rw [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

theorem rcfm_semialg_of_definable [Finite σ] [IsRealClosed R] {A : Set R} {X : Set (σ → R)}
    (hX : A.Definable rcfmOR X) : RcfmIsSemialgebraic X := by
  obtain ⟨B, hB, h⟩ := Set.definable_iff_finitely_definable.1 hX
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 h
  have _ : R ⊨ rcfmRCF := rcfm_model R
  obtain ⟨θ, hθ, he⟩ := rcfm_tarski.formula (α := (B : Set R) ⊕ σ) φ
  exact (rcfm_semialg_of_qf hθ fun b : (B : Set R) => (b : R)).congr fun x =>
    qelm_realize_iff he R _

end Semialgebraic

/-- **Corollary (Tarski and Seidenberg).** Let `R` be a real closed field.

1. A subset of `Rⁿ` is semialgebraic if and only if it is definable with parameters in the ordered
   field `R`.
2. The image of a semialgebraic subset of `Rⁿ⁺¹` under the projection `Rⁿ⁺¹ → Rⁿ` that forgets the
   last coordinate is semialgebraic.

In Lean: the projection sends `x : Fin (n + 1) → R` to `x ∘ Fin.castSucc`. -/
@[book "cor:rcfm-tarski-seidenberg"]
theorem rcfm_tarski_seidenberg {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {n : ℕ} :
    (∀ X : Set (Fin n → R),
      RcfmIsSemialgebraic X ↔ (Set.univ : Set R).Definable rcfmOR X) ∧
    ∀ X : Set (Fin (n + 1) → R), RcfmIsSemialgebraic X →
      RcfmIsSemialgebraic ((fun x => x ∘ Fin.castSucc) '' X) :=
  ⟨fun _ => ⟨RcfmIsSemialgebraic.definable, rcfm_semialg_of_definable⟩,
    fun _ hX => rcfm_semialg_of_definable (hX.definable.image_comp Fin.castSucc)⟩

end Math3.F8
