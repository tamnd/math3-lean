/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Math3.F8.Ch04Examples
import Math3.F8.Ch05Elimination

/-!
# F8 Chapter 5: constructible sets and the theorem of the zeros

This module proves results from Chapter 5 of the volume F8 on the definable sets of an
algebraically closed field `K`.

* The definable subsets of `Kⁿ` are the constructible sets, and polynomial images of constructible
  sets are constructible.
* The definable subsets of `K` are finite or cofinite, and `ℝ` is not definable in `ℂ`.
* The theorem of the zeros of Hilbert.

A formula with parameters in `K` is here a formula whose free variables are the elements of `K` and
the variables of the set, and each element of `K` is the value of its own variable.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Constructible sets -/

/-- A set of points of `K^σ` is constructible if it is a finite union of sets
`{x : f₁(x) = ⋯ = fᵣ(x) = 0, g(x) ≠ 0}` with polynomials `f₁, …, fᵣ, g` over `K`. The list `S` has
one pair `([f₁, …, fᵣ], g)` for each set of the union. -/
def AcfmIsConstructible {σ : Type w'} {K : Type w} [CommRing K] (X : Set (σ → K)) : Prop :=
  ∃ S : List (List (MvPolynomial σ K) × MvPolynomial σ K),
    ∀ x, x ∈ X ↔ ∃ c ∈ S, (∀ f ∈ c.1, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x c.2 ≠ 0

section Constructible

variable {σ : Type w'} {K : Type w} [Field K]

theorem acfm_constructible_empty : AcfmIsConstructible (∅ : Set (σ → K)) :=
  ⟨[], fun x => iff_of_false (Set.notMem_empty x) fun ⟨_, h, _⟩ => List.not_mem_nil h⟩

theorem acfm_constructible_zero (f : MvPolynomial σ K) :
    AcfmIsConstructible {x : σ → K | MvPolynomial.eval x f = 0} := by
  refine ⟨[([f], 1)], fun x => ?_⟩
  simp

theorem acfm_constructible_ne (f : MvPolynomial σ K) :
    AcfmIsConstructible {x : σ → K | MvPolynomial.eval x f ≠ 0} := by
  refine ⟨[([], f)], fun x => ?_⟩
  simp

theorem AcfmIsConstructible.union {X Y : Set (σ → K)} (hX : AcfmIsConstructible X)
    (hY : AcfmIsConstructible Y) : AcfmIsConstructible (X ∪ Y) := by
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

theorem AcfmIsConstructible.inter {X Y : Set (σ → K)} (hX : AcfmIsConstructible X)
    (hY : AcfmIsConstructible Y) : AcfmIsConstructible (X ∩ Y) := by
  obtain ⟨S, hS⟩ := hX
  obtain ⟨T, hT⟩ := hY
  refine ⟨(S.product T).map fun c => (c.1.1 ++ c.2.1, c.1.2 * c.2.2), fun x => ?_⟩
  rw [Set.mem_inter_iff, hS, hT]
  constructor
  · rintro ⟨⟨c, hc, h1, h2⟩, ⟨d, hd, h3, h4⟩⟩
    refine ⟨_, List.mem_map.2 ⟨(c, d), List.mem_product.2 ⟨hc, hd⟩, rfl⟩, fun f hf => ?_, ?_⟩
    · exact (List.mem_append.1 hf).elim (h1 f) (h3 f)
    · rw [map_mul]
      exact mul_ne_zero h2 h4
  · rintro ⟨_, he, h1, h2⟩
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := List.mem_map.1 he
    obtain ⟨hc, hd⟩ := List.mem_product.1 hcd
    rw [map_mul] at h2
    exact ⟨⟨c, hc, fun f hf => h1 f (List.mem_append_left _ hf), left_ne_zero_of_mul h2⟩,
      ⟨d, hd, fun f hf => h1 f (List.mem_append_right _ hf), right_ne_zero_of_mul h2⟩⟩

theorem AcfmIsConstructible.congr {X Y : Set (σ → K)} (hX : AcfmIsConstructible X)
    (h : ∀ x, x ∈ Y ↔ x ∈ X) : AcfmIsConstructible Y :=
  (Set.ext h : Y = X) ▸ hX

theorem AcfmIsConstructible.compl {X : Set (σ → K)} (hX : AcfmIsConstructible X) :
    AcfmIsConstructible Xᶜ := by
  have h1 : ∀ l : List (MvPolynomial σ K),
      AcfmIsConstructible {x : σ → K | ¬ ∀ f ∈ l, MvPolynomial.eval x f = 0} := by
    intro l
    induction l with
    | nil => exact acfm_constructible_empty.congr fun x => by simp
    | cons f l ih =>
      refine ((acfm_constructible_ne f).union ih).congr fun x => ?_
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        List.forall_mem_cons, not_and_or]
  have h2 : ∀ S : List (List (MvPolynomial σ K) × MvPolynomial σ K),
      AcfmIsConstructible {x : σ → K | ¬ ∃ c ∈ S,
        (∀ f ∈ c.1, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x c.2 ≠ 0} := by
    intro S
    induction S with
    | nil => exact (acfm_constructible_ne (1 : MvPolynomial σ K)).congr fun x => by simp
    | cons c S ih =>
      refine (((h1 c.1).union (acfm_constructible_zero c.2)).inter ih).congr fun x => ?_
      rw [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, List.exists_mem_cons_iff, not_or, not_and_or, not_not]
  obtain ⟨S, hS⟩ := hX
  exact (h2 S).congr fun x => (Set.mem_compl_iff _ _).trans (not_congr (hS x))

variable [Ring.CompatibleRing K]

/-- A quantifier-free formula defines a constructible set. -/
theorem acfm_constructible_of_qf {α : Type v} {θ : Language.ring.Formula (α ⊕ σ)}
    (hθ : BoundedFormula.IsQF θ) (a : α → K) :
    AcfmIsConstructible {x : σ → K | θ.Realize (Sum.elim a x)} := by
  have hterm : ∀ t : Language.ring.Term ((α ⊕ σ) ⊕ Fin 0), ∃ f : MvPolynomial σ K,
      ∀ (x : σ → K) (y : Fin 0 → K),
        t.realize (Sum.elim (Sum.elim a x) y) = MvPolynomial.eval x f := fun t => by
    obtain ⟨p, hp⟩ := acfm_term_poly.{w, max v w'} t
    refine ⟨MvPolynomial.aeval (Sum.elim (Sum.elim (fun i => MvPolynomial.C (a i))
      MvPolynomial.X) fun i => i.elim0) p, fun x y => ?_⟩
    refine (hp K _).trans (Eq.trans ?_ (acfm_map_aeval (MvPolynomial.eval x) _ p).symm)
    refine congrArg (fun z => MvPolynomial.aeval z p) (funext fun i => ?_)
    rcases i with (i | i) | i
    · exact (MvPolynomial.eval_C (a i)).symm
    · exact (MvPolynomial.eval_X i).symm
    · exact i.elim0
  induction hθ with
  | falsum => exact acfm_constructible_empty.congr fun x => Iff.rfl
  | of_isAtomic h =>
    cases h with
    | rel R ts => cases R
    | equal t₁ t₂ =>
      obtain ⟨f, hf⟩ := hterm t₁
      obtain ⟨g, hg⟩ := hterm t₂
      refine (acfm_constructible_zero (f - g)).congr fun x => ?_
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [hf, hg, Set.mem_ofPred_eq, map_sub, sub_eq_zero]
  | imp _ _ ih₁ ih₂ =>
    refine (ih₁.compl.union ih₂).congr fun x => ?_
    exact imp_iff_not_or

omit [Ring.CompatibleRing K] in
/-- The value of a polynomial over `K` is the value of a polynomial with integer coefficients, in
which the coefficients are variables. -/
theorem acfm_poly_params (f : MvPolynomial σ K) : ∃ p : MvPolynomial (K ⊕ σ) ℤ,
    ∀ x : σ → K, MvPolynomial.aeval (Sum.elim id x) p = MvPolynomial.eval x f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.X (Sum.inl c), fun x => by simp⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun x => by rw [map_add, map_add, hp, hq]⟩
  | mul_X f i hf =>
    obtain ⟨p, hp⟩ := hf
    exact ⟨p * MvPolynomial.X (Sum.inr i), fun x => by simp [hp]⟩

/-- A constructible set is defined by a quantifier-free formula with parameters. -/
theorem AcfmIsConstructible.exists_qf {X : Set (σ → K)} (hX : AcfmIsConstructible X) :
    ∃ θ : Language.ring.Formula (K ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x, x ∈ X ↔ θ.Realize (Sum.elim id x) := by
  have h0 : ∀ f : MvPolynomial σ K, ∃ θ : Language.ring.Formula (K ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x, MvPolynomial.eval x f = 0 ↔ θ.Realize (Sum.elim id x) := fun f => by
    obtain ⟨p, hp⟩ := acfm_poly_params f
    exact ⟨acfmZero p, acfm_zero_isQF p, fun x => by rw [acfm_realize_zero, hp]⟩
  have h1 : ∀ l : List (MvPolynomial σ K), ∃ θ : Language.ring.Formula (K ⊕ σ),
      BoundedFormula.IsQF θ ∧
        ∀ x, (∀ f ∈ l, MvPolynomial.eval x f = 0) ↔ θ.Realize (Sum.elim id x) := by
    intro l
    induction l with
    | nil =>
      exact ⟨⊤, BoundedFormula.IsQF.top, fun x =>
        iff_of_true (fun f hf => absurd hf List.not_mem_nil) (Formula.realize_top.2 trivial)⟩
    | cons f l ih =>
      obtain ⟨θ, hθ, h2⟩ := ih
      obtain ⟨χ, hχ, h3⟩ := h0 f
      refine ⟨χ ⊓ θ, hχ.inf hθ, fun x => ?_⟩
      rw [List.forall_mem_cons, h3, h2, Formula.realize_inf]
  obtain ⟨S, hS⟩ := hX
  suffices h : ∃ θ : Language.ring.Formula (K ⊕ σ), BoundedFormula.IsQF θ ∧
      ∀ x : σ → K, (∃ c ∈ S, (∀ f ∈ c.1, MvPolynomial.eval x f = 0) ∧
        MvPolynomial.eval x c.2 ≠ 0) ↔ θ.Realize (Sum.elim id x) by
    obtain ⟨θ, hθ, h2⟩ := h
    exact ⟨θ, hθ, fun x => (hS x).trans (h2 x)⟩
  clear hS
  induction S with
  | nil =>
    exact ⟨⊥, BoundedFormula.isQF_bot, fun x =>
      iff_of_false (fun ⟨_, h, _⟩ => List.not_mem_nil h) id⟩
  | cons c S ih =>
    obtain ⟨θ, hθ, h2⟩ := ih
    obtain ⟨χ, hχ, h3⟩ := h1 c.1
    obtain ⟨ψ, hψ, h4⟩ := h0 c.2
    refine ⟨(χ ⊓ Formula.not ψ) ⊔ θ, (hχ.inf hψ.not).sup hθ, fun x => ?_⟩
    rw [List.exists_mem_cons_iff, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      h2, h3, Ne, h4]

/-- In a model of `ACF` a definable set of points is defined by a quantifier-free formula with
finitely many of the parameters. -/
theorem acfm_definable_qf [Finite σ] [IsAlgClosed K] {A : Set K} {X : Set (σ → K)}
    (hX : A.Definable Language.ring X) :
    ∃ (B : Finset K) (θ : Language.ring.Formula (B ⊕ σ)), (B : Set K) ⊆ A ∧
      BoundedFormula.IsQF θ ∧ ∀ x, x ∈ X ↔ θ.Realize (Sum.elim (↑) x) := by
  obtain ⟨B, hB, h⟩ := Set.definable_iff_finitely_definable.1 hX
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 h
  have _ : K ⊨ acfmACF := acfm_model_iff.2 inferInstance
  obtain ⟨θ, hθ, he⟩ := acfm_elimination.formula (α := B ⊕ σ) φ
  exact ⟨B, θ, hB, hθ, fun x => qelm_realize_iff he K _⟩

theorem acfm_constructible_of_definable [Finite σ] [IsAlgClosed K] {A : Set K} {X : Set (σ → K)}
    (hX : A.Definable Language.ring X) : AcfmIsConstructible X := by
  obtain ⟨B, θ, -, hθ, h⟩ := acfm_definable_qf hX
  exact (acfm_constructible_of_qf hθ fun b : B => (b : K)).congr h

theorem AcfmIsConstructible.definable {X : Set (σ → K)} (hX : AcfmIsConstructible X) :
    (Set.univ : Set K).Definable Language.ring X := by
  obtain ⟨θ, -, h⟩ := hX.exists_qf
  refine Set.definable_iff_exists_formula_sum.2
    ⟨θ.relabel (Sum.map (fun c => ⟨c, Set.mem_univ c⟩) id), Set.ext fun x => (h x).trans ?_⟩
  rw [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

end Constructible

/-- **Theorem (Definable sets are constructible).** Let `K` be an algebraically closed field.

1. A set `X ⊆ Kⁿ` is defined by a quantifier-free formula with parameters if and only if it is
   constructible.
2. Each definable set `X ⊆ Kⁿ` is constructible.
3. Let `X ⊆ Kⁿ` be constructible, and let `F : Kⁿ → Kᵐ` be given by polynomials. Then `F(X)` is
   constructible. In particular the projection of a constructible set to some of the coordinates is
   constructible.

In Lean: a formula with parameters is a formula with free variables from `K` and `Fin n`, where each
element of `K` is the value of its own variable. The projection to some of the coordinates is given
by a function `j` from the new indices to the old ones. -/
@[book "thm:acfm-projection"]
theorem acfm_projection {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K] {n : ℕ} :
    (∀ X : Set (Fin n → K),
      (∃ θ : Language.ring.Formula (K ⊕ Fin n), BoundedFormula.IsQF θ ∧
        ∀ x, x ∈ X ↔ θ.Realize (Sum.elim id x)) ↔ AcfmIsConstructible X) ∧
    (∀ X : Set (Fin n → K), (Set.univ : Set K).Definable Language.ring X →
      AcfmIsConstructible X) ∧
    ∀ X : Set (Fin n → K), AcfmIsConstructible X → ∀ m : ℕ,
      (∀ F : Fin m → MvPolynomial (Fin n) K,
        AcfmIsConstructible ((fun x j => MvPolynomial.eval x (F j)) '' X)) ∧
      ∀ j : Fin m → Fin n, AcfmIsConstructible ((fun x => x ∘ j) '' X) := by
  have h2 : ∀ X : Set (Fin n → K), (Set.univ : Set K).Definable Language.ring X →
      AcfmIsConstructible X := fun X => acfm_constructible_of_definable
  have h3 : ∀ X : Set (Fin n → K), AcfmIsConstructible X → ∀ (m : ℕ)
      (F : Fin m → MvPolynomial (Fin n) K),
        AcfmIsConstructible ((fun x j => MvPolynomial.eval x (F j)) '' X) := by
    intro X hX m F
    obtain ⟨S, hS⟩ := hX
    let ρ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin m ⊕ Fin n) K :=
      (MvPolynomial.rename Sum.inr).toRingHom
    have hρ : ∀ (z : Fin m ⊕ Fin n → K) (f : MvPolynomial (Fin n) K),
        MvPolynomial.eval z (ρ f) = MvPolynomial.eval (z ∘ Sum.inr) f := fun z f =>
      MvPolynomial.eval_rename _ _ _
    have hZ : AcfmIsConstructible {z : Fin m ⊕ Fin n → K | z ∘ Sum.inr ∈ X} := by
      refine ⟨S.map fun c => (c.1.map ρ, ρ c.2), fun z => (hS _).trans ⟨?_, ?_⟩⟩
      · rintro ⟨c, hc, h4, h5⟩
        refine ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, fun f hf => ?_, (hρ z c.2).trans_ne h5⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact (hρ z g).trans (h4 g hg)
      · rintro ⟨_, hc', h4, h5⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
        exact ⟨c, hc, fun f hf => (hρ z f).symm.trans (h4 _ (List.mem_map.2 ⟨f, hf, rfl⟩)),
          (hρ z c.2).symm.trans_ne h5⟩
    have hG : AcfmIsConstructible {z : Fin m ⊕ Fin n → K |
        ∀ j, z (Sum.inl j) = MvPolynomial.eval (z ∘ Sum.inr) (F j)} := by
      refine ⟨[(List.ofFn fun j => MvPolynomial.X (Sum.inl j) - ρ (F j), 1)], fun z => ?_⟩
      simp [hρ, sub_eq_zero]
    have h4 := acfm_constructible_of_definable ((hZ.inter hG).definable.image_comp_sumInl_fin n)
    refine h4.congr fun y => ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Sum.elim (fun j => MvPolynomial.eval x (F j)) x, ⟨hx, fun j => rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hj⟩, rfl⟩
      exact ⟨z ∘ Sum.inr, hz, funext fun j => (hj j).symm⟩
  refine ⟨fun X => ⟨fun ⟨θ, hθ, h⟩ => ?_, AcfmIsConstructible.exists_qf⟩, h2, fun X hX m =>
    ⟨h3 X hX m, fun j => ?_⟩⟩
  · exact (acfm_constructible_of_qf hθ id).congr h
  · have h4 := h3 X hX m fun i => MvPolynomial.X (j i)
    simp only [MvPolynomial.eval_X] at h4
    exact h4

/-! ### The line -/

theorem acfm_finite_or_cofinite {K : Type w} [Field K] [Ring.CompatibleRing K] [IsAlgClosed K]
    {S : Set K} (hS : (Set.univ : Set K).Definable₁ Language.ring S) : S.Finite ∨ Sᶜ.Finite := by
  have _ : K ⊨ acfmACF := acfm_model_iff.2 inferInstance
  obtain ⟨n, a, θ, hθ, h⟩ := qelm_definable_qf acfm_elimination hS
  let _ := Ring.compatibleRingOfRing (Polynomial K)
  have h2 := acfm_generic hθ (Polynomial.C : K →+* Polynomial K) (RingHom.id K)
    Function.injective_id a Polynomial.X fun P hP h0 => hP (by rwa [Polynomial.eval₂_C_X] at h0)
  by_cases h3 : θ.Realize (Sum.elim (Polynomial.C ∘ a) fun _ => (Polynomial.X : Polynomial K))
  · exact Or.inr (h2.subset fun d hd h4 => hd ((h d).2 (h4.2 h3)))
  · exact Or.inl (h2.subset fun d hd h4 => h3 (h4.1 ((h d).1 hd)))

/-- **Corollary (Definable subsets of the line).** Let `K` be algebraically closed. Each definable
subset of `K` is finite or cofinite. So `ℝ` is not a definable subset of `ℂ`. -/
@[book "cor:acfm-line"]
theorem acfm_line :
    (∀ (K : Type w) [Field K] [Ring.CompatibleRing K] [IsAlgClosed K] (S : Set K),
      (Set.univ : Set K).Definable₁ Language.ring S → S.Finite ∨ Sᶜ.Finite) ∧
    ∀ [Ring.CompatibleRing ℂ],
      ¬ (Set.univ : Set ℂ).Definable₁ Language.ring (Set.range ((↑) : ℝ → ℂ)) := by
  refine ⟨fun K _ _ _ S => acfm_finite_or_cofinite, fun h => ?_⟩
  obtain h | h := acfm_finite_or_cofinite h
  · exact Set.infinite_range_of_injective Complex.ofReal_injective h
  · refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (⟨t, 1⟩ : ℂ))
      (fun s t hst => congrArg Complex.re hst) (fun t => ?_) h
    rintro ⟨r, hr⟩
    exact zero_ne_one (congrArg Complex.im hr)

/-! ### The theorem of the zeros -/

/-- **Theorem (The theorem of the zeros).** Let `K` be an algebraically closed field, and let `I` be
an ideal of `K[x₁, …, xₙ]`.

1. If `I ≠ K[x]`, then `Z(I)` is not empty.
2. If `f ∈ K[x]` is `0` at each point of `Z(I)`, then `f ^ m ∈ I` for some `m ≥ 1`.

In Lean: the proof uses the theorem of Mathlib that the polynomials that are `0` on `Z(I)` form the
radical of `I`. -/
@[book "thm:acfm-nullstellensatz"]
theorem acfm_nullstellensatz {K : Type w} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    (I ≠ ⊤ → ∃ a : Fin n → K, ∀ f ∈ I, MvPolynomial.eval a f = 0) ∧
    ∀ f : MvPolynomial (Fin n) K,
      (∀ a : Fin n → K, (∀ g ∈ I, MvPolynomial.eval a g = 0) → MvPolynomial.eval a f = 0) →
        ∃ m : ℕ, 1 ≤ m ∧ f ^ m ∈ I := by
  have h2 : ∀ f : MvPolynomial (Fin n) K,
      (∀ a : Fin n → K, (∀ g ∈ I, MvPolynomial.eval a g = 0) → MvPolynomial.eval a f = 0) →
        ∃ m : ℕ, 1 ≤ m ∧ f ^ m ∈ I := by
    intro f hf
    have h3 : f ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
      intro a ha
      rw [MvPolynomial.aeval_eq_eval]
      exact hf a fun g hg => by
        have h4 := ha g hg
        rwa [MvPolynomial.aeval_eq_eval] at h4
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at h3
    obtain ⟨m, hm⟩ := h3
    exact ⟨m + 1, Nat.le_add_left 1 m, pow_succ f m ▸ I.mul_mem_right f hm⟩
  refine ⟨fun hI => ?_, h2⟩
  by_contra h3
  push Not at h3
  refine hI ((Ideal.eq_top_iff_one I).2 ?_)
  obtain ⟨m, -, hm⟩ := h2 1 fun a ha => by
    obtain ⟨g, hg, h4⟩ := h3 a
    exact absurd (ha g hg) h4
  rwa [one_pow] at hm

end Math3.F8
