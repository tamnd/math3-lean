/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch04Elimination

/-!
# F8 Chapter 7: separation by types

This module has the theorem on separation by types, from Chapter 7 of the volume F8.

* If the formulas of a set `Δ` separate the types of a theory, each formula is equivalent to a
  member of `Δ`, `mtyp_separation`.
* If the quantifier-free type of a tuple gives its type, the theory eliminates quantifiers,
  `mtyp_elimination`.

The type of a tuple `a` in a model `M` is the set of the formulas that are true at `a`. So two
tuples have the same type if the same formulas are true at them.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}}

/-- A finite part of a set that is closed under conjunction has a conjunction in the set. -/
theorem mtyp_conj_mem {α : Type w} {T : L.Theory} {Δ : Set (L.Formula α)}
    (hand : ∀ δ ∈ Δ, ∀ δ' ∈ Δ, ∃ ε ∈ Δ, T ⊨ᵇ (δ ⊓ δ').iff ε)
    (hnot : ∀ δ ∈ Δ, ∃ ε ∈ Δ, T ⊨ᵇ δ.not.iff ε) (hbot : ∃ δ ∈ Δ, T ⊨ᵇ δ.not)
    {Γ : Set (L.Formula α)} (hf : Γ.Finite) (hΓ : Γ ⊆ Δ) :
    ∃ δ ∈ Δ, ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] [N ⊨ T] (x : α → N),
      δ.Realize x ↔ ∀ γ ∈ Γ, γ.Realize x := by
  induction Γ, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨β, hβ, h1⟩ := hbot
    obtain ⟨ε, hε, h2⟩ := hnot β hβ
    refine ⟨ε, hε, fun N _ _ _ x => ⟨fun _ γ hγ => hγ.elim, fun _ => ?_⟩⟩
    exact (qelm_realize_iff h2 N x).1 (h1.realize_formula N)
  | insert _ _ ih =>
    obtain ⟨δ, hδ, h1⟩ := ih ((Set.subset_insert _ _).trans hΓ)
    obtain ⟨ε, hε, h2⟩ := hand _ (hΓ (Set.mem_insert _ _)) δ hδ
    refine ⟨ε, hε, fun N _ _ _ x => ?_⟩
    rw [← qelm_realize_iff h2 N x, Formula.realize_inf, h1 N x, Set.forall_mem_insert]

/-- **Separation by types.** "Let `T` be an `𝓛`-theory, `n ≥ 1`, and `Δ` a set of `𝓛`-formulas in
`x = (x₁, …, xₙ)` with two properties.
1. `Δ` is closed under `∧`, `∨` and `¬` up to equivalence modulo `T`. That is, for `δ, δ' ∈ Δ` some
members of `Δ` are equivalent modulo `T` to `δ ∧ δ'`, to `δ ∨ δ'` and to `¬δ`.
2. `Δ` contains a formula `⊥_Δ` that holds in no model of `T`.
Assume that `p ∩ Δ = q ∩ Δ` implies `p = q`, for all `p, q ∈ Sₙ(T)`. Then each `𝓛`-formula `φ(x)`
is equivalent modulo `T` to a member of `Δ`."

In Lean: `Sₙ(T)` is the set of the types of the tuples in models of `T`. So the assumption is about
two tuples `a` and `b` in models of `T`: if the same formulas of `Δ` are true at `a` and at `b`,
then the same formulas are true at `a` and at `b`. It is only used for models in the universe of
the language and of the index type `α` of the variables, which is `Fin n` in the book. The closure
under `∨` follows from the closure under `∧` and `¬`, so it is not an assumption. -/
@[book "thm:mtyp-separation"]
theorem mtyp_separation {α : Type w} (T : L.Theory) (Δ : Set (L.Formula α))
    (hand : ∀ δ ∈ Δ, ∀ δ' ∈ Δ, ∃ ε ∈ Δ, T ⊨ᵇ (δ ⊓ δ').iff ε)
    (hnot : ∀ δ ∈ Δ, ∃ ε ∈ Δ, T ⊨ᵇ δ.not.iff ε) (hbot : ∃ δ ∈ Δ, T ⊨ᵇ δ.not)
    (h : ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (a : α → M) (b : α → N),
      {δ ∈ Δ | δ.Realize a} = {δ ∈ Δ | δ.Realize b} →
        {φ : L.Formula α | φ.Realize a} = {φ : L.Formula α | φ.Realize b})
    (φ : L.Formula α) : ∃ δ ∈ Δ, T ⊨ᵇ φ.iff δ := by
  by_contra hno
  let Γ : Set (L.Formula α) := {χ | χ ∈ Δ ∧ T ⊨ᵇ φ.imp χ}
  obtain ⟨N, _, _, a, hNT, ha⟩ : ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (a : α → N), N ⊨ T ∧ ∀ ψ ∈ insert φ.not Γ, ψ.Realize a := by
    refine cpct_compactness.{u, v, w, max u v w} T _ fun Γ₀ hΓ₀ hfin => ?_
    obtain ⟨θ, hθ, hθΓ⟩ := mtyp_conj_mem hand hnot hbot (hfin.inter_of_left Γ)
      fun χ hχ => hχ.2.1
    have h1 : ¬ T ⊨ᵇ φ.iff θ := fun h1 => hno ⟨θ, hθ, h1⟩
    rw [Theory.models_formula_iff] at h1
    push Not at h1
    obtain ⟨N, x, hx⟩ := h1
    have himp : φ.Realize x → θ.Realize x := fun hφ =>
      (hθΓ N x).2 fun χ hχ => Formula.realize_imp.1 (hχ.2.2.realize_formula N (v := x)) hφ
    have hx' : ¬ φ.Realize x ∧ θ.Realize x := by
      rw [Formula.realize_iff] at hx
      tauto
    refine ⟨N, inferInstance, inferInstance, x, inferInstance, fun ψ hψ => ?_⟩
    rcases hΓ₀ hψ with rfl | hψΓ
    · exact Formula.realize_not.2 hx'.1
    · exact (hθΓ N x).1 hx'.2 ψ ⟨hψ, hψΓ⟩
  have hnφ : ¬ φ.Realize a := Formula.realize_not.1 (ha _ (Set.mem_insert _ _))
  let Δa : Set (L.Formula α) := {χ | χ ∈ Δ ∧ χ.Realize a}
  obtain ⟨M, _, _, b, hMT, hb⟩ : ∃ (M : Type (max u v w)) (_ : L.Structure M) (_ : Nonempty M)
      (b : α → M), M ⊨ T ∧ ∀ ψ ∈ insert φ Δa, ψ.Realize b := by
    refine cpct_compactness.{u, v, w, max u v w} T _ fun Γ₀ hΓ₀ hfin => ?_
    obtain ⟨θ, hθ, hθΓ⟩ := mtyp_conj_mem hand hnot hbot (hfin.inter_of_left Δa)
      fun χ hχ => hχ.2.1
    have hθa : θ.Realize a := (hθΓ N a).2 fun χ hχ => hχ.2.2
    have h1 : ¬ T ⊨ᵇ φ.imp θ.not := fun h1 => by
      obtain ⟨ε, hε, h2⟩ := hnot θ hθ
      have h3 : T ⊨ᵇ φ.imp ε := Theory.models_formula_iff.2 fun K x =>
        Formula.realize_imp.2 fun hx => (qelm_realize_iff h2 K x).1
          (Formula.realize_imp.1 (h1.realize_formula K (v := x)) hx)
      have h4 := ha ε (Set.mem_insert_of_mem _ ⟨hε, h3⟩)
      exact Formula.realize_not.1 ((qelm_realize_iff h2 N a).2 h4) hθa
    rw [Theory.models_formula_iff] at h1
    push Not at h1
    obtain ⟨M, x, hx⟩ := h1
    have hx' : φ.Realize x ∧ θ.Realize x := by
      rw [Formula.realize_imp, Formula.realize_not] at hx
      tauto
    refine ⟨M, inferInstance, inferInstance, x, inferInstance, fun ψ hψ => ?_⟩
    rcases hΓ₀ hψ with rfl | hψΔ
    · exact hx'.1
    · exact (hθΓ M x).1 hx'.2 ψ ⟨hψ, hψΔ⟩
  have h5 : {δ ∈ Δ | δ.Realize a} = {δ ∈ Δ | δ.Realize b} := by
    ext δ
    refine ⟨fun hδ => ⟨hδ.1, hb δ (Set.mem_insert_of_mem _ hδ)⟩, fun hδ => ⟨hδ.1, ?_⟩⟩
    by_contra hn
    obtain ⟨ε, hε, h2⟩ := hnot δ hδ.1
    have h6 := hb ε (Set.mem_insert_of_mem _
      ⟨hε, (qelm_realize_iff h2 N a).1 (Formula.realize_not.2 hn)⟩)
    exact Formula.realize_not.1 ((qelm_realize_iff h2 M b).2 h6) hδ.2
  exact hnφ ((Set.ext_iff.1 (h N M a b h5) φ).2 (hb φ (Set.mem_insert _ _)))

/-- **Quantifier-free types decide types.** "Let `T` be an `𝓛`-theory. Assume that for each `n ≥ 1`,
any two tuples of length `n` in models of `T` that have the same quantifier-free type also have the
same type. Then each `𝓛`-formula `φ(x₁, …, xₙ)` with `n ≥ 1` is equivalent modulo `T` to a
quantifier-free formula `θ(x₁, …, xₙ)`. If in addition `𝓛` has a constant symbol or `T` is complete,
then `T` eliminates quantifiers."

In Lean: the assumption is only used for models in the universe of the language. -/
@[book "cor:mtyp-elimination"]
theorem mtyp_elimination (T : L.Theory)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M]
      [Nonempty N] [M ⊨ T] [N ⊨ T] (a : Fin n → M) (b : Fin n → N),
      (∀ θ : L.Formula (Fin n), BoundedFormula.IsQF θ → (θ.Realize a ↔ θ.Realize b)) →
        ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) :
    (∀ (n : ℕ), 1 ≤ n → ∀ φ : L.Formula (Fin n), ∃ θ : L.Formula (Fin n),
      BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ) ∧
    (Nonempty L.Constants ∨ T.IsComplete → QelmEliminates T) := by
  have h1 : ∀ (n : ℕ), 1 ≤ n → ∀ φ : L.Formula (Fin n), ∃ θ : L.Formula (Fin n),
      BoundedFormula.IsQF θ ∧ T ⊨ᵇ φ.iff θ := by
    intro n hn φ
    refine mtyp_separation T {θ : L.Formula (Fin n) | BoundedFormula.IsQF θ}
      (fun δ hδ δ' hδ' => ⟨_, BoundedFormula.IsQF.inf hδ hδ', ?_⟩)
      (fun δ hδ => ⟨_, BoundedFormula.IsQF.not hδ, ?_⟩)
      ⟨⊥, BoundedFormula.isQF_bot, ?_⟩ (fun M N _ _ _ _ _ _ a b hab => ?_) φ
    · exact Theory.models_formula_iff.2 fun _ _ => Formula.realize_iff.2 Iff.rfl
    · exact Theory.models_formula_iff.2 fun _ _ => Formula.realize_iff.2 Iff.rfl
    · exact Theory.models_formula_iff.2 fun _ _ => Formula.realize_not.2 id
    · refine Set.ext (h n hn M N a b fun θ hθ => ?_)
      have h2 := Set.ext_iff.1 hab θ
      exact ⟨fun h3 => (h2.1 ⟨hθ, h3⟩).2, fun h3 => (h2.2 ⟨hθ, h3⟩).2⟩
  refine ⟨h1, fun hc n φ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  swap
  · exact h1 n hn φ
  rcases hc with ⟨⟨c⟩⟩ | hT
  · obtain ⟨θ, hθ, h2⟩ := h1 1 le_rfl (φ.relabel (Fin.elim0 : Fin 0 → Fin 1))
    refine ⟨BoundedFormula.subst θ fun _ => Constants.term c, qelm_isQF_subst hθ _,
      Theory.models_formula_iff.2 fun N x => Formula.realize_iff.2 ?_⟩
    have h3 := qelm_realize_iff h2 N fun _ => (Constants.term c : L.Term (Fin 0)).realize x
    rw [Formula.realize_relabel, Subsingleton.elim (_ ∘ (Fin.elim0 : Fin 0 → Fin 1)) x] at h3
    exact h3.trans BoundedFormula.realize_subst.symm
  · let σ : L.Sentence := φ.relabel (Fin.elim0 : Fin 0 → Empty)
    have h3 : ∀ (N : T.ModelType) (x : Fin 0 → N), φ.Realize x ↔ N ⊨ σ := fun N x => by
      refine Iff.trans ?_ Formula.realize_relabel.symm
      rw [Subsingleton.elim (_ ∘ (Fin.elim0 : Fin 0 → Empty)) x]
    rcases hT.2 σ with h4 | h4
    · refine ⟨⊤, BoundedFormula.IsQF.top, Theory.models_formula_iff.2 fun N x =>
        Formula.realize_iff.2 ⟨fun _ => Formula.realize_top.2 trivial, fun _ => (h3 N x).2 ?_⟩⟩
      exact h4.realize_sentence N
    · refine ⟨⊥, BoundedFormula.isQF_bot, Theory.models_formula_iff.2 fun N x =>
        Formula.realize_iff.2 ⟨fun h5 => ?_, fun h5 => h5.elim⟩⟩
      exact (Sentence.realize_not N).1 (h4.realize_sentence N) ((h3 N x).1 h5)

end Math3.F8
