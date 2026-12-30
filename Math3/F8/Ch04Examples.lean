/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.ModelTheory.Definability
import Math3.F8.Ch01Spectra
import Math3.F8.Ch04Elimination

/-!
# F8 Chapter 4: infinite sets and vector spaces

This module proves that the theory of the infinite sets and the theories of the infinite vector
spaces over a field eliminate quantifiers, from Chapter 4 of the volume F8.

* `qelm_atoms`: the truth of a quantifier-free formula depends on finitely many atomic formulas.
* `qelm_definable_qf`: a set that is definable with parameters has a quantifier-free definition with
  finitely many parameters, if the theory eliminates quantifiers.
* `QelmPointAtoms`: each atomic formula in one variable `x` says that `x` is one element, the value
  of a term in the parameters, or it does not depend on `x`. A theory with this property and without
  finite models eliminates quantifiers, and the definable subsets of its models are finite or have a
  finite complement.

The theorem that states a labeled result of the book has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w' w''

section General

variable {L : Language.{u, v}}

/-- The truth of a quantifier-free formula depends only on the truth of finitely many atomic
formulas. -/
theorem qelm_atoms {α : Type w} {n : ℕ} {χ : L.BoundedFormula α n} (hχ : χ.IsQF) :
    ∃ Q : Set (L.BoundedFormula α n), Q.Finite ∧ (∀ q ∈ Q, q.IsAtomic) ∧
      ∀ (M : Type w') (N : Type w'') [L.Structure M] [L.Structure N] (v : α → M) (x : Fin n → M)
        (v' : α → N) (x' : Fin n → N), (∀ q ∈ Q, q.Realize v x ↔ q.Realize v' x') →
          (χ.Realize v x ↔ χ.Realize v' x') := by
  induction hχ with
  | falsum => exact ⟨∅, Set.finite_empty, fun _ h => h.elim, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | @of_isAtomic φ h =>
    refine ⟨{φ}, Set.finite_singleton φ, fun q hq => ?_, fun _ _ _ _ _ _ _ _ hQ => hQ φ rfl⟩
    rw [Set.mem_singleton_iff.1 hq]
    exact h
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hf₁, ha₁, h₁⟩ := ih₁
    obtain ⟨Q₂, hf₂, ha₂, h₂⟩ := ih₂
    refine ⟨Q₁ ∪ Q₂, hf₁.union hf₂, fun q hq => hq.elim (ha₁ q) (ha₂ q),
      fun M N _ _ v x v' x' hQ => ?_⟩
    exact imp_congr (h₁ M N v x v' x' fun q hq => hQ q (Or.inl hq))
      (h₂ M N v x v' x' fun q hq => hQ q (Or.inr hq))

/-- A term without bound variables, as a term in the free variables only. -/
theorem qelm_term_down {α : Type w} (t : L.Term (α ⊕ Fin 0)) :
    ∃ s : L.Term α, ∀ (M : Type w') [L.Structure M] (v : α → M) (x : Fin 0 → M),
      t.realize (Sum.elim v x) = s.realize v := by
  refine ⟨t.relabel (Sum.elim id fun i => i.elim0), fun M _ v x => ?_⟩
  rw [Term.realize_relabel]
  refine congrArg (fun y => t.realize y) (funext fun i => ?_)
  obtain i | i := i
  · rfl
  · exact i.elim0

/-- A subset that is definable with parameters is defined by a formula with a finite tuple of
parameters. -/
theorem qelm_definable_params {M : Type w} [L.Structure M] [Nonempty M] {S : Set M}
    (h : (Set.univ : Set M).Definable₁ L S) :
    ∃ (n : ℕ) (a : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)),
      ∀ d : M, d ∈ S ↔ φ.Realize (Sum.elim a fun _ => d) := by
  classical
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (BoundedFormula.freeVarFinset φ)
  let f : BoundedFormula.freeVarFinset φ → Fin n ⊕ Fin 1 :=
    fun x => Sum.elim (fun _ => Sum.inl (e x)) Sum.inr x.1
  let a : Fin n → M :=
    fun i => Sum.elim (fun m : (Set.univ : Set M) => (m : M)) (fun _ => Classical.arbitrary M)
      (e.symm i).1
  refine ⟨n, a, BoundedFormula.restrictFreeVar φ f, fun d => ?_⟩
  have h1 : d ∈ S ↔ φ.Realize (Sum.elim (fun m : (Set.univ : Set M) => (m : M)) fun _ => d) :=
    Set.ext_iff.1 hφ fun _ => d
  refine h1.trans (BoundedFormula.realize_restrictFreeVar _ fun x => ?_).symm
  obtain ⟨m | i, hx⟩ := x
  · have h2 : a (e ⟨Sum.inl m, hx⟩) = m := by
      simp only [a, Equiv.symm_apply_apply, Sum.elim_inl]
    exact h2
  · rfl

/-- If the theory eliminates quantifiers, a subset of a model that is definable with parameters is
defined by a quantifier-free formula with a finite tuple of parameters. -/
theorem qelm_definable_qf {T : L.Theory} (hT : QelmEliminates T) {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] {S : Set M} (h : (Set.univ : Set M).Definable₁ L S) :
    ∃ (n : ℕ) (a : Fin n → M) (θ : L.Formula (Fin n ⊕ Fin 1)), BoundedFormula.IsQF θ ∧
      ∀ d : M, d ∈ S ↔ θ.Realize (Sum.elim a fun _ => d) := by
  obtain ⟨n, a, φ, hφ⟩ := qelm_definable_params h
  obtain ⟨θ, hθ, he⟩ := hT.formula φ
  exact ⟨n, a, θ, hθ, fun d => (hφ d).trans (qelm_realize_iff he M _)⟩

/-- Each atomic formula `q(x, a)` in one variable `x` says in the models of `T` that `x` is the
value of a term `c(a)`, or it is equivalent to a quantifier-free formula `ψ(a)` without `x`. -/
def QelmPointAtoms (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (q : L.Formula (Fin n ⊕ Fin 1)), BoundedFormula.IsAtomic q →
    (∃ c : L.Term (Fin n), ∀ (M : Type w) [L.Structure M] [M ⊨ T] (a : Fin n → M) (d : M),
      q.Realize (Sum.elim a fun _ => d) ↔ d = c.realize a) ∨
    ∃ ψ : L.Formula (Fin n), BoundedFormula.IsQF ψ ∧
      ∀ (M : Type w) [L.Structure M] [M ⊨ T] (a : Fin n → M) (d : M),
        q.Realize (Sum.elim a fun _ => d) ↔ ψ.Realize a

/-- If atomic formulas define points only and all models are infinite, the theory eliminates
quantifiers. -/
theorem qelm_point_eliminates {T : L.Theory} (hT : QelmPointAtoms.{u, v, max u v} T)
    (hinf : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T], Infinite M) : QelmEliminates T := by
  refine qelm_eliminates_of_test fun n χ hχ M N A _ _ _ _ _ _ _ f g a ⟨d, hd⟩ =>
    ⟨N, inferInstance, ElementaryEmbedding.refl L N, ?_⟩
  by_cases hr : ∃ e : A, f e = d
  · obtain ⟨e, rfl⟩ := hr
    have h1 : ∀ (B : Type (max u v)) [L.Structure B] (j : A ↪[L] B),
        (Sum.elim (j ∘ a) fun _ : Fin 1 => j e) = j ∘ Sum.elim a fun _ => e := fun B _ j =>
      (Sum.comp_elim _ _ _).symm
    refine ⟨g e, ?_⟩
    rw [h1] at hd
    have h2 := (cpct_qf_iff hχ.isQF g _).2 ((cpct_qf_iff hχ.isQF f _).1 hd)
    rw [← h1] at h2
    exact h2
  · obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{u, v, 0, max u v, max u v} hχ.isQF
    have key : ∀ q : L.Formula (Fin n ⊕ Fin 1), BoundedFormula.IsAtomic q →
        ∃ F : Set N, F.Finite ∧ ∀ d' ∉ F, (q.Realize (Sum.elim (f ∘ a) fun _ => d) ↔
          q.Realize (Sum.elim (g ∘ a) fun _ => d')) := by
      intro q hq
      obtain ⟨c, hc⟩ | ⟨ψ, hψ, h⟩ := hT n q hq
      · refine ⟨{c.realize (g ∘ a)}, Set.finite_singleton _, fun d' hd' =>
          iff_of_false (fun h1 => hr ⟨c.realize a, ?_⟩) fun h1 => hd' ((hc N _ _).1 h1)⟩
        exact (HomClass.realize_term f).symm.trans ((hc M _ _).1 h1).symm
      · exact ⟨∅, Set.finite_empty, fun d' _ => (h M _ _).trans ((cpct_qf_iff hψ f a).trans
          ((cpct_qf_iff hψ g a).symm.trans (h N _ _).symm))⟩
    choose F hF hF' using key
    have := hQf.to_subtype
    have := hinf N
    have h1 : (⋃ q : Q, F q.1 (hQa q.1 q.2)).Finite := Set.finite_iUnion fun q => hF _ _
    obtain ⟨d', hd'⟩ := h1.exists_notMem
    refine ⟨d', (hQ M N _ _ _ _ fun q hq => ?_).1 hd⟩
    exact (Subsingleton.elim (default : Fin 0 → N) _) ▸
      hF' q (hQa q hq) d' fun h2 => hd' (Set.mem_iUnion.2 ⟨⟨q, hq⟩, h2⟩)

/-- If atomic formulas define points only, a subset that is definable with parameters is finite or
has a finite complement. -/
theorem qelm_point_sets {T : L.Theory} (hT : QelmPointAtoms.{u, v, w} T) (he : QelmEliminates T)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {S : Set M}
    (h : (Set.univ : Set M).Definable₁ L S) : S.Finite ∨ Sᶜ.Finite := by
  obtain ⟨n, a, θ, hθ, hS⟩ := qelm_definable_qf he h
  obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{u, v, 0, w, w} hθ
  have key : ∀ q : L.Formula (Fin n ⊕ Fin 1), BoundedFormula.IsAtomic q →
      ∃ F : Set M, F.Finite ∧ ∀ d ∉ F, ∀ d' ∉ F, (q.Realize (Sum.elim a fun _ => d) ↔
        q.Realize (Sum.elim a fun _ => d')) := by
    intro q hq
    obtain ⟨c, hc⟩ | ⟨ψ, _, h⟩ := hT n q hq
    · exact ⟨{c.realize a}, Set.finite_singleton _, fun d hd d' hd' =>
        iff_of_false (fun h1 => hd ((hc M _ _).1 h1)) fun h1 => hd' ((hc M _ _).1 h1)⟩
    · exact ⟨∅, Set.finite_empty, fun d _ d' _ => (h M _ _).trans (h M _ _).symm⟩
  choose F hF hF' using key
  have := hQf.to_subtype
  have h1 : (⋃ q : Q, F q.1 (hQa q.1 q.2)).Finite := Set.finite_iUnion fun q => hF _ _
  have h2 : ∀ d ∉ ⋃ q : Q, F q.1 (hQa q.1 q.2), ∀ d' ∉ ⋃ q : Q, F q.1 (hQa q.1 q.2),
      (d ∈ S ↔ d' ∈ S) := fun d hd d' hd' =>
    (hS d).trans ((hQ M M _ _ _ _ fun q hq =>
      hF' q (hQa q hq) d (fun h3 => hd (Set.mem_iUnion.2 ⟨⟨q, hq⟩, h3⟩)) d'
        fun h3 => hd' (Set.mem_iUnion.2 ⟨⟨q, hq⟩, h3⟩)).trans (hS d').symm)
  by_cases h3 : ∃ d ∈ S, d ∉ ⋃ q : Q, F q.1 (hQa q.1 q.2)
  · obtain ⟨d, hdS, hd⟩ := h3
    refine Or.inr (h1.subset fun d' hd' => ?_)
    by_contra h4
    exact hd' ((h2 d hd d' h4).1 hdS)
  · refine Or.inl (h1.subset fun d hd => ?_)
    by_contra h4
    exact h3 ⟨d, hd, h4⟩

end General

/-! ### Infinite sets -/

theorem qelm_empty_atoms : QelmPointAtoms.{0, 0, w} Language.empty.infiniteTheory := by
  intro n q hq
  have hvar : ∀ t : Language.empty.Term (Fin n ⊕ Fin 1), ∃ i, t = Term.var i := fun t => by
    cases t with
    | var i => exact ⟨i, rfl⟩
    | func f _ => exact isEmptyElim f
  cases hq with
  | equal t₁ t₂ =>
    obtain ⟨s₁, h₁⟩ := qelm_term_down.{0, 0, 0, w} t₁
    obtain ⟨s₂, h₂⟩ := qelm_term_down.{0, 0, 0, w} t₂
    obtain ⟨i, rfl⟩ := hvar s₁
    obtain ⟨j, rfl⟩ := hvar s₂
    have h : ∀ (M : Type w) [Language.empty.Structure M] (v : Fin n ⊕ Fin 1 → M),
        Formula.Realize (t₁.bdEqual t₂) v ↔ v i = v j := fun M _ v => by
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [h₁, h₂]
      rfl
    obtain i | i := i
    · obtain j | j := j
      · exact Or.inr ⟨(Term.var i).equal (Term.var j),
          (BoundedFormula.IsAtomic.equal _ _).isQF, fun M _ _ a d =>
            (h M _).trans (Formula.realize_equal (t₁ := Term.var i) (t₂ := Term.var j)
              (x := a)).symm⟩
      · exact Or.inl ⟨Term.var i, fun M _ _ a d => (h M _).trans eq_comm⟩
    · obtain j | j := j
      · exact Or.inl ⟨Term.var j, fun M _ _ a d => h M _⟩
      · exact Or.inr ⟨BoundedFormula.imp ⊥ ⊥, BoundedFormula.isQF_bot.imp BoundedFormula.isQF_bot,
          fun M _ _ a d => (h M _).trans ⟨fun _ h1 => h1, fun _ => rfl⟩⟩
  | rel R _ => exact isEmptyElim R

/-! ### Vector spaces -/

section Spaces

variable {K : Type u} [Field K]

/-- The value of a term in a vector space is `l • x + b(a)`, where `x` is one of the variables and
`b` is a term in the other variables. -/
theorem qelm_space_term {n : ℕ} (t : (mstrSpaceLang K).Term (Fin n ⊕ Fin 1)) :
    ∃ (l : K) (b : (mstrSpaceLang K).Term (Fin n)), ∀ (M : Type w) [AddCommGroup M] [Module K M]
      [(mstrSpaceLang K).Structure M], MstrSpaceCompat K M → ∀ (a : Fin n → M) (d : M),
        t.realize (Sum.elim a fun _ => d) = l • d + b.realize a := by
  induction t with
  | var i =>
    obtain i | i := i
    · refine ⟨0, Term.var i, fun M _ _ _ _ a d => ?_⟩
      rw [zero_smul, zero_add]
      rfl
    · refine ⟨1, Term.func (mstrZeroF K) ![], fun M _ _ _ hM a d => ?_⟩
      have h : (Term.func (mstrZeroF K) ![]).realize a = (0 : M) := hM.zero _
      rw [h, one_smul, add_zero]
      rfl
  | func f ts ih =>
    choose l b h using ih
    cases f with
    | zero =>
      refine ⟨0, Term.func (mstrZeroF K) ![], fun M _ _ _ hM a d => ?_⟩
      have h : (Term.func (mstrZeroF K) ![]).realize a = (0 : M) := hM.zero _
      rw [h, zero_smul, add_zero]
      exact hM.zero _
    | add =>
      refine ⟨l 0 + l 1, Term.func (mstrAddF K) ![b 0, b 1], fun M _ _ _ hM a d => ?_⟩
      have h1 : (Term.func (mstrAddF K) ![b 0, b 1]).realize a =
          (b 0).realize a + (b 1).realize a := hM.add _
      refine (hM.add _).trans ?_
      rw [h1, h 0 M hM, h 1 M hM, add_smul, add_add_add_comm]
    | smul c =>
      refine ⟨c * l 0, Term.func (mstrSmulF c) ![b 0], fun M _ _ _ hM a d => ?_⟩
      have h1 : (Term.func (mstrSmulF c) ![b 0]).realize a = c • (b 0).realize a := hM.smul c _
      refine (hM.smul c _).trans ?_
      rw [h1, h 0 M hM, smul_add, mul_smul]

theorem qelm_space_atoms : QelmPointAtoms.{u, 0, w} (mstrSpaceTheory K) := by
  intro n q hq
  cases hq with
  | equal t₁ t₂ =>
    obtain ⟨s₁, h₁⟩ := qelm_term_down.{u, 0, 0, w} t₁
    obtain ⟨s₂, h₂⟩ := qelm_term_down.{u, 0, 0, w} t₂
    obtain ⟨l₁, b₁, g₁⟩ := qelm_space_term.{u, w} s₁
    obtain ⟨l₂, b₂, g₂⟩ := qelm_space_term.{u, w} s₂
    have h : ∀ (M : Type w) [AddCommGroup M] [Module K M] [(mstrSpaceLang K).Structure M],
        MstrSpaceCompat K M → ∀ (a : Fin n → M) (d : M),
          (Formula.Realize (t₁.bdEqual t₂) (Sum.elim a fun _ => d) ↔
            l₁ • d + b₁.realize a = l₂ • d + b₂.realize a) := fun M _ _ _ hM a d => by
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [h₁, h₂, g₁ M hM, g₂ M hM]
    by_cases hl : l₁ = l₂
    · refine Or.inr ⟨b₁.equal b₂, (BoundedFormula.IsAtomic.equal _ _).isQF, fun M _ _ a d => ?_⟩
      have hM := mstr_space_model_laws (K := K) M
      let := hM.group
      let := hM.module
      refine (h M hM.compat a d).trans (Iff.trans ?_ Formula.realize_equal.symm)
      rw [hl, add_right_inj]
    · refine Or.inl ⟨Term.func (mstrSmulF (l₁ - l₂)⁻¹)
        ![(Term.func (mstrAddF K) ![b₂, (Term.func (mstrSmulF (-1)) ![b₁])])], fun M _ _ a d => ?_⟩
      have hM := mstr_space_model_laws (K := K) M
      let := hM.group
      let := hM.module
      have h1 : (Term.func (mstrSmulF (-1 : K)) ![b₁]).realize a = (-1 : K) • b₁.realize a :=
        hM.compat.smul _ _
      have h2 : (Term.func (mstrAddF K) ![b₂, (Term.func (mstrSmulF (-1)) ![b₁])]).realize a =
          b₂.realize a + (Term.func (mstrSmulF (-1 : K)) ![b₁]).realize a := hM.compat.add _
      have h3 : (Term.func (mstrSmulF (l₁ - l₂)⁻¹)
          ![(Term.func (mstrAddF K) ![b₂, (Term.func (mstrSmulF (-1)) ![b₁])])]).realize a =
            (l₁ - l₂)⁻¹ • (Term.func (mstrAddF K)
              ![b₂, (Term.func (mstrSmulF (-1)) ![b₁])]).realize a := hM.compat.smul _ _
      refine (h M hM.compat a d).trans ?_
      rw [h3, h2, h1, eq_inv_smul_iff₀ (sub_ne_zero.2 hl), sub_smul, neg_smul, one_smul,
        ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm (b₂.realize a)]
  | rel R _ => exact Empty.elim R

end Spaces

/-- **Theorem (Infinite sets and vector spaces).** Let `T_∞` be the theory of the infinite sets, in
the language without symbols, and for a field `K` let `T_K` be the theory of the infinite vector
spaces over `K`.

1. `T_∞` eliminates quantifiers and is complete.
2. For each field `K`, `T_K` eliminates quantifiers and is complete.
3. Let `M` be a model of `T_∞` or of `T_K`. Each subset of `M` that is definable with parameters is
   finite or has a finite complement.

In Lean: `T_∞` is `Language.empty.infiniteTheory`, and `T_K` is `mstrSpaceTheory K`. -/
@[book "thm:qelm-examples"]
theorem qelm_examples :
    (QelmEliminates Language.empty.infiniteTheory ∧ Language.empty.infiniteTheory.IsComplete) ∧
    (∀ (K : Type u) [Field K],
      QelmEliminates (mstrSpaceTheory K) ∧ (mstrSpaceTheory K).IsComplete) ∧
    (∀ (M : Type w) [Language.empty.Structure M] [M ⊨ Language.empty.infiniteTheory] (S : Set M),
      (Set.univ : Set M).Definable₁ Language.empty S → S.Finite ∨ Sᶜ.Finite) ∧
    ∀ (K : Type u) [Field K] (M : Type w) [(mstrSpaceLang K).Structure M]
      [M ⊨ mstrSpaceTheory K] (S : Set M),
      (Set.univ : Set M).Definable₁ (mstrSpaceLang K) S → S.Finite ∨ Sᶜ.Finite := by
  have h1 : QelmEliminates Language.empty.infiniteTheory :=
    qelm_point_eliminates qelm_empty_atoms fun M _ h =>
      (model_infiniteTheory_iff Language.empty).1 h
  have h2 : ∀ (K : Type u) [Field K], QelmEliminates (mstrSpaceTheory K) := fun K _ =>
    qelm_point_eliminates qelm_space_atoms fun M _ _ => mstr_space_model_infinite (K := K) M
  refine ⟨⟨h1, Cardinal.empty_infinite_Theory_isComplete⟩, fun K _ => ⟨h2 K, mstr_space_complete K⟩,
    fun M _ hM S hS => ?_, fun K _ M _ _ S hS => ?_⟩
  · have := (model_infiniteTheory_iff Language.empty).1 hM
    exact qelm_point_sets qelm_empty_atoms h1 hS
  · have := mstr_space_model_infinite (K := K) M
    exact qelm_point_sets qelm_space_atoms (h2 K) hS

end Math3.F8
