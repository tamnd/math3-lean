/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch02Inductive
import Math3.F8.Ch04Elimination
import Math3.F8.Ch04Names

/-!
# F8 Chapter 4: model complete theories

This module proves the results on model complete theories, from Chapter 4 of the volume F8.

* Existentially closed structures, and the lemma that they are sandwiched.
* Robinson's test for model completeness.
* A model that lies in all models makes a model complete theory complete.
* New predicates with an existential definition can be dropped.

The relation `M ⊆ N` is an embedding of `M` into `N`, and `M ≼ N` says that this embedding is
elementary. A structure has at least one element, as in the book.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v u' v' w w' w''

variable {L : Language.{u, v}}

/-! ### Primitive formulas -/

/-- A primitive formula is a formula `∃ y, ψ(x, y)`, where `ψ` is a conjunction of literals and `y`
is a finite tuple of variables. -/
def QelmIsPrimitive {α : Type w} (φ : L.Formula α) : Prop :=
  ∃ (k : ℕ) (ψ : L.Formula (α ⊕ Fin k)), QelmIsLitConj ψ ∧ φ = Formula.iExs (Fin k) ψ

theorem QelmIsPrimitive.isExistential {α : Type w} {φ : L.Formula α} (h : QelmIsPrimitive φ) :
    BoundedFormula.IsExistential φ := by
  obtain ⟨k, ψ, hψ, rfl⟩ := h
  exact cpct_isExistential_iExs hψ.isQF

/-- An existential formula that is true in a structure is true in each larger structure. -/
theorem qelm_existential_up {α : Type w} {φ : L.Formula α} (h : BoundedFormula.IsExistential φ)
    {M : Type w'} [L.Structure M] {N : Type w''} [L.Structure N] (f : M ↪[L] N) (x : α → M)
    (hx : φ.Realize x) : φ.Realize (f ∘ x) := by
  have h1 := h.realize_embedding f (v := x) (xs := default) hx
  rwa [Subsingleton.elim (f ∘ default) default] at h1

/-! ### Existentially closed structures -/

/-- **Definition (Existentially closed structure).** A primitive formula is a formula
`∃ y ψ(x, y)`, where `ψ` is a conjunction of literals and `y` is a finite tuple of variables. Let
`M ⊆ N`. We say that `M` is existentially closed in `N` if for each primitive formula `φ(x)` and
each tuple `a` in `M`, `N ⊨ φ(a)` implies `M ⊨ φ(a)`.

In Lean: `QelmIsPrimitive φ` says that `φ` is a primitive formula, and `M ⊆ N` is the embedding `f`
of `M` into `N`.

Partial: An existentially closed structure for a theory is left out here; it is
`QelmIsExistentiallyClosed`. -/
@[book "def:qelm-existentially-closed"]
def QelmIsECIn {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)), QelmIsPrimitive φ → ∀ a : Fin n → M,
    φ.Realize (f ∘ a) → φ.Realize a

/-- **Definition (Existentially closed structure), continued.** Let `T` be a theory. An
existentially closed structure for `T`, or an existentially closed model of `T`, is a model `M` of
`T` that is existentially closed in each model `N ⊇ M` of `T`.

In Lean: `M` and `N` belong to the universe of `L`.

Partial: The primitive formulas and the relation "existentially closed in" are left out here; they
are `QelmIsPrimitive` and `QelmIsECIn`. -/
@[book "def:qelm-existentially-closed"]
def QelmIsExistentiallyClosed (T : L.Theory) (M : Type (max u v)) [L.Structure M] : Prop :=
  M ⊨ T ∧ ∀ (N : Type (max u v)) [L.Structure N], N ⊨ T → ∀ f : M ↪[L] N, QelmIsECIn f

/-- A formula with parameters is a formula in finitely many variables at a finite tuple. The two
universes of the structures are for a structure and for an extension of it. -/
theorem qelm_param_form {M : Type w} {k : ℕ} {χ : L.Formula (Fin k ⊕ M)}
    (hχ : BoundedFormula.IsQF χ) :
    ∃ (n : ℕ) (ψ : L.Formula (Fin n ⊕ Fin k)) (a : Fin n → M), BoundedFormula.IsQF ψ ∧
      (∀ (K : Type w') [L.Structure K] (x : M → K) (z : Fin k → K),
        ψ.Realize (Sum.elim (x ∘ a) z) ↔ χ.Realize (Sum.elim z x)) ∧
      ∀ (K : Type w'') [L.Structure K] (x : M → K) (z : Fin k → K),
        ψ.Realize (Sum.elim (x ∘ a) z) ↔ χ.Realize (Sum.elim z x) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CpctNames χ)
  let g : Fin k ⊕ CpctNames χ → Fin n ⊕ Fin k := Sum.elim Sum.inr fun b => Sum.inl (e b)
  refine ⟨n, Formula.relabel g (χ.restrictFreeVar (cpctKind χ)), fun i => (e.symm i).1,
    qelm_isQF_relabel (cpct_isQF_restrictFreeVar hχ _) _, ?_, ?_⟩
  all_goals
    intro K _ x z
    refine Formula.realize_relabel.trans (BoundedFormula.realize_restrictFreeVar _ ?_)
    rintro ⟨i | b, hb⟩
    · rfl
    · exact congrArg (fun c : CpctNames χ => x c.1) (e.symm_apply_apply ⟨b, hb⟩)

/-- The property of an existentially closed structure for a quantifier-free formula with parameters
in `M`. -/
theorem qelm_ec_qf {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {f : M ↪[L] N}
    (h : QelmIsECIn f) {k : ℕ} {χ : L.Formula (Fin k ⊕ M)} (hχ : BoundedFormula.IsQF χ)
    (y : Fin k → N) (hy : χ.Realize (Sum.elim y f)) :
    ∃ y' : Fin k → M, χ.Realize (Sum.elim y' id) := by
  obtain ⟨n, ψ, a, hψ, eN, eM⟩ := qelm_param_form.{u, v, w, w', w} hχ
  have h1 : ψ.Realize (Sum.elim (f ∘ a) y) := (eN N f y).2 hy
  obtain ⟨ρ, hρ, h2, h3⟩ := qelm_litConj hψ (Sum.elim (f ∘ a) y) (default : Fin 0 → N)
  have h4 : (Formula.iExs (Fin k) ρ : L.Formula (Fin n)).Realize (f ∘ a) :=
    Formula.realize_iExs.2 ⟨y, h2⟩
  obtain ⟨y', h5⟩ := Formula.realize_iExs.1 (h n _ ⟨k, ρ, hρ, rfl⟩ a h4)
  exact ⟨y', (eM M id y').1 ((h3 M _ default h5).2 h1)⟩

/-- A universal formula as a quantifier-free formula for all values of finitely many more
variables, for the structures of two universes. -/
theorem qelm_universal_matrix {α : Type w} {φ : L.Formula α}
    (h : BoundedFormula.IsUniversal φ) :
    ∃ (k : ℕ) (χ : L.Formula (α ⊕ Fin k)), BoundedFormula.IsQF χ ∧
      (∀ (N : Type w') [L.Structure N] (x : α → N),
        φ.Realize x ↔ ∀ y : Fin k → N, χ.Realize (Sum.elim x y)) ∧
      ∀ (N : Type w'') [L.Structure N] (x : α → N),
        φ.Realize x ↔ ∀ y : Fin k → N, χ.Realize (Sum.elim x y) := by
  obtain ⟨k, θ, hθ, he⟩ := cpct_universal_form h
  have he' : φ = θ.alls := he
  refine ⟨k, θ.toFormula, cpct_isQF_toFormula hθ, ?_, ?_⟩
  all_goals
    intro N _ x
    rw [he', BoundedFormula.realize_alls]
    exact forall_congr' fun y => by
      rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- An existentially closed structure passes its universal formulas to the larger structure. -/
theorem qelm_ec_universal {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {f : M ↪[L] N} (h : QelmIsECIn f) {χ : L.Formula M} (hχ : BoundedFormula.IsUniversal χ)
    (h1 : χ.Realize (id : M → M)) : χ.Realize f := by
  obtain ⟨k, ρ, hρ, eM, eN⟩ := qelm_universal_matrix.{u, v, w, w, w'} hχ
  refine (eN N f).2 fun y => by_contra fun hy => ?_
  have hq : BoundedFormula.IsQF ((ρ.relabel Sum.swap).not : L.Formula (Fin k ⊕ M)) :=
    (qelm_isQF_relabel hρ _).not
  obtain ⟨y', h2⟩ := qelm_ec_qf h hq y (Formula.realize_not.2 fun h3 =>
    hy (by simpa only [Sum.elim_swap] using Formula.realize_relabel.1 h3))
  exact Formula.realize_not.1 h2 (Formula.realize_relabel.2
    (by simpa only [Sum.elim_swap] using (eM M id).1 h1 y'))

/-- **Lemma (Existentially closed means sandwiched).** Let `M ⊆ N`. Then `M` is existentially
closed in `N` if and only if there is an elementary extension `M*` of `M` with `M ⊆ N ⊆ M*`, up to
the names of the elements of `M*` outside `M`.

In Lean: `K` is `M*`, `i` is the elementary embedding of `M` into it, `g` is the embedding of `N`,
and `g (f m) = i m` says that the two agree on `M`. -/
@[book "lem:qelm-ec-sandwich"]
theorem qelm_ec_sandwich {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M]
    (f : M ↪[L] N) :
    QelmIsECIn f ↔ ∃ (K : Type (max u v w w')) (_ : L.Structure K) (i : M ↪ₑ[L] K)
      (g : N ↪[L] K), ∀ m, g (f m) = i m := by
  refine ⟨fun h => cpct_elementary_over f fun χ hχ => qelm_ec_universal h hχ, ?_⟩
  rintro ⟨K, _, i, g, hg⟩ n φ hφ a ha
  have h1 := qelm_existential_up hφ.isExistential g _ ha
  have h2 : g ∘ f ∘ a = i ∘ a := funext fun j => hg (a j)
  rw [h2] at h1
  exact (i.map_formula φ a).1 h1

/-! ### Model complete theories -/

/-- **Definition (Model complete theory).** A model complete theory is a theory `T` such that
`M ≼ N` for all models `M ⊆ N` of `T`.

In Lean: `M ⊆ N` is an embedding `i`, and `M ≼ N` says that `i` is an elementary embedding. The
models belong to the universe of `L`; by `QelmIsModelComplete.elementary` the same then holds for
the models in all universes. -/
@[book "def:qelm-model-complete"]
def QelmIsModelComplete (T : L.Theory) : Prop :=
  ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M], M ⊨ T → N ⊨ T →
    ∀ i : M ↪[L] N, ∃ e : M ↪ₑ[L] N, ⇑e = i

theorem qelm_iff_of_models {α : Type w} {T : L.Theory} {φ θ : L.Formula α}
    (h : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (x : α → M),
      φ.Realize x ↔ θ.Realize x) : T ⊨ᵇ φ.iff θ :=
  Theory.models_formula_iff.2 fun M x => Formula.realize_iff.2 (h M x)

/-- If each formula is equivalent to an existential formula, then each embedding of models is
elementary, in all universes. -/
theorem qelm_elementary_of_existential {T : L.Theory}
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n),
      BoundedFormula.IsExistential ψ ∧ T ⊨ᵇ φ.iff ψ)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] (hM : M ⊨ T)
    (hN : N ⊨ T) (i : M ↪[L] N) : ∃ e : M ↪ₑ[L] N, ⇑e = i := by
  have hne : Nonempty N := ‹Nonempty M›.map i
  have up : ∀ (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → M), φ.Realize a →
      φ.Realize (i ∘ a) := fun n φ a ha => by
    obtain ⟨ψ, hψ, he⟩ := h n φ
    exact (qelm_realize_iff he N _).2 (qelm_existential_up hψ i a ((qelm_realize_iff he M _).1 ha))
  exact ⟨⟨i, fun n φ a => ⟨fun h1 => by_contra fun h2 =>
    Formula.realize_not.1 (up n φ.not a (Formula.realize_not.2 h2)) h1, up n φ a⟩⟩, rfl⟩

/-- From part 2 to part 1 of Robinson's test. The induction goes over the formula, for all
embeddings of models together. -/
theorem qelm_elementary_of_ec {T : L.Theory}
    (h : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M], M ⊨ T → N ⊨ T →
      ∀ i : M ↪[L] N, QelmIsECIn i)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M], M ⊨ T → N ⊨ T →
      ∀ (i : M ↪[L] N) (v : α → M) (xs : Fin n → M),
        φ.Realize (i ∘ v) (i ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ =>
    exact fun _ _ _ _ _ _ _ i v xs => (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding i
  | rel R ts =>
    exact fun _ _ _ _ _ _ _ i v xs => (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding i
  | imp _ _ ih₁ ih₂ =>
    exact fun M N _ _ _ hM hN i v xs => imp_congr (ih₁ M N hM hN i v xs) (ih₂ M N hM hN i v xs)
  | all φ ih =>
    intro M N _ _ _ hM hN i v xs
    constructor
    · intro h1 c
      refine (ih M N hM hN i v (Fin.snoc xs c)).1 ?_
      rw [Fin.comp_snoc]
      exact h1 (i c)
    · intro h1 b
      have hne : Nonempty N := ⟨b⟩
      obtain ⟨K, _, j, g, hg⟩ := (qelm_ec_sandwich i).1 (h M N hM hN i)
      have hK : K ⊨ T := (j.theory_model_iff T).1 hM
      have h2 := (j.map_boundedFormula φ.all v xs).2 h1 (g b)
      refine (ih N K hN hK g (i ∘ v) (Fin.snoc (i ∘ xs) b)).1 ?_
      have h3 : g ∘ i ∘ v = j ∘ v := funext fun a => hg (v a)
      have h4 : g ∘ i ∘ xs = j ∘ xs := funext fun a => hg (xs a)
      rw [Fin.comp_snoc, h3, h4]
      exact h2

/-- **Theorem (Robinson's test).** For an `L`-theory `T` the following are equivalent.

1. `T` is model complete.
2. If `M ⊆ N` are models of `T`, then `M` is existentially closed in `N`.
3. Each `L`-formula `φ(x)` is equivalent modulo `T` to a universal formula `ψ(x)`.
4. Each `L`-formula `φ(x)` is equivalent modulo `T` to an existential formula `ψ(x)`. -/
@[book "thm:qelm-robinson-test"]
theorem qelm_robinson_test (T : L.Theory) :
    List.TFAE [QelmIsModelComplete T,
      ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M], M ⊨ T → N ⊨ T →
        ∀ i : M ↪[L] N, QelmIsECIn i,
      ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n),
        BoundedFormula.IsUniversal ψ ∧ T ⊨ᵇ φ.iff ψ,
      ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n),
        BoundedFormula.IsExistential ψ ∧ T ⊨ᵇ φ.iff ψ] := by
  tfae_have 1 → 3 := by
    intro h n φ
    refine (cpct_los_tarski_formula T φ).1 fun M N _ _ _ f hM hN a ha => ?_
    obtain ⟨e, he⟩ := h M N hM hN f
    rw [← he] at ha
    exact (e.map_formula φ a).1 ha
  tfae_have 3 → 4 := by
    intro h n φ
    obtain ⟨ψ, hψ, he⟩ := h n φ.not
    obtain ⟨ρ, hρ, he'⟩ := cpct_not_universal hψ
    refine ⟨ρ, hρ, qelm_iff_of_models fun M _ _ _ x => ?_⟩
    have h1 := qelm_realize_iff he M x
    have h2 := qelm_realize_iff he' M x
    rw [Formula.realize_not] at h1 h2
    rw [h2, ← h1, not_not]
  tfae_have 4 → 1 := fun h M N _ _ _ hM hN i => qelm_elementary_of_existential h hM hN i
  tfae_have 1 → 2 := by
    intro h M N _ _ _ hM hN i n φ _ a ha
    obtain ⟨e, he⟩ := h M N hM hN i
    rw [← he] at ha
    exact (e.map_formula φ a).1 ha
  tfae_have 2 → 1 := fun h M N _ _ _ hM hN i =>
    ⟨⟨i, fun n φ a => by
      have h1 := qelm_elementary_of_ec h φ M N hM hN i a default
      rwa [Subsingleton.elim (i ∘ default) default] at h1⟩, rfl⟩
  tfae_finish

/-- An embedding of models of a model complete theory is elementary, in all universes. -/
theorem QelmIsModelComplete.elementary {T : L.Theory} (h : QelmIsModelComplete T)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] (hM : M ⊨ T)
    (hN : N ⊨ T) (i : M ↪[L] N) : ∃ e : M ↪ₑ[L] N, ⇑e = i :=
  qelm_elementary_of_existential (((qelm_robinson_test T).out 1 4).1 h) hM hN i

/-- **Proposition (A common submodel).** Let `T` be model complete, and let `A` be a model of `T`
that can be embedded into each model of `T`. Then `T` is complete. -/
@[book "prop:qelm-submodel"]
theorem qelm_submodel {T : L.Theory} (h : QelmIsModelComplete T) (A : Type w) [L.Structure A]
    [Nonempty A] (hA : A ⊨ T)
    (hemb : ∀ M : Theory.ModelType.{u, v, max u v} T, Nonempty (A ↪[L] M)) : T.IsComplete := by
  refine ⟨Theory.Model.isSatisfiable A, fun σ => ?_⟩
  have key : ∀ M : Theory.ModelType.{u, v, max u v} T, M ⊨ σ ↔ A ⊨ σ := fun M => by
    obtain ⟨f⟩ := hemb M
    obtain ⟨e, -⟩ := h.elementary hA M.is_model f
    exact (e.map_sentence σ).symm
  by_cases hσ : A ⊨ σ
  · exact Or.inl (Theory.models_sentence_iff.2 fun M => (key M).2 hσ)
  · exact Or.inr (Theory.models_sentence_iff.2 fun M =>
      (Sentence.realize_not M).2 fun h1 => hσ ((key M).1 h1))

/-! ### New predicates with existential definitions -/

/-- **Proposition (Dropping names).** Let `L'` be `L` with more predicates. Let `T` be an
`L`-theory, and let `T'` be `T` with an axiom `∀ x (R(x) ↔ ρ_R(x))` for each new predicate `R`, with
an `L`-formula `ρ_R`. Suppose that `ρ_R` and `¬ ρ_R` are both equivalent modulo `T` to existential
`L`-formulas. If `T'` is model complete, then `T` is model complete.

In Lean: the new predicates are the relations of the language `P`, `L'` is `L.sum P`, and `T'` is
`qelmDefTheory T ρ`. -/
@[book "prop:qelm-drop-names"]
theorem qelm_drop_names {P : Language.{u', v'}} [P.IsRelational] (T : L.Theory)
    (ρ : ∀ n, P.Relations n → L.Formula (Fin n))
    (hρ : ∀ (n : ℕ) (R : P.Relations n),
      (∃ ψ : L.Formula (Fin n), BoundedFormula.IsExistential ψ ∧ T ⊨ᵇ (ρ n R).iff ψ) ∧
        ∃ ψ : L.Formula (Fin n), BoundedFormula.IsExistential ψ ∧ T ⊨ᵇ (ρ n R).not.iff ψ)
    (h : QelmIsModelComplete (qelmDefTheory T ρ)) : QelmIsModelComplete T := by
  intro M N _ _ _ hM hN i
  have hne : Nonempty N := ‹Nonempty M›.map i
  have up : ∀ {n : ℕ} {φ ψ : L.Formula (Fin n)}, BoundedFormula.IsExistential ψ →
      T ⊨ᵇ φ.iff ψ → ∀ a : Fin n → M, φ.Realize a → φ.Realize (i ∘ a) :=
    fun {n φ ψ} hψ he a ha => (qelm_realize_iff he N _).2
      (qelm_existential_up hψ i a ((qelm_realize_iff he M _).1 ha))
  let _ := qelmDefStructure ρ M
  let _ := qelmDefStructure ρ N
  have hM' : M ⊨ qelmDefTheory T ρ := (qelm_model_def T).2 ⟨hM, fun _ _ _ => Iff.rfl⟩
  have hN' : N ⊨ qelmDefTheory T ρ := (qelm_model_def T).2 ⟨hN, fun _ _ _ => Iff.rfl⟩
  let i' : M ↪[L.sum P] N := ⟨i.toEmbedding, by
    intro n f x
    cases f with
    | inl f => exact i.map_fun f x
    | inr f => exact isEmptyElim f, by
    intro n R x
    cases R with
    | inl R => exact i.map_rel R x
    | inr R =>
      obtain ⟨⟨ψ₁, h₁, e₁⟩, ψ₂, h₂, e₂⟩ := hρ n R
      exact ⟨fun h3 => by_contra fun h4 =>
        Formula.realize_not.1 (up h₂ e₂ x (Formula.realize_not.2 h4)) h3, up h₁ e₁ x⟩⟩
  obtain ⟨e, he⟩ := h.elementary hM' hN' i'
  refine ⟨⟨i, fun n φ a => ?_⟩, rfl⟩
  have h1 := e.map_formula ((LHom.sumInl : L →ᴸ L.sum P).onFormula φ) a
  rw [he, LHom.realize_onFormula, LHom.realize_onFormula] at h1
  exact h1

end Math3.F8
