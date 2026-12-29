/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.DirectLimit
import Mathlib.Order.ULift
import Mathlib.Tactic.TFAE
import Math3.F8.Ch02Universal

/-!
# F8 Chapter 2: inductive theories

This module proves the preservation theorem for unions of chains, from Chapter 2 of the volume F8.

* A model of `T_∀∃` lies between two copies: `M ⊆ N ⊆ M'` with `N ⊨ T` and `M ≼ M'`.
* The limit of a sequence of elementary embeddings, `cpct_limit`.
* The theorem of Chang, Łoś and Suszko.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w w' w''

variable {L : Language.{u, v}}

/-! ### The `∀∃`-formulas -/

/-- A `∀∃`-formula: universal quantifiers in front of an existential formula. -/
inductive CpctIsForallExists {α : Type w} : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | of_isExistential {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
    CpctIsForallExists φ
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : CpctIsForallExists φ) :
    CpctIsForallExists φ.all

section Rules

variable {α : Type w} {β : Type w'}

theorem cpct_isForallExists_alls : ∀ {n : ℕ} {φ : L.BoundedFormula α n},
    CpctIsForallExists φ → CpctIsForallExists (n := 0) φ.alls
  | 0, _, h => h
  | n + 1, φ, h => cpct_isForallExists_alls (n := n) (φ := φ.all) h.all

theorem cpct_isExistential_relabel {n m : ℕ} {φ : L.BoundedFormula α m} (h : φ.IsExistential)
    (f : α → β ⊕ (Fin n)) : (φ.relabel f).IsExistential := by
  induction h with
  | of_isQF h => exact (h.relabel f).isExistential
  | ex _ ih =>
    rw [BoundedFormula.relabel_ex]
    exact ih.ex

theorem cpct_isExistential_restrictFreeVar [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsExistential) : ∀ f : φ.freeVarFinset → β, (φ.restrictFreeVar f).IsExistential := by
  induction h with
  | of_isQF h => exact fun f => (cpct_isQF_restrictFreeVar h f).isExistential
  | ex _ ih => exact fun f => (ih _).ex

/-- For an existential formula `χ` the formula `∀ y, χ(x, y)` is a `∀∃`-formula. -/
theorem cpct_isForallExists_allOver {χ : L.Formula (α ⊕ β)}
    (h : BoundedFormula.IsExistential χ) : CpctIsForallExists (n := 0) (cpctAllOver χ) := by
  classical
  exact cpct_isForallExists_alls (.of_isExistential
    (cpct_isExistential_relabel (cpct_isExistential_restrictFreeVar h _) _))

end Rules

/-! ### Inductive theories -/

/-- **Definition (Inductive theory).** An inductive theory is a theory that has the same models as
some set of `∀∃`-sentences.

In Lean: `S` is the set of `∀∃`-sentences, and the models are those in the universe of `L`. Then
`T` and `S` have the same models in each universe, by `cpct_model_iff_of_small`. -/
@[book "def:cpct-inductive-theory"]
def CpctIsInductiveTheory (T : L.Theory) : Prop :=
  ∃ S : L.Theory, (∀ σ ∈ S, CpctIsForallExists (n := 0) σ) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ S ↔ M ⊨ T

/-- The set `T_∀∃` of all `∀∃`-sentences `σ` with `T ⊨ σ`. -/
def cpctForallExistsPart (T : L.Theory) : L.Theory :=
  {σ | CpctIsForallExists (n := 0) σ ∧ T ⊨ᵇ σ}

/-- If each universal formula with parameters in `M` that is true in `M` is true in the extension
`N`, then `N` embeds into an elementary extension of `M`, over `M`. -/
theorem cpct_elementary_over {M : Type w} [L.Structure M] [Nonempty M] {N : Type w'}
    [L.Structure N] (f : M ↪[L] N)
    (h : ∀ χ : L.Formula M, BoundedFormula.IsUniversal χ → χ.Realize (id : M → M) →
      χ.Realize f) :
    ∃ (K : Type (max u v w w')) (_ : L.Structure K) (i : M ↪ₑ[L] K) (g : N ↪[L] K),
      ∀ m, g (f m) = i m := by
  have hneN : Nonempty N := ‹Nonempty M›.map f
  let Γ₁ : Set (L.Formula (M ⊕ N)) :=
    {θ | ∃ ψ : L.Formula M, ψ.Realize (id : M → M) ∧ θ = ψ.relabel Sum.inl}
  let Γ₂ : Set (L.Formula (M ⊕ N)) :=
    {χ | BoundedFormula.IsQF χ ∧ χ.Realize (Sum.elim f (id : N → N))}
  have hfin : ∀ Γ₀ : Set (L.Formula (M ⊕ N)), Γ₀ ⊆ Γ₁ ∪ Γ₂ → Γ₀.Finite →
      ∃ (P : Type w) (_ : L.Structure P) (_ : Nonempty P) (x : M ⊕ N → P),
        P ⊨ (∅ : L.Theory) ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
    intro Γ₀ hΓ₀ hf
    let ι := {χ : L.Formula (M ⊕ N) // χ ∈ Γ₀ ∧ χ ∈ Γ₂}
    have hΓf : Finite Γ₀ := hf.to_subtype
    have hι : Finite ι := Finite.of_injective (fun c : ι => (⟨c.1, c.2.1⟩ : Γ₀))
      fun c d hcd => Subtype.ext (Subtype.mk.inj hcd)
    let χ : L.Formula (M ⊕ N) := Formula.iInf fun c : ι => c.1
    have hχ : BoundedFormula.IsQF χ := cpct_isQF_iInf fun c => c.2.2.1
    have hex : ∃ y : N → M, χ.Realize (Sum.elim id y) := by
      by_contra hno
      have h1 : (cpctAllOver χ.not).Realize (id : M → M) :=
        (cpct_realize_allOver _ _).2 fun y => Formula.realize_not.2 fun hy => hno ⟨y, hy⟩
      have h2 := (cpct_realize_allOver _ f).1 (h _ (cpct_isUniversal_allOver hχ.not) h1) id
      exact Formula.realize_not.1 h2 (Formula.realize_iInf.2 fun c => c.2.2.2)
    obtain ⟨y, hy⟩ := hex
    refine ⟨M, inferInstance, inferInstance, Sum.elim id y, inferInstance, fun θ hθ => ?_⟩
    rcases hΓ₀ hθ with ⟨ψ, hψ, rfl⟩ | h1
    · exact Formula.realize_relabel.2 hψ
    · exact Formula.realize_iInf.1 hy ⟨θ, hθ, h1⟩
  obtain ⟨K, iK, _, x, -, hx⟩ := cpct_compactness (∅ : L.Theory) _ hfin
  have hi : ∀ ψ : L.Formula M, ψ.Realize (id : M → M) →
      ψ.Realize (fun m : M => x (Sum.inl m)) := fun ψ hψ =>
    Formula.realize_relabel.1 (hx _ (Or.inl ⟨ψ, hψ, rfl⟩))
  obtain ⟨g, hg⟩ := cpct_embedding_of_qf (j := fun n : N => x (Sum.inr n)) fun χ hχ hN =>
    Formula.realize_relabel.1 (hx (χ.relabel Sum.inr)
      (Or.inr ⟨hχ.relabel _, Formula.realize_relabel.2 hN⟩))
  refine ⟨K, iK, ⟨_, mstr_elementary_of_true hi⟩, g, fun m => ?_⟩
  have h1 := hx (Term.equal (Term.var (Sum.inr (f m))) (Term.var (Sum.inl m)))
    (Or.inr ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, Formula.realize_equal.2 rfl⟩)
  exact (congrFun hg (f m)).trans (Formula.realize_equal.1 h1)

/-- **Lemma (Between two copies).** Let `M` be a model of `T_∀∃`. Then there are a model `N` of
`T` and a structure `M'` with `M ⊆ N ⊆ M'` and `M ≼ M'`.

In Lean: the inclusions are embeddings `j : M ↪[L] N` and `e : N ↪[L] M'`, and `e ∘ j` is the
elementary embedding `i` of `M` into `M'`. -/
@[book "lem:cpct-sandwich"]
theorem cpct_sandwich (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M]
    (hM : M ⊨ cpctForallExistsPart T) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (M' : Type (max u v w)) (_ : L.Structure M')
      (j : M ↪[L] N) (e : N ↪[L] M') (i : M ↪ₑ[L] M'), N ⊨ T ∧ ∀ m, e (j m) = i m := by
  let Γ : Set (L.Formula M) :=
    {χ | BoundedFormula.IsUniversal χ ∧ χ.Realize (id : M → M)}
  have hfin : ∀ Γ₀ : Set (L.Formula M), Γ₀ ⊆ Γ → Γ₀.Finite →
      ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (x : M → N),
        N ⊨ T ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
    intro Γ₀ hΓ₀ hf
    by_contra hno
    have hΓf : Finite Γ₀ := hf.to_subtype
    obtain ⟨ψ, hψ, e₁⟩ := cpct_iInf_universal (f := fun c : Γ₀ => c.1) fun c => (hΓ₀ c.2).1
    obtain ⟨ρ, hρ, e₂⟩ := cpct_not_universal hψ
    let σ : L.Formula Empty := cpctAllOver (ρ.relabel (Sum.inr : M → Empty ⊕ M))
    have hσ : CpctIsForallExists (n := 0) σ :=
      cpct_isForallExists_allOver (cpct_isExistential_relabel hρ _)
    have hT : T ⊨ᵇ σ := by
      refine Theory.models_formula_iff.2 fun N x => (cpct_realize_allOver _ x).2 fun y => ?_
      refine Formula.realize_relabel.2 ((Formula.realize_iff.1 (e₂.realize_formula N)).2 ?_)
      refine Formula.realize_not.2 fun hy => hno ?_
      have hy' := (Formula.realize_iff.1 (e₁.realize_formula N)).1 hy
      exact ⟨N, inferInstance, inferInstance, y, N.is_model, fun θ hθ =>
        Formula.realize_iInf.1 hy' ⟨θ, hθ⟩⟩
    have h1 : σ.Realize (default : Empty → M) :=
      Theory.realize_sentence_of_mem (cpctForallExistsPart T) (φ := σ) ⟨hσ, hT⟩
    have h2 := Formula.realize_relabel.1 ((cpct_realize_allOver _ _).1 h1 id)
    have h3 := (Formula.realize_iff.1 (e₂.realize_formula M)).1 h2
    refine Formula.realize_not.1 h3 ((Formula.realize_iff.1 (e₁.realize_formula M)).2 ?_)
    exact Formula.realize_iInf.2 fun c => (hΓ₀ c.2).2
  obtain ⟨N, iN, _, x, hNT, hx⟩ := cpct_compactness T _ hfin
  obtain ⟨j, hj⟩ := cpct_embedding_of_qf fun χ hχ hM => hx χ ⟨hχ.isUniversal, hM⟩
  obtain ⟨M', iM', i, e, he⟩ := cpct_elementary_over j fun χ hχ hM => by
    rw [hj]
    exact hx χ ⟨hχ, hM⟩
  exact ⟨N, iN, M', iM', j, e, i, hNT, he⟩

/-! ### Limits of sequences -/

/-- The limit of a sequence of embeddings. -/
theorem cpct_limit_embedding (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (f : ∀ n, G n ↪[L] G (n + 1)) :
    ∃ (K : Type w) (_ : L.Structure K) (i : ∀ n, G n ↪[L] K),
      (∀ n x, i (n + 1) (f n x) = i n x) ∧ ∀ y : K, ∃ n x, i n x = y := by
  let h : ∀ i j : ℕ, i ≤ j → G i ↪[L] G j := fun i j hij => DirectedSystem.natLERec f i j hij
  refine ⟨Language.DirectLimit G h, inferInstance, fun n => Language.DirectLimit.of L ℕ G h n,
    fun n x => ?_, fun y => Language.DirectLimit.exists_of y⟩
  have e : h n (n + 1) (Nat.le_succ n) x = f n x := by
    change (DirectedSystem.natLERec f n (n + 1) (Nat.le_succ n) : G n → G (n + 1)) x = _
    rw [DirectedSystem.coe_natLERec]
    exact Nat.leRecOn_succ' x
  rw [← e]
  exact Language.DirectLimit.of_f

/-- The limit `K` of a sequence of elementary embeddings `G_0 → G_1 → ⋯`: each `G_n` has an
elementary embedding into `K`, and `K` is the union of their images. -/
theorem cpct_limit (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (f : ∀ n, G n ↪ₑ[L] G (n + 1)) :
    ∃ (K : Type w) (_ : L.Structure K) (i : ∀ n, G n ↪ₑ[L] K),
      (∀ n x, i (n + 1) (f n x) = i n x) ∧ ∀ y : K, ∃ n x, i n x = y := by
  obtain ⟨K, iK, i, hi, hK⟩ := cpct_limit_embedding G fun n => (f n).toEmbedding
  have up : ∀ n m : ℕ, n ≤ m → ∃ g : G n ↪ₑ[L] G m, ∀ x, i m (g x) = i n x := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨ElementaryEmbedding.refl L _, fun x => rfl⟩
    | succ m _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨(f m).comp g, fun x => (hi m (g x)).trans (hg x)⟩
  have key : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (n : ℕ) (xs : Fin k → G n),
      φ.Realize (default : Empty → K) (i n ∘ xs) ↔ φ.Realize (default : Empty → G n) xs := by
    intro k φ
    have hqf : ∀ {k : ℕ} {φ : L.BoundedFormula Empty k}, φ.IsQF → ∀ (n : ℕ) (xs : Fin k → G n),
        φ.Realize (default : Empty → K) (i n ∘ xs) ↔
          φ.Realize (default : Empty → G n) xs := fun h n xs => by
      rw [← h.realize_embedding (i n), Subsingleton.elim (i n ∘ default) default]
    induction φ with
    | falsum => exact hqf BoundedFormula.isQF_bot
    | equal t₁ t₂ => exact hqf (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
    | rel R ts => exact hqf (BoundedFormula.IsAtomic.rel R ts).isQF
    | imp _ _ ih₁ ih₂ =>
      intro n xs
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih₁, ih₂]
    | @all k φ ih =>
      intro n xs
      constructor
      · intro h
        rw [BoundedFormula.realize_all] at h ⊢
        intro b
        rw [← ih, Fin.comp_snoc]
        exact h (i n b)
      · intro h
        rw [BoundedFormula.realize_all]
        intro a
        obtain ⟨m₀, b₀, hb₀⟩ := hK a
        obtain ⟨g, hg⟩ := up n (max n m₀) (le_max_left _ _)
        obtain ⟨g₀, hg₀⟩ := up m₀ (max n m₀) (le_max_right _ _)
        have h1 : φ.all.Realize (default : Empty → G (max n m₀)) (g ∘ xs) := by
          rw [← Subsingleton.elim (g ∘ default) default]
          exact (g.map_boundedFormula φ.all default xs).2 h
        have h2 := (ih _ _).2 (BoundedFormula.realize_all.1 h1 (g₀ b₀))
        rw [Fin.comp_snoc, hg₀, hb₀] at h2
        have h3 : i (max n m₀) ∘ g ∘ xs = i n ∘ xs := funext fun l => hg (xs l)
        rwa [h3] at h2
  have hel : ∀ (n : ℕ) ⦃k : ℕ⦄ (φ : L.Formula (Fin k)) (x : Fin k → G n),
      φ.Realize (i n ∘ x) ↔ φ.Realize x := fun n k φ x => by
    rw [← Formula.realize_relabel_sumInr φ (v := (default : Empty → K)),
      ← Formula.realize_relabel_sumInr φ (v := (default : Empty → G n))]
    exact key _ n x
  exact ⟨K, iK, fun n => ⟨i n, hel n⟩, hi, hK⟩

/-! ### Chains of models -/

/-- A `∀∃`-formula that is true in the late members of a chain is true in the union. -/
theorem cpct_forallExists_union {K : Type w} [L.Structure K] {I : Type w'} [LinearOrder I]
    {S : I → L.Substructure K} (hS : Monotone S) (hU : ∀ x : K, ∃ i, x ∈ S i) {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : CpctIsForallExists φ) (xs : Fin n → K) (i₀ : I)
    (h₀ : ∀ l, xs l ∈ S i₀)
    (h : ∀ i, i₀ ≤ i → ∀ hi : ∀ l, xs l ∈ S i,
      φ.Realize (default : Empty → S i) fun l => ⟨xs l, hi l⟩) :
    φ.Realize (default : Empty → K) xs := by
  induction hφ generalizing i₀ with
  | of_isExistential hE =>
    have h1 := hE.realize_embedding (S i₀).subtype (h i₀ le_rfl h₀)
    rwa [Subsingleton.elim ((S i₀).subtype ∘ default) default] at h1
  | @all n φ _ ih =>
    rw [BoundedFormula.realize_all]
    intro a
    obtain ⟨i₁, hi₁⟩ := hU a
    have hsn : ∀ i, i₀ ≤ i → a ∈ S i → ∀ l, (Fin.snoc xs a : Fin (n + 1) → K) l ∈ S i := by
      intro i hi ha l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · rw [Fin.snoc_last]
        exact ha
      · rw [Fin.snoc_castSucc]
        exact hS hi (h₀ l)
    refine ih (Fin.snoc xs a) (max i₀ i₁)
      (hsn _ (le_max_left _ _) (hS (le_max_right _ _) hi₁)) fun i hi hl => ?_
    have hi₀ : i₀ ≤ i := (le_max_left _ _).trans hi
    have ha : a ∈ S i := hS ((le_max_right _ _).trans hi) hi₁
    have h1 := BoundedFormula.realize_all.1 (h i hi₀ fun l => hS hi₀ (h₀ l)) ⟨a, ha⟩
    have e : (Fin.snoc (fun l => ⟨xs l, hS hi₀ (h₀ l)⟩) ⟨a, ha⟩ : Fin (n + 1) → S i) =
        fun l => ⟨(Fin.snoc xs a : Fin (n + 1) → K) l, hl l⟩ := by
      funext l
      refine Subtype.ext ?_
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rwa [e] at h1

theorem cpct_range_model {T : L.Theory} {N : Type w} [L.Structure N] {K : Type w'}
    [L.Structure K] (g : N ↪[L] K) (hN : N ⊨ T) : g.toHom.range ⊨ T :=
  (StrongHomClass.elementarilyEquivalent g.equivRange).theory_model_iff.1 hN

/-- **Theorem (Chang, Łoś and Suszko).** For an `L`-theory `T` the following are equivalent.

1. `T` is inductive.
2. The union of each chain `(M_i)_{i ∈ I}` of models of `T`, with any nonempty linear order `I`,
   is a model of `T`.
3. The union of each chain `M_0 ⊆ M_1 ⊆ M_2 ⊆ ⋯` of models of `T` is a model of `T`.

In Lean: the union of the chain is the structure `K`, and the members of the chain are
substructures `S i` of `K`, growing in `i`, such that each element of `K` is in some `S i`. The
structure `K` belongs to the universe of `L`, and the order `I` can belong to any universe. -/
@[book "thm:cpct-chang-los-suszko"]
theorem cpct_chang_los_suszko (T : L.Theory) :
    List.TFAE [CpctIsInductiveTheory T,
      ∀ (K : Type (max u v)) [L.Structure K] (I : Type w) [LinearOrder I] [Nonempty I]
        (S : I → L.Substructure K) [∀ i, Nonempty (S i)], Monotone S →
        (∀ x : K, ∃ i, x ∈ S i) → (∀ i, S i ⊨ T) → K ⊨ T,
      ∀ (K : Type (max u v)) [L.Structure K] (S : ℕ → L.Substructure K) [∀ i, Nonempty (S i)],
        Monotone S → (∀ x : K, ∃ i, x ∈ S i) → (∀ i, S i ⊨ T) → K ⊨ T] := by
  tfae_have 1 → 2 := by
    rintro ⟨S₀, hS₀, h⟩ K _ I _ hI S hne hS hU hT
    obtain ⟨i₀⟩ := hI
    have hK : Nonempty K := (hne i₀).map Subtype.val
    refine (h K).1 ((Theory.model_iff _).2 fun σ hσ => ?_)
    have h1 := cpct_forallExists_union hS hU (hS₀ σ hσ) default i₀ (fun l => l.elim0)
      fun i _ hi => by
        have hSi : S i ⊨ S₀ := (h (S i)).2 (hT i)
        have h2 : (S i) ⊨ σ := Theory.realize_sentence_of_mem S₀ hσ
        have e : (fun l => ⟨(default : Fin 0 → K) l, hi l⟩ : Fin 0 → S i) = default :=
          Subsingleton.elim _ _
        rw [e]
        exact h2
    exact h1
  tfae_have 2 → 3 := by
    intro h K _ S hne hS hU hT
    exact h K (ULift.{w} ℕ) (fun i => S i.down) (fun i j hij => hS hij)
      (fun x => (hU x).elim fun i hi => ⟨⟨i⟩, hi⟩) fun i => hT i.down
  tfae_have 3 → 1 := by
    intro h
    refine ⟨cpctForallExistsPart T, fun σ hσ => hσ.1, fun M _ _ => ⟨fun hM => ?_, fun hM => ?_⟩⟩
    swap
    · exact (Theory.model_iff _).2 fun σ hσ => hσ.2.realize_sentence M
    let P : Theory.ModelType.{u, v, max u v} (cpctForallExistsPart T) →
        Theory.ModelType.{u, v, max u v} (cpctForallExistsPart T) → Prop := fun M M' =>
      ∃ (N : Theory.ModelType.{u, v, max u v} T) (j : M ↪[L] N) (e : N ↪[L] M')
        (i : M ↪ₑ[L] M'), ∀ m, e (j m) = i m
    have step : ∀ M, ∃ M', P M M' := by
      intro M
      obtain ⟨N, iN, M', iM', j, e, i, hN, he⟩ := cpct_sandwich T M M.is_model
      have hneN : Nonempty N := M.nonempty'.map j
      have hneM : Nonempty M' := hneN.map e
      have hM' : M' ⊨ cpctForallExistsPart T :=
        (i.theory_model_iff (cpctForallExistsPart T)).1 M.is_model
      exact ⟨Theory.ModelType.of _ M', Theory.ModelType.of _ N, j, e, i, he⟩
    choose next hnext using step
    obtain ⟨G, hG, hP⟩ : ∃ G : ℕ → Theory.ModelType.{u, v, max u v} (cpctForallExistsPart T),
        G 0 = Theory.ModelType.of _ M ∧ ∀ n, P (G n) (G (n + 1)) :=
      ⟨fun n => Nat.rec (Theory.ModelType.of _ M) (fun _ s => next s) n, rfl, fun n => hnext _⟩
    choose mid j e i he using hP
    obtain ⟨K, iK, J, hJ, hcov⟩ := @cpct_limit.{u, v, max u v} L
      (fun n => (G n).Carrier) (fun n => (G n).struc) i
    let g : ∀ n, mid n ↪[L] K := fun n => (J (n + 1)).toEmbedding.comp (e n)
    have hg : ∀ n x, g n (j n x) = J n x := fun n x =>
      (congrArg (J (n + 1)) (he n x)).trans (hJ n x)
    have hne : ∀ n, Nonempty (g n).toHom.range := fun n =>
      (mid n).nonempty'.map (g n).equivRange
    have hKT : K ⊨ T := by
      refine h K (fun n => (g n).toHom.range) (monotone_nat_of_le_succ fun n => ?_) ?_ ?_
      · intro y hy
        obtain ⟨x, hx⟩ := Hom.mem_range.1 hy
        exact Hom.mem_range.2 ⟨j (n + 1) (e n x), (hg (n + 1) (e n x)).trans hx⟩
      · intro y
        obtain ⟨n, x, hx⟩ := hcov y
        exact ⟨n, Hom.mem_range.2 ⟨j n x, (hg n x).trans hx⟩⟩
      · exact fun n => cpct_range_model (g n) (mid n).is_model
    have h0 : (G 0).Carrier ⊨ T := ((J 0).theory_model_iff T).2 hKT
    rw [hG] at h0
    exact h0
  tfae_finish

end Math3.F8
