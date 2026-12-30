/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.TeichmullerTukey
import Math3.F8.Ch04ModelComplete

/-!
# F8 Chapter 4: existentially closed models and model companions

This module proves the results on existentially closed models and on model companions, from
Chapter 4 of the volume F8.

* A model of an inductive theory lies in an existentially closed model of bounded size.
* A model complete theory is inductive.
* The uniqueness of the model companion, and its models for an inductive theory.

The relation `M ⊆ N` is an embedding of `M` into `N`. A structure has at least one element, as in
the book.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w'

variable {L : Language.{u, v}}

/-! ### Existentially closed extensions -/

/-- A formula with parameters goes up if it stays true in larger structures. -/
def QelmGoesUp {M : Type w} (φ : L.Formula M) : Prop :=
  ∀ (K K' : Type (max u v)) [L.Structure K] [L.Structure K'] (g : K ↪[L] K') (x : M → K),
    φ.Realize x → φ.Realize (g ∘ x)

/-- Step 1 of the proof: a model of `T` lies in a model `M'` of `T` of bounded size, such that each
formula with parameters in `M` that goes up and is true in some model of `T` over `M'` is true in
`M'`. The proof takes a maximal set of such formulas that are true together in a model over `M`. -/
theorem qelm_solve {T : L.Theory} (M : Type (max u v)) [L.Structure M] [Nonempty M]
    (hM : M ⊨ T) :
    ∃ (M' : Type (max u v)) (_ : L.Structure M') (f : M ↪[L] M'), M' ⊨ T ∧
      #M' ≤ #M + mstrSize L ∧
      ∀ (K : Type (max u v)) [L.Structure K], K ⊨ T → ∀ (g : M' ↪[L] K) (φ : L.Formula M),
        QelmGoesUp φ → φ.Realize (g ∘ f) → φ.Realize f := by
  let F : Set (Set (L.Formula M)) := {S | (∀ φ ∈ S, QelmGoesUp φ) ∧
    ∃ (N : Type (max u v)) (_ : L.Structure N) (f : M ↪[L] N), N ⊨ T ∧ ∀ φ ∈ S, φ.Realize f}
  have hF : Order.IsOfFiniteCharacter F := by
    intro S
    constructor
    · rintro ⟨h1, N, iN, f, hN, h2⟩ S' hS' _
      exact ⟨fun φ hφ => h1 φ (hS' hφ), N, iN, f, hN, fun φ hφ => h2 φ (hS' hφ)⟩
    · intro h
      refine ⟨fun φ hφ => (h {φ} (Set.singleton_subset_iff.2 hφ) (Set.finite_singleton φ)).1 φ
        rfl, ?_⟩
      obtain ⟨K, iK, _, x, hK, hx⟩ := cpct_compactness.{u, v, max u v, max u v} T
        (S ∪ {χ : L.Formula M | BoundedFormula.IsQF χ ∧ χ.Realize (id : M → M)})
        fun Γ₀ hΓ hfin => by
          obtain ⟨_, N, iN, f, hN, h2⟩ := h (Γ₀ ∩ S) Set.inter_subset_right
            (hfin.inter_of_left S)
          exact ⟨N, iN, ‹Nonempty M›.map f, f, hN, fun φ hφ => (hΓ hφ).elim
            (fun h3 => h2 φ ⟨hφ, h3⟩) fun h3 => (cpct_qf_iff h3.1 f id).2 h3.2⟩
      obtain ⟨g, hg⟩ := cpct_embedding_of_qf (j := x) fun χ h1 h2 => hx χ (Or.inr ⟨h1, h2⟩)
      exact ⟨K, iK, g, hK, fun φ hφ => by rw [hg]; exact hx φ (Or.inl hφ)⟩
  have h0 : (∅ : Set (L.Formula M)) ∈ F :=
    ⟨fun φ hφ => absurd hφ (Set.notMem_empty φ), M, _, Embedding.refl L M, hM,
      fun φ hφ => absurd hφ (Set.notMem_empty φ)⟩
  obtain ⟨S, -, ⟨hup, N, iN, f, hN, hSN⟩, hmax⟩ := hF.exists_maximal h0
  obtain ⟨M', iM', f', e, he, hc⟩ : ∃ (M' : Type (max u v)) (_ : L.Structure M')
      (f' : M ↪[L] M') (e : M' ↪ₑ[L] N), e ∘ f' = f ∧ #M' ≤ #M + mstrSize L := by
    by_cases hκ : #M + mstrSize L ≤ #N
    · obtain ⟨E, hE, hc⟩ := mstr_downward (L := L) (Set.range f) (#M + mstrSize L)
        (by simpa only [Cardinal.lift_id] using add_le_add mk_range_le le_rfl) hκ
      exact ⟨E, inferInstance, Embedding.codRestrict E.toSubstructure f fun m => hE ⟨m, rfl⟩,
        E.subtype, rfl, hc.le⟩
    · exact ⟨N, iN, f, ElementaryEmbedding.refl L N, rfl, (not_le.1 hκ).le⟩
  have hS : ∀ φ ∈ S, φ.Realize f' := fun φ hφ =>
    (e.map_formula φ f').1 (by rw [he]; exact hSN φ hφ)
  refine ⟨M', iM', f', (e.theory_model_iff T).2 hN, hc, fun K iK hK g φ hφ h => ?_⟩
  refine hS φ (hmax (y := insert φ S) ⟨?_, K, iK, g.comp f', hK, ?_⟩ (Set.subset_insert φ S)
    (Set.mem_insert φ S))
  · rintro ψ (rfl | hψ)
    exacts [hφ, hup ψ hψ]
  · rintro ψ (rfl | hψ)
    exacts [h, hup ψ hψ M' K g f' (hS ψ hψ)]

/-- The theorem of Chang, Łoś and Suszko for chains of substructures over `ℕ`. -/
theorem qelm_inductive_iff (T : L.Theory) : CpctIsInductiveTheory T ↔
    ∀ (K : Type (max u v)) [L.Structure K] (S : ℕ → L.Substructure K) [∀ i, Nonempty (S i)],
      Monotone S → (∀ x : K, ∃ i, x ∈ S i) → (∀ i, S i ⊨ T) → K ⊨ T :=
  (cpct_chang_los_suszko.{u, v, 0} T).out 1 3

/-- The ranges of the embeddings of a chain into a structure increase. -/
theorem qelm_range_mono {G : ℕ → Type w} [∀ n, L.Structure (G n)] {f : ∀ n, G n ↪[L] G (n + 1)}
    {K : Type w'} [L.Structure K] {i : ∀ n, G n ↪[L] K}
    (hi : ∀ n x, i (n + 1) (f n x) = i n x) : Monotone fun n => (i n).toHom.range :=
  monotone_nat_of_le_succ fun n y hy => by
    obtain ⟨x, hx⟩ := Hom.mem_range.1 hy
    exact Hom.mem_range.2 ⟨f n x, (hi n x).trans hx⟩

/-- **Theorem (Existentially closed extensions).** Let `T` be an inductive `L`-theory and `M` a
model of `T`. Then there is an existentially closed model `N` of `T` with `M ⊆ N` and
`|N| ≤ |M| + |L|`.

In Lean: `M` belongs to the universe of `L`, and `mstrSize L` is `|L|`, the number of the formulas
of `L`. -/
@[book "thm:qelm-existentially-closed"]
theorem qelm_existentially_closed {T : L.Theory} (hT : CpctIsInductiveTheory T)
    (M : Type (max u v)) [L.Structure M] [Nonempty M] (hM : M ⊨ T) :
    ∃ (N : Type (max u v)) (_ : L.Structure N), Nonempty (M ↪[L] N) ∧
      QelmIsExistentiallyClosed T N ∧ #N ≤ #M + mstrSize L := by
  let P : Theory.ModelType.{u, v, max u v} T → Theory.ModelType.{u, v, max u v} T → Prop :=
    fun A B => ∃ f : A ↪[L] B, #B ≤ #A + mstrSize L ∧
      ∀ (K : Type (max u v)) [L.Structure K], K ⊨ T → ∀ (g : B ↪[L] K) (φ : L.Formula A),
        QelmGoesUp φ → φ.Realize (g ∘ f) → φ.Realize f
  have step : ∀ A, ∃ B, P A B := by
    intro A
    obtain ⟨B, iB, f, hB, hc, h⟩ := qelm_solve A A.is_model
    have hne : Nonempty B := A.nonempty'.map f
    exact ⟨Theory.ModelType.of _ B, f, hc, h⟩
  choose next hnext using step
  obtain ⟨G, hG, hP⟩ : ∃ G : ℕ → Theory.ModelType.{u, v, max u v} T,
      G 0 = Theory.ModelType.of _ M ∧ ∀ n, P (G n) (G (n + 1)) :=
    ⟨fun n => Nat.rec (Theory.ModelType.of _ M) (fun _ s => next s) n, rfl, fun n => hnext _⟩
  choose f hc hf using hP
  obtain ⟨K, iK, i, hi, hcov⟩ := @cpct_limit_embedding.{u, v, max u v} L
    (fun n => (G n).Carrier) (fun n => (G n).struc) f
  have hmono := qelm_range_mono hi
  have hne : ∀ n, Nonempty (i n).toHom.range := fun n => (G n).nonempty'.map (i n).equivRange
  have hK : K ⊨ T := (qelm_inductive_iff T).1 hT K
    (fun n => (i n).toHom.range) hmono
    (fun y => (hcov y).imp fun n hn => Hom.mem_range.2 hn)
    fun n => cpct_range_model (i n) (G n).is_model
  refine ⟨K, iK, ?_, ⟨hK, fun N iN hN g n φ hφ a ha => ?_⟩, ?_⟩
  · have h0 : Nonempty ((G 0).Carrier ↪[L] K) := ⟨i 0⟩
    rw [hG] at h0
    exact h0
  · choose p x hx using fun j => hcov (a j)
    obtain ⟨m, hm⟩ : ∃ m, ∀ j, p j ≤ m := ⟨Finset.univ.sup p, fun j =>
      Finset.le_sup (Finset.mem_univ j)⟩
    choose b hb using fun j => Hom.mem_range.1 (hmono (hm j) (Hom.mem_range.2 ⟨x j, hx j⟩))
    have hb' : i (m + 1) ∘ f m ∘ b = a := funext fun j => (hi m (b j)).trans (hb j)
    have h1 : (φ.relabel b : L.Formula (G m)).Realize (f m) := by
      refine hf m N hN (g.comp (i (m + 1))) _ (fun K₁ K₂ _ _ g' x' h2 => ?_) ?_
      · exact Formula.realize_relabel.2
          (qelm_existential_up hφ.isExistential g' _ (Formula.realize_relabel.1 h2))
      · refine Formula.realize_relabel.2 ?_
        have h2 : (g.comp (i (m + 1)) ∘ f m) ∘ b = g ∘ a := by
          rw [← hb']
          rfl
        rw [h2]
        exact ha
    have h3 := qelm_existential_up hφ.isExistential (i (m + 1)) _ (Formula.realize_relabel.1 h1)
    rwa [hb'] at h3
  · have hL : ℵ₀ ≤ mstrSize L := le_max_left _ _
    have hκ : ℵ₀ ≤ #M + mstrSize L := hL.trans (self_le_add_left _ _)
    have hn : ∀ n, #(G n) ≤ #M + mstrSize L := by
      intro n
      induction n with
      | zero => rw [hG]; exact self_le_add_right _ _
      | succ n ih =>
        refine (hc n).trans ((add_le_add ih le_rfl).trans ?_)
        rw [add_assoc, add_eq_self hL]
    have hs : Function.Surjective fun z : Σ n, (G n).Carrier => i z.1 z.2 := fun y => by
      obtain ⟨n, x, hx⟩ := hcov y
      exact ⟨⟨n, x⟩, hx⟩
    refine (mk_le_of_surjective hs).trans ?_
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => #M + mstrSize L) hn).trans ?_
    rw [sum_const]
    simpa using mul_le_of_le hκ hκ le_rfl

/-! ### Sentences that go down to an existentially closed structure -/

/-- A `∀∃`-formula that is true in `N` is true in a structure that is existentially closed in
`N`. -/
theorem qelm_ec_forallExists {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] {f : M ↪[L] N} (h : QelmIsECIn f) {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : CpctIsForallExists φ) :
    ∀ (x : α → M) (xs : Fin n → M), φ.Realize (f ∘ x) (f ∘ xs) → φ.Realize x xs := by
  obtain ⟨K, _, j, g, hg⟩ := (qelm_ec_sandwich f).1 h
  induction hφ with
  | of_isExistential hφ =>
    intro x xs h1
    have h2 := hφ.realize_embedding g h1
    have e₁ : g ∘ f ∘ x = j ∘ x := funext fun a => hg (x a)
    have e₂ : g ∘ f ∘ xs = j ∘ xs := funext fun a => hg (xs a)
    rw [e₁, e₂] at h2
    exact (j.map_boundedFormula _ x xs).1 h2
  | all _ ih =>
    intro x xs h1 c
    refine ih x (Fin.snoc xs c) ?_
    rw [Fin.comp_snoc]
    exact h1 (f c)

/-- A structure that is existentially closed in a model of an inductive theory is a model of this
theory. -/
theorem qelm_ec_model {T : L.Theory} (hT : CpctIsInductiveTheory T) {M N : Type (max u v)}
    [L.Structure M] [L.Structure N] [Nonempty M] {f : M ↪[L] N} (h : QelmIsECIn f)
    (hN : N ⊨ T) : M ⊨ T := by
  obtain ⟨S, hS, he⟩ := hT
  have hne : Nonempty N := ‹Nonempty M›.map f
  have hNS : N ⊨ S := (he N).2 hN
  refine (he M).1 ((Theory.model_iff _).2 fun σ hσ => ?_)
  refine qelm_ec_forallExists h (hS σ hσ) default default ?_
  rw [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (f ∘ default) default]
  exact Theory.realize_sentence_of_mem S hσ

/-- A model complete theory is inductive, because a chain of its models is an elementary chain. -/
theorem QelmIsModelComplete.isInductive {T : L.Theory} (h : QelmIsModelComplete T) :
    CpctIsInductiveTheory T := by
  refine (qelm_inductive_iff T).2 fun K _ S _ hmono hU hS => ?_
  have hch : MstrIsElementaryChain S := fun i j hij => by
    obtain ⟨e, he⟩ := h.elementary (hS i) (hS j) (Substructure.inclusion (hmono hij.le))
    exact ⟨e, fun x => by rw [he]; rfl⟩
  let E : L.ElementarySubstructure K :=
    ⟨S 0, (mstr_elementary_chain.{u, v, max u v, 0, 0} hch hU).1 0⟩
  exact (E.subtype.theory_model_iff T).1 (hS 0)

/-! ### Model companions -/

/-- **Definition (Model companion).** Let `T` be an `L`-theory. A model companion of `T` is a model
complete `L`-theory `T'` with two properties. Each model of `T` is a substructure of a model of
`T'`. Each model of `T'` is a substructure of a model of `T`.

In Lean: the models belong to the universe of `L`. -/
@[book "def:qelm-model-companion"]
def QelmIsModelCompanion (T T' : L.Theory) : Prop :=
  QelmIsModelComplete T' ∧
    (∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∃ (N : Type (max u v)) (_ : L.Structure N), N ⊨ T' ∧ Nonempty (M ↪[L] N)) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T' →
      ∃ (N : Type (max u v)) (_ : L.Structure N), N ⊨ T ∧ Nonempty (M ↪[L] N)

/-- Between two models `M ⊆ M'` of a model complete theory, `M` is existentially closed. -/
theorem qelm_ec_between {T : L.Theory} (h : QelmIsModelComplete T) {M N M' : Type (max u v)}
    [L.Structure M] [L.Structure N] [L.Structure M'] [Nonempty M] (hM : M ⊨ T) (hM' : M' ⊨ T)
    (f : M ↪[L] N) (g : N ↪[L] M') : QelmIsECIn f := by
  obtain ⟨e, he⟩ := h M M' hM hM' (g.comp f)
  exact (qelm_ec_sandwich f).2 ⟨M', _, e, g, fun m => by rw [he]; rfl⟩

/-- One half of part 1 of the theorem on the companion. -/
theorem qelm_companion_unique {T T₁ T₂ : L.Theory} (h₁ : QelmIsModelCompanion T T₁)
    (h₂ : QelmIsModelCompanion T T₂) (M : Type (max u v)) [L.Structure M] [Nonempty M]
    (hM : M ⊨ T₁) : M ⊨ T₂ := by
  obtain ⟨A, _, hA, ⟨a⟩⟩ := h₁.2.2 M hM
  have _ : Nonempty A := ‹Nonempty M›.map a
  obtain ⟨B, _, hB, ⟨b⟩⟩ := h₂.2.1 A hA
  have _ : Nonempty B := ‹Nonempty A›.map b
  obtain ⟨C, _, hC, ⟨c⟩⟩ := h₂.2.2 B hB
  have _ : Nonempty C := ‹Nonempty B›.map c
  obtain ⟨D, _, hD, ⟨d⟩⟩ := h₁.2.1 C hC
  exact qelm_ec_model h₂.1.isInductive
    (qelm_ec_between h₁.1 hM hD (b.comp a) (d.comp c)) hB

/-- One half of part 2 of the theorem on the companion. -/
theorem qelm_companion_ec {T T' : L.Theory} (hT : CpctIsInductiveTheory T)
    (h : QelmIsModelCompanion T T') (M : Type (max u v)) [L.Structure M] [Nonempty M]
    (hM : M ⊨ T') : QelmIsExistentiallyClosed T M := by
  have key : ∀ (N : Type (max u v)) [L.Structure N], N ⊨ T → ∀ f : M ↪[L] N, QelmIsECIn f := by
    intro N _ hN f
    have _ : Nonempty N := ‹Nonempty M›.map f
    obtain ⟨M', _, hM', ⟨g⟩⟩ := h.2.1 N hN
    exact qelm_ec_between h.1 hM hM' f g
  obtain ⟨N, _, hN, ⟨f⟩⟩ := h.2.2 M hM
  exact ⟨qelm_ec_model hT (key N hN f) hN, key⟩

/-- **Theorem (Existence and uniqueness of the companion).** Let `T` be an `L`-theory.

1. Two model companions of `T` have the same models.
2. Let `T` be inductive. If `T'` is a model companion of `T`, then the models of `T'` are exactly
   the existentially closed models of `T`.
3. Let `T` be inductive. If a set `T'` of `L`-sentences has the existentially closed models of `T`
   as its models, then `T'` is a model companion of `T`.

In Lean: part 1 holds for the structures of all universes. In parts 2 and 3 the structures belong
to the universe of `L`. -/
@[book "thm:qelm-companion"]
theorem qelm_companion (T : L.Theory) :
    (∀ T₁ T₂ : L.Theory, QelmIsModelCompanion T T₁ → QelmIsModelCompanion T T₂ →
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂) ∧
    (CpctIsInductiveTheory T → ∀ T' : L.Theory, QelmIsModelCompanion T T' →
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
        M ⊨ T' ↔ QelmIsExistentiallyClosed T M) ∧
    (CpctIsInductiveTheory T → ∀ T' : L.Theory,
      (∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
        M ⊨ T' ↔ QelmIsExistentiallyClosed T M) → QelmIsModelCompanion T T') := by
  refine ⟨fun T₁ T₂ h₁ h₂ M _ _ => cpct_model_iff_of_small (fun N _ _ =>
    ⟨qelm_companion_unique h₁ h₂ N, qelm_companion_unique h₂ h₁ N⟩) M, ?_, ?_⟩
  · intro hT T' h M _ _
    refine ⟨qelm_companion_ec hT h M, fun hM => ?_⟩
    obtain ⟨M', _, hM', ⟨f⟩⟩ := h.2.1 M hM.1
    have _ : Nonempty M' := ‹Nonempty M›.map f
    exact qelm_ec_model h.1.isInductive (hM.2 M' (qelm_companion_ec hT h M' hM').1 f) hM'
  · intro hT T' h
    have hR := (qelm_robinson_test T').out 1 2
    refine ⟨hR.2 fun M N _ _ _ hM hN f => ?_, ?_, ?_⟩
    · have _ : Nonempty N := ‹Nonempty M›.map f
      exact ((h M).1 hM).2 N ((h N).1 hN).1 f
    · intro M _ _ hM
      obtain ⟨N, _, ⟨f⟩, hN, -⟩ := qelm_existentially_closed hT M hM
      have _ : Nonempty N := ‹Nonempty M›.map f
      exact ⟨N, _, (h N).2 hN, ⟨f⟩⟩
    · exact fun M _ _ hM => ⟨M, _, ((h M).1 hM).1, ⟨Embedding.refl L M⟩⟩

end Math3.F8
