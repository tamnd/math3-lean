/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch02Inductive

/-!
# F8 Chapter 2: two theories in two languages

This module proves the theorems on two languages with a common part, from Chapter 2 of the volume
F8.

* Elementary amalgamation, and one step between two languages.
* The joint consistency theorem of Robinson.
* The interpolation theorem of Craig, for sentences and for theories.
* The definability theorem of Beth.

Two languages `L₁` and `L₂` with the common part `L₀` are written as `L₀.sum A` and `L₀.sum B`:
`A` has the symbols of `L₁` that are not in `L₀`, and `B` those of `L₂` that are not in `L₀`. The
union of the two languages is `(L₀.sum A).sum B`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

universe u v u' v' u₁ v₁ w w' w''

/-! ### Elementary amalgamation -/

section Amalgamation

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- **Theorem (Elementary amalgamation).** Let `M` and `N` be `L`-structures and `A` a subset of
`M` and of `N`, such that `M ⊨ φ(a) ↔ N ⊨ φ(a)` for each `L`-formula `φ(x)` and each finite tuple
`a` in `A`. Then there are an elementary extension `K` of `N` and an elementary embedding
`g : M → K` with `g(a) = a` for all `a ∈ A`. In particular, this holds if `A` is the universe of a
common elementary substructure of `M` and `N`.

In Lean: `A` is a type with a map `p` into `M` and a map `q` into `N`, and `K` is an elementary
extension of `N` by the map `i`.

Partial: The last sentence, on a common elementary substructure, is left out here; it is
`cpct_amalgamation_substructure`. -/
@[book "thm:cpct-amalgamation"]
theorem cpct_amalgamation [Nonempty N] {A : Type w''} (p : A → M) (q : A → N)
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → A),
      φ.Realize (p ∘ a) ↔ φ.Realize (q ∘ a)) :
    ∃ (K : Type (max u v w w')) (_ : L.Structure K) (i : N ↪ₑ[L] K) (g : M ↪ₑ[L] K),
      ∀ a, g (p a) = i (q a) := by
  have heq : ∀ a b : A, p a = p b → q a = q b := by
    intro a b hab
    have h1 := (h 2 (Term.equal (Term.var 0) (Term.var 1)) ![a, b]).1
      (Formula.realize_equal.2 hab)
    exact Formula.realize_equal.1 h1
  choose r hr using fun y : Set.range p => y.2
  obtain ⟨K, iK, i, g, hg⟩ := mstr_extend_map (L := L) (f := q ∘ r) (A := Set.range p)
    fun n φ a => by
      have e : (fun l => (a l : M)) = p ∘ r ∘ a := funext fun l => (hr (a l)).symm
      rw [e]
      exact h n φ (r ∘ a)
  exact ⟨K, iK, i, g, fun a => (hg ⟨p a, a, rfl⟩).trans
    (congrArg i (heq _ _ (hr ⟨p a, a, rfl⟩)))⟩

/-- **Theorem (Elementary amalgamation).** The last sentence: the theorem holds if `A` is the
universe of a common elementary substructure of `M` and `N`.

In Lean: `P` is a structure with an elementary embedding `p` into `M` and an elementary embedding
`q` into `N`.

Partial: The theorem for each common subset `A` with the same true formulas is left out here; it is
`cpct_amalgamation`. -/
@[book "thm:cpct-amalgamation"]
theorem cpct_amalgamation_substructure [Nonempty N] {P : Type w''} [L.Structure P]
    (p : P ↪ₑ[L] M) (q : P ↪ₑ[L] N) :
    ∃ (K : Type (max u v w w')) (_ : L.Structure K) (i : N ↪ₑ[L] K) (g : M ↪ₑ[L] K),
      ∀ a, g (p a) = i (q a) :=
  cpct_amalgamation p q fun _ φ a => (p.map_formula φ a).trans (q.map_formula φ a).symm

/-- The inverse of an elementary embedding is a partial elementary map. -/
theorem cpct_partial_inverse (g : M ↪ₑ[L] N) :
    ∃ f : Set.range g → M, MstrIsPartialElementary L (Set.range g) f ∧
      ∀ m, f ⟨g m, m, rfl⟩ = m := by
  choose f hf using fun y : Set.range g => y.2
  refine ⟨f, fun n φ a => ?_, fun m => g.injective (hf ⟨g m, m, rfl⟩)⟩
  have e : (fun l => (a l : N)) = g ∘ f ∘ a := funext fun l => (hf (a l)).symm
  rw [e]
  exact g.map_formula φ (f ∘ a)

end Amalgamation

/-! ### One step between two languages -/

section Step

variable {L₀ : Language.{u, v}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u', v'}}
  {M : Type w} {N : Type w'}

/-- One step between two languages, when only the reduct of `M` to `L₀` is given. -/
theorem cpct_step (φ : L₀ →ᴸ L₂) [L₀.Structure M] [L₂.Structure N] [L₀.Structure N]
    [φ.IsExpansionOn N] [Nonempty N] {A : Set M} {f : A → N}
    (h : MstrIsPartialElementary L₀ A f) :
    ∃ (K : Type (max u' v' w w')) (_ : L₂.Structure K) (_ : L₀.Structure K)
      (_ : φ.IsExpansionOn K) (i : N ↪ₑ[L₂] K) (g : M ↪ₑ[L₀] K), ∀ a : A, g a = i (f a) := by
  classical
  let d : M → N ⊕ M := fun m => if hm : m ∈ A then Sum.inl (f ⟨m, hm⟩) else Sum.inr m
  have hd1 : ∀ (m : M) (hm : m ∈ A), d m = Sum.inl (f ⟨m, hm⟩) := fun m hm => dite_eq_left hm
  have hd2 : ∀ m : M, m ∉ A → d m = Sum.inr m := fun m hm => dite_eq_right hm
  let Γ₁ : Set (L₂.Formula (N ⊕ M)) :=
    {θ | ∃ ψ : L₂.Formula N, ψ.Realize (id : N → N) ∧ θ = ψ.relabel Sum.inl}
  let Γ₂ : Set (L₂.Formula (N ⊕ M)) :=
    {θ | ∃ ψ : L₀.Formula M, ψ.Realize (id : M → M) ∧ θ = (φ.onFormula ψ).relabel d}
  have hfin : ∀ Γ₀ : Set (L₂.Formula (N ⊕ M)), Γ₀ ⊆ Γ₁ ∪ Γ₂ → Γ₀.Finite →
      ∃ (P : Type w') (_ : L₂.Structure P) (_ : Nonempty P) (x : N ⊕ M → P),
        P ⊨ (∅ : L₂.Theory) ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
    intro Γ₀ hΓ₀ hf
    let ι := {θ : L₂.Formula (N ⊕ M) // θ ∈ Γ₀ ∧ θ ∈ Γ₂}
    have hΓf : Finite Γ₀ := hf.to_subtype
    have hι : Finite ι := Finite.of_injective (fun c : ι => (⟨c.1, c.2.1⟩ : Γ₀))
      fun c d hcd => Subtype.ext (Subtype.mk.inj hcd)
    have hc : ∀ c : ι, ∃ ψ : L₀.Formula M, ψ.Realize (id : M → M) ∧
        c.1 = (φ.onFormula ψ).relabel d := fun c => c.2.2
    choose ψ hψ e using hc
    obtain ⟨b, hb, hbψ⟩ := mstr_extend_formula h (Formula.iInf ψ) (Formula.realize_iInf.2 hψ)
    have hbd : Sum.elim (id : N → N) b ∘ d = b := by
      funext m
      change Sum.elim (id : N → N) b (d m) = b m
      by_cases hm : m ∈ A
      · rw [hd1 m hm]
        exact (hb ⟨m, hm⟩).symm
      · rw [hd2 m hm]
        rfl
    refine ⟨N, inferInstance, inferInstance, Sum.elim id b, inferInstance, fun θ hθ => ?_⟩
    rcases hΓ₀ hθ with ⟨χ, hχ, rfl⟩ | h1
    · exact Formula.realize_relabel.2 hχ
    · have h2 := (φ.realize_onFormula _).2 (Formula.realize_iInf.1 hbψ ⟨θ, hθ, h1⟩)
      have h3 : ((φ.onFormula (ψ ⟨θ, hθ, h1⟩)).relabel d).Realize
          (Sum.elim (id : N → N) b) := by
        refine Formula.realize_relabel.2 ?_
        rw [hbd]
        exact h2
      exact (iff_of_eq (congrArg (fun χ : L₂.Formula (N ⊕ M) =>
        χ.Realize (Sum.elim (id : N → N) b)) (e ⟨θ, hθ, h1⟩))).2 h3
  obtain ⟨K, iK, _, x, -, hx⟩ := cpct_compactness (∅ : L₂.Theory) _ hfin
  let k₀ : L₀.Structure K := φ.reduct K
  have hexp : φ.IsExpansionOn K := φ.isExpansionOn_reduct K
  have h1 : ∀ ψ : L₂.Formula N, ψ.Realize (id : N → N) →
      ψ.Realize (fun n : N => x (Sum.inl n)) := fun ψ hψ =>
    Formula.realize_relabel.1 (hx _ (Or.inl ⟨ψ, hψ, rfl⟩))
  have h2 : ∀ ψ : L₀.Formula M, ψ.Realize (id : M → M) →
      ψ.Realize (fun m : M => x (d m)) := fun ψ hψ =>
    (φ.realize_onFormula ψ).1 (Formula.realize_relabel.1 (hx _ (Or.inr ⟨ψ, hψ, rfl⟩)))
  exact ⟨K, iK, k₀, hexp, ⟨_, mstr_elementary_of_true h1⟩, ⟨_, mstr_elementary_of_true h2⟩,
    fun a => congrArg x (hd1 a a.2)⟩

/-- **Lemma (One step between two languages).** Let `M` be an `L₁`-structure and `N` an
`L₂`-structure. Let `A ⊆ M`, and let `f : A → N` be a partial elementary map between the reducts
to `L₀`. Then there are an elementary extension `N'` of `N`, in the language `L₂`, and an
`L₀`-elementary map `g : M → N'` that extends `f`.

In Lean: `L₀` has the maps `φ₁` and `φ₂` into the two languages, and the `L₀`-structures on `M`,
`N` and `N'` are the reducts: this is the meaning of `IsExpansionOn`. -/
@[book "lem:cpct-two-languages"]
theorem cpct_two_languages (φ₁ : L₀ →ᴸ L₁) (φ₂ : L₀ →ᴸ L₂) [L₁.Structure M] [L₀.Structure M]
    [φ₁.IsExpansionOn M] [L₂.Structure N] [L₀.Structure N] [φ₂.IsExpansionOn N] [Nonempty N]
    {A : Set M} {f : A → N} (h : MstrIsPartialElementary L₀ A f) :
    ∃ (N' : Type (max u' v' w w')) (_ : L₂.Structure N') (_ : L₀.Structure N')
      (_ : φ₂.IsExpansionOn N') (i : N ↪ₑ[L₂] N') (g : M ↪ₑ[L₀] N'), ∀ a : A, g a = i (f a) :=
  cpct_step φ₂ h

/-- An elementary embedding for the larger language is one for the smaller language. -/
def cpctReduct (φ : L₀ →ᴸ L₂) [L₀.Structure M] [L₂.Structure M] [φ.IsExpansionOn M]
    [L₀.Structure N] [L₂.Structure N] [φ.IsExpansionOn N] (i : M ↪ₑ[L₂] N) : M ↪ₑ[L₀] N :=
  ⟨i, fun _ ψ x => (φ.realize_onFormula ψ).symm.trans
    ((i.map_formula (φ.onFormula ψ) x).trans (φ.realize_onFormula ψ))⟩

end Step

/-! ### A common model for two languages -/

section Joint

variable {L₀ L₁ L₂ : Language.{u, v}} (φ₁ : L₀ →ᴸ L₁) (φ₂ : L₀ →ᴸ L₂)

/-- One stage of the construction: an `L₁`-structure `M`, an `L₂`-structure `N`, and an
`L₀`-elementary embedding of `M` into `N`. -/
structure CpctStage where
  /-- The `L₁`-structure. -/
  M : Type (max u v)
  /-- The `L₂`-structure. -/
  N : Type (max u v)
  /-- The structure on `M`. -/
  m₁ : L₁.Structure M
  /-- The reduct of `M`. -/
  m₀ : L₀.Structure M
  /-- The structure on `N`. -/
  n₂ : L₂.Structure N
  /-- The reduct of `N`. -/
  n₀ : L₀.Structure N
  hm : φ₁.IsExpansionOn M
  hn : φ₂.IsExpansionOn N
  ne : Nonempty M
  /-- The embedding. -/
  g : M ↪ₑ[L₀] N

attribute [instance] CpctStage.m₁ CpctStage.m₀ CpctStage.n₂ CpctStage.n₀ CpctStage.hm
  CpctStage.hn CpctStage.ne

/-- The next stage. -/
theorem cpct_stage_next (s : CpctStage φ₁ φ₂) :
    ∃ (t : CpctStage φ₁ φ₂) (i : s.M ↪ₑ[L₁] t.M) (h : s.N ↪ₑ[L₀] t.M) (j : s.N ↪ₑ[L₂] t.N),
      (∀ m, h (s.g m) = i m) ∧ ∀ n, t.g (h n) = j n := by
  obtain ⟨f, hf, hfg⟩ := cpct_partial_inverse s.g
  obtain ⟨P, p₁, p₀, hp, i, h, hi⟩ := cpct_step φ₁ hf
  obtain ⟨f', hf', hfh⟩ := cpct_partial_inverse h
  have hneN : Nonempty s.N := s.ne.map s.g
  obtain ⟨Q, q₂, q₀, hq, j, g, hj⟩ := cpct_step φ₂ hf'
  exact ⟨⟨P, Q, p₁, p₀, q₂, q₀, hp, hq, s.ne.map i, g⟩, i, h, j,
    fun m => (hi ⟨s.g m, m, rfl⟩).trans (congrArg i (hfg m)),
    fun n => (hj ⟨h n, n, rfl⟩).trans (congrArg j (hfh n))⟩

variable {φ₁ φ₂}

/-- The limit of a sequence of stages carries both structures. -/
theorem cpct_joint_limit (s : ℕ → CpctStage φ₁ φ₂)
    (i : ∀ n, (s n).M ↪ₑ[L₁] (s (n + 1)).M) (h : ∀ n, (s n).N ↪ₑ[L₀] (s (n + 1)).M)
    (j : ∀ n, (s n).N ↪ₑ[L₂] (s (n + 1)).N) (hi : ∀ n m, h n ((s n).g m) = i n m)
    (hj : ∀ n y, (s (n + 1)).g (h n y) = j n y) :
    ∃ (K : Type (max u v)) (_ : L₀.Structure K) (_ : L₁.Structure K) (_ : L₂.Structure K),
      φ₁.IsExpansionOn K ∧ φ₂.IsExpansionOn K ∧ Nonempty ((s 0).M ↪ₑ[L₁] K) ∧
        Nonempty ((s 0).N ↪ₑ[L₂] K) := by
  obtain ⟨K₁, iK₁, I, hI, hK₁⟩ := cpct_limit (L := L₁) (fun n => (s n).M) i
  obtain ⟨K₂, iK₂, J, hJ, hK₂⟩ := cpct_limit (L := L₂) (fun n => (s n).N) j
  have hg : ∀ n m, (s (n + 1)).g (i n m) = j n ((s n).g m) := fun n m =>
    (congrArg (s (n + 1)).g (hi n m)).symm.trans (hj n ((s n).g m))
  have up : ∀ n m : ℕ, n ≤ m → ∀ x : (s n).M, ∃ y : (s m).M,
      I m y = I n x ∧ J m ((s m).g y) = J n ((s n).g x) := by
    intro n m hnm x
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨x, rfl, rfl⟩
    | succ m _ ih =>
      obtain ⟨y, h1, h2⟩ := ih
      exact ⟨i m y, (hI m y).trans h1,
        (congrArg (J (m + 1)) (hg m y)).trans ((hJ m _).trans h2)⟩
  have single : ∀ k : K₁, ∃ l : K₂, ∃ (n : ℕ) (x : (s n).M),
      I n x = k ∧ J n ((s n).g x) = l := fun k => by
    obtain ⟨n, x, hx⟩ := hK₁ k
    exact ⟨_, n, x, hx, rfl⟩
  choose F hF using single
  have hFI : ∀ n x, F (I n x) = J n ((s n).g x) := by
    intro n x
    obtain ⟨m, y, h1, h2⟩ := hF (I n x)
    obtain ⟨x', h3, h4⟩ := up n (max n m) (le_max_left _ _) x
    obtain ⟨y', h5, h6⟩ := up m (max n m) (le_max_right _ _) y
    have e : y' = x' := (I _).injective (h5.trans (h1.trans h3.symm))
    rw [← h2, ← h6, e, h4]
  have inj : Function.Injective F := by
    intro k k' e
    obtain ⟨n, x, rfl⟩ := hK₁ k
    obtain ⟨m, y, rfl⟩ := hK₁ k'
    obtain ⟨x', h3, h4⟩ := up n (max n m) (le_max_left _ _) x
    obtain ⟨y', h5, h6⟩ := up m (max n m) (le_max_right _ _) y
    rw [hFI, hFI, ← h4, ← h6] at e
    have e' : x' = y' := (s _).g.injective ((J _).injective e)
    rw [← h3, ← h5, e']
  have surj : Function.Surjective F := by
    intro l
    obtain ⟨n, y, rfl⟩ := hK₂ l
    exact ⟨I (n + 1) (h n y), by rw [hFI, hj, hJ]⟩
  have tuple : ∀ {k : ℕ} (xs : Fin k → K₁), ∃ (n : ℕ) (x : Fin k → (s n).M),
      I n ∘ x = xs := by
    intro k xs
    choose n x hx using fun l => hK₁ (xs l)
    have hm : ∀ l, n l ≤ Finset.univ.sup n := fun l => Finset.le_sup (Finset.mem_univ l)
    choose y hy using fun l => (up (n l) _ (hm l) (x l)).imp fun _ h => h.1
    exact ⟨_, y, funext fun l => (hy l).trans (hx l)⟩
  let k₀ : L₀.Structure K₁ := φ₁.reduct K₁
  have e₁ : φ₁.IsExpansionOn K₁ := φ₁.isExpansionOn_reduct K₁
  let l₀ : L₀.Structure K₂ := φ₂.reduct K₂
  have e₂ : φ₂.IsExpansionOn K₂ := φ₂.isExpansionOn_reduct K₂
  have hcomp : ∀ {k : ℕ} (n : ℕ) (x : Fin k → (s n).M),
      F ∘ I n ∘ x = J n ∘ (s n).g ∘ x := fun n x => funext fun l => hFI n (x l)
  have hfun : ∀ {k : ℕ} (f : L₀.Functions k) (xs : Fin k → K₁),
      F (Structure.funMap f xs) = Structure.funMap f (F ∘ xs) := by
    intro k f xs
    obtain ⟨n, x, rfl⟩ := tuple xs
    calc F (Structure.funMap f (I n ∘ x)) = F (I n (Structure.funMap f x)) :=
          congrArg F ((cpctReduct φ₁ (I n)).map_fun f x).symm
      _ = J n ((s n).g (Structure.funMap f x)) := hFI n _
      _ = J n (Structure.funMap f ((s n).g ∘ x)) := congrArg (J n) ((s n).g.map_fun f x)
      _ = Structure.funMap f (J n ∘ (s n).g ∘ x) := (cpctReduct φ₂ (J n)).map_fun f _
      _ = Structure.funMap f (F ∘ I n ∘ x) := congrArg (Structure.funMap f) (hcomp n x).symm
  have hrel : ∀ {k : ℕ} (R : L₀.Relations k) (xs : Fin k → K₁),
      Structure.RelMap R (F ∘ xs) ↔ Structure.RelMap R xs := by
    intro k R xs
    obtain ⟨n, x, rfl⟩ := tuple xs
    rw [hcomp n x]
    exact ((cpctReduct φ₂ (J n)).map_rel R _).trans (((s n).g.map_rel R x).trans
      ((cpctReduct φ₁ (I n)).map_rel R x).symm)
  let E : K₁ ≃ K₂ := _root_.Equiv.ofBijective F ⟨inj, surj⟩
  have hE : ∀ {k : ℕ} (x : Fin k → K₂), F ∘ E.symm ∘ x = x := fun x =>
    funext fun l => E.apply_symm_apply (x l)
  let k₂ : L₂.Structure K₁ :=
    { funMap := fun f x => E.symm (Structure.funMap f (F ∘ x))
      RelMap := fun R x => Structure.RelMap R (F ∘ x) }
  let t : K₂ ≃[L₂] K₁ :=
    { E.symm with
      map_fun' := fun f x =>
        congrArg (fun y => E.symm (Structure.funMap f y)) (hE x).symm
      map_rel' := fun R x => iff_of_eq (congrArg (Structure.RelMap R) (hE x)) }
  refine ⟨K₁, k₀, iK₁, k₂, e₁, ⟨fun f x => ?_, fun R x => ?_⟩, ⟨I 0⟩,
    ⟨t.toElementaryEmbedding.comp (J 0)⟩⟩
  · change E.symm (Structure.funMap (φ₂.onFunction f) (F ∘ x)) = Structure.funMap f x
    rw [φ₂.map_onFunction, ← hfun]
    exact E.symm_apply_apply _
  · change Structure.RelMap (φ₂.onRelation R) (F ∘ x) = Structure.RelMap R x
    rw [φ₂.map_onRelation]
    exact propext (hrel R x)

/-- If an `L₁`-structure `M` and an `L₂`-structure `N` are elementarily equivalent for `L₀`, then
one structure carries elementary extensions of both, with the same reduct to `L₀`. -/
theorem cpct_joint {M N : Type (max u v)} [L₁.Structure M] [L₀.Structure M]
    [φ₁.IsExpansionOn M] [L₂.Structure N] [L₀.Structure N] [φ₂.IsExpansionOn N] [Nonempty M]
    [Nonempty N] (h : M ≅[L₀] N) :
    ∃ (K : Type (max u v)) (_ : L₀.Structure K) (_ : L₁.Structure K) (_ : L₂.Structure K),
      φ₁.IsExpansionOn K ∧ φ₂.IsExpansionOn K ∧ Nonempty (M ↪ₑ[L₁] K) ∧
        Nonempty (N ↪ₑ[L₂] K) := by
  obtain ⟨N', n₂, n₀, hn, j₀, g₀, -⟩ :=
    cpct_step φ₂ (mstr_empty_partial h fun a => (a.2 : False).elim)
  let s₀ : CpctStage φ₁ φ₂ :=
    ⟨M, N', inferInstance, inferInstance, n₂, n₀, inferInstance, hn, inferInstance, g₀⟩
  choose next i h' j hi hj using cpct_stage_next φ₁ φ₂
  let s : ℕ → CpctStage φ₁ φ₂ := fun n =>
    Nat.rec (motive := fun _ => CpctStage φ₁ φ₂) s₀ (fun _ t => next t) n
  obtain ⟨K, k₀, k₁, k₂, e₁, e₂, hM, ⟨J⟩⟩ := cpct_joint_limit s (fun n => i (s n))
    (fun n => h' (s n)) (fun n => j (s n)) (fun n => hi (s n)) fun n => hj (s n)
  exact ⟨K, k₀, k₁, k₂, e₁, e₂, hM, ⟨J.comp j₀⟩⟩

end Joint

/-! ### The joint consistency theorem -/

section Languages

variable (L₀ A B : Language.{u, v})

/-- The inclusion of `L₀` in `L₀ ∪ A`. -/
abbrev cpctBase : L₀ →ᴸ L₀.sum A := LHom.sumInl

/-- The inclusion of `L₀ ∪ A` in the union of the two languages. -/
abbrev cpctInLeft : L₀.sum A →ᴸ (L₀.sum A).sum B := LHom.sumInl

/-- The inclusion of `L₀ ∪ B` in the union of the two languages. -/
abbrev cpctInRight : L₀.sum B →ᴸ (L₀.sum A).sum B := LHom.sumMap LHom.sumInl (LHom.id B)

variable {L₀ A B}

/-- Two structures on one set, for `L₀ ∪ A` and for `L₀ ∪ B`, give a structure for the union. -/
@[instance_reducible]
def cpctUnionStructure {K : Type w} (k₁ : (L₀.sum A).Structure K)
    (k₂ : (L₀.sum B).Structure K) : ((L₀.sum A).sum B).Structure K where
  funMap := Sum.elim (fun f => k₁.funMap f) fun f => k₂.funMap (Sum.inr f)
  RelMap := Sum.elim (fun R => k₁.RelMap R) fun R => k₂.RelMap (Sum.inr R)

theorem cpct_union_left {K : Type w} (k₁ : (L₀.sum A).Structure K)
    (k₂ : (L₀.sum B).Structure K) :
    @LHom.IsExpansionOn _ _ (cpctInLeft L₀ A B) K k₁ (cpctUnionStructure k₁ k₂) :=
  @LHom.IsExpansionOn.mk _ _ (cpctInLeft L₀ A B) K k₁ (cpctUnionStructure k₁ k₂)
    (fun _ _ => rfl) fun _ _ => rfl

theorem cpct_union_right {K : Type w} [L₀.Structure K] (k₁ : (L₀.sum A).Structure K)
    (k₂ : (L₀.sum B).Structure K) (h₁ : (cpctBase L₀ A).IsExpansionOn K)
    (h₂ : (cpctBase L₀ B).IsExpansionOn K) :
    @LHom.IsExpansionOn _ _ (cpctInRight L₀ A B) K k₂ (cpctUnionStructure k₁ k₂) := by
  refine @LHom.IsExpansionOn.mk _ _ (cpctInRight L₀ A B) K k₂ (cpctUnionStructure k₁ k₂)
    (fun f x => ?_) fun R x => ?_
  · rcases f with f | f
    · exact (h₁.map_onFunction f x).trans (h₂.map_onFunction f x).symm
    · rfl
  · rcases R with R | R
    · exact (h₁.map_onRelation R x).trans (h₂.map_onRelation R x).symm
    · rfl

/-- If a model of `T₁` and a model of `T₂` have the same true `L₀`-sentences, then `T₁ ∪ T₂` has a
model. -/
theorem cpct_joint_model {T₁ : (L₀.sum A).Theory} {T₂ : (L₀.sum B).Theory}
    {M N : Type (max u v)} [(L₀.sum A).Structure M] [(L₀.sum B).Structure N] [Nonempty M]
    [Nonempty N] (hM : M ⊨ T₁) (hN : N ⊨ T₂)
    (h : ∀ θ : L₀.Sentence, M ⊨ (cpctBase L₀ A).onSentence θ ↔
      N ⊨ (cpctBase L₀ B).onSentence θ) :
    ((cpctInLeft L₀ A B).onTheory T₁ ∪ (cpctInRight L₀ A B).onTheory T₂).IsSatisfiable := by
  let m₀ : L₀.Structure M := (cpctBase L₀ A).reduct M
  have hm : (cpctBase L₀ A).IsExpansionOn M := (cpctBase L₀ A).isExpansionOn_reduct M
  let n₀ : L₀.Structure N := (cpctBase L₀ B).reduct N
  have hn : (cpctBase L₀ B).IsExpansionOn N := (cpctBase L₀ B).isExpansionOn_reduct N
  have hMN : M ≅[L₀] N := elementarilyEquivalent_iff.2 fun θ =>
    (((cpctBase L₀ A).realize_onSentence M θ).symm.trans (h θ)).trans
      ((cpctBase L₀ B).realize_onSentence N θ)
  obtain ⟨K, k₀, k₁, k₂, e₁, e₂, ⟨i⟩, ⟨j⟩⟩ :=
    cpct_joint (φ₁ := cpctBase L₀ A) (φ₂ := cpctBase L₀ B) hMN
  have hK₁ : K ⊨ T₁ := (i.theory_model_iff T₁).1 hM
  have hK₂ : K ⊨ T₂ := (j.theory_model_iff T₂).1 hN
  have hneK : Nonempty K := ‹Nonempty M›.map i
  have a₁ := cpct_union_left k₁ k₂
  have a₂ := cpct_union_right k₁ k₂ e₁ e₂
  let k : ((L₀.sum A).sum B).Structure K := cpctUnionStructure k₁ k₂
  have hK : K ⊨ (cpctInLeft L₀ A B).onTheory T₁ ∪ (cpctInRight L₀ A B).onTheory T₂ :=
    Theory.model_union_iff.2 ⟨((cpctInLeft L₀ A B).onTheory_model T₁).2 hK₁,
      ((cpctInRight L₀ A B).onTheory_model T₂).2 hK₂⟩
  exact ⟨Theory.ModelType.of _ K⟩

/-- **Theorem (Robinson's joint consistency theorem).** Let `T₁` be an `L₁`-theory and `T₂` an
`L₂`-theory, and let each of them have a model. Let `T₀` be a complete theory in `L₀ = L₁ ∩ L₂`
with `T₁ ⊨ T₀` and `T₂ ⊨ T₀`. Then `T₁ ∪ T₂` has a model.

In Lean: `L₁ = L₀.sum A` and `L₂ = L₀.sum B`, so that `L₀` is the common part, and the two
theories are read in the union `(L₀.sum A).sum B` of the languages. -/
@[book "thm:cpct-robinson"]
theorem cpct_robinson {T₁ : (L₀.sum A).Theory} {T₂ : (L₀.sum B).Theory}
    (h₁ : T₁.IsSatisfiable) (h₂ : T₂.IsSatisfiable) {T₀ : L₀.Theory} (h₀ : T₀.IsComplete)
    (h₁₀ : ∀ θ ∈ T₀, T₁ ⊨ᵇ (cpctBase L₀ A).onSentence θ)
    (h₂₀ : ∀ θ ∈ T₀, T₂ ⊨ᵇ (cpctBase L₀ B).onSentence θ) :
    ((cpctInLeft L₀ A B).onTheory T₁ ∪ (cpctInRight L₀ A B).onTheory T₂).IsSatisfiable := by
  obtain ⟨M⟩ := h₁
  obtain ⟨N⟩ := h₂
  have key : ∀ (C : Language.{u, v}) (T : (L₀.sum C).Theory) (P : Theory.ModelType T)
      (_ : ∀ θ ∈ T₀, T ⊨ᵇ (cpctBase L₀ C).onSentence θ) (θ : L₀.Sentence),
      P ⊨ (cpctBase L₀ C).onSentence θ ↔ T₀ ⊨ᵇ θ := by
    intro C T P hT θ
    let p₀ : L₀.Structure P := (cpctBase L₀ C).reduct P
    have hp : (cpctBase L₀ C).IsExpansionOn P := (cpctBase L₀ C).isExpansionOn_reduct P
    have hP : P ⊨ T₀ := (Theory.model_iff T₀).2 fun η hη =>
      ((cpctBase L₀ C).realize_onSentence P η).1 ((hT η hη).realize_sentence P)
    exact ((cpctBase L₀ C).realize_onSentence P θ).trans (h₀.realize_sentence_iff θ P)
  exact cpct_joint_model M.is_model N.is_model fun θ =>
    (key A T₁ M h₁₀ θ).trans (key B T₂ N h₂₀ θ).symm

end Languages

/-! ### The interpolation theorem -/

section Interpolation

/-- Compactness for a set of sentences of a smaller language. -/
theorem cpct_sat_image {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L')
    (T : L'.Theory) (C : Set L.Sentence)
    (h : ∀ Γ₀ : Set L.Sentence, Γ₀ ⊆ C → Γ₀.Finite →
      ∃ (N : Type w') (_ : L'.Structure N) (_ : Nonempty N),
        N ⊨ T ∧ ∀ θ ∈ Γ₀, N ⊨ φ.onSentence θ) :
    ∃ (K : Type (max u' v')) (_ : L'.Structure K) (_ : Nonempty K),
      K ⊨ T ∧ ∀ θ ∈ C, K ⊨ φ.onSentence θ := by
  let Γ : Set (L'.Formula Empty) := φ.onSentence '' C
  have hfin : ∀ Γ₀ : Set (L'.Formula Empty), Γ₀ ⊆ Γ → Γ₀.Finite →
      ∃ (N : Type w') (_ : L'.Structure N) (_ : Nonempty N) (x : Empty → N),
        N ⊨ T ∧ ∀ ψ ∈ Γ₀, ψ.Realize x := by
    intro Γ₀ h₀ hf
    obtain ⟨t, ht, htf, e⟩ :=
      (Set.exists_subset_image_finite_and (p := fun s => s = Γ₀)).1 ⟨Γ₀, h₀, hf, rfl⟩
    have e' : φ.onSentence '' t = Γ₀ := e
    subst e'
    obtain ⟨N, iN, hN, hT, hr⟩ := h t ht htf
    exact ⟨N, iN, hN, default, hT, Set.forall_mem_image.2 hr⟩
  obtain ⟨K, iK, hK, x, hT, hx⟩ := cpct_compactness T Γ hfin
  refine ⟨K, iK, hK, hT, fun θ hθ => ?_⟩
  have h1 := hx _ (Set.mem_image_of_mem _ hθ)
  rw [Subsingleton.elim x default] at h1
  exact h1

/-- The conjunction of a finite set of sentences. -/
noncomputable def cpctConj {L : Language.{u, v}} (Γ : Set L.Sentence) [Finite Γ] : L.Sentence :=
  Formula.iInf fun c : Γ => (c.1 : L.Formula Empty)

theorem cpct_realize_conj {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L')
    (Γ : Set L.Sentence) [Finite Γ] {K : Type w} [L'.Structure K] :
    K ⊨ φ.onSentence (cpctConj Γ) ↔ ∀ θ ∈ Γ, K ⊨ φ.onSentence θ := by
  let k₀ : L.Structure K := φ.reduct K
  have hk : φ.IsExpansionOn K := φ.isExpansionOn_reduct K
  have h1 : K ⊨ cpctConj Γ ↔ ∀ c : Γ, K ⊨ (c.1 : L.Sentence) := Formula.realize_iInf
  refine (φ.realize_onSentence K _).trans (h1.trans ⟨fun h θ hθ => ?_, fun h c => ?_⟩)
  · exact (φ.realize_onSentence K θ).2 (h ⟨θ, hθ⟩)
  · exact (φ.realize_onSentence K c.1).1 (h c.1 c.2)

theorem cpct_realize_not {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L')
    (θ : L.Sentence) {K : Type w} [L'.Structure K] :
    K ⊨ φ.onSentence (Formula.not θ) ↔ ¬ K ⊨ φ.onSentence θ := by
  let k₀ : L.Structure K := φ.reduct K
  have hk : φ.IsExpansionOn K := φ.isExpansionOn_reduct K
  exact (φ.realize_onSentence K _).trans ((Sentence.realize_not K).trans
    (not_congr (φ.realize_onSentence K θ)).symm)

variable {L₀ A B : Language.{u, v}}

/-- The interpolation theorem for theories: if `T₁ ∪ T₂` has no model, then some sentence `θ` of
the common language follows from `T₁`, and `¬θ` follows from `T₂`. -/
theorem cpct_craig_theory (T₁ : (L₀.sum A).Theory) (T₂ : (L₀.sum B).Theory)
    (h : ¬ ((cpctInLeft L₀ A B).onTheory T₁ ∪
      (cpctInRight L₀ A B).onTheory T₂).IsSatisfiable) :
    ∃ θ : L₀.Sentence, T₁ ⊨ᵇ (cpctBase L₀ A).onSentence θ ∧
      T₂ ⊨ᵇ (cpctBase L₀ B).onSentence (Formula.not θ) := by
  by_contra hno
  have hno' : ∀ θ : L₀.Sentence, T₁ ⊨ᵇ (cpctBase L₀ A).onSentence θ →
      ¬ T₂ ⊨ᵇ (cpctBase L₀ B).onSentence (Formula.not θ) := fun θ h₁ h₂ => hno ⟨θ, h₁, h₂⟩
  obtain ⟨N, iN, hneN, hN, hC⟩ := cpct_sat_image.{u, v, u, v, max u v} (cpctBase L₀ B) T₂
    {θ | T₁ ⊨ᵇ (cpctBase L₀ A).onSentence θ} fun Γ₀ h₀ hf => by
      by_contra hbad
      have hfin : Finite Γ₀ := hf.to_subtype
      refine hno' (cpctConj Γ₀) (Theory.models_sentence_iff.2 fun M => ?_)
        (Theory.models_sentence_iff.2 fun M => ?_)
      · refine (cpct_realize_conj _ Γ₀).2 fun θ hθ => ?_
        have h1 : T₁ ⊨ᵇ (cpctBase L₀ A).onSentence θ := h₀ hθ
        exact h1.realize_sentence M
      · exact (cpct_realize_not _ _).2 fun hM =>
          hbad ⟨M, inferInstance, inferInstance, M.is_model, (cpct_realize_conj _ Γ₀).1 hM⟩
  obtain ⟨M, iM, hneM, hM, hD⟩ := cpct_sat_image.{u, v, u, v, max u v} (cpctBase L₀ A) T₁
    {θ | N ⊨ (cpctBase L₀ B).onSentence θ} fun Γ₀ h₀ hf => by
      by_contra hbad
      have hfin : Finite Γ₀ := hf.to_subtype
      have h1 : T₁ ⊨ᵇ (cpctBase L₀ A).onSentence (Formula.not (cpctConj Γ₀)) :=
        Theory.models_sentence_iff.2 fun M => (cpct_realize_not _ _).2 fun hM =>
          hbad ⟨M, inferInstance, inferInstance, M.is_model, (cpct_realize_conj _ Γ₀).1 hM⟩
      exact (cpct_realize_not _ _).1 (hC _ h1)
        ((cpct_realize_conj _ Γ₀).2 fun θ hθ => h₀ hθ)
  refine h (cpct_joint_model hM hN fun θ => ⟨fun h1 => ?_, fun h1 => hD θ h1⟩)
  by_contra h2
  exact (cpct_realize_not _ _).1 (hD _ ((cpct_realize_not _ _).2 h2)) h1

/-- **Theorem (Craig's interpolation theorem).** Let `σ` be an `L₁`-sentence and `τ` an
`L₂`-sentence with `σ ⊨ τ`. Then there is an interpolant `θ` in `L₁ ∩ L₂`.

In Lean: `L₁ = L₀.sum A` and `L₂ = L₀.sum B`, and `σ ⊨ τ` is read in the union of the languages.
The interpolant is a sentence `θ` of the common part `L₀` with `σ ⊨ θ` and `θ ⊨ τ`. -/
@[book "thm:cpct-craig"]
theorem cpct_craig (σ : (L₀.sum A).Sentence) (τ : (L₀.sum B).Sentence)
    (h : (∅ : ((L₀.sum A).sum B).Theory) ⊨ᵇ
      Formula.imp ((cpctInLeft L₀ A B).onSentence σ) ((cpctInRight L₀ A B).onSentence τ)) :
    ∃ θ : L₀.Sentence,
      (∅ : (L₀.sum A).Theory) ⊨ᵇ Formula.imp σ ((cpctBase L₀ A).onSentence θ) ∧
      (∅ : (L₀.sum B).Theory) ⊨ᵇ Formula.imp ((cpctBase L₀ B).onSentence θ) τ := by
  have hns : ¬ ((cpctInLeft L₀ A B).onTheory {σ} ∪
      (cpctInRight L₀ A B).onTheory {Formula.not τ}).IsSatisfiable := by
    rintro ⟨K⟩
    obtain ⟨h₁, h₂⟩ := Theory.model_union_iff.1 K.is_model
    have h3 : K ⊨ (cpctInLeft L₀ A B).onSentence σ :=
      Theory.realize_sentence_of_mem ((cpctInLeft L₀ A B).onTheory {σ})
        (Set.mem_image_of_mem _ (Set.mem_singleton σ))
    have h4 : K ⊨ (cpctInRight L₀ A B).onSentence (Formula.not τ) :=
      Theory.realize_sentence_of_mem ((cpctInRight L₀ A B).onTheory {Formula.not τ})
        (Set.mem_image_of_mem _ (Set.mem_singleton (Formula.not τ)))
    exact (cpct_realize_not _ _).1 h4 (Formula.realize_imp.1 (h.realize_sentence K) h3)
  obtain ⟨θ, h₁, h₂⟩ := cpct_craig_theory _ _ hns
  refine ⟨θ, Theory.models_sentence_iff.2 fun M => Formula.realize_imp.2 fun hσ => ?_,
    Theory.models_sentence_iff.2 fun N => Formula.realize_imp.2 fun hθ => ?_⟩
  · have hM : M ⊨ ({σ} : (L₀.sum A).Theory) := Theory.model_singleton_iff.2 hσ
    exact h₁.realize_sentence M
  · by_contra hτ
    have hN : N ⊨ ({Formula.not τ} : (L₀.sum B).Theory) :=
      Theory.model_singleton_iff.2 ((Sentence.realize_not N).2 hτ)
    exact (cpct_realize_not _ _).1 (h₂.realize_sentence N) hθ

end Interpolation

/-! ### Definitions of a new relation -/

section Beth

/-- The relation symbols of the language with one relation symbol `R` with `n` places. -/
inductive CpctPred (n : ℕ) : ℕ → Type v
  | R : CpctPred n n

/-- The language with one relation symbol `R` with `n` places. -/
def cpctPredLang (n : ℕ) : Language.{u, v} := ⟨fun _ => PEmpty.{u + 1}, CpctPred.{v} n⟩

variable {L : Language.{u, v}} {n : ℕ}

/-- The new symbol `R` in the language `L ∪ {R}`. -/
def cpctR (L : Language.{u, v}) (n : ℕ) : (L.sum (cpctPredLang.{u, v} n)).Relations n :=
  Sum.inr CpctPred.R

/-- **Definition (Explicit and implicit definitions).** An explicit definition of `R` in `T` is an
`L`-formula `φ(x)` with `T ⊨ ∀ x (R(x) ↔ φ(x))`.

In Lean: `T` is a theory in the language `L ∪ {R}`, written as `L.sum (cpctPredLang n)`. The
variables of `φ` are `x_0, …, x_{n-1}`, and `T ⊨ᵇ` takes all their values.

Partial: The implicit definition is left out here; it is `CpctIsImplicitDefinition`. -/
@[book "def:cpct-definitions"]
def CpctIsExplicitDefinition (T : (L.sum (cpctPredLang.{u, v} n)).Theory)
    (φ : L.Formula (Fin n)) : Prop :=
  T ⊨ᵇ ((cpctR L n).formula fun i => Term.var i).iff
    ((cpctBase L (cpctPredLang.{u, v} n)).onFormula φ)

/-- **Definition (Explicit and implicit definitions).** The theory `T` is an implicit definition
of `R` if each `L`-structure has at most one expansion to a model of `T`. We also say that `T`
defines `R` implicitly.

In Lean: two structures `S` and `S'` for `L ∪ {R}` on one set, with the same reduct to `L`, are
equal when both are models of `T`. The sets are those of one universe `w`; by `cpct_beth` and
`cpct_implicit_of_explicit` the universe of `L` is enough for all the others.

Partial: The explicit definition is left out here; it is `CpctIsExplicitDefinition`. -/
@[book "def:cpct-definitions"]
def CpctIsImplicitDefinition (T : (L.sum (cpctPredLang.{u, v} n)).Theory) : Prop :=
  ∀ (M : Type w) [Nonempty M] (S S' : (L.sum (cpctPredLang.{u, v} n)).Structure M),
    @LHom.reduct _ _ (cpctBase L (cpctPredLang.{u, v} n)) M S =
      @LHom.reduct _ _ (cpctBase L (cpctPredLang.{u, v} n)) M S' →
    @Theory.Model _ M S T → @Theory.Model _ M S' T → S = S'

/-- The truth of an `L`-formula depends only on the reduct to `L`. -/
theorem cpct_realize_reduct {L' : Language.{u', v'}} (φ : L →ᴸ L') {α : Type w'} {M : Type w}
    [L'.Structure M] (ψ : L.Formula α) (x : α → M) :
    (φ.onFormula ψ).Realize x ↔ @Formula.Realize L M (φ.reduct M) α ψ x := by
  let m₀ : L.Structure M := φ.reduct M
  have hm : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
  exact φ.realize_onFormula ψ

theorem cpct_reduct_model {L' : Language.{u', v'}} (φ : L →ᴸ L') {T : L.Theory} {M : Type w}
    [L'.Structure M] (h : M ⊨ φ.onTheory T) : @Theory.Model L M (φ.reduct M) T := by
  let m₀ : L.Structure M := φ.reduct M
  have hm : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
  exact (φ.onTheory_model T).1 h

theorem cpct_realize_explicit {T : (L.sum (cpctPredLang.{u, v} n)).Theory}
    {φ : L.Formula (Fin n)} (h : CpctIsExplicitDefinition T φ) {M : Type w} [Nonempty M]
    [S : (L.sum (cpctPredLang.{u, v} n)).Structure M] (hM : M ⊨ T) (x : Fin n → M) :
    S.RelMap (cpctR L n) x ↔ @Formula.Realize L M
      ((cpctBase L (cpctPredLang.{u, v} n)).reduct M) (Fin n) φ x := by
  have h1 := Formula.realize_iff.1 (h.realize_formula M (v := x))
  have h2 : ((cpctR L n).formula fun i => Term.var i).Realize x ↔ S.RelMap (cpctR L n) x :=
    Formula.realize_rel
  exact h2.symm.trans (h1.trans (cpct_realize_reduct _ φ x))

/-- If `R` has an explicit definition in `T`, then `T` defines `R` implicitly, for the structures
of each universe. -/
theorem cpct_implicit_of_explicit {T : (L.sum (cpctPredLang.{u, v} n)).Theory}
    {φ : L.Formula (Fin n)} (h : CpctIsExplicitDefinition T φ) :
    CpctIsImplicitDefinition.{u, v, w} T := by
  intro M _ S S' hred hS hS'
  have hR : ∀ x, S.RelMap (cpctR L n) x ↔ S'.RelMap (cpctR L n) x := fun x => by
    have h1 := @cpct_realize_explicit _ _ _ _ h M _ S hS x
    have h2 := @cpct_realize_explicit _ _ _ _ h M _ S' hS' x
    rw [hred] at h1
    exact h1.trans h2.symm
  refine Structure.ext ?_ ?_
  · funext k f x
    rcases f with f | f
    · exact congrArg (fun U : L.Structure M => U.funMap f x) hred
    · exact PEmpty.elim f
  · funext k r x
    rcases r with r | r
    · exact congrArg (fun U : L.Structure M => U.RelMap r x) hred
    · cases r
      exact propext (hR x)

variable (L n)

/-- The inclusion of `L ∪ {R}` in the language `L ∪ {R}` with new constants `c_0, …, c_{n-1}`. -/
abbrev cpctNameMap : L.sum (cpctPredLang.{u, v} n) →ᴸ
    (L[[Fin n]]).sum (cpctPredLang.{u, v} n) :=
  LHom.sumMap (L.lhomWithConstants (Fin n)) (LHom.id _)

/-- The sentence `R(c_0, …, c_{n-1})`. -/
def cpctRc : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Sentence :=
  Relations.formula (L := (L[[Fin n]]).sum (cpctPredLang.{u, v} n)) (Sum.inr CpctPred.R)
    fun i => Constants.term (Sum.inl (L.con i))

variable {L n}

/-- The expansion of a structure for `L ∪ {R}` by the values `x_i` of the constants `c_i`. -/
@[instance_reducible]
def cpctNamed {M : Type w} (S : (L.sum (cpctPredLang.{u, v} n)).Structure M) (x : Fin n → M) :
    ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Structure M where
  funMap := Sum.elim (Sum.elim (fun f => S.funMap (Sum.inl f))
    fun f => (constantsOn.structure x).funMap f) fun f => S.funMap (Sum.inr f)
  RelMap := Sum.elim (Sum.elim (fun r => S.RelMap (Sum.inl r))
    fun r => (constantsOn.structure x).RelMap r) fun r => S.RelMap (Sum.inr r)

theorem cpct_named_expansion {M : Type w} (S : (L.sum (cpctPredLang.{u, v} n)).Structure M)
    (x : Fin n → M) :
    @LHom.IsExpansionOn _ _ (cpctNameMap L n) M S (cpctNamed S x) := by
  refine @LHom.IsExpansionOn.mk _ _ (cpctNameMap L n) M S (cpctNamed S x)
    (fun f y => ?_) fun r y => ?_
  · rcases f with f | f <;> rfl
  · rcases r with r | r <;> rfl

theorem cpct_realize_Rc {K : Type w}
    [U : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Structure K] :
    K ⊨ cpctRc L n ↔
      U.RelMap (Sum.inr CpctPred.R) fun i : Fin n => U.funMap (Sum.inl (L.con i)) default := by
  refine Formula.realize_rel.trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
  exact congrArg (U.funMap (Sum.inl (L.con i))) (Subsingleton.elim _ _)

/-- A sentence with the new constants, read as a formula at the values of the constants. -/
theorem cpct_named_realize {M : Type w} (S : (L.sum (cpctPredLang.{u, v} n)).Structure M)
    (x : Fin n → M) (θ : L[[Fin n]].Sentence) :
    @Sentence.Realize _ M (cpctNamed S x)
      ((cpctBase L[[Fin n]] (cpctPredLang.{u, v} n)).onSentence θ) ↔
    @Formula.Realize L M (@LHom.reduct _ _ (cpctBase L (cpctPredLang.{u, v} n)) M S) (Fin n)
      (Formula.equivSentence.symm θ) x := by
  let l : L.Structure M := @LHom.reduct _ _ (cpctBase L (cpctPredLang.{u, v} n)) M S
  let W : L[[Fin n]].Structure M :=
    @Language.withConstantsStructure L M l (Fin n) (constantsOn.structure x)
  let U : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Structure M := cpctNamed S x
  have hexp : (cpctBase L[[Fin n]] (cpctPredLang.{u, v} n)).IsExpansionOn M := by
    refine ⟨fun f y => ?_, fun r y => ?_⟩
    · rcases f with f | f <;> rfl
    · rcases r with r | r <;> rfl
  exact ((cpctBase L[[Fin n]] (cpctPredLang.{u, v} n)).realize_onSentence M θ).trans
    (Formula.realize_equivSentence_symm M θ x).symm

theorem cpct_named_model {T : (L.sum (cpctPredLang.{u, v} n)).Theory} {M : Type w}
    (S : (L.sum (cpctPredLang.{u, v} n)).Structure M) (hM : M ⊨ T) (x : Fin n → M)
    {χ : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Sentence}
    (hχ : @Sentence.Realize _ M (cpctNamed S x) χ) :
    @Theory.Model _ M (cpctNamed S x) (insert χ ((cpctNameMap L n).onTheory T)) := by
  have hexp := cpct_named_expansion S x
  let U : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Structure M := cpctNamed S x
  exact Theory.model_insert_iff.2 ⟨hχ, ((cpctNameMap L n).onTheory_model T).2 hM⟩

/-- When `T` defines `R` implicitly, two copies of `T` with one reduct to `L` cannot differ in
the truth of `R(c)`. -/
theorem cpct_implicit_unsat {T : (L.sum (cpctPredLang.{u, v} n)).Theory}
    (h : CpctIsImplicitDefinition.{u, v, max u v} T) :
    ¬ ((cpctInLeft L[[Fin n]] (cpctPredLang.{u, v} n) (cpctPredLang.{u, v} n)).onTheory
        (insert (cpctRc L n) ((cpctNameMap L n).onTheory T)) ∪
      (cpctInRight L[[Fin n]] (cpctPredLang.{u, v} n) (cpctPredLang.{u, v} n)).onTheory
        (insert (Formula.not (cpctRc L n)) ((cpctNameMap L n).onTheory T))).IsSatisfiable := by
  rintro ⟨K⟩
  obtain ⟨h₁, h₂⟩ := Theory.model_union_iff.1 K.is_model
  let U₁ := (cpctInLeft L[[Fin n]] (cpctPredLang.{u, v} n) (cpctPredLang.{u, v} n)).reduct K
  let U₂ := (cpctInRight L[[Fin n]] (cpctPredLang.{u, v} n) (cpctPredLang.{u, v} n)).reduct K
  have m₁ := (@Theory.model_insert_iff _ K U₁ _ _).1 (cpct_reduct_model _ h₁)
  have m₂ := (@Theory.model_insert_iff _ K U₂ _ _).1 (cpct_reduct_model _ h₂)
  have r₁ := (@cpct_realize_Rc L n K U₁).1 m₁.1
  have r₂ := fun hR => (@Sentence.realize_not _ K U₂ _).1 m₂.1 ((@cpct_realize_Rc L n K U₂).2 hR)
  have e := h K (@LHom.reduct _ _ (cpctNameMap L n) K U₁)
    (@LHom.reduct _ _ (cpctNameMap L n) K U₂) rfl
    (@cpct_reduct_model _ _ (cpctNameMap L n) T K U₁ m₁.2)
    (@cpct_reduct_model _ _ (cpctNameMap L n) T K U₂ m₂.2)
  have e' := congrArg (fun S : (L.sum (cpctPredLang.{u, v} n)).Structure K =>
    S.RelMap (cpctR L n) fun i : Fin n => U₁.funMap (Sum.inl (L.con i)) default) e
  exact r₂ (e'.mp r₁)

/-- **Theorem (Beth's definability theorem).** `T` defines `R` implicitly if and only if `R` has
an explicit definition in `T`.

In Lean: the definition of an implicit definition is used for the structures in the universe of
the language `L`; by `cpct_implicit_of_explicit` it then holds in every universe. -/
@[book "thm:cpct-beth"]
theorem cpct_beth (T : (L.sum (cpctPredLang.{u, v} n)).Theory) :
    CpctIsImplicitDefinition.{u, v, max u v} T ↔
      ∃ φ : L.Formula (Fin n), CpctIsExplicitDefinition T φ := by
  refine ⟨fun h => ?_, fun ⟨φ, h⟩ => cpct_implicit_of_explicit h⟩
  obtain ⟨θ, h₁, h₂⟩ := cpct_craig_theory _ _ (cpct_implicit_unsat h)
  refine ⟨Formula.equivSentence.symm θ, Theory.models_formula_iff.2 fun M x =>
    Formula.realize_iff.2 (Formula.realize_rel.trans ?_)⟩
  let S : (L.sum (cpctPredLang.{u, v} n)).Structure M := inferInstance
  let U : ((L[[Fin n]]).sum (cpctPredLang.{u, v} n)).Structure M := cpctNamed S x
  have hRc : M ⊨ cpctRc L n ↔ S.RelMap (cpctR L n) x := cpct_realize_Rc
  have hθ : M ⊨ (cpctBase L[[Fin n]] (cpctPredLang.{u, v} n)).onSentence θ ↔
      ((cpctBase L (cpctPredLang.{u, v} n)).onFormula
        (Formula.equivSentence.symm θ)).Realize x :=
    (cpct_named_realize S x θ).trans (cpct_realize_reduct _ _ x).symm
  refine ⟨fun hR => hθ.1 ?_, fun hφ => ?_⟩
  · have hU : M ⊨ insert (cpctRc L n) ((cpctNameMap L n).onTheory T) :=
      cpct_named_model S M.is_model x (hRc.2 hR)
    exact h₁.realize_sentence M
  · by_contra hR
    have hU : M ⊨ insert (Formula.not (cpctRc L n)) ((cpctNameMap L n).onTheory T) :=
      cpct_named_model S M.is_model x ((Sentence.realize_not M).2 fun h => hR (hRc.1 h))
    exact (cpct_realize_not _ _).1 (h₂.realize_sentence M) (hθ.2 hφ)

end Beth

end Math3.F8
