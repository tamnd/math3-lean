/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.ModelTheory.Complexity
import Math3.F8.Ch02Universal
import Math3.F8.Ch09Axioms

/-!
# F8 Chapter 9: the theory of a limit

This module ties Section 9.5 of the volume F8. For a finite language of relations, the Fraïssé limit
of a class `K` has the theory `T_K`. This theory is complete, it has one countable model up to
isomorphism, and it eliminates quantifiers.

The proofs of the parts 3 and 4 use a back and forth. Two families in two models are the same if
they have the same equations and the same relations. A new element on one side has a partner on the
other side, so the two families satisfy the same formulas.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

universe u v w w'

variable {L : Language.{u, v}} [L.IsRelational]

/-! ### Structures on `Fin n` -/

section Members

variable {K : Set (Bundled.{w} L.Structure)}

/-- The structure of `n ≥ 1` different elements of `N` is in `K` if the age of `N` is in `K`. -/
theorem frai_pull_mem {N : Type w} [L.Structure N] (hN : fraiAge L N ⊆ K) {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → N} (ha : Function.Injective a) : fraiPull L a ∈ fraiOn K n := by
  let A : L.Structure (ULift.{w} (Fin n)) := fraiPull L (a ∘ ULift.down)
  have h2 : Nonempty (ULift.{w} (Fin n)) := ⟨ULift.up ⟨0, hn⟩⟩
  have f : ULift.{w} (Fin n) ↪[L] N :=
    { toFun := a ∘ ULift.down
      inj' := ha.comp ULift.down_injective
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun _ _ => Iff.rfl }
  exact ⟨⟨ULift.{w} (Fin n), A⟩, hN ⟨h2, Structure.FG.of_finite, ⟨f⟩⟩, Equiv.ulift.symm, rfl⟩

omit [L.IsRelational] in
/-- The age of a member of a hereditary class is in the class. -/
theorem frai_age_member (hK : FraiPieces K) (hh : FraiHereditary K) {D : Bundled.{w} L.Structure}
    (hD : D ∈ K) : fraiAge L D ⊆ K := by
  rintro A ⟨h1, h2, ⟨f⟩⟩
  exact frai_mem_of_embedding hK hh h1 h2 hD f

/-- A member of `K` on `Fin (n + 1)` has a member of `K` on `Fin n` for `n ≥ 1`. -/
theorem frai_on_castSucc (hK : FraiPieces K) (hh : FraiHereditary K) {n : ℕ} (hn : 1 ≤ n)
    {S : L.Structure (Fin (n + 1))} (hS : S ∈ fraiOn K (n + 1)) :
    @fraiPull L _ (Fin n) (Fin (n + 1)) S Fin.castSucc ∈ fraiOn K n := by
  obtain ⟨D, hD, e, rfl⟩ := hS
  exact frai_pull_mem (frai_age_member hK hh hD) hn (a := e ∘ Fin.castSucc)
    (e.injective.comp (Fin.castSucc_injective n))

/-! ### The extension property of the models -/

variable {N : Type w'} [L.Structure N]

/-- The extension property for several new elements. -/
theorem frai_model_extend (hK : FraiPieces K) (hh : FraiHereditary K) (h : FraiModel K N) {n : ℕ}
    (hn : 1 ≤ n) {a : Fin n → N} (ha : Function.Injective a) : ∀ (m : ℕ),
      ∀ S ∈ fraiOn K (n + m), @fraiPull L _ (Fin n) (Fin (n + m)) S (Fin.castAdd m) = fraiPull L a →
        ∃ c : Fin (n + m) → N, Function.Injective c ∧ fraiPull L c = S ∧
          ∀ i, c (Fin.castAdd m i) = a i := by
  intro m
  induction m with
  | zero =>
    intro S _ hS
    exact ⟨a, ha, hS.symm.trans (frai_pull_eq.2 fun r x => Iff.rfl), fun i => rfl⟩
  | succ m ih =>
    intro S hS hSa
    obtain ⟨c, hc, hcS, hca⟩ := ih _ (frai_on_castSucc hK hh (by omega) hS) hSa
    obtain ⟨y, hy, hyS⟩ := h.ext (n + m) (by omega) c hc S hS hcS.symm
    refine ⟨Fin.snoc c y, hy, hyS, fun i => ?_⟩
    rw [← hca i]
    exact Fin.snoc_castSucc (α := fun _ => N) y c (Fin.castAdd m i)

/-- A model of `T_K` has the extension property for `K`. -/
theorem frai_model_extends (hK : FraiPieces K) (hh : FraiHereditary K) (h : FraiModel K N) :
    FraiExtends K N := by
  classical
  intro B hB S hS f
  have hfin : Finite B := Structure.fg_iff_finite.1 (hK.fg B hB)
  have hne : Nonempty S := hK.nonempty _ hS
  obtain ⟨n, ⟨e₁⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨m, ⟨e₂⟩⟩ := Finite.exists_equiv_fin {x : B // ¬ x ∈ S}
  have hn : 1 ≤ n := by
    obtain ⟨x⟩ := hne
    exact Nat.one_le_of_lt (e₁ x).2
  let e : Fin (n + m) ≃ B := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e₁.symm e₂.symm).trans (Equiv.sumCompl fun x : B => x ∈ S))
  have he : ∀ i, e (Fin.castAdd m i) = (e₁.symm i : B) := by
    intro i
    simp [e]
  have h1 : (e ∘ Fin.castAdd m : Fin n → B) = S.subtype ∘ e₁.symm := funext he
  obtain ⟨c, hc, hcS, hca⟩ := frai_model_extend hK hh h hn (a := f ∘ e₁.symm)
    (f.injective.comp e₁.symm.injective) m (fraiPull L e) ⟨B, hB, e, rfl⟩ (by
      change fraiPull L (e ∘ Fin.castAdd m) = _
      rw [h1, frai_pull_embedding, frai_pull_embedding])
  refine ⟨fraiEmbOf e c hc hcS, Embedding.ext fun x => ?_⟩
  have h2 := frai_embOf_apply e c hc hcS (Fin.castAdd m (e₁ x))
  rw [he, e₁.symm_apply_apply, hca] at h2
  change _ = f (e₁.symm (e₁ x)) at h2
  rw [e₁.symm_apply_apply] at h2
  exact h2

/-- One element of a model of `T_K` is a member of `K`. -/
theorem frai_model_point (h : FraiModel K N) (c : N) : ∃ D ∈ K, ∃ (e : Fin 1 ≃ D) (g : D ↪[L] N),
    ∀ i, g (e i) = c := by
  have hc : Function.Injective fun _ : Fin 1 => c := fun i j _ => Subsingleton.elim i j
  obtain ⟨D, hD, e, he⟩ := h.age 1 le_rfl (fun _ => c) hc
  exact ⟨D, hD, e, fraiEmbOf e _ hc he, frai_embOf_apply e _ hc he⟩

/-- Each member of `K` embeds into each model of `T_K` that is not empty. -/
theorem frai_model_embeds (hK : FraiPieces K) (hh : FraiHereditary K) (hj : FraiJointEmbedding K)
    [Nonempty N] (h : FraiModel K N) {B : Bundled.{w} L.Structure} (hB : B ∈ K) :
    Nonempty (B ↪[L] N) := by
  obtain ⟨c⟩ := ‹Nonempty N›
  obtain ⟨D, hD, -, f, -⟩ := frai_model_point h c
  obtain ⟨E, hE, ⟨i⟩, ⟨j⟩⟩ := hj D hD B hB
  obtain ⟨g, -⟩ := frai_extends_embedding hK (frai_model_extends hK hh h) hD hE i f
  exact ⟨g.comp j⟩

/-- A structure whose age is in `K` and that has the extension property for `K` is a model of
`T_K`. -/
theorem frai_model_of_extends {N : Type w} [L.Structure N] (hK : FraiPieces K)
    (hN : fraiAge L N ⊆ K) (h : FraiExtends K N) : FraiModel K N := by
  refine ⟨fun n hn a ha => frai_pull_mem hN hn ha, fun n hn a ha B hB hBa => ?_⟩
  obtain ⟨D, hD, e, he⟩ := frai_pull_mem hN hn ha
  obtain ⟨E, hE, e', rfl⟩ := hB
  have hi : Function.Injective (e' ∘ Fin.castSucc) :=
    e'.injective.comp (Fin.castSucc_injective n)
  have h1 : fraiPull L (e' ∘ Fin.castSucc) = fraiPull L e := hBa.trans he
  obtain ⟨g, hg⟩ := frai_extends_embedding hK h hD hE (fraiEmbOf e _ hi h1) (fraiEmbOf e a ha he)
  have h2 : (Fin.snoc a (g (e' (Fin.last n))) : Fin (n + 1) → N) = g ∘ e' := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · have h3 := DFunLike.congr_fun hg (e j)
      rw [frai_embOf_apply] at h3
      change g (fraiEmbOf e _ hi h1 (e j)) = a j at h3
      rw [frai_embOf_apply] at h3
      rw [Fin.snoc_castSucc]
      exact h3.symm
  refine ⟨g (e' (Fin.last n)), ?_, ?_⟩
  · rw [h2]
    exact g.injective.comp e'.injective
  · rw [h2, frai_pull_embedding]

end Members

/-! ### Back and forth -/

section BackForth

variable {K : Set (Bundled.{w} L.Structure)} {N₁ N₂ : Type*} [L.Structure N₁] [L.Structure N₂]

variable (L) in
/-- Two families are the same if they have the same equations and the same relations. -/
structure FraiSame {ι : Type*} (a : ι → N₁) (b : ι → N₂) : Prop where
  /-- The same equations. -/
  eq_iff : ∀ i j, a i = a j ↔ b i = b j
  /-- The same relations. -/
  pull : fraiPull L a = fraiPull L b

/-- The relation is symmetric. -/
theorem FraiSame.symm {ι : Type*} {a : ι → N₁} {b : ι → N₂} (h : FraiSame L a b) :
    FraiSame L b a :=
  ⟨fun i j => (h.eq_iff i j).symm, h.pull.symm⟩

/-- A change of the indices keeps the relation. -/
theorem FraiSame.comp {ι κ : Type*} {a : ι → N₁} {b : ι → N₂} (h : FraiSame L a b) (q : κ → ι) :
    FraiSame L (a ∘ q) (b ∘ q) :=
  ⟨fun i j => h.eq_iff (q i) (q j), frai_pull_iff.2 fun r x => frai_pull_iff.1 h.pull r (q ∘ x)⟩

/-- Families without repetitions are the same if they have the same relations. -/
theorem frai_same_of_injective {ι : Type*} {a : ι → N₁} {b : ι → N₂} (ha : Function.Injective a)
    (hb : Function.Injective b) (h : fraiPull L a = fraiPull L b) : FraiSame L a b :=
  ⟨fun _ _ => ha.eq_iff.trans hb.eq_iff.symm, h⟩

/-- One element of a model has a partner in each other model. -/
theorem frai_same_point (hK : FraiPieces K) (hh : FraiHereditary K) (hj : FraiJointEmbedding K)
    [Nonempty N₂] (h₁ : FraiModel K N₁) (h₂ : FraiModel K N₂) (c : N₁) :
    ∃ d : N₂, FraiSame L (fun _ : Fin 1 => c) fun _ : Fin 1 => d := by
  obtain ⟨D, hD, e, g, hg⟩ := frai_model_point h₁ c
  obtain ⟨g'⟩ := frai_model_embeds hK hh hj h₂ hD
  have h1 : g ∘ e = fun _ => c := funext hg
  have h2 : g' ∘ e = fun _ => g' (e 0) := funext fun i => congrArg (g' ∘ e) (Subsingleton.elim i 0)
  refine ⟨g' (e 0), fun _ _ => iff_of_true rfl rfl, ?_⟩
  rw [← h1, ← h2, frai_pull_embedding, frai_pull_embedding]

/-- One step of the back and forth: a new element on one side has a partner on the other side. -/
theorem frai_same_step (hK : FraiPieces K) (hh : FraiHereditary K) (hj : FraiJointEmbedding K)
    [Nonempty N₂] (h₁ : FraiModel K N₁) (h₂ : FraiModel K N₂) {ι : Type*} [Finite ι] {a : ι → N₁}
    {b : ι → N₂} (h : FraiSame L a b) (c : N₁) :
    ∃ d : N₂, FraiSame L (fun o : Option ι => o.elim c a) fun o : Option ι => o.elim d b := by
  by_cases hc : ∃ i, a i = c
  · obtain ⟨i, rfl⟩ := hc
    refine ⟨b i, ?_⟩
    have h1 := h.comp fun o : Option ι => o.elim i id
    have h2 : ∀ {N : Type _} (a : ι → N), (a ∘ fun o : Option ι => o.elim i id) =
        fun o : Option ι => o.elim (a i) a := by
      intro N a
      funext o
      cases o <;> rfl
    have h3 : (b ∘ fun o : Option ι => o.elim i id) = fun o : Option ι => o.elim (b i) b := by
      funext o
      cases o <;> rfl
    rw [h2, h3] at h1
    exact h1
  -- list the different elements of the first family
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range a)
  choose p hp using fun j : Fin n => (e.symm j).2
  have hpi : Function.Injective (a ∘ p) := by
    intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    rw [← hp i, ← hp j]
    exact hij
  have hpb : Function.Injective (b ∘ p) := fun i j hij => hpi ((h.eq_iff _ _).2 hij)
  let q : ι → Fin n := fun i => e ⟨a i, i, rfl⟩
  have hqa : ∀ i, a (p (q i)) = a i := by
    intro i
    rw [hp]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  have hqb : ∀ i, b (p (q i)) = b i := fun i => (h.eq_iff _ _).1 (hqa i)
  have hci : Function.Injective (Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁) := by
    rw [Fin.snoc_injective_iff]
    refine ⟨hpi, ?_⟩
    rintro ⟨j, hj⟩
    exact hc ⟨p j, hj⟩
  obtain ⟨d, hd⟩ : ∃ d : N₂, FraiSame L (Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁)
      (Fin.snoc (b ∘ p) d : Fin (n + 1) → N₂) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨d, hd⟩ := frai_same_point hK hh hj h₁ h₂ c
      exact ⟨d, hd⟩
    · obtain ⟨S, hS⟩ : ∃ S : L.Structure (Fin (n + 1)),
          S = fraiPull L (Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁) := ⟨_, rfl⟩
      have hr : ∀ {m} (r : L.Relations m) (x : Fin m → Fin (n + 1)), RelMap r x ↔
          RelMap r ((Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁) ∘ x) := by
        subst hS
        exact fun _ _ => Iff.rfl
      obtain ⟨d, hd, hd'⟩ := h₂.ext n hn (b ∘ p) hpb S (hS ▸ h₁.age (n + 1) (by omega) _ hci) (by
        rw [← (h.comp p).pull]
        refine frai_pull_iff.2 fun r x => ?_
        have h1 : (Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁) ∘ (Fin.castSucc ∘ x) = (a ∘ p) ∘ x :=
          funext fun i => Fin.snoc_castSucc (α := fun _ => N₁) c (a ∘ p) (x i)
        rw [hr, h1])
      exact ⟨d, frai_same_of_injective hci hd (hS.symm.trans hd'.symm)⟩
  refine ⟨d, ?_⟩
  have h1 := hd.comp fun o : Option ι => o.elim (Fin.last n) fun i => (q i).castSucc
  have h2 : ((Fin.snoc (a ∘ p) c : Fin (n + 1) → N₁) ∘
      fun o : Option ι => o.elim (Fin.last n) fun i => (q i).castSucc) =
      fun o : Option ι => o.elim c a := by
    funext o
    cases o with
    | none => simp
    | some i => simp [hqa]
  have h3 : ((Fin.snoc (b ∘ p) d : Fin (n + 1) → N₂) ∘
      fun o : Option ι => o.elim (Fin.last n) fun i => (q i).castSucc) =
      fun o : Option ι => o.elim d b := by
    funext o
    cases o with
    | none => simp
    | some i => simp [hqb]
  rw [h2, h3] at h1
  exact h1

/-- A term of a language of relations is a variable. -/
theorem frai_term_var {β : Type*} (t : L.Term β) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

/-- Two families that are the same satisfy the same formulas. -/
theorem frai_same_realize (hK : FraiPieces K) (hh : FraiHereditary K) (hj : FraiJointEmbedding K)
    [Nonempty N₁] [Nonempty N₂] (h₁ : FraiModel K N₁) (h₂ : FraiModel K N₂) {α : Type*} [Finite α]
    {n : ℕ} (φ : L.BoundedFormula α n) : ∀ {a : α → N₁} {b : α → N₂} {xs : Fin n → N₁}
      {ys : Fin n → N₂}, FraiSame L (Sum.elim a xs) (Sum.elim b ys) →
        (φ.Realize a xs ↔ φ.Realize b ys) := by
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal t₁ t₂ =>
    intro a b xs ys h
    obtain ⟨i, rfl⟩ := frai_term_var t₁
    obtain ⟨j, rfl⟩ := frai_term_var t₂
    exact h.eq_iff i j
  | rel R ts =>
    intro a b xs ys h
    choose x hx using fun i => frai_term_var (ts i)
    obtain rfl : ts = fun i => Term.var (x i) := funext hx
    exact frai_pull_iff.1 h.pull R x
  | imp _ _ ih₁ ih₂ => exact fun h => imp_congr (ih₁ h) (ih₂ h)
  | @all n φ ih =>
    intro a b xs ys h
    let q : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n) :=
      Sum.elim (fun i => some (Sum.inl i)) (Fin.lastCases none fun j => some (Sum.inr j))
    have key : ∀ {N : Type _} (a : α → N) (xs : Fin n → N) (c : N),
        ((fun o : Option (α ⊕ Fin n) => o.elim c (Sum.elim a xs)) ∘ q) =
          Sum.elim a (Fin.snoc xs c : Fin (n + 1) → N) := by
      intro N a xs c
      funext i
      rcases i with i | i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [q]
        · simp [q]
    have key' : ∀ {N : Type _} (a : α → N) (xs : Fin n → N) (c : N),
        ((fun o : Option (α ⊕ Fin n) => o.elim c (Sum.elim a xs)) ∘ q) =
          Sum.elim a (Fin.snoc xs c : Fin (n + 1) → N) := by
      intro N a xs c
      funext i
      rcases i with i | i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [q]
        · simp [q]
    constructor
    · intro hφ d
      obtain ⟨c, hc⟩ := frai_same_step hK hh hj h₂ h₁ h.symm d
      have h1 := hc.comp q
      rw [key, key'] at h1
      exact (ih h1.symm).1 (hφ c)
    · intro hφ c
      obtain ⟨d, hd⟩ := frai_same_step hK hh hj h₁ h₂ h c
      have h1 := hd.comp q
      rw [key, key'] at h1
      exact (ih h1).2 (hφ d)

/-- Two models of `T_K` satisfy the same sentences. -/
theorem frai_same_sentence (hK : FraiPieces K) (hh : FraiHereditary K) (hj : FraiJointEmbedding K)
    [Nonempty N₁] [Nonempty N₂] (h₁ : FraiModel K N₁) (h₂ : FraiModel K N₂) (σ : L.Sentence) :
    N₁ ⊨ σ ↔ N₂ ⊨ σ := by
  obtain ⟨c⟩ := ‹Nonempty N₁›
  have : Nonempty N₁ := ⟨c⟩
  obtain ⟨d, hd⟩ := frai_same_point hK hh hj h₁ h₂ c
  refine frai_same_realize hK hh hj h₁ h₂ σ ?_
  refine ⟨fun i => i.elim Empty.elim Fin.elim0, frai_pull_iff.2 fun r x => ?_⟩
  have h1 := frai_pull_iff.1 hd.pull r fun _ => 0
  have h2 : (Sum.elim default default : Empty ⊕ Fin 0 → N₁) ∘ x =
      (fun _ : Fin 1 => c) ∘ fun _ => 0 :=
    funext fun i => (x i).elim Empty.elim Fin.elim0
  have h3 : (Sum.elim default default : Empty ⊕ Fin 0 → N₂) ∘ x =
      (fun _ : Fin 1 => d) ∘ fun _ => 0 :=
    funext fun i => (x i).elim Empty.elim Fin.elim0
  rw [h2, h3]
  exact h1

end BackForth

/-! ### The theorem -/

section Theory

variable [Finite (Σ m, L.Relations m)]

omit [L.IsRelational] in
open Classical in
/-- The formula that says that a family has given equations and a given structure. -/
noncomputable def fraiType {n : ℕ} (c : (Fin n → Fin n → Prop) × L.Structure (Fin n)) :
    L.Formula (Fin n) :=
  (Formula.iInf fun p : Fin n × Fin n => if c.1 p.1 p.2 then (Term.var p.1).equal (Term.var p.2)
    else ((Term.var p.1).equal (Term.var p.2)).not) ⊓ fraiDiag c.2

/-- The meaning of the formula. -/
theorem frai_type_realize {N : Type*} [L.Structure N] {n : ℕ}
    {c : (Fin n → Fin n → Prop) × L.Structure (Fin n)} {a : Fin n → N} :
    (fraiType c).Realize a ↔ (∀ i j, a i = a j ↔ c.1 i j) ∧ fraiPull L a = c.2 := by
  rw [fraiType, Formula.realize_inf, frai_diag_realize, Formula.realize_iInf]
  refine and_congr_left fun _ => ⟨fun h i j => ?_, ?_⟩
  · have h1 := h (i, j)
    by_cases hc : c.1 i j
    · rw [ite_eq_left hc, Formula.realize_equal] at h1
      exact iff_of_true h1 hc
    · rw [ite_eq_right hc, Formula.realize_not, Formula.realize_equal] at h1
      exact iff_of_false h1 hc
  · rintro h ⟨i, j⟩
    by_cases hc : c.1 i j
    · rw [ite_eq_left hc, Formula.realize_equal]
      exact (h i j).2 hc
    · rw [ite_eq_right hc, Formula.realize_not, Formula.realize_equal]
      exact fun h1 => hc ((h i j).1 h1)

omit [L.IsRelational] in
/-- The formula has no quantifiers. -/
theorem frai_type_isQF {n : ℕ} (c : (Fin n → Fin n → Prop) × L.Structure (Fin n)) :
    BoundedFormula.IsQF (fraiType c) := by
  have h1 : ∀ t₁ t₂ : L.Term (Fin n), BoundedFormula.IsQF (t₁.equal t₂) := fun t₁ t₂ =>
    .of_isAtomic (.equal _ _)
  refine BoundedFormula.IsQF.inf (cpct_isQF_iInf fun p => ?_) (cpct_isQF_iInf fun p => ?_)
  · split
    · exact h1 _ _
    · exact (h1 _ _).not
  · have h2 : BoundedFormula.IsQF (p.1.2.formula fun i => (Term.var (p.2 i) : L.Term (Fin n))) :=
      .of_isAtomic (.rel _ _)
    split
    · exact h2
    · exact h2.not

/-- **Theorem (The theory of a limit).** Let `L` be a finite language of relations, let `K` be a
Fraïssé class of finite `L`-structures, and let `M` be its limit.

1. A structure `N` is a model of `T_K` if and only if `Age(N) = K` and `N` has the extension
   property for `K`.
2. Each countable model of `T_K` is isomorphic to `M`.
3. `T_K` is complete, and it is the theory of `M`.
4. `T_K` eliminates quantifiers.

In Lean: `T_K` is `fraiTheory K`. The finitely generated structures of such a language are finite.
Elimination of quantifiers says that each formula in the variables `x_1, ..., x_n` is equivalent
modulo `T_K` to a formula in these variables without quantifiers. -/
@[book "thm:frai-theory"]
theorem frai_theory {K : Set (Bundled.{w} L.Structure)} (hK : FraiIsClass K) {M : Type w}
    [L.Structure M] (hM : FraiIsLimit K M) :
    (∀ (N : Type w) [L.Structure N] [Nonempty N],
      N ⊨ fraiTheory K ↔ fraiAge L N = K ∧ FraiExtends K N) ∧
    (∀ (N : Type w) [L.Structure N] [Nonempty N] [Countable N],
      N ⊨ fraiTheory K → Nonempty (N ≃[L] M)) ∧
    ((fraiTheory K).IsComplete ∧ ∀ σ : L.Sentence, fraiTheory K ⊨ᵇ σ ↔ M ⊨ σ) ∧
    ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ θ : L.Formula (Fin n),
      BoundedFormula.IsQF θ ∧ fraiTheory K ⊨ᵇ φ.iff θ := by
  have hp := hK.pieces
  have hh := hK.hereditary
  have hj := hK.jointEmbedding
  have part1 : ∀ (N : Type w) [L.Structure N] [Nonempty N],
      N ⊨ fraiTheory K ↔ fraiAge L N = K ∧ FraiExtends K N := by
    intro N _ _
    rw [frai_theory_model]
    constructor
    · intro h
      refine ⟨Set.Subset.antisymm ?_ fun B hB =>
        ⟨hp.nonempty B hB, hp.fg B hB, frai_model_embeds hp hh hj h hB⟩,
        frai_model_extends hp hh h⟩
      rintro A ⟨hA, hfg, ⟨f⟩⟩
      have hfin : Finite A := Structure.fg_iff_finite.1 hfg
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
      have hn : 1 ≤ n := by
        obtain ⟨x⟩ := hA
        exact Nat.one_le_of_lt (e x).2
      obtain ⟨D, hD, e', he'⟩ := h.age n hn (f ∘ e.symm) (f.injective.comp e.symm.injective)
      rw [frai_pull_embedding] at he'
      exact frai_mem_of_embedding hp hh hA hfg hD (fraiEmbOf e.symm e' e'.injective he'.symm)
    · rintro ⟨h1, h2⟩
      exact frai_model_of_extends hp h1.subset h2
  have := hM.nonempty
  have := hM.countable
  have hMext : FraiExtends K M := by
    have h := frai_ultrahomogeneous_extends M hM.ultrahomogeneous
    rwa [hM.age] at h
  have hMT : M ⊨ fraiTheory K := (part1 M).2 ⟨hM.age, hMext⟩
  have hMm := frai_theory_model.1 hMT
  have hcomplete : (fraiTheory K).IsComplete := by
    refine ⟨Theory.Model.isSatisfiable M, fun σ => ?_⟩
    have h1 : ∀ N : Theory.ModelType.{u, v, max u v} (fraiTheory K), M ⊨ σ ↔ N ⊨ σ := fun N =>
      frai_same_sentence hp hh hj hMm (frai_theory_model.1 N.is_model) σ
    by_cases hσ : M ⊨ σ
    · exact Or.inl (Theory.models_sentence_iff.2 fun N => (h1 N).1 hσ)
    · refine Or.inr (Theory.models_sentence_iff.2 fun N => ?_)
      exact Formula.realize_not.2 fun h => hσ ((h1 N).2 h)
  refine ⟨part1, fun N _ _ _ hN => ?_, ⟨hcomplete, fun σ =>
    (hcomplete.realize_sentence_iff σ M).symm⟩, fun n φ => ?_⟩
  · obtain ⟨h1, h2⟩ := (part1 N).1 hN
    refine (frai_extension_homogeneous N).2.2 M ?_ hM.ultrahomogeneous (h1.trans hM.age.symm)
    exact (frai_extension_homogeneous N).1.2 (h1.symm ▸ h2)
  · -- the formula is a disjunction of the finitely many types that satisfy it
    let good : Set ((Fin n → Fin n → Prop) × L.Structure (Fin n)) :=
      {c | ∃ (N : Theory.ModelType.{u, v, max u v} (fraiTheory K)) (a : Fin n → N),
        φ.Realize a ∧ (fraiType c).Realize a}
    refine ⟨(Formula.iInf fun c : good => (fraiType c.1).not).not,
      (cpct_isQF_iInf fun c : good => (frai_type_isQF c.1).not).not,
      Theory.models_formula_iff.2 fun N b => Formula.realize_iff.2 ?_⟩
    rw [Formula.realize_not, Formula.realize_iInf]
    constructor
    · intro hφ h
      have h1 : (fraiType ((fun i j => b i = b j), fraiPull L b)).Realize b :=
        frai_type_realize.2 ⟨fun i j => Iff.rfl, rfl⟩
      exact Formula.realize_not.1 (h ⟨_, N, b, hφ, h1⟩) h1
    · intro h
      by_contra hφ
      refine h fun c => Formula.realize_not.2 fun hc => hφ ?_
      obtain ⟨N', a, ha, hca⟩ := c.2
      obtain ⟨h1, h2⟩ := frai_type_realize.1 hc
      obtain ⟨h3, h4⟩ := frai_type_realize.1 hca
      have h5 : FraiSame L a b := ⟨fun i j => (h3 i j).trans (h1 i j).symm, h4.trans h2.symm⟩
      have h6 : FraiSame L (Sum.elim a (default : Fin 0 → N'))
          (Sum.elim b (default : Fin 0 → N)) := by
        have h7 := h5.comp (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)
        have h8 : (Sum.elim a default : Fin n ⊕ Fin 0 → N') = a ∘ Sum.elim id Fin.elim0 :=
          funext fun i => by rcases i with i | i; exacts [rfl, i.elim0]
        have h9 : (Sum.elim b default : Fin n ⊕ Fin 0 → N) = b ∘ Sum.elim id Fin.elim0 :=
          funext fun i => by rcases i with i | i; exacts [rfl, i.elim0]
        rw [h8, h9]
        exact h7
      exact (frai_same_realize hp hh hj (frai_theory_model.1 N'.is_model)
        (frai_theory_model.1 N.is_model) φ h6).1 ha

end Theory

end Math3.F8
