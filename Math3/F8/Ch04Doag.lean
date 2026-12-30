/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WithBot
import Mathlib.Tactic.Positivity
import Math3.F8.Ch04Examples
import Math3.F8.Ch04OrderedGroups

/-!
# F8 Chapter 4: ordered divisible abelian groups

This module proves that the theory `DOAG` of the ordered divisible abelian groups eliminates
quantifiers and is complete, from Chapter 4 of the volume F8. A subset of such a group is definable
with parameters if and only if it is a finite union of points and intervals.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w w'

/-! ### The language and the theory -/

/-- The function symbols `0`, `-` and `+` of the language of ordered groups. -/
inductive QelmOagFunc : ℕ → Type
  | zero : QelmOagFunc 0
  | neg : QelmOagFunc 1
  | add : QelmOagFunc 2

/-- The relation symbol `<` of the language of ordered groups. -/
inductive QelmOagRel : ℕ → Type
  | lt : QelmOagRel 2

/-- The language `{+, -, 0, <}` of ordered groups. -/
def qelmOagLang : Language.{0, 0} :=
  ⟨QelmOagFunc, QelmOagRel⟩

/-- The symbol `0`. -/
abbrev qelmZeroF : qelmOagLang.Functions 0 := QelmOagFunc.zero

/-- The symbol `-`. -/
abbrev qelmNegF : qelmOagLang.Functions 1 := QelmOagFunc.neg

/-- The symbol `+`. -/
abbrev qelmAddF : qelmOagLang.Functions 2 := QelmOagFunc.add

/-- The symbol `<`. -/
abbrev qelmLtR : qelmOagLang.Relations 2 := QelmOagRel.lt

/-- An ordered group is a structure for the language of ordered groups. -/
instance qelmOagStructure (G : Type w) [AddCommGroup G] [LT G] : qelmOagLang.Structure G where
  funMap
    | QelmOagFunc.zero, _ => 0
    | QelmOagFunc.neg, x => -x 0
    | QelmOagFunc.add, x => x 0 + x 1
  RelMap
    | QelmOagRel.lt, x => x 0 < x 1

/-- The operations and the order of a structure are those of the ordered group on the same set. -/
structure QelmDoagCompat (M : Type w) [qelmOagLang.Structure M] [AddCommGroup M] [LinearOrder M] :
    Prop extends QelmOagCompat qelmZeroF qelmAddF qelmLtR M where
  neg : ∀ x : Fin 1 → M, funMap qelmNegF x = -x 0

theorem qelm_doag_compat (G : Type w) [AddCommGroup G] [LinearOrder G] : QelmDoagCompat G :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩, fun _ => rfl⟩

/-- The term `-t`. -/
def qelmNegT {α : Type w} (t : qelmOagLang.Term α) : qelmOagLang.Term α :=
  qelmNegF.apply₁ t

theorem QelmDoagCompat.negT {M : Type w} [qelmOagLang.Structure M] [AddCommGroup M]
    [LinearOrder M] (hM : QelmDoagCompat M) {α : Type w'} (t : qelmOagLang.Term α) (v : α → M) :
    (qelmNegT t).realize v = -t.realize v :=
  Term.realize_functions_apply₁.trans (hM.neg _)

/-- **Definition (Ordered divisible abelian group).** An *ordered divisible abelian group* is an
ordered abelian group `G ≠ 0` such that for each `g ∈ G` and each `n ≥ 1` there is an `h ∈ G` with
`n h = g`.

Partial: The theory `DOAG` of these groups is left out here; it is `qelmDoagTheory`. -/
@[book "def:qelm-doag"]
structure QelmIsDoag (G : Type w) [AddCommGroup G] [LinearOrder G] : Prop
    extends IsOrderedAddMonoid G, Nontrivial G where
  div : ∀ (g : G) (n : ℕ), 1 ≤ n → ∃ h : G, n • h = g

theorem QelmIsDoag.zdiv {G : Type w} [AddCommGroup G] [LinearOrder G] (hG : QelmIsDoag G) (y : G)
    (n : ℤ) (hn : 0 < n) : ∃ x : G, n • x = y := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  obtain ⟨x, hx⟩ := hG.div y k (by exact_mod_cast hn)
  exact ⟨x, (natCast_zsmul x k).trans hx⟩

/-- The axioms of the ordered divisible abelian groups. -/
inductive QelmDoagAxiom : qelmOagLang.Sentence → Prop
  | oag {σ : qelmOagLang.Sentence} : QelmOagAxiom qelmZeroF qelmAddF qelmLtR σ → QelmDoagAxiom σ
  | neg : QelmDoagAxiom (mstrAll
      ((qelmAddT qelmAddF (qelmNegT (qelmX 0)) (qelmX 0)).equal (qelmZeroT qelmZeroF)))
  | nontrivial : QelmDoagAxiom (mstrEx
      ((Term.var (0 : Fin 1) : qelmOagLang.Term (Fin 1)).equal (qelmZeroT qelmZeroF)).not)
  | div (n : ℕ) : QelmDoagAxiom (mstrAll (Formula.iExs (Fin 1)
      ((qelmTimesT qelmZeroF qelmAddF (n + 1) (Term.var (Sum.inr 0))).equal
        (Term.var (Sum.inl (0 : Fin 3))))))

/-- **Definition (Ordered divisible abelian group), continued.** The theory of the ordered divisible
abelian groups is `DOAG`. The theorem `qelm_doag_model` says that its models are exactly these
groups.

Partial: The definition of these groups is left out here; it is `QelmIsDoag`. -/
@[book "def:qelm-doag"]
def qelmDoagTheory : qelmOagLang.Theory :=
  {σ | QelmDoagAxiom σ}

theorem QelmDoagCompat.model {M : Type w} [qelmOagLang.Structure M] [AddCommGroup M]
    [LinearOrder M] (hM : QelmDoagCompat M) (h : QelmIsDoag M) : M ⊨ qelmDoagTheory := by
  have := h.toIsOrderedAddMonoid
  have := h.toNontrivial
  refine (Theory.model_iff _).2 ?_
  rintro φ (hφ : QelmDoagAxiom φ)
  cases hφ with
  | oag hσ => exact (Theory.model_iff _).1 hM.toQelmOagCompat.model φ hσ
  | neg =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_equal.2 ?_
    rw [hM.addT, hM.negT, hM.zeroT, neg_add_cancel]
  | nontrivial =>
    obtain ⟨y, hy⟩ := exists_ne (0 : M)
    refine (mstr_realize_ex M _).2 ⟨fun _ => y, Formula.realize_not.2 fun h1 => hy ?_⟩
    have h2 := Formula.realize_equal.1 h1
    rwa [hM.zeroT] at h2
  | div n =>
    refine (mstr_realize_all M _).2 fun x => Formula.realize_iExs.2 ?_
    obtain ⟨y, hy⟩ := h.div (x 0) (n + 1) (Nat.le_add_left 1 n)
    refine ⟨fun _ => y, Formula.realize_equal.2 ?_⟩
    rw [hM.timesT]
    exact hy

/-- The models of `DOAG` are the ordered divisible abelian groups. -/
theorem qelm_doag_model {M : Type w} [S : qelmOagLang.Structure M] :
    M ⊨ qelmDoagTheory ↔
      ∃ (_ : AddCommGroup M) (_ : LinearOrder M), QelmIsDoag M ∧ QelmDoagCompat M := by
  refine ⟨fun h => ?_, fun ⟨_, _, h, hM⟩ => hM.model h⟩
  have law : ∀ {σ : qelmOagLang.Sentence}, QelmDoagAxiom σ → M ⊨ σ := fun {σ} hσ =>
    (Theory.model_iff _).1 h _ hσ
  obtain ⟨_, _, _, hM⟩ := qelm_oag_model (M := M)
    ((Theory.model_iff _).2 fun σ hσ => law (.oag hσ))
  refine ⟨inferInstance, inferInstance, ⟨‹_›, ?_, ?_⟩, ⟨hM, ?_⟩⟩
  · obtain ⟨y, hy⟩ := (mstr_realize_ex M _).1 (law .nontrivial)
    refine ⟨y 0, 0, fun h1 => Formula.realize_not.1 hy (Formula.realize_equal.2 ?_)⟩
    rw [hM.zeroT]
    exact h1
  · intro g n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 ((mstr_realize_all M _).1 (law (.div k)) fun _ => g)
    have h1 := Formula.realize_equal.1 hy
    rw [hM.timesT] at h1
    exact ⟨y 0, h1⟩
  · intro x
    have h1 := Formula.realize_equal.1 ((mstr_realize_all M _).1 (law .neg) fun _ => x 0)
    rw [hM.addT, hM.zeroT] at h1
    have h2 : ![x 0] = x := funext fun i => by
      fin_cases i
      rfl
    have h3 : (qelmNegT (qelmX 0)).realize (fun _ => x 0) = funMap qelmNegF ![x 0] :=
      Term.realize_functions_apply₁
    rw [h3, h2] at h1
    exact eq_neg_of_add_eq_zero_left h1

/-! ### Atomic formulas -/

/-- The value of a term in an ordered group is `m x + b(a)`, where `x` is one of the variables and
`b` is a term in the other variables. -/
theorem qelm_doag_term {n : ℕ} (t : qelmOagLang.Term (Fin n ⊕ Fin 1)) :
    ∃ (m : ℤ) (b : qelmOagLang.Term (Fin n)), ∀ (M : Type w) [AddCommGroup M] [LinearOrder M]
      [qelmOagLang.Structure M], QelmDoagCompat M → ∀ (a : Fin n → M) (d : M),
        t.realize (Sum.elim a fun _ => d) = m • d + b.realize a := by
  induction t with
  | var i =>
    obtain i | i := i
    · refine ⟨0, Term.var i, fun M _ _ _ _ a d => ?_⟩
      rw [zero_smul, zero_add]
      rfl
    · refine ⟨1, qelmZeroT qelmZeroF, fun M _ _ _ hM a d => ?_⟩
      rw [hM.zeroT, one_smul, add_zero]
      rfl
  | func f ts ih =>
    choose m b h using ih
    cases f with
    | zero =>
      refine ⟨0, qelmZeroT qelmZeroF, fun M _ _ _ hM a d => ?_⟩
      rw [hM.zeroT, zero_smul, add_zero]
      exact hM.zero _
    | neg =>
      refine ⟨-m 0, qelmNegT (b 0), fun M _ _ _ hM a d => (hM.neg _).trans ?_⟩
      rw [hM.negT, h 0 M hM, neg_smul, neg_add]
    | add =>
      refine ⟨m 0 + m 1, qelmAddT qelmAddF (b 0) (b 1), fun M _ _ _ hM a d =>
        (hM.add _).trans ?_⟩
      rw [hM.addT, h 0 M hM, h 1 M hM, add_smul, add_add_add_comm]

/-- The truth of an atomic formula in an ordered group depends only on the sign of an expression
`m x + b(a)`. -/
theorem qelm_doag_atom {n : ℕ} {q : qelmOagLang.Formula (Fin n ⊕ Fin 1)}
    (hq : BoundedFormula.IsAtomic q) : ∃ (m : ℤ) (b : qelmOagLang.Term (Fin n)),
      ∀ (M N : Type w) [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
        [qelmOagLang.Structure M] [AddCommGroup N] [LinearOrder N] [IsOrderedAddMonoid N]
        [qelmOagLang.Structure N], QelmDoagCompat M → QelmDoagCompat N →
          ∀ (a : Fin n → M) (d : M) (a' : Fin n → N) (d' : N),
            QelmSameSign (m • d + b.realize a) (m • d' + b.realize a') →
              (q.Realize (Sum.elim a fun _ => d) ↔ q.Realize (Sum.elim a' fun _ => d')) := by
  cases hq with
  | equal t₁ t₂ =>
    obtain ⟨s₁, hs₁⟩ := qelm_term_down.{0, 0, 0, w} t₁
    obtain ⟨s₂, hs₂⟩ := qelm_term_down.{0, 0, 0, w} t₂
    obtain ⟨m₁, b₁, h₁⟩ := qelm_doag_term.{w} s₁
    obtain ⟨m₂, b₂, h₂⟩ := qelm_doag_term.{w} s₂
    have key : ∀ (M : Type w) [AddCommGroup M] [LinearOrder M] [qelmOagLang.Structure M],
        QelmDoagCompat M → ∀ (a : Fin n → M) (d : M),
          (Formula.Realize (t₁.bdEqual t₂) (Sum.elim a fun _ => d) ↔
            (m₁ - m₂) • d + (qelmAddT qelmAddF b₁ (qelmNegT b₂)).realize a = 0) := by
      intro M _ _ _ hM a d
      refine (BoundedFormula.realize_bdEqual _ _).trans ?_
      rw [hs₁, hs₂, h₁ M hM, h₂ M hM, hM.addT, hM.negT, ← sub_eq_zero]
      refine iff_of_eq (congrArg (· = 0) ?_)
      module
    exact ⟨m₁ - m₂, qelmAddT qelmAddF b₁ (qelmNegT b₂),
      fun M N _ _ _ _ _ _ _ _ hM hN a d a' d' h =>
        (key M hM a d).trans (h.eq_zero.trans (key N hN a' d').symm)⟩
  | rel R ts =>
    cases R with
    | lt =>
      obtain ⟨s₁, hs₁⟩ := qelm_term_down.{0, 0, 0, w} (ts 0)
      obtain ⟨s₂, hs₂⟩ := qelm_term_down.{0, 0, 0, w} (ts 1)
      obtain ⟨m₁, b₁, h₁⟩ := qelm_doag_term.{w} s₁
      obtain ⟨m₂, b₂, h₂⟩ := qelm_doag_term.{w} s₂
      have key : ∀ (M : Type w) [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
          [qelmOagLang.Structure M], QelmDoagCompat M → ∀ (a : Fin n → M) (d : M),
            (Formula.Realize (qelmLtR.boundedFormula ts) (Sum.elim a fun _ => d) ↔
              0 < (m₂ - m₁) • d + (qelmAddT qelmAddF b₂ (qelmNegT b₁)).realize a) := by
        intro M _ _ _ _ hM a d
        refine BoundedFormula.realize_rel.trans ((hM.lt _).trans ?_)
        rw [hs₁, hs₂, h₁ M hM, h₂ M hM, hM.addT, hM.negT, ← sub_pos]
        refine iff_of_eq (congrArg (0 < ·) ?_)
        module
      exact ⟨m₂ - m₁, qelmAddT qelmAddF b₂ (qelmNegT b₁),
        fun M N _ _ _ _ _ _ _ _ hM hN a d a' d' h =>
          (key M hM a d).trans (h.1.trans (key N hN a' d').symm)⟩

/-- The integer combinations of elements of a common substructure have the same sign in both
groups. -/
theorem qelm_common_sign {M N A : Type w} [AddCommGroup M] [LinearOrder M] [AddCommGroup N]
    [LinearOrder N] [qelmOagLang.Structure M] [qelmOagLang.Structure N] [qelmOagLang.Structure A]
    (hM : QelmDoagCompat M) (hN : QelmDoagCompat N) (f : A ↪[qelmOagLang] M)
    (g : A ↪[qelmOagLang] N) (x y : A) (k r : ℤ) :
    QelmSameSign (k • f x + r • f y) (k • g x + r • g y) := by
  let H : AddSubgroup (M × N) :=
    { carrier := Set.range fun x : A => (f x, g x)
      zero_mem' := ⟨funMap qelmZeroF ![], Prod.ext ((f.map_fun qelmZeroF _).trans (hM.zero _))
        ((g.map_fun qelmZeroF _).trans (hN.zero _))⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨funMap qelmAddF ![x, y], Prod.ext ((f.map_fun qelmAddF _).trans (hM.add _))
          ((g.map_fun qelmAddF _).trans (hN.add _))⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨funMap qelmNegF ![x], Prod.ext ((f.map_fun qelmNegF _).trans (hM.neg _))
          ((g.map_fun qelmNegF _).trans (hN.neg _))⟩ }
  obtain ⟨u, hu⟩ := H.add_mem (H.zsmul_mem ⟨x, rfl⟩ k) (H.zsmul_mem ⟨y, rfl⟩ r)
  obtain ⟨o, ho⟩ := H.zero_mem
  have h1 : f u = k • f x + r • f y := congrArg Prod.fst hu
  have h2 : g u = k • g x + r • g y := congrArg Prod.snd hu
  have h3 : f o = 0 := congrArg Prod.fst ho
  have h4 : g o = 0 := congrArg Prod.snd ho
  have h5 : ∀ s t : A, f s < f t ↔ g s < g t := fun s t =>
    (hM.lt (f ∘ ![s, t])).symm.trans ((f.map_rel qelmLtR ![s, t]).trans
      ((g.map_rel qelmLtR ![s, t]).symm.trans (hN.lt (g ∘ ![s, t]))))
  rw [← h1, ← h2]
  refine ⟨?_, ?_⟩
  · have h6 := h5 o u
    rwa [h3, h4] at h6
  · have h6 := h5 u o
    rwa [h3, h4] at h6

/-- `DOAG` eliminates quantifiers. -/
theorem qelm_doag_eliminates : QelmEliminates qelmDoagTheory := by
  refine qelm_eliminates_of_test fun n χ hχ M N A _ _ _ _ _ hMT hNT f g a ⟨d, hd⟩ =>
    ⟨N, inferInstance, ElementaryEmbedding.refl qelmOagLang N, ?_⟩
  obtain ⟨_, _, hMD, hM⟩ := qelm_doag_model.1 hMT
  obtain ⟨_, _, hND, hN⟩ := qelm_doag_model.1 hNT
  have := hMD.toIsOrderedAddMonoid
  have := hND.toIsOrderedAddMonoid
  have := hND.toNontrivial
  obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{0, 0, 0, 0, 0} hχ.isQF
  have := hQf.to_subtype
  choose m b hmb using fun q : Q => qelm_doag_atom.{0} (hQa q.1 q.2)
  obtain ⟨e, he⟩ := qelm_same_cut hND.zdiv m (fun q => (b q).realize (f ∘ a))
    (fun q => (b q).realize (g ∘ a)) (fun i j k r => by
      rw [HomClass.realize_term f, HomClass.realize_term f, HomClass.realize_term g,
        HomClass.realize_term g]
      exact qelm_common_sign hM hN f g _ _ k r) d
  refine ⟨e, (hQ M N _ _ _ _ fun q hq => ?_).1 hd⟩
  have h1 := hmb ⟨q, hq⟩ M N hM hN (f ∘ a) d (g ∘ a) e (he ⟨q, hq⟩)
  exact (Subsingleton.elim (default : Fin 0 → N) _) ▸ h1

/-- The group `0` can be embedded into each ordered group. -/
theorem qelm_doag_zero {M : Type w} [qelmOagLang.Structure M] [AddCommGroup M] [LinearOrder M]
    (hM : QelmDoagCompat M) : Nonempty (PUnit.{w' + 1} ↪[qelmOagLang] M) := by
  refine ⟨⟨⟨fun _ => 0, fun _ _ _ => rfl⟩, ?_, ?_⟩⟩
  · intro n f x
    cases f with
    | zero => exact (hM.zero _).symm
    | neg => exact ((hM.neg _).trans neg_zero).symm
    | add => exact ((hM.add _).trans (add_zero 0)).symm
  · intro n r x
    cases r with
    | lt => exact (hM.lt _).trans (iff_of_false (lt_irrefl _) (lt_irrefl _))

/-- The rational numbers are an ordered divisible abelian group. -/
theorem qelm_rat_doag : QelmIsDoag ℚ :=
  { toIsOrderedAddMonoid := inferInstance
    toNontrivial := inferInstance
    div := fun g n hn => ⟨g / n, by
      have h : (n : ℚ) ≠ 0 := by positivity
      rw [nsmul_eq_mul, mul_div_cancel₀ _ h]⟩ }

/-- **Theorem (Ordered divisible abelian groups).** `DOAG` eliminates quantifiers and is
complete. -/
@[book "thm:qelm-doag"]
theorem qelm_doag : QelmEliminates qelmDoagTheory ∧ qelmDoagTheory.IsComplete := by
  refine ⟨qelm_doag_eliminates, ?_⟩
  have : ℚ ⊨ qelmDoagTheory := (qelm_doag_compat ℚ).model qelm_rat_doag
  refine qelm_complete_of_embeds qelm_doag_eliminates (Theory.Model.isSatisfiable ℚ) PUnit.{1}
    fun M => ?_
  obtain ⟨_, _, _, hM⟩ := qelm_doag_model.1 M.is_model
  exact qelm_doag_zero hM

/-! ### Definable subsets of the line -/

/-- A point `{c}` or an interval `(c, d) = {x : c < x < d}` with ends in `G ∪ {-∞, ∞}`. The end
`-∞` is `⊥` in `WithBot G`, and the end `∞` is `⊤` in `WithTop G`. -/
def QelmIsPiece {G : Type w} [LinearOrder G] (C : Set G) : Prop :=
  (∃ c : G, C = {c}) ∨
    ∃ (c : WithBot G) (d : WithTop G), C = {x : G | c < (x : WithBot G) ∧ (x : WithTop G) < d}

/-- If the truth of `x ∈ S` depends only on the place of `x` with respect to finitely many points,
then `S` is a finite union of points and intervals. -/
theorem qelm_pieces {G : Type w} [LinearOrder G] {P : Set G} (hP : P.Finite) {S : Set G}
    (hS : ∀ x y : G, (∀ p ∈ P, (p < x ↔ p < y) ∧ (x < p ↔ y < p)) → (x ∈ S ↔ y ∈ S)) :
    ∃ F : Set (Set G), F.Finite ∧ (∀ C ∈ F, QelmIsPiece C) ∧ S = ⋃₀ F := by
  classical
  let D : (P → Prop × Prop) → Set G :=
    fun t => {y | ∀ p : P, ((t p).1 ↔ p.1 < y) ∧ ((t p).2 ↔ y < p.1)}
  let C : G → Set G := fun x => D fun p => (p.1 < x, x < p.1)
  have hC : ∀ x, x ∈ C x := fun x p => ⟨Iff.rfl, Iff.rfl⟩
  have := hP.to_subtype
  have hD : (Set.range D).Finite := Set.finite_range D
  refine ⟨C '' S, hD.subset ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ P
    · refine Or.inl ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hC x, fun y hy => ?_⟩⟩
      have h1 := hy ⟨x, hx⟩
      exact le_antisymm (not_lt.1 fun h2 => lt_irrefl x (h1.1.2 h2))
        (not_lt.1 fun h2 => lt_irrefl x (h1.2.2 h2))
    · let P' : Finset G := hP.toFinset
      have hP' : ∀ p, p ∈ P' ↔ p ∈ P := fun p => hP.mem_toFinset
      refine Or.inr ⟨(P'.filter (· < x)).sup fun p => (p : WithBot G),
        (P'.filter (x < ·)).inf fun p => (p : WithTop G), Set.ext fun y => ?_⟩
      have h1 : (P'.filter (· < x)).sup (fun p => (p : WithBot G)) < (y : WithBot G) ↔
          ∀ p ∈ P, p < x → p < y := by
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe y)]
        refine ⟨fun h p hp hpx => WithBot.coe_lt_coe.1
          (h p (Finset.mem_filter.2 ⟨(hP' p).2 hp, hpx⟩)), fun h p hp => WithBot.coe_lt_coe.2 ?_⟩
        exact h p ((hP' p).1 (Finset.mem_filter.1 hp).1) (Finset.mem_filter.1 hp).2
      have h2 : (y : WithTop G) < (P'.filter (x < ·)).inf (fun p => (p : WithTop G)) ↔
          ∀ p ∈ P, x < p → y < p := by
        rw [Finset.lt_inf_iff (WithTop.coe_lt_top y)]
        refine ⟨fun h p hp hpx => WithTop.coe_lt_coe.1
          (h p (Finset.mem_filter.2 ⟨(hP' p).2 hp, hpx⟩)), fun h p hp => WithTop.coe_lt_coe.2 ?_⟩
        exact h p ((hP' p).1 (Finset.mem_filter.1 hp).1) (Finset.mem_filter.1 hp).2
      refine Iff.trans ?_ (and_congr h1 h2).symm
      constructor
      · exact fun h => ⟨fun p hp => (h ⟨p, hp⟩).1.1, fun p hp => (h ⟨p, hp⟩).2.1⟩
      · rintro ⟨h3, h4⟩ ⟨p, hp⟩
        have hne : p ≠ x := fun h => hx (h ▸ hp)
        refine ⟨⟨h3 p hp, fun h5 => ?_⟩, ⟨h4 p hp, fun h5 => ?_⟩⟩
        · exact hne.lt_or_gt.resolve_right fun h6 => lt_asymm h5 (h4 p hp h6)
        · exact hne.lt_or_gt.resolve_left fun h6 => lt_asymm h5 (h3 p hp h6)
  · refine Set.Subset.antisymm (fun x hx => ⟨C x, ⟨x, hx, rfl⟩, hC x⟩) ?_
    rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact (hS x y fun p hp => hy ⟨p, hp⟩).1 hx

section Line

variable {G : Type w} [AddCommGroup G] [LinearOrder G]

theorem qelm_definable_lt (c : G) :
    (Set.univ : Set G).Definable₁ qelmOagLang {x | c < x} := by
  refine Set.definable_iff_exists_formula_sum.2 ⟨qelmLtT qelmLtR
    (Term.var (Sum.inl ⟨c, trivial⟩)) (Term.var (Sum.inr 0)), Set.ext fun x => ?_⟩
  have h := (qelm_doag_compat G).ltT (Term.var (Sum.inl ⟨c, trivial⟩)) (Term.var (Sum.inr 0))
    (Sum.elim (fun m : (Set.univ : Set G) => (m : G)) x)
  exact h.symm

theorem qelm_definable_gt (c : G) :
    (Set.univ : Set G).Definable₁ qelmOagLang {x | x < c} := by
  refine Set.definable_iff_exists_formula_sum.2 ⟨qelmLtT qelmLtR
    (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩)), Set.ext fun x => ?_⟩
  have h := (qelm_doag_compat G).ltT (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨c, trivial⟩))
    (Sum.elim (fun m : (Set.univ : Set G) => (m : G)) x)
  exact h.symm

theorem qelm_piece_definable {C : Set G} (h : QelmIsPiece C) :
    (Set.univ : Set G).Definable₁ qelmOagLang C := by
  obtain ⟨c, rfl⟩ | ⟨c, d, rfl⟩ := h
  · exact Set.Definable.singleton_of_mem _ (Set.mem_univ c)
  · have h1 : (Set.univ : Set G).Definable₁ qelmOagLang {x | c < (x : WithBot G)} := by
      induction c with
      | bot =>
        have h2 : {x : Fin 1 → G | x 0 ∈ {x : G | (⊥ : WithBot G) < (x : WithBot G)}} =
            Set.univ := Set.eq_univ_of_forall fun x => WithBot.bot_lt_coe _
        rw [Set.Definable₁, h2]
        exact Set.definable_univ
      | coe c =>
        simp only [WithBot.coe_lt_coe]
        exact qelm_definable_lt c
    have h2 : (Set.univ : Set G).Definable₁ qelmOagLang {x | (x : WithTop G) < d} := by
      induction d with
      | top =>
        have h3 : {x : Fin 1 → G | x 0 ∈ {x : G | (x : WithTop G) < (⊤ : WithTop G)}} =
            Set.univ := Set.eq_univ_of_forall fun x => WithTop.coe_lt_top _
        rw [Set.Definable₁, h3]
        exact Set.definable_univ
      | coe d =>
        simp only [WithTop.coe_lt_coe]
        exact qelm_definable_gt d
    exact h1.inter h2

/-- **Corollary (Definable subsets of an ordered group).** Let `G` be an ordered divisible abelian
group. A subset of `G` is definable with parameters if and only if it is a finite union of points
and of intervals `(c, d) = {x : c < x < d}` with `c, d ∈ G ∪ {-∞, ∞}`. -/
@[book "cor:qelm-doag-line"]
theorem qelm_doag_line (hG : QelmIsDoag G) (S : Set G) :
    (Set.univ : Set G).Definable₁ qelmOagLang S ↔
      ∃ F : Set (Set G), F.Finite ∧ (∀ C ∈ F, QelmIsPiece C) ∧ S = ⋃₀ F := by
  have := hG.toIsOrderedAddMonoid
  constructor
  · intro h
    have hM := qelm_doag_compat G
    have : G ⊨ qelmDoagTheory := hM.model hG
    obtain ⟨n, a, θ, hθ, hS⟩ := qelm_definable_qf qelm_doag_eliminates h
    obtain ⟨Q, hQf, hQa, hQ⟩ := qelm_atoms.{0, 0, 0, w, w} hθ
    have := hQf.to_subtype
    choose m b hmb using fun q : Q => qelm_doag_atom.{w} (hQa q.1 q.2)
    have h1 : ∀ q : Q, ∃ p : G, m q ≠ 0 → m q • p = -(b q).realize a := fun q => by
      by_cases hq : m q = 0
      · exact ⟨0, fun h2 => absurd hq h2⟩
      · obtain h2 | h2 := lt_or_gt_of_ne hq
        · obtain ⟨p, hp⟩ := hG.zdiv ((b q).realize a) (-m q) (neg_pos.2 h2)
          exact ⟨p, fun _ => by rw [← hp, neg_smul, neg_neg]⟩
        · obtain ⟨p, hp⟩ := hG.zdiv (-(b q).realize a) (m q) h2
          exact ⟨p, fun _ => hp⟩
    choose p hp using h1
    refine qelm_pieces (Set.finite_range p) fun x y hxy => ?_
    refine (hS x).trans (Iff.trans (hQ G G _ _ _ _ fun q hq => ?_) (hS y).symm)
    refine hmb ⟨q, hq⟩ G G hM hM a x a y ?_
    have h2 := hxy _ ⟨⟨q, hq⟩, rfl⟩
    generalize (⟨q, hq⟩ : Q) = q' at h2
    by_cases h3 : m q' = 0
    · rw [h3, zero_smul, zero_smul]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h4 : ∀ t : G, m q' • t + (b q').realize a = m q' • (t - p q') := fun t => by
        rw [smul_sub, hp q' h3, sub_neg_eq_add]
      have h5 : QelmSameSign (x - p q') (y - p q') := by
        refine ⟨?_, ?_⟩
        · rw [sub_pos, sub_pos]
          exact h2.1
        · rw [sub_neg, sub_neg]
          exact h2.2
      rw [h4, h4]
      obtain h6 | h6 := lt_or_gt_of_ne h3
      · refine qelm_sameSign_neg_iff.1 ?_
        rw [← neg_smul, ← neg_smul]
        exact (qelm_sameSign_zsmul (neg_pos.2 h6)).2 h5
      · exact (qelm_sameSign_zsmul h6).2 h5
  · rintro ⟨F, hF, hFC, rfl⟩
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      rw [Set.sUnion_empty]
      exact Set.definable_empty
    | insert _ _ ih =>
      rw [Set.sUnion_insert]
      exact (qelm_piece_definable (hFC _ (Set.mem_insert _ _))).union
        (ih fun C hC => hFC C (Set.mem_insert_of_mem _ hC))

end Line

end Math3.F8
