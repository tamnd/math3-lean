/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Card
import Mathlib.ModelTheory.Definability
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 1: definable closure and algebraic closure

This module defines the two closures of a set in a structure and proves the results of Chapter 1
of the volume F8 on them.

* The rules: monotone, finite character, idempotent, and the bound for the size.
* An elementary extension does not change the closures of a set in the small model.

The main tool is the formula `mstrAtMost φ k`, which says that `φ` has at most `k` solutions.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w'

section Definitions

variable (L : Language.{u, v}) {M : Type w} [L.Structure M]

/-- **Definition (Definable closure).** Let `M` be an `L`-structure and `A ⊆ M`. An element
`b ∈ M` is definable over `A` if the set `{b}` is definable over `A`. The set `dcl(A)` of these
elements is the definable closure of `A`.

Partial: The algebraic closure in part 2 is left out here; it is `mstrAcl`. -/
@[book "def:mstr-closure"]
def mstrDcl (A : Set M) : Set M :=
  {b | A.Definable₁ L {b}}

/-- **Definition (Algebraic closure in a structure).** An element `b ∈ M` is algebraic over `A`
if it lies in a finite set that is definable over `A`. The set `acl(A)` of these elements is the
algebraic closure of `A` in `M`.

Partial: The definable closure in part 1 is left out here; it is `mstrDcl`. -/
@[book "def:mstr-closure"]
def mstrAcl (A : Set M) : Set M :=
  {b | ∃ s : Set M, s.Finite ∧ A.Definable₁ L s ∧ b ∈ s}

end Definitions

/-! ### The formula for at most `k` solutions -/

section AtMost

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {ι : Type*}

/-- The set of the solutions `m` of a formula `φ(c, m)`. -/
def mstrSol (φ : L.Formula (ι ⊕ Fin 1)) (c : ι → M) : Set M :=
  {m | φ.Realize (Sum.elim c fun _ => m)}

theorem mstr_mem_sol {φ : L.Formula (ι ⊕ Fin 1)} {c : ι → M} {m : M} :
    m ∈ mstrSol φ c ↔ φ.Realize (Sum.elim c fun _ => m) :=
  Iff.rfl

/-- A set has at most `k` elements exactly when it does not contain `k + 1` different ones. -/
theorem mstr_card_le_iff (S : Set M) (k : ℕ) :
    #S ≤ k ↔ ¬∃ z : Fin (k + 1) → M, (∀ i, z i ∈ S) ∧ ∀ i j, i ≠ j → z i ≠ z j := by
  have h : (k : Cardinal.{w}) + 1 ≤ #S ↔ Nonempty (Fin (k + 1) ↪ S) := by
    rw [← Cardinal.lift_mk_le']
    simp
  rw [← not_lt, not_iff_not, ← Cardinal.natCast_add_one_le_iff, h]
  constructor
  · rintro ⟨f⟩
    exact ⟨fun i => f i, fun i => (f i).2, fun i j hij e => hij (f.injective (Subtype.ext e))⟩
  · rintro ⟨z, hz, hd⟩
    refine ⟨⟨fun i => ⟨z i, hz i⟩, fun i j e => ?_⟩⟩
    by_contra hij
    exact hd i j hij (congrArg Subtype.val e)

/-- The formula that says that `φ(c, ·)` has at most `k` solutions. -/
noncomputable def mstrAtMost (φ : L.Formula (ι ⊕ Fin 1)) (k : ℕ) : L.Formula ι :=
  (Formula.iExs (Fin (k + 1))
    (Formula.iInf (fun i : Fin (k + 1) =>
        φ.relabel (Sum.elim Sum.inl fun _ => Sum.inr i : ι ⊕ Fin 1 → ι ⊕ Fin (k + 1))) ⊓
      Formula.iInf fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} =>
        (Term.equal (Term.var (Sum.inr p.1.1)) (Term.var (Sum.inr p.1.2)) :
          L.Formula (ι ⊕ Fin (k + 1))).not)).not

theorem mstr_realize_atMost (φ : L.Formula (ι ⊕ Fin 1)) (k : ℕ) (c : ι → M) :
    (mstrAtMost φ k).Realize c ↔ #(mstrSol φ c) ≤ k := by
  rw [mstr_card_le_iff, mstrAtMost, Formula.realize_not, not_iff_not, Formula.realize_iExs]
  refine exists_congr fun z => ?_
  rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf]
  refine and_congr (forall_congr' fun i => ?_) ⟨fun h i j hij => ?_, fun h p => ?_⟩
  · rw [Formula.realize_relabel, mstr_mem_sol]
    refine iff_of_eq (congrArg φ.Realize (funext fun x => ?_))
    cases x <;> rfl
  · have h1 := h ⟨(i, j), hij⟩
    rw [Formula.realize_not, Formula.realize_equal] at h1
    exact h1
  · rw [Formula.realize_not, Formula.realize_equal]
    exact h p.1.1 p.1.2 p.2

theorem mstr_finite_of_card_le {S : Set M} {k : ℕ} (h : #S ≤ k) : S.Finite :=
  Cardinal.lt_aleph0_iff_set_finite.1 (h.trans_lt Cardinal.natCast_lt_aleph0)

theorem mstr_card_le_ncard {S : Set M} (h : S.Finite) : #S ≤ S.ncard :=
  (Set.cast_ncard h).ge

end AtMost

/-! ### Definable sets with parameters from a family -/

section Families

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A set that a formula without parameters defines is definable over each set. -/
theorem mstr_definable_formula (A : Set M) {α : Type*} (φ : L.Formula α) :
    A.Definable L {v : α → M | φ.Realize v} :=
  (Set.empty_definable_iff.2 ⟨φ, rfl⟩).mono (Set.empty_subset A)

/-- A set is definable over the range of `c` exactly when it is the set of solutions of a formula
`φ(c, x)`. -/
theorem mstr_definable_range {ι : Type*} (c : ι → M) (s : Set M) :
    (Set.range c).Definable₁ L s ↔ ∃ φ : L.Formula (ι ⊕ Fin 1), s = mstrSol φ c := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.relabel (Sum.map (Set.rangeSplitting c) id), Set.ext fun m => ?_⟩
    have h1 := Set.ext_iff.1 hφ fun _ => m
    refine h1.trans (Iff.trans ?_ Formula.realize_relabel.symm)
    refine iff_of_eq (congrArg φ.Realize (funext fun x => ?_))
    cases x with
    | inl p => exact (Set.apply_rangeSplitting c p).symm
    | inr j => rfl
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.relabel (Sum.map (Set.rangeFactorization c) id), Set.ext fun x => ?_⟩
    refine Iff.trans ?_ Formula.realize_relabel.symm
    refine iff_of_eq (congrArg φ.Realize (funext fun y => ?_))
    cases y with
    | inl p => rfl
    | inr j => exact congrArg x (Subsingleton.elim _ _)

theorem mstr_mem_dcl_range {ι : Type*} {c : ι → M} {b : M} :
    b ∈ mstrDcl L (Set.range c) ↔ ∃ φ : L.Formula (ι ⊕ Fin 1), mstrSol φ c = {b} :=
  (mstr_definable_range c {b}).trans (exists_congr fun _ => eq_comm)

theorem mstr_mem_acl_range {ι : Type*} {c : ι → M} {b : M} :
    b ∈ mstrAcl L (Set.range c) ↔
      ∃ φ : L.Formula (ι ⊕ Fin 1), (mstrSol φ c).Finite ∧ b ∈ mstrSol φ c := by
  constructor
  · rintro ⟨s, hs, hd, hb⟩
    obtain ⟨φ, rfl⟩ := (mstr_definable_range c s).1 hd
    exact ⟨φ, hs, hb⟩
  · rintro ⟨φ, hs, hb⟩
    exact ⟨_, hs, (mstr_definable_range c _).2 ⟨φ, rfl⟩, hb⟩

end Families

/-! ### The rules -/

section Rules

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The formula `χ` in the proof of rule 4: the set of all `x` with a tuple `y`, such that each
`y p` lies in the definable set `t p`, `φ(y, ·)` has at most `k` solutions, and `x` is one of
them, is definable. -/
theorem mstr_closure_step {A : Set M} {P : Type*} [Finite P] (φ : L.Formula (P ⊕ Fin 1))
    {t : P → Set M} (ht : ∀ p, A.Definable₁ L (t p)) (k : ℕ) :
    A.Definable₁ L
      {x | ∃ y : P → M, (∀ p, y p ∈ t p) ∧ #(mstrSol φ y) ≤ k ∧ x ∈ mstrSol φ y} := by
  have h1 : A.Definable L (⋂ p, (fun g : Fin 1 ⊕ P → M => g ∘ fun _ : Fin 1 => Sum.inr p) ⁻¹'
      {x : Fin 1 → M | x 0 ∈ t p}) :=
    Set.definable_iInter_of_finite fun p => (ht p).preimage_comp _
  have h2 := (mstr_definable_formula A (mstrAtMost φ k)).preimage_comp
    (Sum.inr : P → Fin 1 ⊕ P)
  have h3 := (mstr_definable_formula A φ).preimage_comp (Sum.swap : P ⊕ Fin 1 → Fin 1 ⊕ P)
  have h := ((h1.inter h2).inter h3).exists_of_finite
  refine (congrArg (A.Definable L) (Set.ext fun x => ?_)).mp h
  refine exists_congr fun y => ?_
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  refine and_congr Iff.rfl (and_congr (mstr_realize_atMost φ k y) ?_)
  refine iff_of_eq (congrArg φ.Realize (funext fun q => ?_))
  cases q with
  | inl p => rfl
  | inr j => exact congrArg x (Subsingleton.elim _ _)

/-- The set of the last lemma is finite when all `t p` are finite. -/
theorem mstr_closure_step_finite {P : Type*} [Finite P] (φ : L.Formula (P ⊕ Fin 1))
    {t : P → Set M} (ht : ∀ p, (t p).Finite) (k : ℕ) :
    {x | ∃ y : P → M, (∀ p, y p ∈ t p) ∧ #(mstrSol φ y) ≤ k ∧ x ∈ mstrSol φ y}.Finite := by
  have hY : {y : P → M | (∀ p, y p ∈ t p) ∧ #(mstrSol φ y) ≤ k}.Finite :=
    (Set.Finite.pi' ht).subset fun _ hy => hy.1
  refine (hY.biUnion fun y hy => mstr_finite_of_card_le hy.2).subset ?_
  rintro x ⟨y, hy, hk, hx⟩
  exact Set.mem_biUnion (show y ∈ {y : P → M | _} from ⟨hy, hk⟩) hx

theorem mstr_subset_dcl (A : Set M) : A ⊆ mstrDcl L A :=
  fun _ ha => Set.Definable.singleton_of_mem L ha

theorem mstr_dcl_subset_acl (A : Set M) : mstrDcl L A ⊆ mstrAcl L A :=
  fun b hb => ⟨{b}, Set.finite_singleton b, hb, Set.mem_singleton b⟩

theorem mstr_dcl_mono {A B : Set M} (h : A ⊆ B) : mstrDcl L A ⊆ mstrDcl L B :=
  fun _ hb => Set.Definable.mono hb h

theorem mstr_acl_mono {A B : Set M} (h : A ⊆ B) : mstrAcl L A ⊆ mstrAcl L B :=
  fun _ ⟨s, hs, hd, hb⟩ => ⟨s, hs, Set.Definable.mono hd h, hb⟩

theorem mstr_dcl_idem (A : Set M) : mstrDcl L (mstrDcl L A) = mstrDcl L A := by
  refine Set.Subset.antisymm (fun b hb => ?_) (mstr_subset_dcl _)
  obtain ⟨A₀, hA₀, hd⟩ := Set.definable_iff_finitely_definable.1 hb
  have hb' : b ∈ mstrDcl L (Set.range ((↑) : ↥(A₀ : Set M) → M)) := by
    rw [Subtype.range_coe]
    exact hd
  obtain ⟨φ, hφ⟩ := mstr_mem_dcl_range.1 hb'
  have h := mstr_closure_step φ (t := fun p : (A₀ : Set M) => {(p : M)})
    (fun p => hA₀ p.2) 1
  refine (congrArg (A.Definable₁ L) (Set.ext fun x => ?_)).mp h
  constructor
  · rintro ⟨y, hy, -, hx⟩
    have hy' : y = ((↑) : ↥(A₀ : Set M) → M) := funext hy
    rw [hy', hφ] at hx
    exact hx
  · intro hx
    refine ⟨((↑) : ↥(A₀ : Set M) → M), fun p => rfl, ?_, ?_⟩
    · rw [hφ, Cardinal.mk_singleton, Nat.cast_one]
    · rw [hφ]
      exact hx

theorem mstr_acl_idem (A : Set M) : mstrAcl L (mstrAcl L A) = mstrAcl L A := by
  refine Set.Subset.antisymm ?_ ((mstr_subset_dcl _).trans (mstr_dcl_subset_acl _))
  rintro b ⟨s, hs, hsd, hbs⟩
  obtain ⟨A₀, hA₀, hd⟩ := Set.definable_iff_finitely_definable.1 hsd
  have hb' : b ∈ mstrAcl L (Set.range ((↑) : ↥(A₀ : Set M) → M)) := by
    rw [Subtype.range_coe]
    exact ⟨s, hs, hd, hbs⟩
  obtain ⟨φ, hφ, hbφ⟩ := mstr_mem_acl_range.1 hb'
  choose t ht htd hpt using fun p : (A₀ : Set M) => hA₀ p.2
  exact ⟨_, mstr_closure_step_finite φ ht _,
    mstr_closure_step φ htd (mstrSol φ ((↑) : ↥(A₀ : Set M) → M)).ncard,
    ((↑) : ↥(A₀ : Set M) → M), hpt, mstr_card_le_ncard hφ, hbφ⟩

/-- The number of the formulas with variables in `α` is at most `|α| + |L|`. -/
theorem mstr_card_formula_le (α : Type w) :
    #(L.Formula α) ≤ Cardinal.lift.{max u v} #α + Cardinal.lift.{w} (mstrSize L) := by
  have h1 : #(L.Formula α) ≤ #(Σ n, L.BoundedFormula α n) :=
    Cardinal.mk_le_of_injective (f := fun φ : L.Formula α => (⟨0, φ⟩ : Σ n, L.BoundedFormula α n))
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have h2 : ℵ₀ ≤ Cardinal.lift.{w} (mstrSize L) :=
    Cardinal.aleph0_le_lift.2 (le_max_left _ _)
  refine h1.trans (BoundedFormula.card_le.trans (max_le (h2.trans le_add_self) ?_))
  gcongr
  exact le_max_right _ _

theorem mstr_acl_card (A : Set M) :
    Cardinal.lift.{max u v} #(mstrAcl L A) ≤
      Cardinal.lift.{max u v} #A + Cardinal.lift.{w} (mstrSize L) := by
  classical
  have hA : ∀ b : mstrAcl L A, ∃ φ : L.Formula (A ⊕ Fin 1),
      (mstrSol φ ((↑) : A → M)).Finite ∧ (b : M) ∈ mstrSol φ ((↑) : A → M) := fun b => by
    refine mstr_mem_acl_range.1 ?_
    rw [Subtype.range_coe]
    exact b.2
  choose φ hφ hb using hA
  have hg : ∀ S : Set M, ∃ g : M → ℕ, S.Finite → Set.InjOn g S := fun S => by
    by_cases hS : S.Finite
    · obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 hS.countable
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hS⟩
  choose g hg using hg
  let F : mstrAcl L A → L.Formula (A ⊕ Fin 1) × ℕ := fun b =>
    (φ b, g (mstrSol (φ b) ((↑) : A → M)) b)
  have hF : Function.Injective F := by
    intro x y hxy
    have h1 : φ x = φ y := congrArg Prod.fst hxy
    have h2 : g (mstrSol (φ x) ((↑) : A → M)) x = g (mstrSol (φ y) ((↑) : A → M)) y :=
      congrArg Prod.snd hxy
    rw [← h1] at h2
    exact Subtype.ext (hg _ (hφ x) (hb x) (h1 ▸ hb y) h2)
  have h1 := Cardinal.lift_mk_le_lift_mk_of_injective hF
  have h2 : ℵ₀ ≤ Cardinal.lift.{max u v} #A + Cardinal.lift.{w} (mstrSize L) :=
    (Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans le_add_self
  have h3 : #(L.Formula (A ⊕ Fin 1)) ≤
      Cardinal.lift.{max u v} #A + Cardinal.lift.{w} (mstrSize L) := by
    refine (mstr_card_formula_le _).trans ?_
    rw [Cardinal.mk_sum, Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_lift, add_assoc]
    gcongr
    have h4 : Cardinal.lift.{max u v w, 0} #(Fin 1) ≤ Cardinal.lift.{w} (mstrSize L) := by
      rw [Cardinal.mk_fin, Nat.cast_one, Cardinal.lift_one]
      exact Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_lift.2 (le_max_left _ _))
    exact (add_le_add_left h4 _).trans
      (Cardinal.add_eq_self (Cardinal.aleph0_le_lift.2 (le_max_left _ _))).le
  have h5 : #(L.Formula (A ⊕ Fin 1) × ℕ) ≤
      Cardinal.lift.{max u v} #A + Cardinal.lift.{w} (mstrSize L) := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact Cardinal.mul_le_of_le h2 h3 h2
  exact (Cardinal.lift_umax.{w, max u v} ▸ h1).trans
    ((Cardinal.lift_id'.{w, max u v} _).le.trans h5)

/-- **Proposition (Rules for the closures).** Let `A, B ⊆ M`, and let `cl` be one of `dcl` and
`acl` in `M`.

1. `A ⊆ dcl(A) ⊆ acl(A)`.
2. If `A ⊆ B`, then `cl(A) ⊆ cl(B)`.
3. If `b ∈ cl(A)`, then `b ∈ cl(A₀)` for a finite set `A₀ ⊆ A`.
4. `cl(cl(A)) = cl(A)`.
5. `|acl(A)| ≤ |A| + |L|`.

In Lean: rules 2 to 4 are stated for `dcl` and for `acl`, and `|L|` is `mstrSize L`. -/
@[book "prop:mstr-closure-rules"]
theorem mstr_closure_rules (A B : Set M) :
    (A ⊆ mstrDcl L A ∧ mstrDcl L A ⊆ mstrAcl L A) ∧
    (A ⊆ B → mstrDcl L A ⊆ mstrDcl L B ∧ mstrAcl L A ⊆ mstrAcl L B) ∧
    ((∀ b ∈ mstrDcl L A, ∃ A₀ : Set M, A₀.Finite ∧ A₀ ⊆ A ∧ b ∈ mstrDcl L A₀) ∧
      ∀ b ∈ mstrAcl L A, ∃ A₀ : Set M, A₀.Finite ∧ A₀ ⊆ A ∧ b ∈ mstrAcl L A₀) ∧
    (mstrDcl L (mstrDcl L A) = mstrDcl L A ∧ mstrAcl L (mstrAcl L A) = mstrAcl L A) ∧
    Cardinal.lift.{max u v} #(mstrAcl L A) ≤
      Cardinal.lift.{max u v} #A + Cardinal.lift.{w} (mstrSize L) := by
  refine ⟨⟨mstr_subset_dcl A, mstr_dcl_subset_acl A⟩,
    fun h => ⟨mstr_dcl_mono h, mstr_acl_mono h⟩, ⟨fun b hb => ?_, ?_⟩,
    ⟨mstr_dcl_idem A, mstr_acl_idem A⟩, mstr_acl_card A⟩
  · obtain ⟨A₀, hA₀, hd⟩ := Set.definable_iff_finitely_definable.1 hb
    exact ⟨A₀, A₀.finite_toSet, hA₀, hd⟩
  · rintro b ⟨s, hs, hsd, hbs⟩
    obtain ⟨A₀, hA₀, hd⟩ := Set.definable_iff_finitely_definable.1 hsd
    exact ⟨A₀, A₀.finite_toSet, hA₀, s, hs, hd, hbs⟩

end Rules

/-! ### Larger models -/

section Extension

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- A formula with parameters in the small model that has finitely many solutions in one of the
two models has the same solutions in both. -/
theorem mstr_sol_extension (i : M ↪ₑ[L] N) {ι : Type*} (φ : L.Formula (ι ⊕ Fin 1)) (c : ι → M)
    (h : (mstrSol φ c).Finite ∨ (mstrSol φ (i ∘ c)).Finite) :
    mstrSol φ (i ∘ c) = i '' mstrSol φ c := by
  have key : ∀ k : ℕ, #(mstrSol φ (i ∘ c)) ≤ k ↔ #(mstrSol φ c) ≤ k := fun k =>
    (mstr_realize_atMost φ k (i ∘ c)).symm.trans
      ((i.map_formula (mstrAtMost φ k) c).trans (mstr_realize_atMost φ k c))
  have hM : (mstrSol φ c).Finite := h.elim id fun hN =>
    mstr_finite_of_card_le ((key _).1 (mstr_card_le_ncard hN))
  have h1 : #(mstrSol φ (i ∘ c)) ≤ (mstrSol φ c).ncard := (key _).2 (mstr_card_le_ncard hM)
  have hN : (mstrSol φ (i ∘ c)).Finite := mstr_finite_of_card_le h1
  have hsub : i '' mstrSol φ c ⊆ mstrSol φ (i ∘ c) := by
    rintro _ ⟨m, hm, rfl⟩
    have h2 := (i.map_formula φ (Sum.elim c fun _ => m)).2 hm
    rw [Sum.comp_elim] at h2
    exact h2
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ hN).symm
  rw [Set.ncard_image_of_injective _ i.injective]
  rw [← Set.cast_ncard hN, Nat.cast_le] at h1
  exact h1

theorem mstr_dcl_image (i : M ↪ₑ[L] N) (A : Set M) :
    mstrDcl L (i '' A) = i '' mstrDcl L A := by
  have e1 : i '' A = Set.range (i ∘ ((↑) : A → M)) := by rw [Set.range_comp, Subtype.range_coe]
  have e2 : mstrDcl L A = mstrDcl L (Set.range ((↑) : A → M)) := by rw [Subtype.range_coe]
  rw [e1, e2]
  ext n
  rw [mstr_mem_dcl_range]
  constructor
  · rintro ⟨φ, hφ⟩
    have h := mstr_sol_extension i φ _ (Or.inr (hφ ▸ Set.finite_singleton n))
    rw [hφ] at h
    obtain ⟨m, hm, rfl⟩ : n ∈ i '' mstrSol φ ((↑) : A → M) := h ▸ Set.mem_singleton n
    refine ⟨m, mstr_mem_dcl_range.2 ⟨φ, ?_⟩, rfl⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hm, fun x hx => i.injective ?_⟩
    exact Set.mem_singleton_iff.1 (h.symm ▸ Set.mem_image_of_mem i hx)
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨φ, hφ⟩ := mstr_mem_dcl_range.1 hm
    refine ⟨φ, ?_⟩
    rw [mstr_sol_extension i φ _ (Or.inl (hφ ▸ Set.finite_singleton m)), hφ, Set.image_singleton]

theorem mstr_acl_image (i : M ↪ₑ[L] N) (A : Set M) :
    mstrAcl L (i '' A) = i '' mstrAcl L A := by
  have e1 : i '' A = Set.range (i ∘ ((↑) : A → M)) := by rw [Set.range_comp, Subtype.range_coe]
  have e2 : mstrAcl L A = mstrAcl L (Set.range ((↑) : A → M)) := by rw [Subtype.range_coe]
  rw [e1, e2]
  ext n
  rw [mstr_mem_acl_range]
  constructor
  · rintro ⟨φ, hφ, hn⟩
    have e := mstr_sol_extension i φ _ (Or.inr hφ)
    rw [e] at hφ hn
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨m, mstr_mem_acl_range.2 ⟨φ, hφ.of_finite_image i.injective.injOn, hm⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨φ, hφ, hm⟩ := mstr_mem_acl_range.1 hm
    refine ⟨φ, ?_⟩
    rw [mstr_sol_extension i φ _ (Or.inl hφ)]
    exact ⟨hφ.image i, Set.mem_image_of_mem i hm⟩

/-- **Proposition (Closures in an elementary extension).** Let `M ≼ N` and `A ⊆ M`. Then
`dcl(A)` in `N` is equal to `dcl(A)` in `M`, and `acl(A)` in `N` is equal to `acl(A)` in `M`. In
particular each elementary substructure of `N` that contains `A` contains `acl(A)` of `N`.

In Lean: `M ≼ N` is an elementary embedding `i : M ↪ₑ[L] N`, so the sets of `M` are sent to `N`
by `i`. The last part is stated for each elementary substructure `S` of `N`. -/
@[book "prop:mstr-closure-extension"]
theorem mstr_closure_extension (i : M ↪ₑ[L] N) (A : Set M) :
    mstrDcl L (i '' A) = i '' mstrDcl L A ∧ mstrAcl L (i '' A) = i '' mstrAcl L A ∧
    ∀ (S : L.ElementarySubstructure N) (B : Set N), B ⊆ S → mstrAcl L B ⊆ S := by
  refine ⟨mstr_dcl_image i A, mstr_acl_image i A, fun S B hB => ?_⟩
  have h1 : S.subtype '' (((↑) : S → N) ⁻¹' B) = B :=
    (Subtype.image_preimage_coe (S : Set N) B).trans (Set.inter_eq_right.2 hB)
  have h2 := mstr_acl_image S.subtype (((↑) : S → N) ⁻¹' B)
  rw [h1] at h2
  rw [h2]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end Extension

end Math3.F8
