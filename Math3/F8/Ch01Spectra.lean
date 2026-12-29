/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Finsupp
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 1: counting models

This module defines the number `I(T, κ)` of the models of a theory `T` of the size `κ`, where
isomorphic models count as one, and it computes this number for the running examples of the volume
F8: infinite sets, infinite vector spaces over a field, dense linear orders without endpoints, and
algebraically closed fields.

* `mstrSpectrum T κ` is `I(T, κ)`.
* `mstrSpaceTheory K` is the theory `T_K` of the infinite vector spaces over `K`.
* The theories of the other examples are `infiniteTheory`, `dlo` and `ACF p` of Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Function
open scoped Cardinal

universe u v w

/-! ### The number of models of one size -/

section Spectrum

variable {L : Language.{u, v}}

/-- The models of `T` of the size `κ`. -/
def MstrModelsOf (T : L.Theory) (κ : Cardinal.{w}) : Type max u v (w + 1) :=
  {M : Theory.ModelType.{u, v, w} T // #M = κ}

/-- Two models of the size `κ` are equivalent if and only if they are isomorphic. -/
@[instance_reducible]
def mstrIsoSetoid (T : L.Theory) (κ : Cardinal.{w}) : Setoid (MstrModelsOf T κ) where
  r M N := Nonempty (M.1 ≃[L] N.1)
  iseqv :=
    ⟨fun M => ⟨Language.Equiv.refl L M.1⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

/-- The number `I(T, κ)` of the models of `T` of the size `κ`, where isomorphic models count as
one. -/
noncomputable def mstrSpectrum (T : L.Theory) (κ : Cardinal.{w}) : Cardinal.{max u v (w + 1)} :=
  #(Quotient (mstrIsoSetoid T κ))

/-- If an invariant takes equal values exactly on isomorphic models, the number of models is the
number of the values. -/
theorem mstr_spectrum_range {T : L.Theory} {κ : Cardinal.{w}} {C : Type max u v (w + 1)}
    (inv : MstrModelsOf T κ → C) (h : ∀ M N, inv M = inv N ↔ Nonempty (M.1 ≃[L] N.1)) :
    mstrSpectrum T κ = #(Set.range inv) := by
  refine Cardinal.mk_congr (Equiv.ofBijective
    (Quotient.lift (s := mstrIsoSetoid T κ) (fun M => (⟨inv M, M, rfl⟩ : Set.range inv))
      fun M N hMN => Subtype.ext ((h M N).2 hMN)) ⟨?_, ?_⟩)
  · rintro ⟨M⟩ ⟨N⟩ hMN
    exact Quotient.sound (s := mstrIsoSetoid T κ) ((h M N).1 (congrArg Subtype.val hMN))
  · rintro ⟨_, M, rfl⟩
    exact ⟨Quotient.mk (mstrIsoSetoid T κ) M, rfl⟩

/-- A theory that is categorical in `κ` and has a model of the size `κ` has one model of this
size. -/
theorem mstr_spectrum_one {T : L.Theory} {κ : Cardinal.{w}} (hT : κ.Categorical T)
    (M : Theory.ModelType.{u, v, w} T) (hM : #M = κ) : mstrSpectrum T κ = 1 := by
  refine Cardinal.eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk (mstrIsoSetoid T κ) ⟨M, hM⟩⟩⟩
  rintro ⟨A⟩ ⟨B⟩
  exact Quotient.sound (s := mstrIsoSetoid T κ) (hT A.1 B.1 A.2 B.2)

/-- A theory without models of the size `κ` has no model of this size to count. -/
theorem mstr_spectrum_zero {T : L.Theory} {κ : Cardinal.{w}}
    (h : ∀ M : Theory.ModelType.{u, v, w} T, #M ≠ κ) : mstrSpectrum T κ = 0 := by
  refine Cardinal.mk_eq_zero_iff.2 ⟨?_⟩
  rintro ⟨M⟩
  exact h M.1 M.2

/-- Two models of the size `κ` that are not isomorphic give `2 ≤ I(T, κ)`. -/
theorem mstr_two_le_spectrum {T : L.Theory} {κ : Cardinal.{w}}
    (M N : Theory.ModelType.{u, v, w} T) (hM : #M = κ) (hN : #N = κ)
    (h : ¬ Nonempty (M ≃[L] N)) : 2 ≤ mstrSpectrum T κ :=
  Cardinal.two_le_iff.2 ⟨Quotient.mk (mstrIsoSetoid T κ) ⟨M, hM⟩,
    Quotient.mk (mstrIsoSetoid T κ) ⟨N, hN⟩,
    fun e => h (Quotient.exact (s := mstrIsoSetoid T κ) e)⟩

end Spectrum

/-! ### Infinite sets -/

/-- **Proposition (Models of the running examples), part 1.** Let `κ` be an infinite cardinal.
Then `I(T_∞, κ) = 1`, where `T_∞` is the theory of infinite sets in the language without symbols.
The theory `T_∞` is complete.

In Lean: `T_∞` is `Language.empty.infiniteTheory`, whose axioms say for each `n` that there are at
least `n` elements.

Partial: Parts 2 to 5 are left out here; they are `mstr_spectra_finite_field`,
`mstr_spectra_infinite_field`, `mstr_spectra_orders` and `mstr_spectra_fields`. -/
@[book "prop:mstr-spectra"]
theorem mstr_spectra_sets :
    (∀ κ : Cardinal.{w}, ℵ₀ ≤ κ → mstrSpectrum Language.empty.infiniteTheory κ = 1) ∧
      Language.empty.infiniteTheory.IsComplete := by
  refine ⟨fun κ hκ => ?_, Cardinal.empty_infinite_Theory_isComplete⟩
  let _ : Language.empty.Structure κ.out := emptyStructure
  have : Infinite κ.out := Cardinal.infinite_iff.2 (by rwa [Cardinal.mk_out])
  exact mstr_spectrum_one (Cardinal.empty_theory_categorical κ _)
    (Theory.ModelType.of _ κ.out) (Cardinal.mk_out κ)

/-! ### The language and the theory of vector spaces -/

section SpaceLanguage

/-- The function symbols of the language of vector spaces over `K`: a constant `0`, a binary
symbol `+`, and a unary symbol for each scalar. -/
inductive MstrSpaceFunctions (K : Type u) : ℕ → Type u
  | zero : MstrSpaceFunctions K 0
  | add : MstrSpaceFunctions K 2
  | smul (a : K) : MstrSpaceFunctions K 1

/-- The language `L_K` of the vector spaces over `K`. It has no relation symbols. -/
def mstrSpaceLang (K : Type u) : Language.{u, 0} :=
  ⟨MstrSpaceFunctions K, fun _ => Empty⟩

variable (K : Type u)

/-- The symbol `0` of the language of vector spaces. -/
abbrev mstrZeroF : (mstrSpaceLang K).Functions 0 := MstrSpaceFunctions.zero

/-- The symbol `+` of the language of vector spaces. -/
abbrev mstrAddF : (mstrSpaceLang K).Functions 2 := MstrSpaceFunctions.add

variable {K} in
/-- The symbol of a scalar in the language of vector spaces. -/
abbrev mstrSmulF (a : K) : (mstrSpaceLang K).Functions 1 := MstrSpaceFunctions.smul a

/-- The symbols of the language of vector spaces are `0`, `+` and the scalars. -/
def mstrSpaceSymbols : (Σ n, (mstrSpaceLang K).Functions n) ≃ Option (Option K) where
  toFun
    | ⟨_, MstrSpaceFunctions.zero⟩ => none
    | ⟨_, MstrSpaceFunctions.add⟩ => some none
    | ⟨_, MstrSpaceFunctions.smul a⟩ => some (some a)
  invFun
    | none => ⟨0, mstrZeroF K⟩
    | some none => ⟨2, mstrAddF K⟩
    | some (some a) => ⟨1, mstrSmulF a⟩
  left_inv := by rintro ⟨_, _ | _ | a⟩ <;> rfl
  right_inv := by rintro (_ | _ | a) <;> rfl

/-- The size of the language `L_K` is `max(ℵ₀, |K|)`. -/
theorem mstr_space_size : mstrSize (mstrSpaceLang K) = max ℵ₀ #K := by
  have hE : IsEmpty (Σ n, (mstrSpaceLang K).Relations n) := ⟨fun r => Empty.elim r.2⟩
  have h : (mstrSpaceLang K).card = #K + 1 + 1 := by
    have e : (mstrSpaceLang K).Symbols ≃ Option (Option K) :=
      (Equiv.sumEmpty _ _).trans (mstrSpaceSymbols K)
    exact (Cardinal.mk_congr e).trans (by rw [Cardinal.mk_option, Cardinal.mk_option])
  rw [mstrSize, h]
  refine le_antisymm (max_le (le_max_left _ _) ?_)
    (max_le_max le_rfl (le_self_add.trans le_self_add))
  rcases lt_or_ge #K ℵ₀ with hK | hK
  · exact (Cardinal.add_lt_aleph0 (Cardinal.add_lt_aleph0 hK Cardinal.one_lt_aleph0)
      Cardinal.one_lt_aleph0).le.trans (le_max_left _ _)
  · rw [Cardinal.add_one_eq hK, Cardinal.add_one_eq hK]
    exact le_max_right _ _

/-- The constant `0` of a structure for the language of vector spaces. -/
def mstrOZero (M : Type w) [(mstrSpaceLang K).Structure M] : M :=
  funMap (mstrZeroF K) ![]

variable {M : Type w} [(mstrSpaceLang K).Structure M]

/-- The addition of a structure for the language of vector spaces. -/
def mstrOAdd (x y : M) : M :=
  funMap (mstrAddF K) ![x, y]

variable {K} in
/-- The multiplication by a scalar in a structure for the language of vector spaces. -/
def mstrOSmul (a : K) (x : M) : M :=
  funMap (mstrSmulF a) ![x]

/-- The term `0`. -/
def mstrZeroT : (mstrSpaceLang K).Term (Fin 3) :=
  Term.func (mstrZeroF K) ![]

variable {K} in
/-- The term `s + t`. -/
def mstrAddT (s t : (mstrSpaceLang K).Term (Fin 3)) : (mstrSpaceLang K).Term (Fin 3) :=
  (mstrAddF K).apply₂ s t

variable {K} in
/-- The term `a • t`. -/
def mstrSmulT (a : K) (t : (mstrSpaceLang K).Term (Fin 3)) : (mstrSpaceLang K).Term (Fin 3) :=
  (mstrSmulF a).apply₁ t

/-- The variable with the number `i`. -/
def mstrVarT (i : Fin 3) : (mstrSpaceLang K).Term (Fin 3) :=
  Term.var i

theorem mstr_realize_zeroT (x : Fin 3 → M) : (mstrZeroT K).realize x = mstrOZero K M :=
  congrArg (funMap (mstrZeroF K)) (Subsingleton.elim _ _)

variable {K} in
theorem mstr_realize_addT (s t : (mstrSpaceLang K).Term (Fin 3)) (x : Fin 3 → M) :
    (mstrAddT s t).realize x = mstrOAdd K (s.realize x) (t.realize x) :=
  Term.realize_functions_apply₂

variable {K} in
theorem mstr_realize_smulT (a : K) (t : (mstrSpaceLang K).Term (Fin 3)) (x : Fin 3 → M) :
    (mstrSmulT a t).realize x = mstrOSmul a (t.realize x) :=
  Term.realize_functions_apply₁

theorem mstr_realize_varT (i : Fin 3) (x : Fin 3 → M) : (mstrVarT K i).realize x = x i :=
  rfl

variable {K} in
/-- The sentence that says that the terms `s` and `t` are equal for all values of the
variables. -/
noncomputable def mstrLaw (s t : (mstrSpaceLang K).Term (Fin 3)) : (mstrSpaceLang K).Sentence :=
  mstrAll (s.equal t)

variable {K} in
theorem mstr_realize_law (s t : (mstrSpaceLang K).Term (Fin 3)) :
    M ⊨ mstrLaw s t ↔ ∀ x : Fin 3 → M, s.realize x = t.realize x :=
  (mstr_realize_all M _).trans (forall_congr' fun _ => Formula.realize_equal)

variable [Field K]

/-- The axioms of the vector spaces over `K`. -/
inductive MstrSpaceAxiom : (mstrSpaceLang K).Sentence → Prop
  | add_assoc : MstrSpaceAxiom (mstrLaw
      (mstrAddT (mstrAddT (mstrVarT K 0) (mstrVarT K 1)) (mstrVarT K 2))
      (mstrAddT (mstrVarT K 0) (mstrAddT (mstrVarT K 1) (mstrVarT K 2))))
  | add_comm : MstrSpaceAxiom (mstrLaw (mstrAddT (mstrVarT K 0) (mstrVarT K 1))
      (mstrAddT (mstrVarT K 1) (mstrVarT K 0)))
  | zero_add : MstrSpaceAxiom (mstrLaw (mstrAddT (mstrZeroT K) (mstrVarT K 0)) (mstrVarT K 0))
  | neg_add : MstrSpaceAxiom (mstrLaw (mstrAddT (mstrSmulT (-1) (mstrVarT K 0)) (mstrVarT K 0))
      (mstrZeroT K))
  | smul_add (a : K) : MstrSpaceAxiom (mstrLaw
      (mstrSmulT a (mstrAddT (mstrVarT K 0) (mstrVarT K 1)))
      (mstrAddT (mstrSmulT a (mstrVarT K 0)) (mstrSmulT a (mstrVarT K 1))))
  | add_smul (a b : K) : MstrSpaceAxiom (mstrLaw (mstrSmulT (a + b) (mstrVarT K 0))
      (mstrAddT (mstrSmulT a (mstrVarT K 0)) (mstrSmulT b (mstrVarT K 0))))
  | mul_smul (a b : K) : MstrSpaceAxiom (mstrLaw (mstrSmulT (a * b) (mstrVarT K 0))
      (mstrSmulT a (mstrSmulT b (mstrVarT K 0))))
  | one_smul : MstrSpaceAxiom (mstrLaw (mstrSmulT 1 (mstrVarT K 0)) (mstrVarT K 0))

/-- The theory of all vector spaces over `K`. -/
def mstrSpaceAxioms : (mstrSpaceLang K).Theory :=
  {σ | MstrSpaceAxiom K σ}

/-- The theory `T_K` of the infinite vector spaces over `K`. -/
def mstrSpaceTheory : (mstrSpaceLang K).Theory :=
  mstrSpaceAxioms K ∪ (mstrSpaceLang K).infiniteTheory

/-- The laws of a vector space for the operations of a structure. -/
structure MstrSpaceLaws (M : Type w) [(mstrSpaceLang K).Structure M] : Prop where
  add_assoc : ∀ x y z : M,
    mstrOAdd K (mstrOAdd K x y) z = mstrOAdd K x (mstrOAdd K y z)
  add_comm : ∀ x y : M, mstrOAdd K x y = mstrOAdd K y x
  zero_add : ∀ x : M, mstrOAdd K (mstrOZero K M) x = x
  neg_add : ∀ x : M, mstrOAdd K (mstrOSmul (-1 : K) x) x = mstrOZero K M
  smul_add : ∀ (a : K) (x y : M),
    mstrOSmul a (mstrOAdd K x y) = mstrOAdd K (mstrOSmul a x) (mstrOSmul a y)
  add_smul : ∀ (a b : K) (x : M),
    mstrOSmul (a + b) x = mstrOAdd K (mstrOSmul a x) (mstrOSmul b x)
  mul_smul : ∀ (a b : K) (x : M), mstrOSmul (a * b) x = mstrOSmul a (mstrOSmul b x)
  one_smul : ∀ x : M, mstrOSmul (1 : K) x = x

/-- A structure is a model of the axioms if and only if its operations satisfy the laws of a
vector space. -/
theorem mstr_space_axioms_iff : M ⊨ mstrSpaceAxioms K ↔ MstrSpaceLaws K M := by
  constructor
  · intro h
    have law : ∀ s t, MstrSpaceAxiom K (mstrLaw s t) →
        ∀ x : Fin 3 → M, s.realize x = t.realize x :=
      fun s t hs => (mstr_realize_law s t).1 (Theory.model_iff _ |>.1 h _ hs)
    refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun a x y => ?_,
      fun a b x => ?_, fun a b x => ?_, fun x => ?_⟩
    · have h := law _ _ .add_assoc ![x, y, z]
      simp only [mstr_realize_addT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ .add_comm ![x, y, y]
      simp only [mstr_realize_addT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ .zero_add ![x, x, x]
      simp only [mstr_realize_addT, mstr_realize_zeroT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ .neg_add ![x, x, x]
      simp only [mstr_realize_addT, mstr_realize_smulT, mstr_realize_zeroT,
        mstr_realize_varT] at h
      exact h
    · have h := law _ _ (.smul_add a) ![x, y, y]
      simp only [mstr_realize_addT, mstr_realize_smulT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ (.add_smul a b) ![x, x, x]
      simp only [mstr_realize_addT, mstr_realize_smulT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ (.mul_smul a b) ![x, x, x]
      simp only [mstr_realize_smulT, mstr_realize_varT] at h
      exact h
    · have h := law _ _ .one_smul ![x, x, x]
      simp only [mstr_realize_smulT, mstr_realize_varT] at h
      exact h
  · intro h
    refine (Theory.model_iff _).2 ?_
    rintro φ (hφ : MstrSpaceAxiom K φ)
    cases hφ <;> refine (mstr_realize_law _ _).2 fun x => ?_ <;>
      simp only [mstr_realize_addT, mstr_realize_smulT, mstr_realize_zeroT, mstr_realize_varT]
    · exact h.add_assoc _ _ _
    · exact h.add_comm _ _
    · exact h.zero_add _
    · exact h.neg_add _
    · exact h.smul_add _ _ _
    · exact h.add_smul _ _ _
    · exact h.mul_smul _ _ _
    · exact h.one_smul _

/-- The operations of a structure are the operations of a vector space on the same set. -/
structure MstrSpaceCompat (V : Type w) [AddCommGroup V] [Module K V]
    [(mstrSpaceLang K).Structure V] : Prop where
  zero : ∀ x : Fin 0 → V, funMap (mstrZeroF K) x = 0
  add : ∀ x : Fin 2 → V, funMap (mstrAddF K) x = x 0 + x 1
  smul : ∀ (a : K) (x : Fin 1 → V), funMap (mstrSmulF a) x = a • x 0

/-- The structure for the language of vector spaces on a vector space. -/
@[instance_reducible]
def mstrSpaceStructure (V : Type w) [AddCommGroup V] [Module K V] :
    (mstrSpaceLang K).Structure V where
  funMap
    | MstrSpaceFunctions.zero => fun _ => 0
    | MstrSpaceFunctions.add => fun x => x 0 + x 1
    | MstrSpaceFunctions.smul a => fun x => a • x 0
  RelMap r := Empty.elim r

variable {K}

theorem mstr_spaceStructure_compat (V : Type w) [AddCommGroup V] [Module K V] :
    @MstrSpaceCompat K _ V _ _ (mstrSpaceStructure K V) :=
  @MstrSpaceCompat.mk K _ V _ _ (mstrSpaceStructure K V)
    (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The operations of a vector space satisfy the laws. -/
theorem MstrSpaceCompat.laws {V : Type w} [AddCommGroup V] [Module K V]
    [(mstrSpaceLang K).Structure V] (h : MstrSpaceCompat K V) : MstrSpaceLaws K V := by
  have h0 : mstrOZero K V = 0 := h.zero _
  have h1 : ∀ x y : V, mstrOAdd K x y = x + y := fun x y => h.add _
  have h2 : ∀ (a : K) (x : V), mstrOSmul a x = a • x := fun a x => h.smul a _
  constructor <;> intros <;> simp only [h0, h1, h2]
  · exact _root_.add_assoc _ _ _
  · exact _root_.add_comm _ _
  · exact _root_.zero_add _
  · rw [neg_smul, _root_.one_smul, neg_add_cancel]
  · exact _root_.smul_add _ _ _
  · exact _root_.add_smul _ _ _
  · exact SemigroupAction.mul_smul _ _ _
  · exact _root_.one_smul _ _

/-- The group of a structure that satisfies the laws. -/
@[instance_reducible]
def MstrSpaceLaws.group (h : MstrSpaceLaws K M) : AddCommGroup M where
  add x y := mstrOAdd K x y
  zero := mstrOZero K M
  neg x := mstrOSmul (-1 : K) x
  add_assoc := h.add_assoc
  zero_add := h.zero_add
  add_zero x := (h.add_comm _ _).trans (h.zero_add x)
  neg_add_cancel := h.neg_add
  add_comm := h.add_comm
  nsmul := @nsmulRec M ⟨mstrOZero K M⟩ ⟨fun x y => mstrOAdd K x y⟩
  zsmul := @zsmulRec M ⟨mstrOZero K M⟩ ⟨fun x y => mstrOAdd K x y⟩
    ⟨fun x => mstrOSmul (-1 : K) x⟩ (@nsmulRec M ⟨mstrOZero K M⟩ ⟨fun x y => mstrOAdd K x y⟩)

/-- The vector space of a structure that satisfies the laws. -/
@[instance_reducible]
def MstrSpaceLaws.module (h : MstrSpaceLaws K M) :
    @Module K M _ h.group.toAddCommMonoid :=
  letI := h.group
  letI : SMul K M := ⟨fun a x => mstrOSmul a x⟩
  Module.ofMinimalAxioms h.smul_add h.add_smul h.mul_smul h.one_smul

theorem MstrSpaceLaws.compat (h : MstrSpaceLaws K M) :
    @MstrSpaceCompat K _ M h.group h.module _ := by
  let := h.group
  let := h.module
  refine ⟨fun x => ?_, fun x => ?_, fun a x => ?_⟩
  · exact congrArg (funMap (mstrZeroF K)) (Subsingleton.elim _ _)
  · refine congrArg (funMap (mstrAddF K)) (funext fun i => ?_)
    fin_cases i <;> rfl
  · refine congrArg (funMap (mstrSmulF a)) (funext fun i => ?_)
    fin_cases i
    rfl

/-- Two vector spaces over `K` have the same dimension if and only if they are isomorphic as
structures. -/
theorem mstr_space_iso_iff {V W : Type w} [AddCommGroup V] [Module K V]
    [(mstrSpaceLang K).Structure V] [AddCommGroup W] [Module K W]
    [(mstrSpaceLang K).Structure W] (hV : MstrSpaceCompat K V) (hW : MstrSpaceCompat K W) :
    Module.rank K V = Module.rank K W ↔ Nonempty (V ≃[mstrSpaceLang K] W) := by
  constructor
  · intro h
    obtain ⟨f⟩ := nonempty_linearEquiv_of_rank_eq h
    refine ⟨{ f.toEquiv with map_fun' := fun {n} g x => ?_, map_rel' := fun r _ => ?_ }⟩
    · cases g with
      | zero => exact (congrArg f (hV.zero x)).trans ((map_zero f).trans (hW.zero _).symm)
      | add => exact (congrArg f (hV.add x)).trans ((map_add f _ _).trans (hW.add (f ∘ x)).symm)
      | smul a =>
        exact (congrArg f (hV.smul a x)).trans
          ((map_smul f a _).trans (hW.smul a (f ∘ x)).symm)
    · exact Empty.elim r
  · rintro ⟨e⟩
    have h1 : ∀ x y : V, e (x + y) = e x + e y := fun x y => by
      have h := e.map_fun (mstrAddF K) ![x, y]
      rw [hV.add, hW.add] at h
      exact h
    have h2 : ∀ (a : K) (x : V), e (a • x) = a • e x := fun a x => by
      have h := e.map_fun (mstrSmulF a) ![x]
      rw [hV.smul, hW.smul] at h
      exact h
    exact LinearEquiv.rank_eq { e.toEquiv with map_add' := h1, map_smul' := h2 }

theorem mstr_space_model_laws (M : Type w) [(mstrSpaceLang K).Structure M]
    [h : M ⊨ mstrSpaceTheory K] : MstrSpaceLaws K M :=
  (mstr_space_axioms_iff K).1 (Theory.model_union_iff.1 h).1

theorem mstr_space_model_infinite (M : Type w) [(mstrSpaceLang K).Structure M]
    [h : M ⊨ mstrSpaceTheory K] : Infinite M :=
  (model_infiniteTheory_iff (mstrSpaceLang K)).1 (Theory.model_union_iff.1 h).2

theorem mstr_space_model (V : Type w) [AddCommGroup V] [Module K V] [Infinite V]
    [(mstrSpaceLang K).Structure V] (h : MstrSpaceCompat K V) : V ⊨ mstrSpaceTheory K :=
  Theory.model_union_iff.2 ⟨(mstr_space_axioms_iff K).2 h.laws, inferInstance⟩

variable (K) in
/-- The dimension of a model of `T_K`. -/
noncomputable def mstrModelRank (M : Type w) [(mstrSpaceLang K).Structure M]
    [M ⊨ mstrSpaceTheory K] : Cardinal.{w} :=
  @Module.rank K M _ (mstr_space_model_laws (K := K) M).group.toAddCommMonoid
    (mstr_space_model_laws (K := K) M).module

theorem mstr_modelRank_congr {M V : Type w} [(mstrSpaceLang K).Structure M]
    [M ⊨ mstrSpaceTheory K] [AddCommGroup V] [Module K V] [(mstrSpaceLang K).Structure V]
    (hV : MstrSpaceCompat K V) :
    mstrModelRank K M = Module.rank K V ↔ Nonempty (M ≃[mstrSpaceLang K] V) := by
  let := (mstr_space_model_laws (K := K) M).group
  let := (mstr_space_model_laws (K := K) M).module
  exact mstr_space_iso_iff (mstr_space_model_laws (K := K) M).compat hV

/-- Two models of `T_K` are isomorphic if and only if they have the same dimension. -/
theorem mstr_modelRank_iff {M N : Type w} [(mstrSpaceLang K).Structure M]
    [M ⊨ mstrSpaceTheory K] [(mstrSpaceLang K).Structure N] [N ⊨ mstrSpaceTheory K] :
    mstrModelRank K M = mstrModelRank K N ↔ Nonempty (M ≃[mstrSpaceLang K] N) := by
  let := (mstr_space_model_laws (K := K) N).group
  let := (mstr_space_model_laws (K := K) N).module
  exact mstr_modelRank_congr (mstr_space_model_laws (K := K) N).compat

end SpaceLanguage

/-! ### The sizes of vector spaces -/

section SpaceSizes

variable {K : Type u} [Field K]

/-- An infinite vector space over a finite field has the size of its bases. -/
theorem mstr_space_card_finite [Finite K] (V : Type u) [AddCommGroup V] [Module K V]
    [Infinite V] : Module.rank K V = #V := by
  obtain ⟨⟨ι, B⟩⟩ := Module.Free.exists_basis (R := K) (M := V)
  have hι : Infinite ι := by
    by_contra h
    have : Finite ι := not_infinite_iff_finite.1 h
    have : Finite V :=
      Finite.of_equiv (ι → K) (Finsupp.equivFunOnFinite.symm.trans B.repr.toEquiv.symm)
    exact not_finite V
  rw [Cardinal.mk_congr B.repr.toEquiv, Cardinal.mk_finsupp_of_infinite, B.mk_eq_rank'',
    ← B.mk_eq_rank'']
  exact (max_eq_left ((Cardinal.lt_aleph0_of_finite K).le.trans (Cardinal.aleph0_le_mk ι))).symm

/-- A vector space `V ≠ 0` with the dimension `δ` over an infinite field `K` has the size
`max(δ, |K|)`. -/
theorem mstr_space_card_infinite [Infinite K] (V : Type u) [AddCommGroup V] [Module K V]
    [Infinite V] : #V = max (Module.rank K V) #K := by
  obtain ⟨⟨ι, B⟩⟩ := Module.Free.exists_basis (R := K) (M := V)
  have hι : Nonempty ι := B.index_nonempty
  rw [Cardinal.mk_congr B.repr.toEquiv, Cardinal.mk_finsupp_of_infinite', B.mk_eq_rank'']

variable (M : Type u) [(mstrSpaceLang K).Structure M] [M ⊨ mstrSpaceTheory K]

theorem mstr_model_card_finite [Finite K] : mstrModelRank K M = #M := by
  let := (mstr_space_model_laws (K := K) M).group
  let := (mstr_space_model_laws (K := K) M).module
  have := mstr_space_model_infinite (K := K) M
  exact mstr_space_card_finite M

theorem mstr_model_card_infinite [Infinite K] : #M = max (mstrModelRank K M) #K := by
  let := (mstr_space_model_laws (K := K) M).group
  let := (mstr_space_model_laws (K := K) M).module
  have := mstr_space_model_infinite (K := K) M
  exact mstr_space_card_infinite M

theorem mstr_model_rank_pos : 1 ≤ mstrModelRank K M := by
  let := (mstr_space_model_laws (K := K) M).group
  let := (mstr_space_model_laws (K := K) M).module
  have := mstr_space_model_infinite (K := K) M
  exact Cardinal.one_le_iff_pos.2 (rank_pos (R := K) (M := M))

variable (K) in
/-- For each `δ ≥ 1`, which must be infinite for a finite field, there is a model of `T_K` with
the dimension `δ`. -/
theorem mstr_space_exists (δ : Cardinal.{u}) (h1 : 1 ≤ δ) (h : ℵ₀ ≤ max δ #K) :
    ∃ N : Theory.ModelType.{u, 0, u} (mstrSpaceTheory K), mstrModelRank K N = δ := by
  have hne : Nonempty δ.out := Cardinal.mk_ne_zero_iff.1 (by
    rw [Cardinal.mk_out]
    exact Cardinal.one_le_iff_ne_zero.1 h1)
  have hinf : Infinite (δ.out →₀ K) := by
    rcases le_max_iff.1 h with h | h
    · have : Infinite δ.out := Cardinal.infinite_iff.2 (by rwa [Cardinal.mk_out])
      infer_instance
    · have : Infinite K := Cardinal.infinite_iff.2 h
      infer_instance
  let _ := mstrSpaceStructure K (δ.out →₀ K)
  have hc := mstr_spaceStructure_compat (K := K) (δ.out →₀ K)
  have := mstr_space_model _ hc
  refine ⟨Theory.ModelType.of _ (δ.out →₀ K), ?_⟩
  exact ((mstr_modelRank_congr hc).2 ⟨Language.Equiv.refl _ _⟩).trans
    ((rank_finsupp_self' K).trans (Cardinal.mk_out δ))

/-- `T_K` is categorical in each infinite size above the size of `K`, and in each infinite size
if `K` is finite. -/
theorem mstr_space_categorical (κ : Cardinal.{u}) (h : Finite K ∨ #K < κ) :
    κ.Categorical (mstrSpaceTheory K) := by
  have key : ∀ M : Theory.ModelType.{u, 0, u} (mstrSpaceTheory K), #M = κ →
      mstrModelRank K M = κ := by
    intro M hM
    rcases finite_or_infinite K with hK | hK
    · exact (mstr_model_card_finite M).trans hM
    · have hlt : #K < κ := h.resolve_left (not_finite_iff_infinite.2 hK)
      have hmax := (mstr_model_card_infinite (K := K) M).symm.trans hM
      rcases max_choice (mstrModelRank K M) #K with e | e
      · exact e.symm.trans hmax
      · exact absurd (e.symm.trans hmax) hlt.ne
  exact fun M N hM hN => mstr_modelRank_iff.1 ((key M hM).trans (key N hN).symm)

/-- In the sizes of `mstr_space_categorical` there is exactly one model of `T_K`. -/
theorem mstr_space_spectrum_one (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (h : Finite K ∨ #K < κ) :
    mstrSpectrum (mstrSpaceTheory K) κ = 1 := by
  obtain ⟨M, hM⟩ := mstr_space_exists K κ (Cardinal.one_le_aleph0.trans hκ)
    (hκ.trans (le_max_left _ _))
  refine mstr_spectrum_one (mstr_space_categorical κ h) M ?_
  rcases finite_or_infinite K with hK | hK
  · exact (mstr_model_card_finite M).symm.trans hM
  · have hlt : #K < κ := h.resolve_left (not_finite_iff_infinite.2 hK)
    rw [mstr_model_card_infinite (K := K) M, hM, max_eq_left hlt.le]

variable (K) in
/-- The theory `T_K` is complete. -/
theorem mstr_space_complete : (mstrSpaceTheory K).IsComplete := by
  have h0 : ℵ₀ ≤ Order.succ (max ℵ₀ #K) := (le_max_left _ _).trans (Order.le_succ _)
  refine mstr_vaught (mstrSpaceTheory K) (Order.succ (max ℵ₀ #K)) ?_
    (fun M => mstr_space_model_infinite (K := K) M)
    (mstr_space_categorical _ (Or.inr (Order.lt_succ_of_le (le_max_right _ _)))) ?_
  · obtain ⟨M, _⟩ := mstr_space_exists K ℵ₀ Cardinal.one_le_aleph0 (le_max_left _ _)
    exact ⟨M⟩
  · rw [mstr_space_size, Cardinal.lift_id, Cardinal.lift_id]
    exact Order.le_succ _

/-- **Proposition (Models of the running examples), part 2.** Let `κ` be an infinite cardinal. If
`K` is a finite field, then `I(T_K, κ) = 1` for all `κ`, where `T_K` is the theory of the infinite
vector spaces over `K`. The theory `T_K` is complete.

In Lean: `T_K` is `mstrSpaceTheory K` in the language `mstrSpaceLang K`, which has the symbols `0`
and `+` and a unary symbol for each scalar.

Partial: Part 1 and parts 3 to 5 are left out here; they are `mstr_spectra_sets`,
`mstr_spectra_infinite_field`, `mstr_spectra_orders` and `mstr_spectra_fields`. -/
@[book "prop:mstr-spectra"]
theorem mstr_spectra_finite_field (K : Type u) [Field K] [Finite K] :
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → mstrSpectrum (mstrSpaceTheory K) κ = 1) ∧
      (mstrSpaceTheory K).IsComplete :=
  ⟨fun κ hκ => mstr_space_spectrum_one κ hκ (Or.inl inferInstance), mstr_space_complete K⟩

end SpaceSizes

/-! ### Counting cardinals -/

section CountCardinals

open Cardinal in
/-- There are `ℵ₀ + |α|` cardinals from `1` to `ℵ_α`. -/
theorem mstr_count_alephs (α : Ordinal.{u}) :
    #{δ : Cardinal.{u} | 1 ≤ δ ∧ δ ≤ ℵ_ α} = Cardinal.lift.{u + 1} (ℵ₀ + α.card) := by
  have hn : ∀ n : ℕ, ((n + 1 : ℕ) : Cardinal.{u}) ≤ ℵ_ α := fun n =>
    (Cardinal.natCast_lt_aleph0 (n := n + 1)).le.trans (Cardinal.aleph0_le_aleph α)
  have h1 : ∀ n : ℕ, (1 : Cardinal.{u}) ≤ ((n + 1 : ℕ) : Cardinal.{u}) := fun n => by
    exact_mod_cast Nat.le_add_left 1 n
  let f : ℕ ⊕ Set.Iic α → {δ : Cardinal.{u} | 1 ≤ δ ∧ δ ≤ ℵ_ α} :=
    Sum.elim (fun n => ⟨((n + 1 : ℕ) : Cardinal.{u}), h1 n, hn n⟩)
      fun β => ⟨ℵ_ β.1, Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph _),
        Cardinal.aleph_le_aleph.2 β.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (m | β) (n | γ) h
      · have h' : ((m + 1 : ℕ) : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) :=
          congrArg Subtype.val h
        exact congrArg Sum.inl (Nat.succ_injective (Nat.cast_injective h'))
      · have h' : ((m + 1 : ℕ) : Cardinal.{u}) = ℵ_ γ.1 := congrArg Subtype.val h
        exact absurd h' (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _)).ne
      · have h' : ℵ_ β.1 = ((n + 1 : ℕ) : Cardinal.{u}) := congrArg Subtype.val h
        exact absurd h'.symm
          (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _)).ne
      · have h' : ℵ_ β.1 = ℵ_ γ.1 := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (le_antisymm (Cardinal.aleph_le_aleph.1 h'.le)
          (Cardinal.aleph_le_aleph.1 h'.ge)))
    · rintro ⟨δ, hδ1, hδ2⟩
      rcases lt_or_ge δ ℵ₀ with h | h
      · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 h
        have hn1 : 1 ≤ n := by exact_mod_cast hδ1
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact ⟨Sum.inl m, rfl⟩
      · obtain ⟨β, rfl⟩ := Cardinal.mem_range_aleph_iff.2 h
        exact ⟨Sum.inr ⟨β, Cardinal.aleph_le_aleph.1 hδ2⟩, rfl⟩
  have hI : #(Set.Iic α) = Cardinal.lift.{u + 1} (α.card + 1) := by
    rw [← Order.Iio_succ, Ordinal.cardinalMk_Iio, Order.succ_eq_add_one, Ordinal.card_add_one]
  rw [← Cardinal.mk_congr (Equiv.ofBijective f hf), Cardinal.mk_sum, hI, Cardinal.mk_nat,
    Cardinal.lift_aleph0, Cardinal.lift_uzero, Cardinal.lift_add, Cardinal.lift_one,
    Cardinal.lift_add, Cardinal.lift_aleph0, add_comm _ (1 : Cardinal), ← add_assoc,
    Cardinal.add_one_eq le_rfl]

/-- There are `ℵ₀` cardinals up to `ℵ₀`. -/
theorem mstr_count_countable : #{δ : Cardinal.{u} | δ ≤ ℵ₀} = ℵ₀ := by
  have h1 : {δ : Cardinal.{u} | δ ≤ ℵ₀}.Countable := by
    refine ((Set.countable_range (Nat.cast : ℕ → Cardinal.{u})).union
      (Set.countable_singleton ℵ₀)).mono fun δ hδ => ?_
    rcases (show δ ≤ ℵ₀ from hδ).lt_or_eq with h | h
    · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 h
      exact Or.inl ⟨n, rfl⟩
    · exact Or.inr h
  have h2 : {δ : Cardinal.{u} | δ ≤ ℵ₀}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → Cardinal.{u}))
      Nat.cast_injective fun _ => Cardinal.natCast_lt_aleph0.le
  have := h1.to_subtype
  have := h2.to_subtype
  exact Cardinal.mk_eq_aleph0 _

end CountCardinals

/-! ### Vector spaces over an infinite field -/

/-- **Proposition (Models of the running examples), part 3.** If `K` is a field of the size `ℵ_α`,
then `I(T_K, κ)` is `0` for `κ < ℵ_α`, it is `ℵ₀ + |α|` for `κ = ℵ_α`, and it is `1` for
`κ > ℵ_α`. The theory `T_K` is complete.

In Lean: `T_K` is `mstrSpaceTheory K`. The number of models lies one universe above the cardinal
`ℵ₀ + |α|`, which is therefore lifted.

Partial: Parts 1, 2, 4 and 5 are left out here; they are `mstr_spectra_sets`,
`mstr_spectra_finite_field`, `mstr_spectra_orders` and `mstr_spectra_fields`. -/
@[book "prop:mstr-spectra"]
theorem mstr_spectra_infinite_field (K : Type u) [Field K] (α : Ordinal.{u}) (hK : #K = ℵ_ α) :
    (∀ κ : Cardinal.{u}, κ < ℵ_ α → mstrSpectrum (mstrSpaceTheory K) κ = 0) ∧
      mstrSpectrum (mstrSpaceTheory K) (ℵ_ α) = Cardinal.lift.{u + 1} (ℵ₀ + α.card) ∧
      (∀ κ : Cardinal.{u}, ℵ_ α < κ → mstrSpectrum (mstrSpaceTheory K) κ = 1) ∧
      (mstrSpaceTheory K).IsComplete := by
  have h0 : ℵ₀ ≤ #K := hK ▸ Cardinal.aleph0_le_aleph α
  have : Infinite K := Cardinal.infinite_iff.2 h0
  refine ⟨fun κ hκ => mstr_spectrum_zero fun M hM => ?_, ?_, fun κ hκ => ?_,
    mstr_space_complete K⟩
  · have h : #K ≤ #M := (le_max_right _ _).trans (mstr_model_card_infinite (K := K) M).ge
    rw [hK, hM] at h
    exact absurd h hκ.not_ge
  · rw [mstr_spectrum_range (fun M : MstrModelsOf (mstrSpaceTheory K) (ℵ_ α) =>
      mstrModelRank K M.1) fun M N => mstr_modelRank_iff, ← mstr_count_alephs]
    congr 2
    ext δ
    constructor
    · rintro ⟨M, rfl⟩
      refine ⟨mstr_model_rank_pos (K := K) M.1, ?_⟩
      exact (le_max_left _ _).trans ((mstr_model_card_infinite (K := K) M.1).ge.trans M.2.le)
    · rintro ⟨h1, h2⟩
      obtain ⟨M, hM⟩ := mstr_space_exists K δ h1 (h0.trans (le_max_right _ _))
      refine ⟨⟨M, ?_⟩, hM⟩
      rw [mstr_model_card_infinite (K := K) M, hM, hK, max_eq_right h2]
  · exact mstr_space_spectrum_one κ ((Cardinal.aleph0_le_aleph α).trans hκ.le)
      (Or.inr (hK ▸ hκ))

/-! ### Dense linear orders -/

section Orders

/-- A dense linear order without endpoints is a model of `DLO`. -/
theorem mstr_dlo_model (P : Type w) [LinearOrder P] [DenselyOrdered P] [NoMinOrder P]
    [NoMaxOrder P] : @Theory.Model Language.order P (orderStructure P) Language.order.dlo := by
  let := orderStructure P
  have : Language.order.OrderedStructure P := ⟨fun _ => Iff.rfl⟩
  infer_instance

/-- The model of `DLO` on a dense linear order without endpoints. -/
def mstrDloModel (P : Type w) [LinearOrder P] [DenselyOrdered P] [NoMinOrder P]
    [NoMaxOrder P] [Nonempty P] : Theory.ModelType.{0, 0, w} Language.order.dlo :=
  letI := orderStructure P
  haveI := mstr_dlo_model P
  Theory.ModelType.of _ P

/-- If all initial segments of `P` have a size below `κ` and one initial segment of `Q` has the
size `κ`, the two orders are not isomorphic. -/
theorem mstr_dlo_not_iso {P Q : Type w} [LinearOrder P] [DenselyOrdered P] [NoMinOrder P]
    [NoMaxOrder P] [Nonempty P] [LinearOrder Q] [DenselyOrdered Q] [NoMinOrder Q]
    [NoMaxOrder Q] [Nonempty Q] (κ : Cardinal.{w}) (hP : ∀ x : P, #(Set.Iio x) < κ) (y : Q)
    (hQ : κ ≤ #(Set.Iio y)) :
    ¬ Nonempty (mstrDloModel P ≃[Language.order] mstrDloModel Q) := by
  rintro ⟨e⟩
  let g : Q → P := e.symm
  have hg : ∀ a b : Q, g a ≤ g b ↔ a ≤ b := fun a b =>
    e.symm.map_rel (leSymb : Language.order.Relations 2) ![a, b]
  have hlt : ∀ a b : Q, a < b → g a < g b := fun a b hab =>
    lt_of_not_ge fun h => hab.not_ge ((hg b a).1 h)
  have hinj : Function.Injective g := e.symm.injective
  have h : #(Set.Iio y) ≤ #(Set.Iio (g y)) :=
    Cardinal.mk_le_of_injective (f := fun a : Set.Iio y => (⟨g a, hlt _ _ a.2⟩ : Set.Iio (g y)))
      fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  exact absurd (hQ.trans h) (hP _).not_ge

variable (A : Type w) [LinearOrder A]

instance mstr_lex_noMax : NoMaxOrder (A ×ₗ ℚ) :=
  ⟨fun x => ⟨toLex ((ofLex x).1, (ofLex x).2 + 1),
    Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, lt_add_one (ofLex x).2⟩)⟩⟩

instance mstr_lex_noMin : NoMinOrder (A ×ₗ ℚ) :=
  ⟨fun x => ⟨toLex ((ofLex x).1, (ofLex x).2 - 1),
    Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, sub_one_lt (ofLex x).2⟩)⟩⟩

variable {A}

omit [LinearOrder A] in
theorem mstr_lex_card (hA : ℵ₀ ≤ #A) : #(A ×ₗ ℚ) = #A := by
  have h : #(A ×ₗ ℚ) = #A * ℵ₀ := by
    rw [Cardinal.mk_congr (ofLex : A ×ₗ ℚ ≃ A × ℚ), Cardinal.mk_prod, Cardinal.lift_uzero,
      Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_aleph0]
  rw [h, Cardinal.mul_aleph0_eq hA]

variable [WellFoundedLT A] (hA : Cardinal.ord #A = Ordinal.type (α := A) (· < ·))
  (h0 : ℵ₀ < #A)

include hA h0

/-- The points of `A × ℚ` below one point are fewer than the elements of `A`. -/
theorem mstr_lex_below (x : A ×ₗ ℚ) : #(Set.Iio x) < #A := by
  have h1 : #(Set.Iio x) ≤ #(Set.Iic (ofLex x).1 × ℚ) := by
    refine Cardinal.mk_le_of_injective (f := fun y : Set.Iio x =>
      ((⟨(ofLex y.1).1, ?_⟩, (ofLex y.1).2) : Set.Iic (ofLex x).1 × ℚ)) ?_
    · rcases Prod.Lex.lt_iff.1 (show y.1 < x from y.2) with h | h
      · exact h.le
      · exact h.1.le
    · intro y z hyz
      have e1 : (ofLex y.1).1 = (ofLex z.1).1 := congrArg (fun p => (p.1 : A)) hyz
      have e2 : (ofLex y.1).2 = (ofLex z.1).2 :=
        congrArg (fun p : Set.Iic (ofLex x).1 × ℚ => p.2) hyz
      exact Subtype.ext (ofLex.injective (Prod.ext e1 e2))
  refine h1.trans_lt ?_
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_aleph0]
  exact Cardinal.mul_lt_of_lt h0.le (Cardinal.mk_Iic_lt _ hA h0.le) h0

/-- Above each point of `A × ℚ` there are as many points as `A` has elements. -/
theorem mstr_lex_above (x : A ×ₗ ℚ) : #A ≤ #(Set.Ioi x) := by
  have : Infinite A := Cardinal.infinite_iff.2 h0.le
  rw [← Cardinal.mk_compl_of_infinite (Set.Iic (ofLex x).1) (Cardinal.mk_Iic_lt _ hA h0.le)]
  refine Cardinal.mk_le_of_injective (f := fun b : ((Set.Iic (ofLex x).1)ᶜ : Set A) =>
    (⟨toLex (b.1, 0), Prod.Lex.lt_iff.2 (Or.inl (not_le.1 b.2))⟩ : Set.Ioi x)) ?_
  intro b d hbd
  have e : toLex (b.1, (0 : ℚ)) = toLex (d.1, 0) := congrArg Subtype.val hbd
  exact Subtype.ext (congrArg Prod.fst (toLex.injective e))

end Orders

/-- **Proposition (Models of the running examples), part 4.** `I(DLO, ℵ₀) = 1`, and
`I(DLO, κ) ≥ 2` for `κ > ℵ₀`, where `DLO` is the theory of dense linear orders without endpoints.
The theory `DLO` is complete.

In Lean: `DLO` is `Language.order.dlo`. For an uncountable `κ` the two models are `κ × ℚ` with the
lexicographic order and the reversed order.

Partial: Parts 1 to 3 and part 5 are left out here; they are `mstr_spectra_sets`,
`mstr_spectra_finite_field`, `mstr_spectra_infinite_field` and `mstr_spectra_fields`. -/
@[book "prop:mstr-spectra"]
theorem mstr_spectra_orders :
    mstrSpectrum Language.order.dlo (ℵ₀ : Cardinal.{w}) = 1 ∧
      (∀ κ : Cardinal.{w}, ℵ₀ < κ → 2 ≤ mstrSpectrum Language.order.dlo κ) ∧
      Language.order.dlo.IsComplete := by
  refine ⟨?_, fun κ hκ => ?_, dlo_isComplete⟩
  · refine mstr_spectrum_one aleph0_categorical_dlo (mstrDloModel (PUnit.{w + 1} ×ₗ ℚ)) ?_
    have : Infinite (PUnit.{w + 1} ×ₗ ℚ) :=
      Infinite.of_injective (fun q : ℚ => toLex (PUnit.unit, q)) fun a b h =>
        congrArg Prod.snd (toLex.injective h)
    have : Countable (PUnit.{w + 1} ×ₗ ℚ) :=
      (ofLex : PUnit.{w + 1} ×ₗ ℚ ≃ PUnit × ℚ).injective.countable
    exact Cardinal.mk_eq_aleph0 (PUnit.{w + 1} ×ₗ ℚ)
  · have hc : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
    have hA : Cardinal.ord #κ.ord.ToType = Ordinal.type (α := κ.ord.ToType) (· < ·) := by
      rw [hc, Ordinal.type_toType]
    have h0 : ℵ₀ < #κ.ord.ToType := hc.symm ▸ hκ
    have hne : Nonempty κ.ord.ToType :=
      Cardinal.mk_ne_zero_iff.1 (Cardinal.aleph0_pos.trans h0).ne'
    have hs : #(κ.ord.ToType ×ₗ ℚ) = κ := (mstr_lex_card h0.le).trans hc
    have hs' : #(κ.ord.ToType ×ₗ ℚ)ᵒᵈ = κ := hs
    obtain ⟨x⟩ : Nonempty (κ.ord.ToType ×ₗ ℚ) := inferInstance
    refine mstr_two_le_spectrum (mstrDloModel (κ.ord.ToType ×ₗ ℚ))
      (mstrDloModel (κ.ord.ToType ×ₗ ℚ)ᵒᵈ) hs hs' ?_
    refine mstr_dlo_not_iso κ (fun y => (mstr_lex_below hA h0 y).trans_eq hc)
      (OrderDual.toDual x) ?_
    have h := mstr_lex_above hA h0 x
    rw [hc] at h
    exact h

/-! ### Algebraically closed fields -/

section Fields

variable {p : ℕ} (hp : p.Prime ∨ p = 0)

include hp in
theorem mstr_zmod_domain : IsDomain (ZMod p) := by
  rcases hp with hp | rfl
  · have := Fact.mk hp
    infer_instance
  · exact inferInstanceAs (IsDomain ℤ)

include hp in
theorem mstr_zmod_countable : Countable (ZMod p) := by
  rcases hp with hp | rfl
  · have := Fact.mk hp
    infer_instance
  · exact inferInstanceAs (Countable ℤ)

variable {F G : Type w} [Field F] [Algebra (ZMod p) F] [CharP F p]
  [Field G] [Algebra (ZMod p) G] [CharP G p]

variable (F) in
theorem mstr_zmod_faithful : FaithfulSMul (ZMod p) F := by
  refine (faithfulSMul_iff_algebraMap_injective (ZMod p) F).2 ?_
  rw [show algebraMap (ZMod p) F = ZMod.castHom (dvd_refl p) F from Subsingleton.elim _ _]
  exact ZMod.castHom_injective F

include hp in
/-- An algebraically closed field of characteristic `p` with the transcendence degree `δ` over the
prime ring has the size `max(ℵ₀, δ)`. -/
theorem mstr_acf_card [IsAlgClosed F] : #F = max ℵ₀ (Algebra.trdeg (ZMod p) F) := by
  have := mstr_zmod_domain hp
  have := mstr_zmod_countable hp
  have := mstr_zmod_faithful (p := p) F
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (ZMod p) F
  rw [← hx.cardinalMk_eq_trdeg]
  refine le_antisymm ?_
    (max_le (Cardinal.aleph0_le_mk F) (Cardinal.mk_le_of_injective hx.1.injective))
  have h := IsAlgClosed.cardinal_le_max_transcendence_basis x hx
  have h' : #F ≤ max (max (Cardinal.lift.{w} #(ZMod p)) #ι) ℵ₀ := by
    simpa only [Cardinal.lift_id, Cardinal.lift_id', Cardinal.lift_umax] using h
  refine h'.trans (max_le (max_le ?_ (le_max_right _ _)) (le_max_left _ _))
  exact (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0).trans (le_max_left _ _)

include hp in
/-- Two algebraically closed fields of characteristic `p` have the same transcendence degree over
the prime ring if and only if they are isomorphic. -/
theorem mstr_acf_iso_iff [IsAlgClosed F] [IsAlgClosed G] [Ring.CompatibleRing F]
    [Ring.CompatibleRing G] :
    Algebra.trdeg (ZMod p) F = Algebra.trdeg (ZMod p) G ↔ Nonempty (F ≃[Language.ring] G) := by
  have := mstr_zmod_domain hp
  have := mstr_zmod_faithful (p := p) F
  have := mstr_zmod_faithful (p := p) G
  constructor
  · intro h
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (ZMod p) F
    obtain ⟨ι', y, hy⟩ := exists_isTranscendenceBasis' (ZMod p) G
    obtain ⟨e⟩ := Cardinal.eq.1
      (hx.cardinalMk_eq_trdeg.trans (h.trans hy.cardinalMk_eq_trdeg.symm))
    exact ⟨Ring.languageEquivEquivRingEquiv.symm
      (IsAlgClosed.equivOfTranscendenceBasis x y e hx hy)⟩
  · rintro ⟨e⟩
    let f : F ≃+* G := Ring.languageEquivEquivRingEquiv e
    refine AlgEquiv.trdeg_eq (AlgEquiv.ofRingEquiv (R := ZMod p) (f := f) fun r => ?_)
    exact RingHom.congr_fun (Subsingleton.elim
      ((f : F →+* G).comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) G)) r

/-- The transcendence degree over the prime ring of a model of `ACF_p`. -/
noncomputable def mstrModelTrdeg (p : ℕ) (M : Type w) [Language.ring.Structure M]
    [M ⊨ Theory.ACF p] : Cardinal.{w} :=
  letI := Field.fieldOfModelACF p M
  haveI := Field.modelField_of_modelACF p M
  letI := Field.compatibleRingOfModelField M
  haveI := Field.charP_of_model_fieldOfChar p M
  letI := ZMod.algebra M p
  Algebra.trdeg (ZMod p) M

include hp in
theorem mstr_modelTrdeg_congr [IsAlgClosed F] [Ring.CompatibleRing F] {M : Type w}
    [Language.ring.Structure M] [M ⊨ Theory.ACF p] :
    mstrModelTrdeg p M = Algebra.trdeg (ZMod p) F ↔ Nonempty (M ≃[Language.ring] F) := by
  let := Field.fieldOfModelACF p M
  have := Field.modelField_of_modelACF p M
  let := Field.compatibleRingOfModelField M
  have := Field.isAlgClosed_of_model_ACF p M
  have := Field.charP_of_model_fieldOfChar p M
  let := ZMod.algebra M p
  exact mstr_acf_iso_iff hp

include hp in
/-- Two models of `ACF_p` are isomorphic if and only if they have the same transcendence
degree. -/
theorem mstr_modelTrdeg_iff {M N : Type w} [Language.ring.Structure M] [M ⊨ Theory.ACF p]
    [Language.ring.Structure N] [N ⊨ Theory.ACF p] :
    mstrModelTrdeg p M = mstrModelTrdeg p N ↔ Nonempty (M ≃[Language.ring] N) := by
  let := Field.fieldOfModelACF p N
  have := Field.modelField_of_modelACF p N
  let := Field.compatibleRingOfModelField N
  have := Field.isAlgClosed_of_model_ACF p N
  have := Field.charP_of_model_fieldOfChar p N
  let := ZMod.algebra N p
  exact mstr_modelTrdeg_congr hp

include hp in
theorem mstr_model_acf_card (M : Type w) [Language.ring.Structure M] [M ⊨ Theory.ACF p] :
    #M = max ℵ₀ (mstrModelTrdeg p M) := by
  let := Field.fieldOfModelACF p M
  have := Field.modelField_of_modelACF p M
  let := Field.compatibleRingOfModelField M
  have := Field.isAlgClosed_of_model_ACF p M
  have := Field.charP_of_model_fieldOfChar p M
  let := ZMod.algebra M p
  exact mstr_acf_card hp

include hp in
/-- For each cardinal `δ` there is a model of `ACF_p` with the transcendence degree `δ`: an
algebraic closure of a field of rational functions in `δ` variables. -/
theorem mstr_acf_exists (δ : Cardinal.{w}) :
    ∃ M : Theory.ModelType.{0, 0, w} (Theory.ACF p), mstrModelTrdeg p M = δ := by
  have := mstr_zmod_domain hp
  let P := MvPolynomial δ.out (ZMod p)
  let Q := FractionRing P
  let E := AlgebraicClosure Q
  have h1 : Algebra.IsAlgebraic P E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := P) (K := Q) (C := E)).2 inferInstance
  have h2 : FaithfulSMul P E := by
    refine (faithfulSMul_iff_algebraMap_injective P E).2 ?_
    rw [IsScalarTower.algebraMap_eq P Q E]
    exact (algebraMap Q E).injective.comp (IsFractionRing.injective P Q)
  have hx := (IsTranscendenceBasis.mvPolynomial δ.out (ZMod p)).algebraMap_comp (A := E)
  have hchar : CharP E p := charP_of_injective_algebraMap hx.1.algebraMap_injective p
  let _ := Ring.compatibleRingOfRing E
  refine ⟨Theory.ModelType.of (Theory.ACF p) E, ?_⟩
  exact ((mstr_modelTrdeg_congr hp (M := E) (F := E)).2 ⟨Language.Equiv.refl _ E⟩).trans
    (hx.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_out δ))

end Fields

/-- **Proposition (Models of the running examples), part 5.** `I(ACF_p, ℵ₀) = ℵ₀`, and
`I(ACF_p, κ) = 1` for `κ > ℵ₀`, where `ACF_p` is the theory of algebraically closed fields of
characteristic `p`, and `p` is a prime number or `0`. The theory `ACF_p` is complete.

In Lean: `ACF_p` is Mathlib's `Theory.ACF p`. The invariant is the transcendence degree over the
prime ring `ZMod p`, which is `ℤ` for `p = 0`.

Partial: Parts 1 to 4 are left out here; they are `mstr_spectra_sets`, `mstr_spectra_finite_field`,
`mstr_spectra_infinite_field` and `mstr_spectra_orders`. -/
@[book "prop:mstr-spectra"]
theorem mstr_spectra_fields (p : ℕ) (hp : p.Prime ∨ p = 0) :
    mstrSpectrum (Theory.ACF p) (ℵ₀ : Cardinal.{w}) = ℵ₀ ∧
      (∀ κ : Cardinal.{w}, ℵ₀ < κ → mstrSpectrum (Theory.ACF p) κ = 1) ∧
      (Theory.ACF p).IsComplete := by
  refine ⟨?_, fun κ hκ => ?_, Field.ACF_isComplete hp⟩
  · rw [mstr_spectrum_range (fun M : MstrModelsOf (Theory.ACF p) (ℵ₀ : Cardinal.{w}) =>
      mstrModelTrdeg p M.1) fun M N => mstr_modelTrdeg_iff hp, ← mstr_count_countable.{w}]
    congr 2
    ext δ
    constructor
    · rintro ⟨M, rfl⟩
      exact (le_max_right _ _).trans ((mstr_model_acf_card hp M.1).ge.trans M.2.le)
    · intro hδ
      obtain ⟨M, hM⟩ := mstr_acf_exists hp δ
      refine ⟨⟨M, ?_⟩, hM⟩
      rw [mstr_model_acf_card hp M, hM]
      exact max_eq_left hδ
  · obtain ⟨M, hM⟩ := mstr_acf_exists hp κ
    refine mstr_spectrum_one (Field.ACF_categorical κ hκ) M ?_
    rw [mstr_model_acf_card hp M, hM, max_eq_right hκ.le]

end Math3.F8
