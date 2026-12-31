/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch02Universal

/-!
# F8 Chapter 7: types

This module has the types of Chapter 7 of the volume F8.

* Partial types, complete types, realized types and the type of a tuple, `MtypIsPartial`,
  `MtypIsComplete`, `MtypIsRealized` and `mtypTp`.
* A set of formulas is a partial type if and only if some elementary extension realizes it,
  `mtyp_realize`, and many partial types have one elementary extension, `mtyp_realize_all`.
* Types do not change in an elementary extension, `mtyp_extension_types`.

The parameters are a family `c : P → M`. For a set `A` of `M` the family is the inclusion of `A`,
which is `Subtype.val`. An `L(A)`-formula in the variables `x` is an `L`-formula with the names
`A ⊕ α`, where `α` is the index type of `x`. For the tuples of the book `α` is `Fin n`.

A structure has at least one element, as in the book. So the theorems have the assumption
`[Nonempty M]`, which Mathlib does not put into `L.Structure M`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂ w₃

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
  {P : Type w₁} {α : Type w₂}

/-! ### Types -/

/-- **Types.** "Let `𝔐` be an `𝓛`-structure, let `A ⊆ M`, let `n ≥ 1`, and let
`x = (x₁, …, xₙ)`. 1. A **partial type** over `A` in `x` is a set `p(x)` of `𝓛(A)`-formulas with
free variables among `x₁, …, xₙ`, such that each finite subset of `p` has a solution in `𝔐`."

In Lean: the parameters are a family `c : P → M`, which is the inclusion for a set `A`, and the
variables have any index type `α`, which is `Fin n` in the book.

Partial: This declaration is part 1. Part 2 is `MtypIsComplete` and `MtypS`, part 3 is
`MtypIsRealized`, and part 4 is `mtypTp`. -/
@[book "def:mtyp-type"]
def MtypIsPartial (c : P → M) (p : Set (L.Formula (P ⊕ α))) : Prop :=
  ∀ Γ ⊆ p, Γ.Finite → ∃ b : α → M, ∀ φ ∈ Γ, φ.Realize (Sum.elim c b)

/-- **Types.** "2. A partial type `p` is a **complete type** if `φ ∈ p` or `¬φ ∈ p` for each
`𝓛(A)`-formula `φ(x)`."

Partial: This declaration is the first sentence of part 2. The set `Sₙ(A)` of the complete types
is `MtypS`, part 1 is `MtypIsPartial`, part 3 is `MtypIsRealized`, and part 4 is `mtypTp`. -/
@[book "def:mtyp-type"]
def MtypIsComplete (c : P → M) (p : Set (L.Formula (P ⊕ α))) : Prop :=
  MtypIsPartial c p ∧ ∀ φ, φ ∈ p ∨ φ.not ∈ p

/-- **Types.** "The set of the complete types over `A` in `x` is `Sₙ^𝔐(A)`, or `Sₙ(A)` when `𝔐` is
fixed."

Partial: This declaration is the last sentence of part 2. The complete types are
`MtypIsComplete`, part 1 is `MtypIsPartial`, part 3 is `MtypIsRealized`, and part 4 is
`mtypTp`. -/
@[book "def:mtyp-type"]
def MtypS (L : Language.{u, v}) [L.Structure M] (c : P → M) (α : Type w₂) :
    Type (max u v w₁ w₂) :=
  {p : Set (L.Formula (P ⊕ α)) // MtypIsComplete c p}

/-- A tuple `b` realizes a set of formulas if it makes each of them true. -/
def MtypRealizes (c : P → M) (p : Set (L.Formula (P ⊕ α))) (b : α → M) : Prop :=
  ∀ φ ∈ p, φ.Realize (Sum.elim c b)

/-- **Types.** "3. A tuple `b ∈ Mⁿ` *realizes* `p` if `𝔐 ⊨ φ(b)` for each `φ ∈ p`. If some tuple in
`M` realizes `p`, then `p` is a **realized type** of `𝔐`. Otherwise `𝔐` *omits* `p`."

In Lean: `MtypRealizes c p b` says that `b` realizes `p`. The structure omits `p` if
`¬ MtypIsRealized c p`.

Partial: This declaration is part 3. Part 1 is `MtypIsPartial`, part 2 is `MtypIsComplete` and
`MtypS`, and part 4 is `mtypTp`. -/
@[book "def:mtyp-type"]
def MtypIsRealized (c : P → M) (p : Set (L.Formula (P ⊕ α))) : Prop :=
  ∃ b : α → M, MtypRealizes c p b

/-- **Types.** "4. The *type* of a tuple `b ∈ Mⁿ` over `A` is `tp(b/A) = {φ(x) : φ` an
`𝓛(A)`-formula with `𝔐 ⊨ φ(b)}`. We write `tp^𝔐(b/A)` if we must name the structure, and `tp(b)`
for `tp(b/∅)`."

In Lean: for `tp(b)` the family `c` is empty.

Partial: This declaration is part 4. Part 1 is `MtypIsPartial`, part 2 is `MtypIsComplete` and
`MtypS`, and part 3 is `MtypIsRealized`. -/
@[book "def:mtyp-type"]
def mtypTp (L : Language.{u, v}) [L.Structure M] (c : P → M) (b : α → M) :
    Set (L.Formula (P ⊕ α)) :=
  {φ | φ.Realize (Sum.elim c b)}

theorem mtyp_mem_tp {c : P → M} {b : α → M} {φ : L.Formula (P ⊕ α)} :
    φ ∈ mtypTp L c b ↔ φ.Realize (Sum.elim c b) :=
  Iff.rfl

theorem mtyp_tp_complete (c : P → M) (b : α → M) : MtypIsComplete c (mtypTp L c b) := by
  refine ⟨fun Γ hΓ _ => ⟨b, fun φ hφ => hΓ hφ⟩, fun φ => ?_⟩
  by_cases h : φ.Realize (Sum.elim c b)
  · exact Or.inl h
  · exact Or.inr (Formula.realize_not.2 h)

theorem MtypIsPartial.mono {c : P → M} {p q : Set (L.Formula (P ⊕ α))} (h : MtypIsPartial c q)
    (hp : p ⊆ q) : MtypIsPartial c p :=
  fun Γ hΓ hf => h Γ (hΓ.trans hp) hf

theorem MtypIsRealized.partial {c : P → M} {p : Set (L.Formula (P ⊕ α))}
    (h : MtypIsRealized c p) : MtypIsPartial c p := by
  obtain ⟨b, hb⟩ := h
  exact fun Γ hΓ _ => ⟨b, fun φ hφ => hb φ (hΓ hφ)⟩

section Complete

variable {c : P → M} {p q : Set (L.Formula (P ⊕ α))}

/-- A formula that follows from a finite part of a complete type lies in the type. -/
theorem MtypIsComplete.mem_of_finite (h : MtypIsComplete c p) {Γ : Set (L.Formula (P ⊕ α))}
    (hΓ : Γ ⊆ p) (hf : Γ.Finite) {φ : L.Formula (P ⊕ α)}
    (hφ : ∀ b : α → M, (∀ γ ∈ Γ, γ.Realize (Sum.elim c b)) → φ.Realize (Sum.elim c b)) :
    φ ∈ p := by
  refine (h.2 φ).resolve_right fun hn => ?_
  obtain ⟨b, hb⟩ := h.1 (insert φ.not Γ) (Set.insert_subset hn hΓ) (hf.insert _)
  exact Formula.realize_not.1 (hb _ (Set.mem_insert _ _))
    (hφ b fun γ hγ => hb γ (Set.mem_insert_of_mem _ hγ))

theorem MtypIsComplete.mem_of_mem (h : MtypIsComplete c p) {φ ψ : L.Formula (P ⊕ α)}
    (hφ : φ ∈ p) (hψ : ∀ b : α → M, φ.Realize (Sum.elim c b) → ψ.Realize (Sum.elim c b)) :
    ψ ∈ p :=
  h.mem_of_finite (Set.singleton_subset_iff.2 hφ) (Set.finite_singleton φ)
    fun b hb => hψ b (hb φ rfl)

theorem MtypIsComplete.mem_congr (h : MtypIsComplete c p) {φ ψ : L.Formula (P ⊕ α)}
    (hφ : ∀ b : α → M, φ.Realize (Sum.elim c b) ↔ ψ.Realize (Sum.elim c b)) :
    φ ∈ p ↔ ψ ∈ p :=
  ⟨fun h1 => h.mem_of_mem h1 fun b => (hφ b).1, fun h1 => h.mem_of_mem h1 fun b => (hφ b).2⟩

theorem MtypIsComplete.not_mem_iff (h : MtypIsComplete c p) {φ : L.Formula (P ⊕ α)} :
    φ.not ∈ p ↔ φ ∉ p := by
  refine ⟨fun hn hφ => ?_, (h.2 φ).resolve_left⟩
  obtain ⟨b, hb⟩ := h.1 {φ, φ.not} (Set.insert_subset hφ (Set.singleton_subset_iff.2 hn))
    (Set.toFinite _)
  exact Formula.realize_not.1 (hb _ (Set.mem_insert_of_mem _ rfl)) (hb _ (Set.mem_insert _ _))

theorem MtypIsComplete.inf_mem_iff (h : MtypIsComplete c p) {φ ψ : L.Formula (P ⊕ α)} :
    φ ⊓ ψ ∈ p ↔ φ ∈ p ∧ ψ ∈ p := by
  refine ⟨fun h1 => ⟨h.mem_of_mem h1 fun b hb => (Formula.realize_inf.1 hb).1,
    h.mem_of_mem h1 fun b hb => (Formula.realize_inf.1 hb).2⟩, fun h1 => ?_⟩
  exact h.mem_of_finite (Set.insert_subset h1.1 (Set.singleton_subset_iff.2 h1.2))
    (Set.toFinite _) fun b hb => Formula.realize_inf.2
      ⟨hb _ (Set.mem_insert _ _), hb _ (Set.mem_insert_of_mem _ rfl)⟩

theorem MtypIsComplete.sup_mem_iff (h : MtypIsComplete c p) {φ ψ : L.Formula (P ⊕ α)} :
    φ ⊔ ψ ∈ p ↔ φ ∈ p ∨ ψ ∈ p := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra hn
    rw [not_or] at hn
    refine hn.2 (h.mem_of_finite (Γ := {φ ⊔ ψ, φ.not}) (Set.insert_subset h1
      (Set.singleton_subset_iff.2 (h.not_mem_iff.2 hn.1))) (Set.toFinite _) fun b hb => ?_)
    exact (Formula.realize_sup.1 (hb _ (Set.mem_insert _ _))).resolve_left
      (Formula.realize_not.1 (hb _ (Set.mem_insert_of_mem _ rfl)))
  · exact h1.elim (fun h2 => h.mem_of_mem h2 fun b hb => Formula.realize_sup.2 (Or.inl hb))
      fun h2 => h.mem_of_mem h2 fun b hb => Formula.realize_sup.2 (Or.inr hb)

/-- A complete type is a maximal partial type. -/
theorem MtypIsComplete.eq_of_subset (h : MtypIsComplete c p) (hq : MtypIsPartial c q)
    (hpq : p ⊆ q) : p = q := by
  refine hpq.antisymm fun φ hφ => (h.2 φ).resolve_right fun hn => ?_
  obtain ⟨b, hb⟩ := hq {φ, φ.not} (Set.insert_subset hφ (Set.singleton_subset_iff.2 (hpq hn)))
    (Set.toFinite _)
  exact Formula.realize_not.1 (hb _ (Set.mem_insert_of_mem _ rfl)) (hb _ (Set.mem_insert _ _))

/-- The realizations of a complete type are the tuples that have it as their type. -/
theorem MtypIsComplete.realizes_iff (h : MtypIsComplete c p) {b : α → M} :
    MtypRealizes c p b ↔ mtypTp L c b = p :=
  ⟨fun hb => (h.eq_of_subset (mtyp_tp_complete c b).1 hb).symm, fun hb _ hφ => hb.ge hφ⟩

end Complete

/-! ### Solutions of finite sets of formulas -/

/-- A formula that says of the parameters that a finite set of formulas has a solution. -/
noncomputable def mtypSolv (Γ : Finset (L.Formula (P ⊕ α))) : L.Formula P :=
  (cpctAllOver (Formula.iInf fun φ : Γ => (φ : L.Formula (P ⊕ α))).not).not

theorem mtyp_realize_solv [Nonempty M] (Γ : Finset (L.Formula (P ⊕ α))) (c : P → M) :
    (mtypSolv Γ).Realize c ↔ ∃ b : α → M, ∀ φ ∈ Γ, φ.Realize (Sum.elim c b) := by
  rw [mtypSolv, Formula.realize_not, cpct_realize_allOver, not_forall]
  refine exists_congr fun b => ?_
  rw [Formula.realize_not, not_not, Formula.realize_iInf]
  exact ⟨fun h φ hφ => h ⟨φ, hφ⟩, fun h φ => h φ.1 φ.2⟩

theorem mtyp_partial_iff_solv [Nonempty M] {c : P → M} {p : Set (L.Formula (P ⊕ α))} :
    MtypIsPartial c p ↔
      ∀ Γ : Finset (L.Formula (P ⊕ α)), (Γ : Set (L.Formula (P ⊕ α))) ⊆ p →
        (mtypSolv Γ).Realize c := by
  refine ⟨fun h Γ hΓ => (mtyp_realize_solv Γ c).2 (h Γ hΓ Γ.finite_toSet), fun h Γ hΓ hf => ?_⟩
  obtain ⟨b, hb⟩ := (mtyp_realize_solv hf.toFinset c).1 (h hf.toFinset (by simpa using hΓ))
  exact ⟨b, fun φ hφ => hb φ (hf.mem_toFinset.2 hφ)⟩

/-- The partial types depend on the structure only through the formulas that hold for the
parameters. -/
theorem mtyp_partial_congr [Nonempty M] [Nonempty N] {c : P → M} {d : P → N}
    (h : ∀ φ : L.Formula P, φ.Realize c ↔ φ.Realize d) (p : Set (L.Formula (P ⊕ α))) :
    MtypIsPartial c p ↔ MtypIsPartial d p := by
  rw [mtyp_partial_iff_solv, mtyp_partial_iff_solv]
  exact forall₂_congr fun Γ _ => h _

theorem mtyp_complete_congr [Nonempty M] [Nonempty N] {c : P → M} {d : P → N}
    (h : ∀ φ : L.Formula P, φ.Realize c ↔ φ.Realize d) (p : Set (L.Formula (P ⊕ α))) :
    MtypIsComplete c p ↔ MtypIsComplete d p :=
  and_congr (mtyp_partial_congr h p) Iff.rfl

theorem mtyp_tp_embedding (f : M ↪ₑ[L] N) (c : P → M) (b : α → M) :
    mtypTp L (f ∘ c) (f ∘ b) = mtypTp L c b := by
  ext φ
  rw [mtyp_mem_tp, mtyp_mem_tp, ← Sum.comp_elim]
  exact f.map_formula φ _

/-- **Types do not change in an elementary extension.** "Let `𝔐 ≼ 𝔑` and `A ⊆ M`. Then
`Th(𝔐_A) = Th(𝔑_A)`. By part 1(b) of the proposition on the realization of types the two structures
have the same partial types over `A`, so `Sₙ^𝔐(A) = Sₙ^𝔑(A)`. For `b ∈ Mⁿ` also
`tp^𝔐(b/A) = tp^𝔑(b/A)`. A type over `A` depends on `𝔐` only through `Th(𝔐_A)`."

In Lean: `f : M ↪ₑ[L] N` is the elementary extension, and the parameters are a family `c : P → M`.
A sentence of `𝓛(A)` is a formula with the variables `P`, evaluated at the parameters, so the first
part is `Th(𝔐_A) = Th(𝔑_A)`. In the last part `K` is any structure with parameters `d` that have the
same true sentences. -/
theorem mtyp_extension_types [Nonempty M] (f : M ↪ₑ[L] N) (c : P → M) :
    (∀ φ : L.Formula P, φ.Realize (f ∘ c) ↔ φ.Realize c) ∧
    (∀ p : Set (L.Formula (P ⊕ α)), MtypIsPartial (f ∘ c) p ↔ MtypIsPartial c p) ∧
    (∀ p : Set (L.Formula (P ⊕ α)), MtypIsComplete (f ∘ c) p ↔ MtypIsComplete c p) ∧
    (∀ b : α → M, mtypTp L (f ∘ c) (f ∘ b) = mtypTp L c b) ∧
    ∀ (K : Type w₃) [L.Structure K] [Nonempty K] (d : P → K),
      (∀ φ : L.Formula P, φ.Realize d ↔ φ.Realize c) → ∀ p : Set (L.Formula (P ⊕ α)),
        (MtypIsPartial d p ↔ MtypIsPartial c p) ∧ (MtypIsComplete d p ↔ MtypIsComplete c p) := by
  have h : ∀ φ : L.Formula P, φ.Realize (f ∘ c) ↔ φ.Realize c := fun φ => f.map_formula φ c
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  exact ⟨h, mtyp_partial_congr h, mtyp_complete_congr h, mtyp_tp_embedding f c,
    fun K _ _ d hd p => ⟨mtyp_partial_congr hd p, mtyp_complete_congr hd p⟩⟩

/-! ### Realization in an elementary extension -/

/-- A map into an elementary substructure is elementary if it is elementary into the whole. -/
theorem mtyp_restrict (f : M ↪ₑ[L] N) (S : L.ElementarySubstructure N) (h : ∀ a, f a ∈ S) :
    ∃ g : M ↪ₑ[L] S, ∀ a, (g a : N) = f a :=
  ⟨⟨fun a => ⟨f a, h a⟩, fun n φ x => by
    rw [← S.subtype.map_formula, ← f.map_formula]
    rfl⟩, fun _ => rfl⟩

theorem mtyp_range_le {A : Type w₁} {B : Type (max w₁ w₂)} (f : A → B) :
    #(Set.range f) ≤ Cardinal.lift.{w₂} #A := by
  have h := Cardinal.mk_range_le_lift (f := f)
  rwa [Cardinal.lift_id', Cardinal.lift_umax] at h

/-- Many partial types are realized in one elementary extension, without a bound for its size. -/
theorem mtyp_realize_family [Nonempty M] {ι : Type w₁} {P : ι → Type w₂} {β : ι → Type w₃}
    (c : ∀ i, P i → M) (p : ∀ i, Set (L.Formula (P i ⊕ β i)))
    (h : ∀ i, MtypIsPartial (c i) (p i)) :
    ∃ (N : Type (max u v w w₁ w₃)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ∀ i, MtypIsRealized (f ∘ c i) (p i) := by
  let r : ∀ i, P i ⊕ β i → M ⊕ Σ i, β i := fun i =>
    Sum.elim (Sum.inl ∘ c i) fun a => Sum.inr ⟨i, a⟩
  let S : Set (Σ i, L.Formula (P i ⊕ β i)) := {s | s.2 ∈ p s.1}
  let g : (Σ i, L.Formula (P i ⊕ β i)) → L.Formula (M ⊕ Σ i, β i) := fun s => s.2.relabel (r s.1)
  let Γ₁ : Set (L.Formula (M ⊕ Σ i, β i)) :=
    (Formula.relabel Sum.inl) '' {φ : L.Formula M | φ.Realize (id : M → M)}
  have key : ∀ Γ₀ : Set (L.Formula (M ⊕ Σ i, β i)), Γ₀ ⊆ Γ₁ ∪ g '' S → Γ₀.Finite →
      ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (x : (M ⊕ Σ i, β i) → N),
        N ⊨ (∅ : L.Theory) ∧ ∀ φ ∈ Γ₀, φ.Realize x := by
    intro Γ₀ hΓ₀ hf
    obtain ⟨D, hD, hDf, hDe⟩ : ∃ D ⊆ S, D.Finite ∧ g '' D = Γ₀ ∩ g '' S :=
      (Set.exists_subset_image_finite_and (p := fun t => t = Γ₀ ∩ g '' S)).1
        ⟨_, Set.inter_subset_right, hf.inter_of_left _, rfl⟩
    have hs : ∀ i, ∃ b : β i → M, ∀ φ, (⟨i, φ⟩ : Σ i, L.Formula (P i ⊕ β i)) ∈ D →
        φ.Realize (Sum.elim (c i) b) := fun i =>
      h i {φ | (⟨i, φ⟩ : Σ i, L.Formula (P i ⊕ β i)) ∈ D} (fun φ hφ => hD hφ)
        (hDf.preimage sigma_mk_injective.injOn)
    choose b hb using hs
    refine ⟨M, inferInstance, inferInstance, Sum.elim id fun s => b s.1 s.2,
      Theory.model_iff _ |>.2 fun φ hφ => hφ.elim, fun φ hφ => ?_⟩
    rcases hΓ₀ hφ with ⟨ψ, hψ, rfl⟩ | h2
    · exact Formula.realize_relabel.2 hψ
    · have h3 : φ ∈ g '' D := hDe.ge ⟨hφ, h2⟩
      obtain ⟨⟨i, ψ⟩, hψ, rfl⟩ := h3
      refine Formula.realize_relabel.2 ?_
      have h4 : (Sum.elim id fun s : Σ i, β i => b s.1 s.2) ∘ r i = Sum.elim (c i) (b i) := by
        funext s
        rcases s with a | a <;> rfl
      rw [h4]
      exact hb i ψ hψ
  obtain ⟨N, iN, _, x, -, hx⟩ := cpct_compactness (∅ : L.Theory) (Γ₁ ∪ g '' S) key
  have he : ∀ ψ : L.Formula M, ψ.Realize (id : M → M) → ψ.Realize (x ∘ Sum.inl) := fun ψ hψ =>
    Formula.realize_relabel.1 (hx _ (Or.inl ⟨ψ, hψ, rfl⟩))
  refine ⟨N, iN, ⟨x ∘ Sum.inl, fun n φ y => mstr_elementary_of_true he φ y⟩, fun i =>
    ⟨fun a => x (Sum.inr ⟨i, a⟩), fun φ hφ => ?_⟩⟩
  have h5 : φ.Realize (x ∘ r i) :=
    Formula.realize_relabel.1 (hx _ (Or.inr ⟨⟨i, φ⟩, hφ, rfl⟩))
  have h6 : x ∘ r i = Sum.elim ((x ∘ Sum.inl) ∘ c i) fun a => x (Sum.inr ⟨i, a⟩) := by
    funext s
    rcases s with a | a <;> rfl
  rw [h6] at h5
  exact h5

/-- **Realizing types.** "Let `𝔐` be an `𝓛`-structure, `A ⊆ M`, and `p(x)` a set of
`𝓛(A)`-formulas in `x = (x₁, …, xₙ)`. Let `d = (d₁, …, dₙ)` be new constant symbols. 1. These are
equivalent: (a) `p` is a partial type over `A` in `𝔐`; (b) `Th(𝔐_A) ∪ p(d)` has a model; (c) some
elementary extension of `𝔐` realizes `p`."

In Lean: the parameters are a family `c : P → M`, and the index type `α` of the variables is any
type. The language of `Th(𝔐_A) ∪ p(d)` has the names `P ⊕ α`, where the names from `P` are for the
parameters and the names from `α` are the symbols `d`. A sentence of `Th(𝔐_A)` is a formula with the
variables `P` that is true at `c`, and `Formula.equivSentence` puts the names for the variables.

Partial: This declaration is part 1. Part 2, on the realization of many partial types in one
extension with a bound for its size, is `mtyp_realize_all`. -/
@[book "prop:mtyp-realize"]
theorem mtyp_realize [Nonempty M] (c : P → M) (p : Set (L.Formula (P ⊕ α))) :
    List.TFAE [MtypIsPartial c p,
      Theory.IsSatisfiable (L := L[[P ⊕ α]]) (Formula.equivSentence ''
        ((Formula.relabel Sum.inl) '' {φ : L.Formula P | φ.Realize c} ∪ p)),
      ∃ (N : Type (max u v w w₂)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
        MtypIsRealized (f ∘ c) p] := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨N, iN, f, hf⟩ := mtyp_realize_family.{u, v, w, 0, w₁, w₂}
      (fun _ : Unit => c) (fun _ => p) fun _ => h
    exact ⟨N, iN, f, hf ()⟩
  tfae_have 3 → 2 := by
    rintro ⟨N, iN, f, b, hb⟩
    have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
    let _ : (constantsOn (P ⊕ α)).Structure N := constantsOn.structure (Sum.elim (f ∘ c) b)
    have hN : N ⊨ (Formula.equivSentence ''
        ((Formula.relabel Sum.inl) '' {φ : L.Formula P | φ.Realize c} ∪ p) :
          L[[P ⊕ α]].Theory) := by
      rw [Theory.model_iff]
      rintro _ ⟨φ, hφ, rfl⟩
      refine (Formula.realize_equivSentence N φ).2 ?_
      change φ.Realize (Sum.elim (f ∘ c) b)
      rcases hφ with ⟨ψ, hψ, rfl⟩ | hφ
      · exact Formula.realize_relabel.2 ((f.map_formula ψ c).2 hψ)
      · exact hb φ hφ
    exact Theory.Model.isSatisfiable N
  tfae_have 2 → 1 := by
    rintro ⟨N⟩
    let e : P ⊕ α → N := fun a => (L.con a : N)
    let _ : L.Structure N := (L.lhomWithConstants (P ⊕ α)).reduct N
    have : (L.lhomWithConstants (P ⊕ α)).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
    have hN : ∀ φ ∈ (Formula.relabel Sum.inl) '' {φ : L.Formula P | φ.Realize c} ∪ p,
        φ.Realize e := fun φ hφ =>
      (Formula.realize_equivSentence N φ).1
        ((Theory.model_iff _).1 N.is_model _ ⟨φ, hφ, rfl⟩)
    rw [mtyp_partial_iff_solv]
    intro Γ hΓ
    by_contra hn
    have h1 : (mtypSolv Γ).not.Realize (e ∘ Sum.inl) :=
      Formula.realize_relabel.1 (hN _ (Or.inl ⟨_, Formula.realize_not.2 hn, rfl⟩))
    refine Formula.realize_not.1 h1 ((mtyp_realize_solv Γ _).2 ⟨e ∘ Sum.inr, fun φ hφ => ?_⟩)
    rw [Sum.elim_comp_inl_inr]
    exact hN φ (Or.inr (hΓ hφ))
  tfae_finish

/-- Each partial type lies in a complete type. -/
theorem MtypIsPartial.exists_complete [Nonempty M] {c : P → M} {p : Set (L.Formula (P ⊕ α))}
    (h : MtypIsPartial c p) : ∃ q, p ⊆ q ∧ MtypIsComplete c q := by
  obtain ⟨N, iN, f, b, hb⟩ := (mtyp_realize c p).out 1 3 |>.1 h
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  exact ⟨mtypTp L (f ∘ c) b, hb,
    (mtyp_complete_congr (fun φ => f.map_formula φ c) _).1 (mtyp_tp_complete _ b)⟩

/-- **Realizing types.** "2. Let `(pᵢ)_{i ∈ I}` be partial types in `𝔐`, where `pᵢ` is over a set
`Aᵢ ⊆ M`. Then there is an elementary extension `𝔑` of `𝔐` that realizes each `pᵢ`, with
`|N| ≤ |M| + |𝓛| + |I|`."

In Lean: the type `pᵢ` is over a family `c i : P i → M` and has `n i` variables. The structures and
the index set live in any universes, so the bound has lifts of cardinals. `mstrSize L` is the size
of the language, which is infinite.

Partial: This declaration is part 2. Part 1, the three equivalent conditions, is `mtyp_realize`. -/
@[book "prop:mtyp-realize"]
theorem mtyp_realize_all [Nonempty M] {ι : Type w₁} {P : ι → Type w₂} {n : ι → ℕ}
    (c : ∀ i, P i → M) (p : ∀ i, Set (L.Formula (P i ⊕ Fin (n i))))
    (h : ∀ i, MtypIsPartial (c i) (p i)) :
    ∃ (N : Type (max u v w w₁)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      (∀ i, MtypIsRealized (f ∘ c i) (p i)) ∧
      #N ≤ Cardinal.lift.{max u v w₁} #M + Cardinal.lift.{max w w₁} (mstrSize L) +
        Cardinal.lift.{max u v w} #ι := by
  obtain ⟨K, iK, f, hf⟩ := mtyp_realize_family.{u, v, w, w₁, w₂, 0} c p h
  let κ : Cardinal.{max u v w w₁} := Cardinal.lift.{max u v w₁} #M +
    Cardinal.lift.{max w w₁} (mstrSize L) + Cardinal.lift.{max u v w} #ι
  rcases le_total #K κ with hK | hK
  · exact ⟨K, iK, f, hf, hK⟩
  choose b hb using hf
  have hκ : ℵ₀ ≤ κ := by
    refine le_trans ?_ (self_le_add_right _ _)
    refine le_trans ?_ (self_le_add_left _ _)
    exact Cardinal.aleph0_le_lift.2 (le_max_left _ _)
  have h1 : #(Set.range f) ≤ κ := (mtyp_range_le.{w, max u v w₁} f).trans
    ((self_le_add_right _ _).trans (self_le_add_right _ _))
  have h3 : #(Set.range fun s : Σ i, Fin (n i) => b s.1 s.2) ≤ κ := by
    have h4 : #(Σ i, Fin (n i)) ≤ #ι * ℵ₀ := by
      have h5 : Function.Injective fun s : Σ i, Fin (n i) => (s.1, (s.2 : ℕ)) := by
        rintro ⟨i, a⟩ ⟨j, a'⟩ hs
        have h6 : i = j := congrArg Prod.fst hs
        subst h6
        exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd hs))
      refine (Cardinal.mk_le_of_injective h5).trans (le_of_eq ?_)
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    have h7 : Cardinal.lift.{max u v w} #(Σ i, Fin (n i)) ≤ κ := by
      refine (Cardinal.lift_le.2
        (h4.trans (Cardinal.mul_le_max_of_aleph0_le_right le_rfl))).trans ?_
      rw [Cardinal.lift_max, Cardinal.lift_aleph0]
      exact max_le (self_le_add_left _ _) hκ
    exact (mtyp_range_le.{w₁, max u v w} _).trans h7
  let X : Set K := Set.range f ∪ Set.range fun s : Σ i, Fin (n i) => b s.1 s.2
  have hX : #X ≤ κ := (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ h1 h3)
  have hL : Cardinal.lift.{max w w₁} (mstrSize L) ≤ κ :=
    (self_le_add_left _ _).trans (self_le_add_right _ _)
  obtain ⟨S, hXS, hS⟩ := mstr_downward X κ (by
    refine Cardinal.add_le_of_le (Cardinal.aleph0_le_lift.2 hκ) (Cardinal.lift_le.2 hX) ?_
    have h8 := Cardinal.lift_le.{max u v}.2 hL
    rw [Cardinal.lift_lift] at h8
    exact h8) hK
  obtain ⟨g, hg⟩ := mtyp_restrict f S fun a => hXS (Or.inl ⟨a, rfl⟩)
  refine ⟨S, inferInstance, g, fun i => ⟨fun a => ⟨b i a, hXS (Or.inr ⟨⟨i, a⟩, rfl⟩)⟩,
    fun φ hφ => ?_⟩, hS.le⟩
  refine (S.subtype.map_formula φ _).1 ?_
  have h9 : S.subtype ∘ Sum.elim (g ∘ c i) (fun a => ⟨b i a, hXS (Or.inr ⟨⟨i, a⟩, rfl⟩)⟩) =
      Sum.elim (f ∘ c i) (b i) := by
    funext s
    rcases s with a | a
    · exact hg _
    · rfl
  rw [h9]
  exact hb i φ hφ

/-! ### Change of the parameters -/

/-- A complete type over a family of parameters is the same as a complete type over any other family
with the same range. The formulas of the new type come from the old one by `s`, which sends each new
name to an old name of the same element. -/
theorem MtypIsComplete.reindex {Q : Type w₃} {c : P → M} {d : Q → M} {s : Q → P}
    (hs : ∀ a, c (s a) = d a) {p : Set (L.Formula (P ⊕ α))} (h : MtypIsComplete c p) :
    MtypIsComplete d {φ : L.Formula (Q ⊕ α) | φ.relabel (Sum.map s id) ∈ p} := by
  have key : ∀ (φ : L.Formula (Q ⊕ α)) (b : α → M),
      (φ.relabel (Sum.map s id)).Realize (Sum.elim c b) ↔ φ.Realize (Sum.elim d b) := by
    intro φ b
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    have h1 : c ∘ s = d := funext hs
    rw [h1, Function.comp_id]
  refine ⟨fun Γ hΓ hf => ?_, fun φ => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 (Formula.relabel (Sum.map s id) '' Γ)
      (by rintro _ ⟨φ, hφ, rfl⟩; exact hΓ hφ) (hf.image _)
    exact ⟨b, fun φ hφ => (key φ b).1 (hb _ ⟨φ, hφ, rfl⟩)⟩
  · by_cases h1 : φ.relabel (Sum.map s id) ∈ p
    · exact Or.inl h1
    · refine Or.inr ((h.mem_congr fun b => ?_).1 (h.not_mem_iff.2 h1))
      rw [Formula.realize_not, key, key, Formula.realize_not]

/-- The realizations of a complete type do not change with the names of the parameters. -/
theorem MtypIsComplete.realizes_reindex {Q : Type w₃} {c : P → M} {d : Q → M} {s : Q → P}
    (hs : ∀ a, c (s a) = d a) (hr : Set.range c ⊆ Set.range d) {p : Set (L.Formula (P ⊕ α))}
    (h : MtypIsComplete c p) {b : α → M}
    (hb : MtypRealizes d {φ : L.Formula (Q ⊕ α) | φ.relabel (Sum.map s id) ∈ p} b) :
    MtypRealizes c p b := by
  have h1 : ∀ x : P, ∃ a : Q, d a = c x := fun x => hr ⟨x, rfl⟩
  choose t ht using h1
  intro φ hφ
  have key : ∀ y : α → M, (φ.relabel (Sum.map t id)).Realize (Sum.elim d y) ↔
      φ.Realize (Sum.elim c y) := by
    intro y
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    have h2 : d ∘ t = c := funext ht
    rw [h2, Function.comp_id]
  refine (key b).1 (hb _ ?_)
  refine (h.mem_congr fun y => ?_).1 hφ
  rw [Formula.realize_relabel, Sum.elim_comp_map]
  have h3 : c ∘ s = d := funext hs
  rw [h3, Function.comp_id]
  exact (key y).symm

end Math3.F8
