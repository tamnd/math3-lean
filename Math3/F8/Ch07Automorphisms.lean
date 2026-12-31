/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07SameType
import Math3.F8.Ch01Closure
import Math3.F8.Ch01Imaginaries

/-!
# F8 Chapter 7: closure and automorphisms

In a big model the realizations of a type over a small set are the orbits of the automorphisms over
this set, and the closures and the definable sets are those that the automorphisms see. This module
has the theorem of Section 7.7 of the volume F8.

The book proves part 4 with two uses of saturation. Here one use is enough: the set
`{φ(x, e), ¬φ(y, e)} ∪ {θ(x) ↔ θ(y)}`, where `θ` goes over the formulas over `A`, is not realized.
So finitely many `θ` decide the set `X`, and `X` is a Boolean combination of the sets that they
define. Parts 2 and 3 follow from part 4.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w₁

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- The orbit of a tuple over a set `A`: its images under the automorphisms that fix each element of
`A`. -/
def mtypOrbit (L : Language.{u, v}) {U : Type w} [L.Structure U] (A : Set U) {α : Type w₁}
    (b : α → U) : Set (α → U) :=
  {c | ∃ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) ∧ σ ∘ b = c}

/-- An automorphism over `A` keeps the types over `A`. -/
theorem mtyp_tp_automorphism {A : Set U} {α : Type w₁} (σ : U ≃[L] U) (hσ : ∀ a ∈ A, σ a = a)
    (b : α → U) :
    mtypTp L (Subtype.val : A → U) (σ ∘ b) = mtypTp L (Subtype.val : A → U) b := by
  have h := mtyp_tp_embedding σ.toElementaryEmbedding (Subtype.val : A → U) b
  have h1 : σ.toElementaryEmbedding ∘ (Subtype.val : A → U) = Subtype.val :=
    funext fun a => hσ a a.2
  rw [h1] at h
  exact h

/-- An automorphism over `A` maps each set that is definable over `A` onto itself. -/
theorem mtyp_definable_automorphism {A : Set U} {α : Type w₁} {X : Set (α → U)}
    (hX : A.Definable L X) (σ : U ≃[L] U) (hσ : ∀ a ∈ A, σ a = a) :
    (fun x : α → U => σ ∘ x) '' X = X := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hX
  have key : ∀ (τ : U ≃[L] U), (∀ a ∈ A, τ a = a) → ∀ x : α → U,
      φ.Realize (Sum.elim (Subtype.val : A → U) x) →
        φ.Realize (Sum.elim (Subtype.val : A → U) (τ ∘ x)) := fun τ hτ x hx =>
    (Set.ext_iff.1 (mtyp_tp_automorphism τ hτ x) φ).2 hx
  have hs : ∀ a ∈ A, σ.symm a = a := fun a ha =>
    (congrArg σ.symm (hσ a ha).symm).trans (σ.symm_apply_apply a)
  refine Set.Subset.antisymm ?_ fun x hx => ⟨σ.symm ∘ x, key _ hs x hx, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact key σ hσ x hx
  · exact funext fun i => σ.apply_symm_apply (x i)

/-- Finitely many formulas over `A` that decide a set define it over `A`. -/
theorem mtyp_definable_of_decide {A : Set U} {α : Type w₁} {X : Set (α → U)}
    {Θ : Set (L.Formula (A ⊕ α))} (hΘ : Θ.Finite)
    (h : ∀ x ∈ X, ∀ y, (∀ θ ∈ Θ, θ.Realize (Sum.elim (Subtype.val : A → U) x) ↔
      θ.Realize (Sum.elim (Subtype.val : A → U) y)) → y ∈ X) : A.Definable L X := by
  classical
  induction Θ, hΘ using Set.Finite.induction_on generalizing X with
  | empty =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Set.definable_empty
    · rw [show X = Set.univ from Set.eq_univ_of_forall fun y => h x hx y fun θ hθ => hθ.elim]
      exact Set.definable_univ
  | @insert θ Θ _ _ ih =>
    let D : Set (α → U) := {x | θ.Realize (Sum.elim (Subtype.val : A → U) x)}
    have hD : A.Definable L D := Set.definable_iff_exists_formula_sum.2 ⟨θ, rfl⟩
    -- The two parts of `X` are the parts in `D` of a set that the other formulas decide.
    let X₁ : Set (α → U) := {y | ∃ x ∈ X ∩ D, ∀ η ∈ Θ,
      η.Realize (Sum.elim (Subtype.val : A → U) x) ↔ η.Realize (Sum.elim (Subtype.val : A → U) y)}
    let X₂ : Set (α → U) := {y | ∃ x ∈ X ∩ Dᶜ, ∀ η ∈ Θ,
      η.Realize (Sum.elim (Subtype.val : A → U) x) ↔ η.Realize (Sum.elim (Subtype.val : A → U) y)}
    have h1 : A.Definable L X₁ := ih fun x hx y hy => by
      obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨z, hz, fun η hη => (hzx η hη).trans (hy η hη)⟩
    have h2 : A.Definable L X₂ := ih fun x hx y hy => by
      obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨z, hz, fun η hη => (hzx η hη).trans (hy η hη)⟩
    have h3 : X = X₁ ∩ D ∪ X₂ ∩ Dᶜ := by
      refine Set.Subset.antisymm (fun x hx => ?_) ?_
      · by_cases hxD : x ∈ D
        · exact Or.inl ⟨⟨x, ⟨hx, hxD⟩, fun _ _ => Iff.rfl⟩, hxD⟩
        · exact Or.inr ⟨⟨x, ⟨hx, hxD⟩, fun _ _ => Iff.rfl⟩, hxD⟩
      · rintro y (⟨⟨x, ⟨hx, hxD⟩, hxy⟩, hyD⟩ | ⟨⟨x, ⟨hx, hxD⟩, hxy⟩, hyD⟩)
        · refine h x hx y fun η hη => ?_
          rcases hη with rfl | hη
          · exact iff_of_true hxD hyD
          · exact hxy η hη
        · refine h x hx y fun η hη => ?_
          rcases hη with rfl | hη
          · exact iff_of_false hxD hyD
          · exact hxy η hη
    rw [h3]
    exact (h1.inter hD).union (h2.inter hD.compl)

section Big

variable {κ : Cardinal.{w}} {A : Set U}

theorem mtyp_orbit_eq (h : MtypIsBig L U κ) (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) {n : ℕ} (b : Fin n → U) :
    mtypOrbit L A b =
      {c | MtypRealizes (Subtype.val : A → U) (mtypTp L (Subtype.val : A → U) b) c} := by
  ext c
  refine Iff.trans ?_ (mtyp_tp_complete (L := L) (Subtype.val : A → U) b).realizes_iff.symm
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact mtyp_tp_automorphism σ hσ b
  · intro hc
    obtain ⟨σ, hσ⟩ := h.same (mtyp_same_iff_tp.2 hc.symm) (by
      rw [Set.Sum.elim_range, Subtype.range_coe]
      exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ hA
        ((Set.finite_range b).lt_aleph0.le.trans hκ)))
    exact ⟨σ, fun a ha => hσ (Sum.inl ⟨a, ha⟩), funext fun i => hσ (Sum.inr i)⟩

theorem mtyp_definable_of_automorphisms [Nonempty U] (h : MtypIsBig L U κ) (hκ : ℵ₀ ≤ κ)
    (hA : #A ≤ κ) {n : ℕ} {X : Set (Fin n → U)} (hX : (Set.univ : Set U).Definable L X)
    (hinv : ∀ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) → (fun x : Fin n → U => σ ∘ x) '' X = X) :
    A.Definable L X := by
  classical
  obtain ⟨E, -, hE⟩ := Set.definable_iff_finitely_definable.1 hX
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hE
  let c : A ⊕ (E : Set U) → U := Sum.elim Subtype.val Subtype.val
  let l : Fin n → Fin (n + n) := Fin.castAdd n
  let r : Fin n → Fin (n + n) := Fin.natAdd n
  let φ₁ : L.Formula ((A ⊕ (E : Set U)) ⊕ Fin (n + n)) := φ.relabel (Sum.map Sum.inr l)
  let φ₂ : L.Formula ((A ⊕ (E : Set U)) ⊕ Fin (n + n)) := (φ.relabel (Sum.map Sum.inr r)).not
  let F : L.Formula (A ⊕ Fin n) → L.Formula ((A ⊕ (E : Set U)) ⊕ Fin (n + n)) := fun θ =>
    (θ.relabel (Sum.map Sum.inl l)).iff (θ.relabel (Sum.map Sum.inl r))
  have hφr : ∀ (s : Fin n → Fin (n + n)) (z : Fin (n + n) → U),
      (φ.relabel (Sum.map (Sum.inr : ↥(E : Set U) → A ⊕ (E : Set U)) s)).Realize (Sum.elim c z) ↔
        z ∘ s ∈ X := fun s z => by
    rw [hφ]
    exact mstr_relabel_iff fun x => by rcases x with x | x <;> rfl
  have hF : ∀ (θ : L.Formula (A ⊕ Fin n)) (z : Fin (n + n) → U), (F θ).Realize (Sum.elim c z) ↔
      (θ.Realize (Sum.elim (Subtype.val : A → U) (z ∘ l)) ↔
        θ.Realize (Sum.elim (Subtype.val : A → U) (z ∘ r))) := fun θ z =>
    Formula.realize_iff.trans (iff_congr
      (mstr_relabel_iff fun x => by rcases x with x | x <;> rfl)
      (mstr_relabel_iff fun x => by rcases x with x | x <;> rfl))
  have hn : ¬ MtypIsPartial c (insert φ₁ (insert φ₂ (Set.range F))) := by
    intro hp
    obtain ⟨z, hz⟩ := h.saturated.family_fin (hκ.trans (Order.le_succ κ)) c (by
      refine Order.lt_succ_iff.2 ?_
      rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
      exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ hA
        (E.finite_toSet.lt_aleph0.le.trans hκ))) hp
    have h1 : z ∘ l ∈ X := (hφr l z).1 (hz φ₁ (Set.mem_insert _ _))
    have h2 : z ∘ r ∉ X := fun h3 =>
      Formula.realize_not.1 (hz φ₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ((hφr r z).2 h3)
    have h3 : z ∘ r ∈ mtypOrbit L A (z ∘ l) := by
      rw [mtyp_orbit_eq h hκ hA]
      exact fun θ hθ => ((hF θ z).1 (hz _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨θ, rfl⟩)))).1 hθ
    obtain ⟨σ, hσ, h4⟩ := h3
    refine h2 ?_
    rw [← hinv σ hσ]
    exact ⟨z ∘ l, h1, h4⟩
  unfold MtypIsPartial at hn
  push Not at hn
  obtain ⟨Γ, hΓ, hfin, hno⟩ := hn
  obtain ⟨Θ, hΘ⟩ := (hfin.inter_of_left (Set.range F)).exists_finset_coe
  choose! θ hθ using fun γ (hγ : γ ∈ Θ) =>
    (show γ ∈ Γ ∩ Set.range F from hΘ ▸ Finset.mem_coe.2 hγ).2
  refine mtyp_definable_of_decide (Θ := θ '' (Θ : Set _)) (Θ.finite_toSet.image θ)
    fun x hx y hxy => ?_
  by_contra hy
  have hl : Fin.append x y ∘ l = x := funext fun i => Fin.append_left x y i
  have hr : Fin.append x y ∘ r = y := funext fun i => Fin.append_right x y i
  obtain ⟨γ, hγ, hγn⟩ := hno (Fin.append x y)
  refine hγn ?_
  rcases hΓ hγ with rfl | rfl | hγF
  · exact (hφr l _).2 (hl.symm ▸ hx)
  · exact Formula.realize_not.2 fun h1 => hy (hr ▸ (hφr r _).1 h1)
  · have h1 : γ ∈ Θ := Finset.mem_coe.1 (hΘ.symm ▸ ⟨hγ, hγF⟩)
    rw [← hθ γ h1, hF, hl, hr]
    exact hxy _ ⟨γ, h1, rfl⟩

/-- A finite set of tuples with one entry is definable with parameters. -/
theorem mtyp_finite_definable {S : Set U} (hS : S.Finite) :
    (Set.univ : Set U).Definable₁ L S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert b S _ _ ih =>
    have h1 : (Set.univ : Set U).Definable₁ L {b} := mstr_subset_dcl _ (Set.mem_univ b)
    exact h1.union ih

/-- A set of elements that the automorphisms over `A` keep and that is definable with parameters is
definable over `A`. -/
theorem mtyp_definable₁_of_automorphisms [Nonempty U] (h : MtypIsBig L U κ) (hκ : ℵ₀ ≤ κ)
    (hA : #A ≤ κ) {S : Set U} (hS : (Set.univ : Set U).Definable₁ L S)
    (hinv : ∀ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) → ∀ x ∈ S, σ x ∈ S) : A.Definable₁ L S := by
  refine mtyp_definable_of_automorphisms h hκ hA hS fun σ hσ => ?_
  have hs : ∀ a ∈ A, σ.symm a = a := fun a ha =>
    (congrArg σ.symm (hσ a ha).symm).trans (σ.symm_apply_apply a)
  refine Set.Subset.antisymm ?_ fun x hx => ⟨σ.symm ∘ x, hinv _ hs _ hx, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hinv σ hσ _ hx
  · exact funext fun i => σ.apply_symm_apply (x i)

theorem mtyp_definable₁_automorphism {S : Set U} (hS : A.Definable₁ L S) (σ : U ≃[L] U)
    (hσ : ∀ a ∈ A, σ a = a) {x : U} (hx : x ∈ S) : σ x ∈ S := by
  have h1 := mtyp_definable_automorphism hS σ hσ
  have h2 : σ ∘ (fun _ : Fin 1 => x) ∈ {y : Fin 1 → U | y 0 ∈ S} := by
    rw [← h1]
    exact ⟨_, hx, rfl⟩
  exact h2

end Big

/-- **Closure by automorphisms.** "Let `A ⊆ U` be small and `b` a tuple in `𝕌`. 1. The orbit of `b`
over `A` is the set of the realizations of `tp(b/A)` in `𝕌`. 2. An element `b` lies in `dcl(A)` if
and only if each `σ ∈ Aut(𝕌/A)` fixes it. 3. An element `b` lies in `acl(A)` if and only if its
orbit over `A` is finite. 4. Let `X ⊆ Uⁿ` be definable with parameters, and `σ(X) = X` for each
`σ ∈ Aut(𝕌/A)`. Then `X` is definable over `A`. Conversely, each such `σ` maps a set definable over
`A` onto itself."

In Lean: `U` is a big model of a complete theory, `MtypIsBigModel`, and `Aut(𝕌/A)` is the set of the
automorphisms that fix each element of `A`. -/
@[book "thm:mtyp-automorphisms"]
theorem mtyp_automorphisms {T : L.Theory} {κ : Cardinal.{w}} (h : MtypIsBigModel T U κ) {A : Set U}
    (hA : MtypIsSmall κ A) :
    (∀ (n : ℕ) (b : Fin n → U), {c | ∃ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) ∧ σ ∘ b = c} =
      {c | MtypRealizes (Subtype.val : A → U) (mtypTp L (Subtype.val : A → U) b) c}) ∧
    (∀ b : U, b ∈ mstrDcl L A ↔ ∀ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) → σ b = b) ∧
    (∀ b : U, b ∈ mstrAcl L A ↔
      {c | ∃ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) ∧ σ b = c}.Finite) ∧
    ∀ (n : ℕ) (X : Set (Fin n → U)),
      ((Set.univ : Set U).Definable L X → (∀ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) →
        (fun x : Fin n → U => σ ∘ x) '' X = X) → A.Definable L X) ∧
      (A.Definable L X → ∀ σ : U ≃[L] U, (∀ a ∈ A, σ a = a) →
        (fun x : Fin n → U => σ ∘ x) '' X = X) := by
  obtain ⟨-, -, hinf, hsize, hbig⟩ := h
  have : Nonempty U := inferInstance
  have hκ : ℵ₀ ≤ κ := Cardinal.aleph0_le_lift.1
    ((Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans hsize)
  refine ⟨fun n b => mtyp_orbit_eq hbig hκ hA b, fun b => ⟨fun hb σ hσ => ?_, fun hb => ?_⟩,
    fun b => ⟨?_, fun hb => ?_⟩, fun n X => ⟨fun hX hinv =>
      mtyp_definable_of_automorphisms hbig hκ hA hX hinv,
      fun hX σ hσ => mtyp_definable_automorphism hX σ hσ⟩⟩
  · exact mtyp_definable₁_automorphism (S := {b}) hb σ hσ rfl
  · refine mtyp_definable₁_of_automorphisms hbig hκ hA (mstr_subset_dcl _ (Set.mem_univ b)) ?_
    rintro σ hσ _ rfl
    exact hb σ hσ
  · rintro ⟨S, hfin, hS, hbS⟩
    refine hfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact mtyp_definable₁_automorphism hS σ hσ hbS
  · refine ⟨_, hb, mtyp_definable₁_of_automorphisms hbig hκ hA (mtyp_finite_definable hb) ?_,
      FirstOrder.Language.Equiv.refl L U, fun _ _ => rfl, rfl⟩
    rintro σ hσ _ ⟨τ, hτ, rfl⟩
    refine ⟨σ.comp τ, fun a ha => ?_, rfl⟩
    exact (congrArg σ (hτ a ha)).trans (hσ a ha)

end Math3.F8
