/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Definability
import Math3.F8.Ch03Classes

/-!
# F8 Chapter 3: pseudofinite structures

This module ties the first part of Section 3.7 of the volume F8.

* Pseudofinite structures and pseudofinite fields.
* An infinite structure is pseudofinite exactly when it is elementarily equivalent to an
  ultraproduct of finite structures.
* A definable map of a definable set into itself is injective exactly when it is onto.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2

universe u v w w' w''

/-! ### The definition, and ultraproducts of finite structures -/

section Definition

/-- **Definition (Pseudofinite structure).** A pseudofinite structure is an infinite `L`-structure
`M` such that each `L`-sentence that is true in `M` has a finite model.

In Lean: the finite model belongs to the lowest universe. By `ulpr_finite_small` a finite model of
any universe gives one there.

Partial: The pseudofinite field is left out here; it is `UlprIsPseudofiniteField`. -/
@[book "def:ulpr-pseudofinite"]
def UlprIsPseudofinite (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Infinite M ∧ ∀ σ : L.Sentence, M ⊨ σ → ∃ N : UlprStr.{u, v, 0} L, Finite N ∧ N ⊨ σ

/-- **Definition (Pseudofinite field).** A pseudofinite field is a field that is a pseudofinite
structure in the language of rings.

Partial: The pseudofinite structure in general is left out here as a separate notion; it is
`UlprIsPseudofinite`. -/
@[book "def:ulpr-pseudofinite"]
def UlprIsPseudofiniteField (K : Type w) [Field K] [Ring.CompatibleRing K] : Prop :=
  UlprIsPseudofinite Language.ring K

variable {L : Language.{u, v}}

/-- A sentence with a finite model has a finite model in the lowest universe. -/
theorem ulpr_finite_small (N : Type w) [L.Structure N] [Nonempty N] [Finite N] {σ : L.Sentence}
    (h : N ⊨ σ) : ∃ K : UlprStr.{u, v, 0} L, Finite K ∧ K ⊨ σ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
  let _ : L.Structure (Fin n) := e.inducedStructure
  have hne : Nonempty (Fin n) := e.symm.nonempty
  have hσ : Fin n ⊨ σ :=
    (StrongHomClass.realize_sentence (e.inducedStructureEquiv : N ≃[L] Fin n) σ).1 h
  exact ⟨Theory.ModelType.of ∅ (Fin n), inferInstanceAs (Finite (Fin n)), hσ⟩

/-- An infinite structure that is elementarily equivalent to an ultraproduct of finite structures
is pseudofinite. The structures and the index set can belong to any universes. -/
theorem ulpr_pseudofinite_of_equivalent {M : Type w} [L.Structure M] [Infinite M] {I : Type w'}
    (U : Ultrafilter I) (N : I → Type w'') [∀ i, L.Structure (N i)] [∀ i, Nonempty (N i)]
    [∀ i, Finite (N i)] (h : M ≅[L] LskUltraproduct U N) : UlprIsPseudofinite L M := by
  refine ⟨inferInstance, fun σ hσ => ?_⟩
  obtain ⟨i, hi⟩ := ((Ultraproduct.sentence_realize σ).1 ((h.realize_sentence σ).1 hσ)).exists
  exact ulpr_finite_small (N i) hi

/-- **Proposition (Pseudofinite means close to an ultraproduct).** An infinite `L`-structure is
pseudofinite if and only if it is elementarily equivalent to an ultraproduct of finite
`L`-structures.

In Lean: the index set belongs to the universe of the `L`-sentences and the finite structures
belong to the lowest universe, which makes the direction from left to right stronger. The other
direction holds for all universes, see `ulpr_pseudofinite_of_equivalent`. -/
@[book "prop:ulpr-pseudofinite-ultraproduct"]
theorem ulpr_pseudofinite_ultraproduct (M : Type w) [L.Structure M] [Infinite M] :
    UlprIsPseudofinite L M ↔
      ∃ (I : Type (max u v)) (U : Ultrafilter I) (N : I → UlprStr.{u, v, 0} L),
        (∀ i, Finite (N i)) ∧ (M ≅[L] LskUltraproduct U fun i => N i) := by
  constructor
  · intro h
    obtain ⟨I, U, N, hN, heq⟩ :=
      ulpr_equivalent_ultraproduct.{u, v, w, 0, 0} M (fun N => Finite N) fun Δ hΔ => by
        obtain ⟨N, hN, hσ⟩ := h.2 (ulprConj Δ) ((ulpr_realize_conj Δ M).2 hΔ)
        exact ⟨N, hN, (ulpr_realize_conj Δ N).1 hσ⟩
    exact ⟨I, U, N, hN, heq.symm⟩
  · rintro ⟨I, U, N, hN, heq⟩
    exact ulpr_pseudofinite_of_equivalent U (fun i => N i) heq

/-- If a formula is true in a pseudofinite structure at some values of its variables, then it is
true in a finite structure at some values of its variables. -/
theorem ulpr_pseudofinite_formula {M : Type w} [L.Structure M] (hM : UlprIsPseudofinite L M)
    {P : Type w'} (χ : L.Formula P) {a : P → M} (hχ : χ.Realize a) :
    ∃ N : UlprStr.{u, v, 0} L, Finite N ∧ ∃ b : P → N, χ.Realize b := by
  classical
  have h0 := BoundedFormula.realize_restrictFreeVar (φ := χ) (f := id) (xs := default)
    (v := fun p : χ.freeVarFinset => a p) a fun _ => rfl
  have h1 : M ⊨ χ.exClosure := (Formula.realize_exClosure χ).2 ⟨fun p => a p, h0.2 hχ⟩
  obtain ⟨N, hN, hσ⟩ := hM.2 _ h1
  obtain ⟨y, hy⟩ := (Formula.realize_exClosure χ).1 hσ
  let b : P → N := fun p => if h : p ∈ χ.freeVarFinset then y ⟨p, h⟩ else Classical.arbitrary N
  have hb : ∀ p : χ.freeVarFinset, b p = y p := fun p => dite_eq_left p.2
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := χ) (f := id) (xs := default)
    (v := y) b fun p => (hb p).symm
  exact ⟨N, hN, b, h2.1 hy⟩

end Definition

/-! ### Formulas that speak about a map -/

section Maps

variable {L : Language.{u, v}} {P : Type w'} {V : Type} [Finite V]

/-- The formula that says that two tuples of variables have the same values. -/
noncomputable def ulprSame {Q : Type w'} (s t : V → Q) : L.Formula Q :=
  Formula.iInf fun j => (Term.var (s j) : L.Term Q).equal (Term.var (t j))

theorem ulpr_realize_same {Q : Type w'} (s t : V → Q) {N : Type w} [L.Structure N] (z : Q → N) :
    (ulprSame s t : L.Formula Q).Realize z ↔ z ∘ s = z ∘ t :=
  Formula.realize_iInf.trans
    ⟨fun h => funext fun j => Formula.realize_equal.1 (h j),
      fun h j => Formula.realize_equal.2 (congrFun h j)⟩

variable (φ : L.Formula (P ⊕ V)) (ψ : L.Formula (P ⊕ (V ⊕ V)))

/-- The formula `∀ x y, ψ(x, y) → φ(x) ∧ φ(y)`. -/
noncomputable def ulprInside : L.Formula P :=
  Formula.iAlls (V ⊕ V) (ψ.imp (φ.relabel (Sum.map id Sum.inl) ⊓ φ.relabel (Sum.map id Sum.inr)))

/-- The formula `∀ x, φ(x) → ∃ y, ψ(x, y)`. -/
noncomputable def ulprTotal : L.Formula P :=
  Formula.iAlls V (φ.imp (Formula.iExs V
    (ψ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)))))

/-- The formula `∀ y, φ(y) → ∃ x, ψ(x, y)`. -/
noncomputable def ulprOnto : L.Formula P :=
  Formula.iAlls V (φ.imp (Formula.iExs V
    (ψ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))))))

/-- The formula `∀ x y y', ψ(x, y) → ψ(x, y') → y = y'`. -/
noncomputable def ulprFunctional : L.Formula P :=
  Formula.iAlls (V ⊕ (V ⊕ V)) ((ψ.relabel (Sum.map id (Sum.map id Sum.inl))).imp
    ((ψ.relabel (Sum.map id (Sum.map id Sum.inr))).imp
      (ulprSame (fun j => Sum.inr (Sum.inr (Sum.inl j))) fun j => Sum.inr (Sum.inr (Sum.inr j)))))

/-- The formula `∀ x x' y, ψ(x, y) → ψ(x', y) → x = x'`. -/
noncomputable def ulprInjective : L.Formula P :=
  Formula.iAlls ((V ⊕ V) ⊕ V) ((ψ.relabel (Sum.map id (Sum.map Sum.inl id))).imp
    ((ψ.relabel (Sum.map id (Sum.map Sum.inr id))).imp
      (ulprSame (fun j => Sum.inr (Sum.inl (Sum.inl j))) fun j => Sum.inr (Sum.inl (Sum.inr j)))))

variable {N : Type w} [L.Structure N] (b : P → N)

theorem ulpr_realize_inside : (ulprInside φ ψ).Realize b ↔
    ∀ x y : V → N, ψ.Realize (Sum.elim b (Sum.elim x y)) →
      φ.Realize (Sum.elim b x) ∧ φ.Realize (Sum.elim b y) := by
  have hl : ∀ z : V ⊕ V → N, Sum.elim b z ∘ Sum.map id Sum.inl = Sum.elim b (z ∘ Sum.inl) :=
    fun z => funext fun s => by rcases s with p | x <;> rfl
  have hr : ∀ z : V ⊕ V → N, Sum.elim b z ∘ Sum.map id Sum.inr = Sum.elim b (z ∘ Sum.inr) :=
    fun z => funext fun s => by rcases s with p | x <;> rfl
  have key : ∀ z : V ⊕ V → N,
      (ψ.imp (φ.relabel (Sum.map id Sum.inl) ⊓ φ.relabel (Sum.map id Sum.inr))).Realize
        (Sum.elim b z) ↔ (ψ.Realize (Sum.elim b z) →
          φ.Realize (Sum.elim b (z ∘ Sum.inl)) ∧ φ.Realize (Sum.elim b (z ∘ Sum.inr))) :=
    fun z => by
      rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
        Formula.realize_relabel, hl, hr]
  refine Formula.realize_iAlls.trans ⟨fun h x y => (key (Sum.elim x y)).1 (h _),
    fun h z => (key z).2 ?_⟩
  have h1 := h (z ∘ Sum.inl) (z ∘ Sum.inr)
  rwa [Sum.elim_comp_inl_inr] at h1

theorem ulpr_realize_total : (ulprTotal φ ψ).Realize b ↔
    ∀ x : V → N, φ.Realize (Sum.elim b x) →
      ∃ y : V → N, ψ.Realize (Sum.elim b (Sum.elim x y)) := by
  refine Formula.realize_iAlls.trans (forall_congr' fun x => ?_)
  refine Formula.realize_imp.trans (imp_congr Iff.rfl ?_)
  refine Formula.realize_iExs.trans (exists_congr fun y => ?_)
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg ψ.Realize (funext fun s => ?_)))
  rcases s with p | j | j <;> rfl

theorem ulpr_realize_onto : (ulprOnto φ ψ).Realize b ↔
    ∀ y : V → N, φ.Realize (Sum.elim b y) →
      ∃ x : V → N, ψ.Realize (Sum.elim b (Sum.elim x y)) := by
  refine Formula.realize_iAlls.trans (forall_congr' fun x => ?_)
  refine Formula.realize_imp.trans (imp_congr Iff.rfl ?_)
  refine Formula.realize_iExs.trans (exists_congr fun y => ?_)
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg ψ.Realize (funext fun s => ?_)))
  rcases s with p | j | j <;> rfl

theorem ulpr_realize_functional : (ulprFunctional ψ).Realize b ↔
    ∀ x y y' : V → N, ψ.Realize (Sum.elim b (Sum.elim x y)) →
      ψ.Realize (Sum.elim b (Sum.elim x y')) → y = y' := by
  have h1 : ∀ z : V ⊕ (V ⊕ V) → N, Sum.elim b z ∘ Sum.map id (Sum.map id Sum.inl) =
      Sum.elim b (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl)) :=
    fun z => funext fun s => by rcases s with p | x | y <;> rfl
  have h2 : ∀ z : V ⊕ (V ⊕ V) → N, Sum.elim b z ∘ Sum.map id (Sum.map id Sum.inr) =
      Sum.elim b (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) :=
    fun z => funext fun s => by rcases s with p | x | y <;> rfl
  refine Formula.realize_iAlls.trans ⟨fun h x y y' hy hy' => ?_, fun h z => ?_⟩
  · have h3 := h (Sum.elim x (Sum.elim y y'))
    rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_relabel,
      Formula.realize_relabel, ulpr_realize_same] at h3
    exact h3 (by rw [h1]; exact hy) (by rw [h2]; exact hy')
  · rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_relabel,
      Formula.realize_relabel, ulpr_realize_same]
    intro hy hy'
    refine h (z ∘ Sum.inl) _ _ ?_ ?_
    · rwa [h1] at hy
    · rwa [h2] at hy'

theorem ulpr_realize_injective : (ulprInjective ψ).Realize b ↔
    ∀ x x' y : V → N, ψ.Realize (Sum.elim b (Sum.elim x y)) →
      ψ.Realize (Sum.elim b (Sum.elim x' y)) → x = x' := by
  have h1 : ∀ z : (V ⊕ V) ⊕ V → N, Sum.elim b z ∘ Sum.map id (Sum.map Sum.inl id) =
      Sum.elim b (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) :=
    fun z => funext fun s => by rcases s with p | x | y <;> rfl
  have h2 : ∀ z : (V ⊕ V) ⊕ V → N, Sum.elim b z ∘ Sum.map id (Sum.map Sum.inr id) =
      Sum.elim b (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) :=
    fun z => funext fun s => by rcases s with p | x | y <;> rfl
  refine Formula.realize_iAlls.trans ⟨fun h x x' y hy hy' => ?_, fun h z => ?_⟩
  · have h3 := h (Sum.elim (Sum.elim x x') y)
    rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_relabel,
      Formula.realize_relabel, ulpr_realize_same] at h3
    exact h3 (by rw [h1]; exact hy) (by rw [h2]; exact hy')
  · rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_relabel,
      Formula.realize_relabel, ulpr_realize_same]
    intro hy hy'
    refine h _ _ (z ∘ Sum.inr) ?_ ?_
    · rwa [h1] at hy
    · rwa [h2] at hy'

end Maps

/-! ### Injective maps are onto -/

/-- On a finite set the graph `R` of a map of `S` into itself belongs to an injective map exactly
when it belongs to a map onto `S`. -/
theorem ulpr_finite_graph {W : Type w} [Finite W] {S : W → Prop} {R : W → W → Prop}
    (h₁ : ∀ x y, R x y → S x ∧ S y) (h₂ : ∀ x, S x → ∃ y, R x y)
    (h₃ : ∀ x y y', R x y → R x y' → y = y') :
    (∀ x x' y, R x y → R x' y → x = x') ↔ ∀ y, S y → ∃ x, R x y := by
  choose g hg using fun x : {x // S x} => h₂ x x.2
  have key : Function.Injective (fun x : {x // S x} => (⟨g x, (h₁ _ _ (hg x)).2⟩ : {x // S x})) ↔
      Function.Surjective fun x : {x // S x} => (⟨g x, (h₁ _ _ (hg x)).2⟩ : {x // S x}) :=
    Finite.injective_iff_surjective
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := key.1 (fun x x' hxx' => by
      have h4 : g x = g x' := congrArg Subtype.val hxx'
      exact Subtype.ext (h x x' (g x) (hg x) (h4 ▸ hg x'))) ⟨y, hy⟩
    have h5 : g x = y := congrArg Subtype.val hx
    exact ⟨x, h5 ▸ hg x⟩
  · intro h x x' y hx hx'
    have hinj := key.2 fun y => by
      obtain ⟨x, hx⟩ := h y y.2
      exact ⟨⟨x, (h₁ _ _ hx).1⟩, Subtype.ext (h₃ _ _ _ (hg _) hx)⟩
    have h6 : (⟨x, (h₁ _ _ hx).1⟩ : {x // S x}) = ⟨x', (h₁ _ _ hx').1⟩ :=
      hinj (Subtype.ext ((h₃ _ _ _ (hg _) hx).trans (h₃ _ _ _ (hg _) hx').symm))
    exact congrArg Subtype.val h6

/-- **Proposition (Definable maps of a pseudofinite structure).** Let `M` be a pseudofinite
structure, let `D ⊆ M^k` be definable with parameters, and let `f : D → D` be a map whose graph is
definable with parameters. Then `f` is injective if and only if it is onto.

In Lean: the parameters come from the whole of `M`, and the graph is the set of the pairs
`(x, f(x))` in `M^k × M^k`, as a set of functions on `Fin k ⊕ Fin k`. -/
@[book "prop:ulpr-pigeonhole"]
theorem ulpr_pigeonhole {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hM : UlprIsPseudofinite L M) {k : ℕ} (D : Set (Fin k → M))
    (hD : (Set.univ : Set M).Definable L D) (f : D → D)
    (hf : (Set.univ : Set M).Definable L
      {z : Fin k ⊕ Fin k → M | ∃ x : D, z = Sum.elim (x : Fin k → M) (f x : Fin k → M)}) :
    Function.Injective f ↔ Function.Surjective f := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.1 hf
  let b : ↥(Set.univ : Set M) → M := fun p => p
  have hS : ∀ x : Fin k → M, φ.Realize (Sum.elim b x) ↔ x ∈ D := fun x =>
    (Set.ext_iff.1 hφ x).symm
  have hR : ∀ x y : Fin k → M, ψ.Realize (Sum.elim b (Sum.elim x y)) ↔
      ∃ x' : D, (x' : Fin k → M) = x ∧ (f x' : Fin k → M) = y := fun x y => by
    refine (Set.ext_iff.1 hψ (Sum.elim x y)).symm.trans (exists_congr fun x' => ?_)
    refine ⟨fun h => ⟨funext fun j => (congrFun h (Sum.inl j)).symm,
      funext fun j => (congrFun h (Sum.inr j)).symm⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl
  have h1 : (ulprInside φ ψ).Realize b := (ulpr_realize_inside φ ψ b).2 fun x y h => by
    obtain ⟨x', rfl, rfl⟩ := (hR x y).1 h
    exact ⟨(hS _).2 x'.2, (hS _).2 (f x').2⟩
  have h2 : (ulprTotal φ ψ).Realize b := (ulpr_realize_total φ ψ b).2 fun x h =>
    ⟨f ⟨x, (hS x).1 h⟩, (hR _ _).2 ⟨⟨x, (hS x).1 h⟩, rfl, rfl⟩⟩
  have h3 : (ulprFunctional ψ).Realize b := (ulpr_realize_functional ψ b).2 fun x y y' h h' => by
    obtain ⟨x₁, rfl, rfl⟩ := (hR _ _).1 h
    obtain ⟨x₂, hx, rfl⟩ := (hR _ _).1 h'
    rw [Subtype.ext hx]
  have hinj : (ulprInjective ψ).Realize b ↔ Function.Injective f := by
    rw [ulpr_realize_injective]
    constructor
    · intro h x x' hxx'
      exact Subtype.ext (h x x' (f x) ((hR _ _).2 ⟨x, rfl, rfl⟩)
        ((hR _ _).2 ⟨x', rfl, by rw [hxx']⟩))
    · intro h x x' y hx hx'
      obtain ⟨x₁, rfl, rfl⟩ := (hR _ _).1 hx
      obtain ⟨x₂, rfl, h4⟩ := (hR _ _).1 hx'
      rw [h (Subtype.ext h4)]
  have honto : (ulprOnto φ ψ).Realize b ↔ Function.Surjective f := by
    rw [ulpr_realize_onto]
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := h y ((hS _).2 y.2)
      obtain ⟨x', -, h4⟩ := (hR _ _).1 hx
      exact ⟨x', Subtype.ext h4⟩
    · intro h y hy
      obtain ⟨x, hx⟩ := h ⟨y, (hS y).1 hy⟩
      exact ⟨x, (hR _ _).2 ⟨x, rfl, by rw [hx]⟩⟩
  have key : ∀ χ : L.Formula (Set.univ : Set M), χ.Realize b →
      ∃ N : UlprStr.{u, v, 0} L, ∃ c : ↥(Set.univ : Set M) → N, χ.Realize c ∧
        ((ulprInjective ψ).Realize c ↔ (ulprOnto φ ψ).Realize c) := fun χ hχ => by
    obtain ⟨N, hN, c, hc⟩ := ulpr_pseudofinite_formula hM
      (χ ⊓ (ulprInside φ ψ ⊓ (ulprTotal φ ψ ⊓ ulprFunctional ψ)))
      (Formula.realize_inf.2 ⟨hχ, Formula.realize_inf.2 ⟨h1, Formula.realize_inf.2 ⟨h2, h3⟩⟩⟩)
    obtain ⟨hc0, hc'⟩ := Formula.realize_inf.1 hc
    obtain ⟨hc1, hc'⟩ := Formula.realize_inf.1 hc'
    obtain ⟨hc2, hc3⟩ := Formula.realize_inf.1 hc'
    refine ⟨N, c, hc0, ?_⟩
    rw [ulpr_realize_injective, ulpr_realize_onto]
    exact ulpr_finite_graph ((ulpr_realize_inside φ ψ c).1 hc1)
      ((ulpr_realize_total φ ψ c).1 hc2) ((ulpr_realize_functional ψ c).1 hc3)
  rw [← hinj, ← honto]
  constructor
  · intro h
    by_contra hcon
    obtain ⟨N, c, hc, hiff⟩ := key ((ulprInjective ψ) ⊓ (ulprOnto φ ψ).not)
      (Formula.realize_inf.2 ⟨h, hcon⟩)
    obtain ⟨h4, h5⟩ := Formula.realize_inf.1 hc
    exact h5 (hiff.1 h4)
  · intro h
    by_contra hcon
    obtain ⟨N, c, hc, hiff⟩ := key ((ulprOnto φ ψ) ⊓ (ulprInjective ψ).not)
      (Formula.realize_inf.2 ⟨h, hcon⟩)
    obtain ⟨h4, h5⟩ := Formula.realize_inf.1 hc
    exact h5 (hiff.2 h4)

end Math3.F8
