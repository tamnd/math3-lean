/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Separation
import Math3.F8.Ch07Existence

/-!
# F8 Chapter 7: elimination by back and forth

If the partners of one more element exist between any two `ℵ₀`-saturated models, for tuples with the
same quantifier-free type, then the theory eliminates quantifiers. This is the method of
Section 7.9 of the volume F8.

The theorem on separation by types takes the quantifier-free formulas here for each number of
variables. So the sentences need no separate case: the formula `⊥` is quantifier-free.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

variable {L : Language.{u, v}}

/-- Two tuples have the same quantifier-free type. -/
def MtypSameQF (L : Language.{u, v}) {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {α : Type w₁} (a : α → M) (b : α → N) : Prop :=
  ∀ θ : L.Formula α, BoundedFormula.IsQF θ → (θ.Realize a ↔ θ.Realize b)

section QF

variable {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N] {α : Type w₁}

theorem MtypSameQF.symm {a : α → M} {b : α → N} (h : MtypSameQF L a b) : MtypSameQF L b a :=
  fun θ hθ => (h θ hθ).symm

theorem MtypSameQF.comp {β : Type w₂} {a : α → M} {b : α → N} (h : MtypSameQF L a b) (g : β → α) :
    MtypSameQF L (a ∘ g) (b ∘ g) := fun _ hθ =>
  Formula.realize_relabel.symm.trans ((h _ (qelm_isQF_relabel hθ g)).trans
    Formula.realize_relabel)

theorem MtypSame.sameQF {a : α → M} {b : α → N} (h : MtypSame L a b) : MtypSameQF L a b :=
  fun _ _ => h _

theorem MtypSameQF.trans {K : Type w₂} [L.Structure K] {a : α → M} {b : α → N} {d : α → K}
    (h : MtypSameQF L a b) (h' : MtypSameQF L b d) : MtypSameQF L a d :=
  fun θ hθ => (h θ hθ).trans (h' θ hθ)

end QF

/-- The claim of the method: with the partners of one more element, the quantifier-free type of a
tuple in an `ℵ₀`-saturated model decides its type. -/
theorem mtyp_back_and_forth_claim {T : L.Theory}
    (h : ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T]
      [N ⊨ T], MtypIsKSaturated L M ℵ₀ → MtypIsKSaturated L N ℵ₀ →
        ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N), MtypSameQF L a b →
          ∀ c : M, ∃ d : N, MtypSameQF L (Fin.snoc a c : Fin (n + 1) → M) (Fin.snoc b d))
    {n k : ℕ} (φ : L.BoundedFormula (Fin n) k) :
    ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T]
      [N ⊨ T], MtypIsKSaturated L M ℵ₀ → MtypIsKSaturated L N ℵ₀ →
        ∀ (a : Fin n → M) (x : Fin k → M) (b : Fin n → N) (y : Fin k → N),
          MtypSameQF L (Sum.elim a x) (Sum.elim b y) → (φ.Realize a x ↔ φ.Realize b y) := by
  -- One more element for a tuple that has two parts.
  have step : ∀ (k : ℕ) (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T], MtypIsKSaturated L M ℵ₀ → MtypIsKSaturated L N ℵ₀ →
        ∀ (a : Fin n → M) (x : Fin k → M) (b : Fin n → N) (y : Fin k → N),
          MtypSameQF L (Sum.elim a x) (Sum.elim b y) → ∀ c : M, ∃ d : N,
            MtypSameQF L (Sum.elim a (Fin.snoc x c : Fin (k + 1) → M))
              (Sum.elim b (Fin.snoc y d : Fin (k + 1) → N)) := by
    intro k M N _ _ _ _ _ _ hM hN a x b y hab c
    obtain ⟨d, hd⟩ := h M N hM hN (n + k) _ _ (hab.comp finSumFinEquiv.symm) c
    refine ⟨d, ?_⟩
    let g : Fin n ⊕ Fin (k + 1) → Fin (n + k + 1) :=
      Sum.elim (fun i => (Fin.castAdd k i).castSucc) (Fin.natAdd n)
    have key : ∀ (K : Type w) (a : Fin n → K) (x : Fin k → K) (c : K),
        (Fin.snoc (Sum.elim a x ∘ finSumFinEquiv.symm) c : Fin (n + k + 1) → K) ∘ g =
          Sum.elim a (Fin.snoc x c : Fin (k + 1) → K) := by
      intro K a x c
      funext i
      rcases i with i | i
      · change (Fin.snoc (Sum.elim a x ∘ finSumFinEquiv.symm) c : Fin (n + k + 1) → K)
          (Fin.castAdd k i).castSucc = a i
        rw [Fin.snoc_castSucc, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd]
        rfl
      · change (Fin.snoc (Sum.elim a x ∘ finSumFinEquiv.symm) c : Fin (n + k + 1) → K)
          (Fin.natAdd n i) = (Fin.snoc x c : Fin (k + 1) → K) i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last, Fin.natAdd_last, Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Fin.natAdd_castSucc, Fin.snoc_castSucc, Function.comp_apply,
            finSumFinEquiv_symm_apply_natAdd]
          rfl
    have h1 := hd.comp g
    rwa [key, key] at h1
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ =>
    intro M N _ _ _ _ _ _ _ _ a x b y hab
    have h1 := hab (t₁.equal t₂) (BoundedFormula.IsAtomic.equal _ _).isQF
    rwa [Formula.realize_equal, Formula.realize_equal] at h1
  | rel R ts =>
    intro M N _ _ _ _ _ _ _ _ a x b y hab
    have h1 := hab (R.formula ts) (BoundedFormula.IsAtomic.rel _ _).isQF
    rwa [Formula.realize_rel, Formula.realize_rel] at h1
  | imp φ ψ ih₁ ih₂ =>
    intro M N _ _ _ _ _ _ hM hN a x b y hab
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ M N hM hN a x b y hab) (ih₂ M N hM hN a x b y hab)
  | all φ ih =>
    intro M N _ _ _ _ _ _ hM hN a x b y hab
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro hφ d
      obtain ⟨c, hc⟩ := step _ N M hN hM b y a x hab.symm d
      exact (ih M N hM hN a _ b _ hc.symm).1 (hφ c)
    · intro hφ c
      obtain ⟨d, hd⟩ := step _ M N hM hN a x b y hab c
      exact (ih M N hM hN a _ b _ hd).2 (hφ d)

/-- **Elimination by back and forth.** "Let `T` be an `𝓛`-theory. Assume the following for all
`ℵ₀`-saturated models `𝔐` and `𝔑` of `T`, each `n ≥ 0`, and all `a ∈ Mⁿ` and `b ∈ Nⁿ` with
`qftp(a) = qftp(b)`: for each `c ∈ M` there is a `d ∈ N` with `qftp(a, c) = qftp(b, d)`. Then `T`
eliminates quantifiers."

In Lean: it is enough to assume this for the models in the universe of the language. `MtypSameQF`
says that two tuples satisfy the same quantifier-free formulas. -/
@[book "thm:mtyp-back-and-forth"]
theorem mtyp_back_and_forth (T : L.Theory)
    (h : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T], MtypIsKSaturated L M ℵ₀ → MtypIsKSaturated L N ℵ₀ →
        ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N), MtypSameQF L a b →
          ∀ c : M, ∃ d : N, MtypSameQF L (Fin.snoc a c : Fin (n + 1) → M) (Fin.snoc b d)) :
    QelmEliminates T := by
  have refl : ∀ {n : ℕ} (φ : L.Formula (Fin n)), T ⊨ᵇ φ.iff φ := fun φ =>
    Theory.models_formula_iff.2 fun M x => Formula.realize_iff.2 Iff.rfl
  intro n φ
  refine mtyp_separation.{u, v, 0} T {θ : L.Formula (Fin n) | BoundedFormula.IsQF θ}
    (fun δ hδ δ' hδ' => ⟨δ ⊓ δ', BoundedFormula.IsQF.inf hδ hδ', refl _⟩)
    (fun δ hδ => ⟨δ.not, BoundedFormula.IsQF.not hδ, refl _⟩)
    ⟨⊥, BoundedFormula.isQF_bot, Theory.models_formula_iff.2 fun M x =>
      Formula.realize_not.2 id⟩ ?_ φ
  intro M N _ _ _ _ _ _ a b hab
  have hsat : ∀ (K : Type (max u v)) [L.Structure K] [Nonempty K], ∃ (K' : Type (max u v))
      (_ : L.Structure K') (_ : K ↪ₑ[L] K'), MtypIsKSaturated L K' ℵ₀ := by
    intro K _ _
    obtain ⟨K', iK, f, hK⟩ := mtyp_saturated_extension.{u, v, max u v, 0} L K ℵ₀
    rw [Cardinal.lift_aleph0] at hK
    exact ⟨K', iK, f, hK⟩
  obtain ⟨M', iM, f, hM⟩ := hsat M
  obtain ⟨N', iN, g, hN⟩ := hsat N
  have : Nonempty M' := ⟨f (Classical.arbitrary M)⟩
  have : Nonempty N' := ⟨g (Classical.arbitrary N)⟩
  have : M' ⊨ T := f.theory_model_iff T |>.1 inferInstance
  have : N' ⊨ T := g.theory_model_iff T |>.1 inferInstance
  have h1 : MtypSameQF L a b := fun θ hθ =>
    ⟨fun h2 => ((Set.ext_iff.1 hab θ).1 ⟨hθ, h2⟩).2, fun h2 =>
      ((Set.ext_iff.1 hab θ).2 ⟨hθ, h2⟩).2⟩
  have h2 : MtypSameQF L (f ∘ a) (g ∘ b) := (mtyp_same_embedding f a).sameQF.trans
    (h1.trans (mtyp_same_embedding g b).symm.sameQF)
  have h3 : MtypSameQF L (Sum.elim (f ∘ a) (default : Fin 0 → M'))
      (Sum.elim (g ∘ b) (default : Fin 0 → N')) := by
    have h4 := h2.comp (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)
    have h5 : ∀ (K : Type (max u v)) (x : Fin n → K),
        x ∘ (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) =
          Sum.elim x (default : Fin 0 → K) := fun K x => by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    rwa [h5, h5] at h4
  ext ψ
  exact (f.map_formula ψ a).symm.trans ((mtyp_back_and_forth_claim h ψ M' N' hM hN _ _ _ _
    h3).trans (g.map_formula ψ b))

end Math3.F8
