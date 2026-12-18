/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn
import Mathlib.Logic.Equiv.List
import Math3.F2.Ch03NaturalDeduction
import Math3.Core

/-!
# F2 Chapter 4: soundness and completeness

This module states and proves the results of Chapter 4 of the volume F2.

* Soundness of natural deduction, and a three-valued semantics that shows that excluded
  middle, double negation and Peirce's law have no intuitionistic derivation.
* Consistent sets, maximal consistent sets and their properties.
* The countability of the formulas and Lindenbaum's lemma, by Zorn's lemma.
* The truth lemma, completeness, and the decidability of derivability.
* Compactness, trees of binary strings and König's lemma.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open PropForm

variable {σ : Type*}

/-! ### Soundness -/

theorem PropForm.Satisfies.insert {v : Assignment σ} {Γ : Set (PropForm σ)} {φ : PropForm σ}
    (hv : Satisfies v Γ) (hφ : eval v φ = true) : Satisfies v (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact hv ψ hψ

/-- **Theorem (Soundness).** For each set `Γ` of formulas and each formula `φ`: if `Γ ⊢ φ`,
then `Γ ⊨ φ`. -/
@[book "thm:psc-soundness"]
theorem Derivable.soundness {Γ : Set (PropForm σ)} {φ : PropForm σ} (h : Derivable Γ φ) :
    Entails Γ φ := by
  induction h with
  | assum hφ => exact fun v hv => hv _ hφ
  | andI _ _ ih1 ih2 => intro v hv; simp [eval, ih1 v hv, ih2 v hv]
  | andE1 _ ih =>
    intro v hv
    have h := ih v hv
    simp only [eval, Bool.and_eq_true] at h
    exact h.1
  | andE2 _ ih =>
    intro v hv
    have h := ih v hv
    simp only [eval, Bool.and_eq_true] at h
    exact h.2
  | @impI Γ φ ψ _ ih =>
    intro v hv
    cases hφ : eval v φ
    · simp [eval, hφ]
    · simp [eval, ih v (hv.insert hφ)]
  | impE _ _ ih1 ih2 => intro v hv; simpa [eval, ih2 v hv] using ih1 v hv
  | orI1 _ ih => intro v hv; simp [eval, ih v hv]
  | orI2 _ ih => intro v hv; simp [eval, ih v hv]
  | @orE Γ φ ψ χ _ _ _ ih1 ih2 ih3 =>
    intro v hv
    have h := ih1 v hv
    cases hφ : eval v φ
    · have hψ : eval v ψ = true := by simpa [eval, hφ] using h
      exact ih3 v (hv.insert hψ)
    · exact ih2 v (hv.insert hφ)
  | botE _ ih =>
    intro v hv
    have h := ih v hv
    simp [eval] at h
  | @raa Γ φ _ ih =>
    intro v hv
    by_contra hφ
    have h := ih v (hv.insert (by simpa using hφ))
    simp [eval] at h

/-- The three-valued value of a formula, with `0`, `1` and `2` for `0`, `1/2` and `1`: `∧` is
the minimum, `∨` is the maximum, and `a → b` is `2` when `a ≤ b` and `b` otherwise. -/
def val3 (w : σ → ℕ) : PropForm σ → ℕ
  | var p => min (w p) 2
  | bot => 0
  | conj a b => min (val3 w a) (val3 w b)
  | disj a b => max (val3 w a) (val3 w b)
  | imp a b => if val3 w a ≤ val3 w b then 2 else val3 w b

theorem val3_le_two (w : σ → ℕ) (φ : PropForm σ) : val3 w φ ≤ 2 := by
  induction φ with
  | var p => exact min_le_right _ _
  | bot => exact Nat.zero_le _
  | conj a b iha _ => exact (min_le_left _ _).trans iha
  | disj a b iha ihb => exact max_le iha ihb
  | imp a b _ ihb =>
    simp only [val3]
    split_ifs <;> omega

theorem IDerivable.val3_ge {Γ : Set (PropForm σ)} {φ : PropForm σ} (h : IDerivable Γ φ)
    (w : σ → ℕ) : ∀ m ≤ 2, (∀ γ ∈ Γ, m ≤ val3 w γ) → m ≤ val3 w φ := by
  induction h with
  | assum hφ => exact fun m _ hΓ => hΓ _ hφ
  | andI _ _ ih1 ih2 =>
    intro m hm hΓ
    exact le_min (ih1 m hm hΓ) (ih2 m hm hΓ)
  | andE1 _ ih => exact fun m hm hΓ => (le_min_iff.1 (ih m hm hΓ)).1
  | andE2 _ ih => exact fun m hm hΓ => (le_min_iff.1 (ih m hm hΓ)).2
  | @impI Γ a b _ ih =>
    intro m hm hΓ
    have h := ih (min m (val3 w a)) (by omega) fun γ hγ => by
      rcases hγ with rfl | hγ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hΓ γ hγ)
    simp only [val3]
    split_ifs <;> omega
  | @impE Γ a b _ _ ih1 ih2 =>
    intro m hm hΓ
    have h1 := ih1 m hm hΓ
    have h2 := ih2 m hm hΓ
    simp only [val3] at h1
    split_ifs at h1 <;> omega
  | orI1 _ ih => exact fun m hm hΓ => le_max_of_le_left (ih m hm hΓ)
  | orI2 _ ih => exact fun m hm hΓ => le_max_of_le_right (ih m hm hΓ)
  | @orE Γ a b c _ _ _ ih1 ih2 ih3 =>
    intro m hm hΓ
    have h1 := ih1 m hm hΓ
    have h2 := ih2 (min m (val3 w a)) (by omega) fun γ hγ => by
      rcases hγ with rfl | hγ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hΓ γ hγ)
    have h3 := ih3 (min m (val3 w b)) (by omega) fun γ hγ => by
      rcases hγ with rfl | hγ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hΓ γ hγ)
    simp only [val3] at h1
    omega
  | botE _ ih =>
    intro m hm hΓ
    have h := ih m hm hΓ
    simp only [val3] at h
    omega

/-- **Proposition (Three values and intuitionistic logic).** Let `D` be an intuitionistic
derivation with the conclusion `φ` and the open assumptions `A`. For each three-valued
assignment `w`, `w̄(φ) ≥ min {w̄(χ) : χ ∈ A}`, where the minimum of the empty set is `1`. In
particular, if `⊢ᵢ φ`, then `w̄(φ) = 1` for each `w`. So none of `p ∨ ¬p`, `¬¬p → p` and
`((p → q) → p) → p` is derivable without RAA.

In Lean: the values are `0`, `1` and `2` in place of `0`, `1/2` and `1`, and the first claim is
stated for each lower bound `m` of the values of the assumptions. The variables `p` and `q` are
distinct. -/
@[book "prop:psc-peirce-not-intuitionistic"]
theorem not_intuitionistic (p q : σ) (hqp : q ≠ p) :
    (∀ (Γ : Set (PropForm σ)) (φ : PropForm σ) (w : σ → ℕ), IDerivable Γ φ →
        ∀ m ≤ 2, (∀ γ ∈ Γ, m ≤ val3 w γ) → m ≤ val3 w φ) ∧
      (∀ (φ : PropForm σ) (w : σ → ℕ), IDerivable ∅ φ → val3 w φ = 2) ∧
      ¬ IDerivable ∅ (disj (var p) (neg (var p))) ∧
      ¬ IDerivable ∅ (imp (neg (neg (var p))) (var p)) ∧
      ¬ IDerivable ∅ (imp (imp (imp (var p) (var q)) (var p)) (var p)) := by
  classical
  have top : ∀ (φ : PropForm σ) (w : σ → ℕ), IDerivable ∅ φ → val3 w φ = 2 := fun φ w h =>
    le_antisymm (val3_le_two w φ) (h.val3_ge w 2 le_rfl fun _ hγ => absurd hγ (Set.notMem_empty _))
  refine ⟨fun Γ φ w h => h.val3_ge w, top, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := top _ (fun x => if x = p then 1 else 0) h
    simp [val3, neg] at this
  · have := top _ (fun x => if x = p then 1 else 0) h
    simp [val3, neg] at this
  · have := top _ (fun x => if x = p then 1 else 0) h
    simp [val3, hqp] at this

/-! ### Consistent sets -/

/-- **Definition (Consistent set).** A consistent set of formulas is a set `Γ` with `Γ ⊬ ⊥`.
A set `Γ` with `Γ ⊢ ⊥` is inconsistent. -/
@[book "def:psc-consistent"]
def Consistent (Γ : Set (PropForm σ)) : Prop :=
  ¬ Derivable Γ bot

/-- **Proposition (Consistency and derivability).** For each set `Γ` of formulas and each
formula `φ`:
1. `Γ` is inconsistent if and only if `Γ ⊢ ψ` for each formula `ψ`;
2. `Γ ⊬ φ` if and only if `Γ ∪ {¬φ}` is consistent;
3. `Γ ∪ {φ}` is inconsistent if and only if `Γ ⊢ ¬φ`;
4. `Γ` is consistent if and only if each finite subset of `Γ` is consistent. -/
@[book "prop:psc-consistent-iff"]
theorem consistent_iff (Γ : Set (PropForm σ)) (φ : PropForm σ) :
    (¬ Consistent Γ ↔ ∀ ψ, Derivable Γ ψ) ∧
      (¬ Derivable Γ φ ↔ Consistent (insert (neg φ) Γ)) ∧
      (¬ Consistent (insert φ Γ) ↔ Derivable Γ (neg φ)) ∧
      (Consistent Γ ↔
        ∀ Γ₀ : Finset (PropForm σ), ↑Γ₀ ⊆ Γ → Consistent (↑Γ₀ : Set (PropForm σ))) := by
  refine ⟨⟨fun h ψ => .botE (not_not.1 h), fun h hc => hc (h bot)⟩,
    ⟨fun hn hb => hn (.raa hb), fun hc hd => hc (.impE .head hd.weaken)⟩,
    ⟨fun h => .impI (not_not.1 h), fun h hc => hc (.impE h.weaken .head)⟩,
    ⟨fun hc Γ₀ hΓ₀ hd => hc (hd.mono hΓ₀), fun h hd => ?_⟩⟩
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := hd.finite_assumptions
  exact h Γ₀ hΓ₀ hd₀

/-- **Corollary (Satisfiable sets are consistent).** Each satisfiable set of formulas is
consistent. -/
@[book "cor:psc-satisfiable-consistent"]
theorem Satisfiable.consistent {Γ : Set (PropForm σ)} (h : Satisfiable Γ) : Consistent Γ := by
  obtain ⟨v, hv⟩ := h
  intro hd
  have := hd.soundness v hv
  simp [eval] at this

/-- **Proposition (Two forms of completeness).** Suppose that each consistent set of formulas
is satisfiable. Then `Γ ⊨ φ` implies `Γ ⊢ φ`, for each set `Γ` and each formula `φ`. -/
@[book "prop:psc-completeness-form"]
theorem derivable_of_entails_of_forall
    (H : ∀ Δ : Set (PropForm σ), Consistent Δ → Satisfiable Δ)
    {Γ : Set (PropForm σ)} {φ : PropForm σ} (h : Entails Γ φ) : Derivable Γ φ := by
  by_contra hn
  exact entails_iff_not_satisfiable.1 h (H _ ((consistent_iff Γ φ).2.1.1 hn))

/-! ### Maximal consistent sets -/

/-- **Definition (Maximal consistent set).** A set `Γ` of formulas is a maximal consistent set
if `Γ` is consistent and, for each formula `φ ∉ Γ`, the set `Γ ∪ {φ}` is inconsistent. -/
@[book "def:psc-maximal-consistent"]
def MaxConsistent (Γ : Set (PropForm σ)) : Prop :=
  Consistent Γ ∧ ∀ φ, φ ∉ Γ → ¬ Consistent (insert φ Γ)

namespace MaxConsistent

variable {Γ : Set (PropForm σ)}

theorem mem_of_derivable (h : MaxConsistent Γ) {φ : PropForm σ} (hd : Derivable Γ φ) :
    φ ∈ Γ := by
  by_contra hφ
  exact h.1 (.impE (.impI (not_not.1 (h.2 φ hφ))) hd)

theorem bot_notMem (h : MaxConsistent Γ) : bot ∉ Γ := fun hb => h.1 (.assum hb)

theorem mem_or_neg_mem (h : MaxConsistent Γ) (φ : PropForm σ) : φ ∈ Γ ∨ neg φ ∈ Γ := by
  by_cases hφ : φ ∈ Γ
  · exact Or.inl hφ
  · exact Or.inr (h.mem_of_derivable (.impI (not_not.1 (h.2 φ hφ))))

theorem not_mem_and_neg_mem (h : MaxConsistent Γ) (φ : PropForm σ) :
    ¬ (φ ∈ Γ ∧ neg φ ∈ Γ) :=
  fun ⟨h1, h2⟩ => h.1 (.impE (.assum h2) (.assum h1))

theorem conj_mem (h : MaxConsistent Γ) (φ ψ : PropForm σ) :
    conj φ ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun hc => ⟨h.mem_of_derivable (.andE1 (.assum hc)), h.mem_of_derivable (.andE2 (.assum hc))⟩,
    fun ⟨h1, h2⟩ => h.mem_of_derivable (.andI (.assum h1) (.assum h2))⟩

theorem disj_mem (h : MaxConsistent Γ) (φ ψ : PropForm σ) :
    disj φ ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro hd
    by_contra hn
    push Not at hn
    have h1 := (h.mem_or_neg_mem φ).resolve_left hn.1
    have h2 := (h.mem_or_neg_mem ψ).resolve_left hn.2
    exact h.1 (.orE (.assum hd) (.impE (Derivable.assum h1).weaken .head)
      (.impE (Derivable.assum h2).weaken .head))
  · rintro (h1 | h2)
    · exact h.mem_of_derivable (.orI1 (.assum h1))
    · exact h.mem_of_derivable (.orI2 (.assum h2))

theorem imp_mem (h : MaxConsistent Γ) (φ ψ : PropForm σ) :
    imp φ ψ ∈ Γ ↔ φ ∉ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro hi
    by_cases hφ : φ ∈ Γ
    · exact Or.inr (h.mem_of_derivable (.impE (.assum hi) (.assum hφ)))
    · exact Or.inl hφ
  · rintro (hφ | hψ)
    · have hn := (h.mem_or_neg_mem φ).resolve_left hφ
      exact h.mem_of_derivable (.impI (.botE (.impE (Derivable.assum hn).weaken .head)))
    · exact h.mem_of_derivable (.impI (Derivable.assum hψ).weaken)

end MaxConsistent

/-- **Proposition (Properties of maximal consistent sets).** Let `Γ` be a maximal consistent
set. For all formulas `φ` and `ψ`:
1. if `Γ ⊢ φ`, then `φ ∈ Γ`;
2. `⊥ ∉ Γ`;
3. exactly one of `φ` and `¬φ` lies in `Γ`;
4. `φ ∧ ψ ∈ Γ` if and only if `φ ∈ Γ` and `ψ ∈ Γ`;
5. `φ ∨ ψ ∈ Γ` if and only if `φ ∈ Γ` or `ψ ∈ Γ`;
6. `φ → ψ ∈ Γ` if and only if `φ ∉ Γ` or `ψ ∈ Γ`. -/
@[book "prop:psc-maximal-properties"]
theorem MaxConsistent.properties {Γ : Set (PropForm σ)} (h : MaxConsistent Γ)
    (φ ψ : PropForm σ) :
    (Derivable Γ φ → φ ∈ Γ) ∧ bot ∉ Γ ∧ ((φ ∈ Γ ∨ neg φ ∈ Γ) ∧ ¬ (φ ∈ Γ ∧ neg φ ∈ Γ)) ∧
      (conj φ ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ) ∧ (disj φ ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ) ∧
      (imp φ ψ ∈ Γ ↔ φ ∉ Γ ∨ ψ ∈ Γ) :=
  ⟨h.mem_of_derivable, h.bot_notMem, ⟨h.mem_or_neg_mem φ, h.not_mem_and_neg_mem φ⟩,
    h.conj_mem φ ψ, h.disj_mem φ ψ, h.imp_mem φ ψ⟩

/-- An injective code of the symbols into `σ ⊕ ℕ`. -/
def Sym.code : Sym σ → σ ⊕ ℕ
  | .var p => .inl p
  | .bot => .inr 0
  | .and => .inr 1
  | .or => .inr 2
  | .imp => .inr 3
  | .lpar => .inr 4
  | .rpar => .inr 5

theorem Sym.code_injective : Function.Injective (Sym.code (σ := σ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Sym.code]

instance [Countable σ] : Countable (Sym σ) := Sym.code_injective.countable

instance [Countable σ] : Countable (PropForm σ) := toStr_injective.countable

/-- **Lemma (The formulas are countable).** The set of all formulas is countably infinite. So
there is a list `φ₀, φ₁, φ₂, …` in which each formula occurs. -/
@[book "lem:psc-formulas-countable"]
theorem formulas_countable :
    Countable (PropForm ℕ) ∧ Infinite (PropForm ℕ) ∧
      ∃ f : ℕ → PropForm ℕ, Function.Surjective f :=
  ⟨inferInstance, Infinite.of_injective var fun _ _ h => var.inj h,
    @exists_surjective_nat _ ⟨bot⟩ _⟩

/-- **Theorem (Lindenbaum's lemma for any set of variables).** Let the variables form any set
`V`. Each consistent set of formulas is contained in a maximal consistent set. -/
@[book "thm:psc-lindenbaum-zorn"]
theorem lindenbaum {Γ : Set (PropForm σ)} (hΓ : Consistent Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ MaxConsistent Δ := by
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty {Δ | Γ ⊆ Δ ∧ Consistent Δ}
    (fun c hc hchain ⟨Δ₀, hΔ₀⟩ => by
      refine ⟨⋃₀ c, ⟨(hc hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀), fun hd => ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      obtain ⟨Γ₀, hΓ₀, hd₀⟩ := hd.finite_assumptions
      obtain ⟨t, htc, ht⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
        ⟨Δ₀, hΔ₀⟩ Γ₀.finite_toSet hΓ₀
      exact (hc htc).2 (hd₀.mono ht))
    Γ ⟨subset_rfl, hΓ⟩
  refine ⟨Δ, hΓΔ, hmax.1.2, fun φ hφ hc => hφ ?_⟩
  exact hmax.2 ⟨hmax.1.1.trans (Set.subset_insert _ _), hc⟩ (Set.subset_insert _ _)
    (Set.mem_insert _ _)

/-- **Theorem (Lindenbaum's lemma).** Each consistent set of formulas is contained in a maximal
consistent set.

In Lean: the variables are the natural numbers, as in the book; the proof is the one for any
set of variables. -/
@[book "thm:psc-lindenbaum"]
theorem lindenbaum_nat {Γ : Set (PropForm ℕ)} (hΓ : Consistent Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ MaxConsistent Δ :=
  lindenbaum hΓ

/-! ### Completeness -/

open Classical in
/-- The assignment of a set `Γ`: a variable is true when it lies in `Γ`. -/
noncomputable def canonical (Γ : Set (PropForm σ)) : Assignment σ :=
  fun p => decide (var p ∈ Γ)

/-- **Lemma (Truth lemma).** Let `Γ*` be a maximal consistent set and `v` the assignment with
`v(p) = 1` exactly when `p ∈ Γ*`. For each formula `φ`: `v̄(φ) = 1` if and only if
`φ ∈ Γ*`. -/
@[book "lem:psc-truth-lemma"]
theorem truth_lemma {Γ : Set (PropForm σ)} (h : MaxConsistent Γ) (φ : PropForm σ) :
    eval (canonical Γ) φ = true ↔ φ ∈ Γ := by
  induction φ with
  | var p => simp [eval, canonical]
  | bot => simp [eval, h.bot_notMem]
  | conj a b iha ihb =>
    rw [h.conj_mem, ← iha, ← ihb]
    simp [eval]
  | disj a b iha ihb =>
    rw [h.disj_mem, ← iha, ← ihb]
    simp [eval]
  | imp a b iha ihb =>
    rw [h.imp_mem, ← iha, ← ihb]
    simp only [eval]
    cases eval (canonical Γ) a <;> cases eval (canonical Γ) b <;> decide

/-- **Theorem (Completeness).**
1. Each consistent set of formulas is satisfiable.
2. For each set `Γ` of formulas and each formula `φ`: if `Γ ⊨ φ`, then `Γ ⊢ φ`. -/
@[book "thm:psc-completeness"]
theorem completeness :
    (∀ Γ : Set (PropForm σ), Consistent Γ → Satisfiable Γ) ∧
      ∀ (Γ : Set (PropForm σ)) (φ : PropForm σ), Entails Γ φ → Derivable Γ φ := by
  have H : ∀ Γ : Set (PropForm σ), Consistent Γ → Satisfiable Γ := by
    intro Γ hΓ
    obtain ⟨Δ, hΓΔ, hΔ⟩ := lindenbaum hΓ
    exact ⟨canonical Δ, fun φ hφ => (truth_lemma hΔ φ).2 (hΓΔ hφ)⟩
  exact ⟨H, fun _ _ => derivable_of_entails_of_forall H⟩

/-- **Corollary (Soundness and completeness).** For each set `Γ` of formulas and each formula
`φ`, `Γ ⊢ φ` if and only if `Γ ⊨ φ`. A set of formulas is consistent if and only if it is
satisfiable. In particular, `⊢ φ` if and only if `φ` is a tautology. -/
@[book "cor:psc-strong-completeness"]
theorem derivable_iff_entails (Γ : Set (PropForm σ)) (φ : PropForm σ) :
    (Derivable Γ φ ↔ Entails Γ φ) ∧ (Consistent Γ ↔ Satisfiable Γ) ∧
      (Derivable ∅ φ ↔ ∀ v : Assignment σ, eval v φ = true) :=
  ⟨⟨Derivable.soundness, completeness.2 Γ φ⟩, ⟨completeness.1 Γ, Satisfiable.consistent⟩,
    ⟨fun h v => h.soundness v fun _ hγ => absurd hγ (Set.notMem_empty _),
      fun h => completeness.2 _ _ fun v _ => h v⟩⟩

/-- The finite set of the variables of a formula. -/
def varsF [DecidableEq σ] : PropForm σ → Finset σ
  | var p => {p}
  | bot => ∅
  | conj a b => varsF a ∪ varsF b
  | disj a b => varsF a ∪ varsF b
  | imp a b => varsF a ∪ varsF b

theorem mem_varsF [DecidableEq σ] {p : σ} {φ : PropForm σ} (h : p ∈ vars φ) : p ∈ varsF φ := by
  induction φ with
  | var q => simpa [vars, varsF] using h
  | bot => simp [vars] at h
  | conj a b iha ihb =>
    simp only [vars, Set.mem_union] at h
    rcases h with h | h
    · exact Finset.mem_union_left _ (iha h)
    · exact Finset.mem_union_right _ (ihb h)
  | disj a b iha ihb =>
    simp only [vars, Set.mem_union] at h
    rcases h with h | h
    · exact Finset.mem_union_left _ (iha h)
    · exact Finset.mem_union_right _ (ihb h)
  | imp a b iha ihb =>
    simp only [vars, Set.mem_union] at h
    rcases h with h | h
    · exact Finset.mem_union_left _ (iha h)
    · exact Finset.mem_union_right _ (ihb h)

/-- The assignment that extends an assignment on a finite set `V` of variables by `0`. -/
def extendAssignment [DecidableEq σ] (V : Finset σ) (v : V → Bool) : Assignment σ :=
  fun p => if h : p ∈ V then v ⟨p, h⟩ else false

/-- The decision procedure for `Γ ⊢ φ` with `Γ` finite: it checks all assignments on the
variables of `Γ` and `φ`. -/
def entailsB [DecidableEq σ] (Γ : Finset (PropForm σ)) (φ : PropForm σ) : Bool :=
  decide (∀ v : (Γ.biUnion varsF ∪ varsF φ : Finset σ) → Bool,
    (∀ γ ∈ Γ, eval (extendAssignment _ v) γ = true) → eval (extendAssignment _ v) φ = true)

/-- **Corollary (Derivability is decidable).** There is an algorithm that decides, for a finite
set `Γ` of formulas and a formula `φ`, whether `Γ ⊢ φ`.

In Lean: the algorithm is the function `entailsB`, which checks the truth table on the variables
of `Γ` and `φ`. -/
@[book "cor:psc-decidable"]
theorem entailsB_iff [DecidableEq σ] (Γ : Finset (PropForm σ)) (φ : PropForm σ) :
    entailsB Γ φ = true ↔ Derivable ↑Γ φ := by
  rw [(derivable_iff_entails _ φ).1]
  simp only [entailsB, decide_eq_true_eq]
  constructor
  · intro h w hw
    have key : ∀ ψ, varsF ψ ⊆ Γ.biUnion varsF ∪ varsF φ →
        eval (extendAssignment (Γ.biUnion varsF ∪ varsF φ) fun x => w x.1) ψ = eval w ψ :=
      fun ψ hψ => coincidence fun p hp => by simp [extendAssignment, hψ (mem_varsF hp)]
    rw [← key φ Finset.subset_union_right]
    refine h _ fun γ hγ => ?_
    rw [key γ ((Finset.subset_biUnion_of_mem varsF hγ).trans Finset.subset_union_left)]
    exact hw γ (Finset.mem_coe.2 hγ)
  · intro h v hv
    exact h _ fun γ hγ => hv γ (Finset.mem_coe.1 hγ)

/-! ### Compactness -/

/-- **Definition (Finitely satisfiable).** A set `Γ` of formulas is finitely satisfiable if each
finite subset of `Γ` is satisfiable. -/
@[book "def:psc-finitely-satisfiable"]
def FinitelySatisfiable (Γ : Set (PropForm σ)) : Prop :=
  ∀ Γ₀ : Finset (PropForm σ), ↑Γ₀ ⊆ Γ → Satisfiable (↑Γ₀ : Set (PropForm σ))

/-- **Theorem (Compactness).**
1. A set of formulas is satisfiable if and only if it is finitely satisfiable.
2. For each set `Γ` of formulas and each formula `φ`: `Γ ⊨ φ` if and only if `Γ₀ ⊨ φ` for some
finite subset `Γ₀` of `Γ`. -/
@[book "thm:psc-compactness"]
theorem compactness (Γ : Set (PropForm σ)) (φ : PropForm σ) :
    (Satisfiable Γ ↔ FinitelySatisfiable Γ) ∧
      (Entails Γ φ ↔ ∃ Γ₀ : Finset (PropForm σ), ↑Γ₀ ⊆ Γ ∧ Entails ↑Γ₀ φ) := by
  refine ⟨⟨fun ⟨v, hv⟩ Γ₀ hΓ₀ => ⟨v, fun ψ hψ => hv ψ (hΓ₀ hψ)⟩, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · refine completeness.1 Γ ((consistent_iff Γ φ).2.2.2.2 fun Γ₀ hΓ₀ => ?_)
    exact Satisfiable.consistent (h Γ₀ hΓ₀)
  · obtain ⟨Γ₀, hΓ₀, hd⟩ := (completeness.2 Γ φ h).finite_assumptions
    exact ⟨Γ₀, hΓ₀, hd.soundness⟩
  · rintro ⟨Γ₀, hΓ₀, h⟩ v hv
    exact h v fun ψ hψ => hv ψ (hΓ₀ hψ)

/-- **Theorem (Compactness by König's lemma).** Each finitely satisfiable set of formulas is
satisfiable.

In Lean: the variables are the natural numbers, as in the book; the proof uses the compactness
theorem above. -/
@[book "thm:psc-compactness-konig"]
theorem satisfiable_of_finitelySatisfiable {Γ : Set (PropForm ℕ)}
    (h : FinitelySatisfiable Γ) : Satisfiable Γ :=
  (compactness Γ bot).1.2 h

/-! ### König's lemma -/

/-- **Definition (Tree of binary strings).** A tree of binary strings is a set `T` of binary
strings such that each initial segment of a member of `T` is a member of `T`. -/
@[book "def:psc-string-tree"]
def IsStringTree (T : Set (List Bool)) : Prop :=
  ∀ s ∈ T, ∀ t, t <+: s → t ∈ T

/-- **Definition (Infinite path).** An infinite path through a tree `T` of binary strings is an
infinite sequence `b = (b₀, b₁, b₂, …)` such that the string `b₀ b₁ … bₙ₋₁` lies in `T` for each
`n`. -/
@[book "def:psc-infinite-path"]
def IsInfinitePath (T : Set (List Bool)) (b : ℕ → Bool) : Prop :=
  ∀ n, (List.range n).map b ∈ T

/-- The strings of `T` that extend `s` form an infinite set. -/
def KGood (T : Set (List Bool)) (s : List Bool) : Prop :=
  {t | t ∈ T ∧ s <+: t}.Infinite

open Classical in
/-- The next bit: `0` if the extension by `0` has infinitely many extensions in `T`, else `1`. -/
noncomputable def kNext (T : Set (List Bool)) (s : List Bool) : Bool :=
  if KGood T (s ++ [false]) then false else true

/-- The first `n` bits of the path of König's lemma. -/
noncomputable def kPre (T : Set (List Bool)) : ℕ → List Bool
  | 0 => []
  | n + 1 => kPre T n ++ [kNext T (kPre T n)]

theorem kGood_next {T : Set (List Bool)} {s : List Bool} (h : KGood T s) :
    KGood T (s ++ [kNext T s]) := by
  unfold kNext
  split_ifs with hf
  · exact hf
  · by_contra ht
    have h' : ¬ ({t | t ∈ T ∧ s <+: t}).Finite := h
    apply h'
    have hsub : {t | t ∈ T ∧ s <+: t} ⊆ ({s} ∪ {t | t ∈ T ∧ s ++ [false] <+: t}) ∪
        {t | t ∈ T ∧ s ++ [true] <+: t} := by
      rintro t ⟨htT, l, rfl⟩
      rcases l with _ | ⟨x, l⟩
      · exact Set.mem_union_left _ (Set.mem_union_left _ (by simp))
      · cases x
        · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨htT, l, by simp⟩)
        · exact Set.mem_union_right _ ⟨htT, l, by simp⟩
    exact (((Set.finite_singleton s).union (Set.not_infinite.1 hf)).union
      (Set.not_infinite.1 ht)).subset hsub

theorem kPre_eq (T : Set (List Bool)) (n : ℕ) :
    kPre T n = (List.range n).map fun k => kNext T (kPre T k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kPre, ih, List.range_succ, List.map_append, ← ih]; rfl

/-- **Theorem (König's lemma).** Each infinite tree of binary strings has an infinite path. -/
@[book "thm:psc-konig"]
theorem konig {T : Set (List Bool)} (hT : IsStringTree T) (hinf : T.Infinite) :
    ∃ b : ℕ → Bool, IsInfinitePath T b := by
  have hgood : ∀ n, KGood T (kPre T n) := by
    intro n
    induction n with
    | zero =>
      change Set.Infinite {t | t ∈ T ∧ [] <+: t}
      simpa using hinf
    | succ n ih => exact kGood_next ih
  refine ⟨fun n => kNext T (kPre T n), fun n => ?_⟩
  rw [← kPre_eq]
  obtain ⟨t, htT, hpre⟩ := (hgood n).nonempty
  exact hT t htT _ hpre

end Math3.F2
