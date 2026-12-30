/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Fraisse
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Math3.Core.Book

/-!
# F8 Chapter 9: automorphism groups

This module ties the first part of Section 9.8 of the volume F8.

* Two tuples of an ultrahomogeneous structure in a language of relations are in one orbit exactly
  when they have the same quantifier-free type.
* The automorphisms of the rational numbers that are linear between given points.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set

universe u v w

/-! ### Orbits -/

section Orbits

variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M] {n : ℕ}

/-- Two tuples with the same equalities and the same relations are in one orbit. -/
theorem frai_orbit_of_atomic (h : L.IsUltrahomogeneous M) {a b : Fin n → M}
    (h1 : ∀ i j, a i = a j ↔ b i = b j)
    (h2 : ∀ (m : ℕ) (R : L.Relations m) (f : Fin m → Fin n),
      RelMap R (a ∘ f) ↔ RelMap R (b ∘ f)) :
    ∃ g : M ≃[L] M, ⇑g ∘ a = b := by
  have h3 : ∀ x : Substructure.closure L (range a), ∃ i, a i = x := fun x =>
    (Substructure.mem_closure_iff_of_isRelational L _ _).1 x.2
  choose i hi using h3
  let f : Substructure.closure L (range a) ↪[L] M :=
    { toFun := fun x => b (i x)
      inj' := fun x y hxy => Subtype.ext (by rw [← hi x, ← hi y]; exact (h1 _ _).2 hxy)
      map_fun' := fun F => isEmptyElim F
      map_rel' := fun {m} R xs => by
        have h4 : (fun j => (xs j : M)) = a ∘ i ∘ xs := funext fun j => (hi (xs j)).symm
        change RelMap R (b ∘ i ∘ xs) ↔ RelMap R fun j => (xs j : M)
        rw [h4]
        exact (h2 m R (i ∘ xs)).symm }
  obtain ⟨g, hg⟩ := h _ (Substructure.fg_closure (finite_range a)) f
  refine ⟨g, funext fun j => ?_⟩
  have hj : a j ∈ Substructure.closure L (range a) := Substructure.subset_closure ⟨j, rfl⟩
  have h5 : f ⟨a j, hj⟩ = g (a j) := by rw [hg]; rfl
  exact h5.symm.trans ((h1 _ _).1 (hi ⟨a j, hj⟩))

/-- **Proposition (Orbits of a limit).** Let `M` be ultrahomogeneous in a language of relations.
Two `n`-tuples `a` and `b` of `M` lie in the same orbit of `Aut(M)` if and only if they have the
same quantifier-free type. If the language is finite, there are finitely many orbits on `M ^ n` for
each `n`.

In Lean: the orbit of `a` is the set of the tuples `g ∘ a` for `g : M ≃[L] M`. -/
@[book "prop:frai-orbits"]
theorem frai_orbits (h : L.IsUltrahomogeneous M) (n : ℕ) :
    (∀ a b : Fin n → M, (∃ g : M ≃[L] M, ⇑g ∘ a = b) ↔
      ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize a ↔ φ.Realize b)) ∧
    (Finite (Σ m, L.Relations m) →
      (range fun a : Fin n → M => range fun g : M ≃[L] M => ⇑g ∘ a).Finite) := by
  constructor
  · refine fun a b => ⟨?_, fun h1 => frai_orbit_of_atomic h (fun i j => ?_) fun m R f => ?_⟩
    · rintro ⟨g, rfl⟩ φ -
      exact (StrongHomClass.realize_formula g φ).symm
    · have h2 := h1 ((Term.var i).equal (Term.var j)) (BoundedFormula.IsAtomic.equal _ _).isQF
      rwa [Formula.realize_equal, Formula.realize_equal] at h2
    · have h2 := h1 (R.formula fun k => Term.var (f k)) (BoundedFormula.IsAtomic.rel _ _).isQF
      rwa [Formula.realize_rel, Formula.realize_rel] at h2
  · intro hL
    let t : (Fin n → M) → (Fin n × Fin n → Prop) × (∀ p : Σ m, L.Relations m,
        (Fin p.1 → Fin n) → Prop) :=
      fun a => (fun p => a p.1 = a p.2, fun p f => RelMap p.2 (a ∘ f))
    have h1 : ∀ a b, t a = t b → (range fun g : M ≃[L] M => ⇑g ∘ a) =
        range fun g : M ≃[L] M => ⇑g ∘ b := by
      intro a b hab
      obtain ⟨g, rfl⟩ := frai_orbit_of_atomic h
        (fun i j => iff_of_eq (congrFun (congrArg Prod.fst hab) (i, j)))
        fun m R f => iff_of_eq (congrFun (congrFun (congrArg Prod.snd hab) ⟨m, R⟩) f)
      ext c
      constructor
      · rintro ⟨g', rfl⟩
        refine ⟨g'.comp g.symm, funext fun i => ?_⟩
        exact congrArg g' (g.symm_apply_apply (a i))
      · rintro ⟨g', rfl⟩
        exact ⟨g'.comp g, rfl⟩
    refine (finite_range fun s : range t => range fun g : M ≃[L] M => ⇑g ∘ s.2.choose).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨t a, a, rfl⟩, h1 _ _ (Exists.choose_spec (⟨a, rfl⟩ : t a ∈ range t))⟩

end Orbits

/-! ### Automorphisms of the rational numbers -/

/-- The function `g` is given by the formulas of the proposition: a translation up to the first
point and from the last point on, and a linear function between two neighbors. -/
structure FraiPiecewise {k : ℕ} (a b : Fin (k + 1) → ℚ) (g : ℚ → ℚ) : Prop where
  /-- The formula up to the first point. -/
  left : ∀ x ≤ a 0, g x = x + (b 0 - a 0)
  /-- The formula from the last point on. -/
  right : ∀ x, a (Fin.last k) ≤ x → g x = x + (b (Fin.last k) - a (Fin.last k))
  /-- The formula between two neighbors. -/
  mid : ∀ (i : Fin k) (x : ℚ), a i.castSucc ≤ x → x ≤ a i.succ →
    g x = b i.castSucc + (b i.succ - b i.castSucc) / (a i.succ - a i.castSucc) * (x - a i.castSucc)

/-- The pieces cover the line. -/
theorem frai_pieces_cover : ∀ {k : ℕ} (a : Fin (k + 1) → ℚ) (x : ℚ),
    x ≤ a 0 ∨ a (Fin.last k) ≤ x ∨ ∃ i : Fin k, a i.castSucc ≤ x ∧ x ≤ a i.succ
  | 0, a, x => (le_total x (a 0)).imp_right Or.inl
  | k + 1, a, x => by
    rcases frai_pieces_cover (fun i : Fin (k + 1) => a i.castSucc) x with h | h | ⟨i, h1, h2⟩
    · exact Or.inl h
    · rcases le_total x (a (Fin.last (k + 1))) with h1 | h1
      · exact Or.inr (Or.inr ⟨Fin.last k, h, h1⟩)
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨i.castSucc, h1, h2⟩)

section Rationals

variable {k : ℕ} {a b : Fin (k + 1) → ℚ}

/-- There is a function that is given by the formulas: they agree where two of them apply. -/
theorem frai_piecewise_exists (ha : StrictMono a) : ∃ g, FraiPiecewise a b g := by
  classical
  let F : Fin k → ℚ → ℚ := fun i x =>
    b i.castSucc + (b i.succ - b i.castSucc) / (a i.succ - a i.castSucc) * (x - a i.castSucc)
  have h0 : ∀ i : Fin k, a i.succ - a i.castSucc ≠ 0 := fun i =>
    (sub_pos.2 (ha i.castSucc_lt_succ)).ne'
  have hl : ∀ i, F i (a i.castSucc) = b i.castSucc := fun i => by simp [F]
  have hr : ∀ i, F i (a i.succ) = b i.succ := fun i => by
    simp only [F]
    rw [div_mul_cancel₀ _ (h0 i)]
    ring
  -- each formula gives the value `b i` at the point `a i`
  have key : ∀ (i : Fin k) (j : Fin (k + 1)), a i.castSucc ≤ a j → a j ≤ a i.succ →
      F i (a j) = b j := by
    intro i j h1 h2
    have h3 := Fin.le_def.1 (ha.le_iff_le.1 h1)
    have h4 := Fin.le_def.1 (ha.le_iff_le.1 h2)
    rw [Fin.val_castSucc] at h3
    rw [Fin.val_succ] at h4
    rcases Nat.lt_or_ge i.1 j.1 with h | h
    · rw [show j = i.succ from Fin.ext (by rw [Fin.val_succ]; omega), hr]
    · rw [show j = i.castSucc from Fin.ext (by rw [Fin.val_castSucc]; omega), hl]
  have same : ∀ (i j : Fin k) (x : ℚ), i < j → x ≤ a i.succ → a j.castSucc ≤ x →
      F i x = F j x := by
    intro i j x hij h1 h2
    have h3 : a i.succ ≤ a j.castSucc := ha.monotone (Fin.le_def.2 (by
      rw [Fin.val_succ, Fin.val_castSucc]; exact hij))
    obtain rfl : x = a i.succ := le_antisymm h1 (h3.trans h2)
    rw [hr, key j _ h2 (ha.monotone (Fin.succ_le_succ_iff.2 hij.le))]
  let g : ℚ → ℚ := fun x =>
    if x ≤ a 0 then x + (b 0 - a 0)
    else if h : ∃ i : Fin k, a i.castSucc ≤ x ∧ x ≤ a i.succ then F h.choose x
    else x + (b (Fin.last k) - a (Fin.last k))
  refine ⟨g, fun x hx => ite_eq_left hx, fun x hx => ?_, fun i x h1 h2 => ?_⟩
  · by_cases h1 : x ≤ a 0
    · have h2 : a 0 = a (Fin.last k) := le_antisymm (ha.monotone (Fin.zero_le _)) (hx.trans h1)
      have h3 : g x = x + (b 0 - a 0) := ite_eq_left h1
      rw [h3, ha.injective h2]
    · by_cases h2 : ∃ i : Fin k, a i.castSucc ≤ x ∧ x ≤ a i.succ
      · have h3 : g x = F h2.choose x := (ite_eq_right h1).trans (dite_eq_left h2)
        obtain ⟨h4, h5⟩ := h2.choose_spec
        obtain rfl : x = a (Fin.last k) :=
          le_antisymm (h5.trans (ha.monotone (Fin.le_last _))) hx
        rw [h3, key _ _ h4 h5]
        ring
      · exact (ite_eq_right h1).trans (dite_eq_right h2)
  · change g x = F i x
    by_cases h3 : x ≤ a 0
    · have h4 : a i.castSucc = a 0 :=
        le_antisymm (h1.trans h3) (ha.monotone (Fin.zero_le _))
      obtain rfl : x = a 0 := le_antisymm h3 (h4 ▸ h1)
      have h5 : g (a 0) = a 0 + (b 0 - a 0) := ite_eq_left h3
      rw [h5, key i 0 h1 h2]
      ring
    · have h4 : ∃ i : Fin k, a i.castSucc ≤ x ∧ x ≤ a i.succ := ⟨i, h1, h2⟩
      have h5 : g x = F h4.choose x := (ite_eq_right h3).trans (dite_eq_left h4)
      obtain ⟨h6, h7⟩ := h4.choose_spec
      rw [h5]
      rcases lt_trichotomy h4.choose i with h | h | h
      · exact same _ _ x h h7 h1
      · rw [h]
      · exact (same _ _ x h h2 h6).symm

variable {g : ℚ → ℚ}

/-- The function sends `a i` to `b i`. -/
theorem frai_piecewise_apply (ha : StrictMono a) (hg : FraiPiecewise a b g) (i : Fin (k + 1)) :
    g (a i) = b i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [hg.left _ le_rfl]
    ring
  · have h := ha i.castSucc_lt_succ
    rw [hg.mid i _ h.le le_rfl, div_mul_cancel₀ _ (sub_pos.2 h).ne']
    ring

/-- The function is strictly increasing. -/
theorem frai_piecewise_strictMono (ha : StrictMono a) (hb : StrictMono b)
    (hg : FraiPiecewise a b g) : StrictMono g := by
  have h1 : ∀ i : Fin (k + 1), StrictMonoOn g (Iic (a i)) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro x hx y hy hxy
      rw [hg.left x hx, hg.left y hy]
      linarith
    | succ i ih =>
      have h := ha i.castSucc_lt_succ
      have h2 : StrictMonoOn g (Icc (a i.castSucc) (a i.succ)) := by
        intro x hx y hy hxy
        rw [hg.mid i x hx.1 hx.2, hg.mid i y hy.1 hy.2]
        have h3 : 0 < (b i.succ - b i.castSucc) / (a i.succ - a i.castSucc) :=
          div_pos (sub_pos.2 (hb i.castSucc_lt_succ)) (sub_pos.2 h)
        have h4 := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (a i.castSucc)) h3
        linarith
      have h3 := ih.union h2 isGreatest_Iic (isLeast_Icc h.le)
      rwa [Iic_union_Icc_eq_Iic h.le] at h3
  refine (h1 (Fin.last k)).Iic_union_Ici fun x hx y hy hxy => ?_
  rw [hg.right x hx, hg.right y hy]
  linarith

/-- The function is surjective. -/
theorem frai_piecewise_surjective (ha : StrictMono a) (hb : StrictMono b)
    (hg : FraiPiecewise a b g) : Function.Surjective g := by
  intro y
  rcases frai_pieces_cover b y with h | h | ⟨i, h1, h2⟩
  · exact ⟨y - (b 0 - a 0), by rw [hg.left _ (by linarith)]; ring⟩
  · exact ⟨y - (b (Fin.last k) - a (Fin.last k)), by rw [hg.right _ (by linarith)]; ring⟩
  · have h3 := sub_pos.2 (ha i.castSucc_lt_succ)
    have h4 := sub_pos.2 (hb i.castSucc_lt_succ)
    refine ⟨a i.castSucc + (a i.succ - a i.castSucc) / (b i.succ - b i.castSucc) *
      (y - b i.castSucc), ?_⟩
    have h5 : 0 ≤ (a i.succ - a i.castSucc) / (b i.succ - b i.castSucc) := (div_pos h3 h4).le
    have h6 := mul_nonneg h5 (sub_nonneg.2 h1)
    have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (b i.castSucc)) h5
    rw [div_mul_cancel₀ _ h4.ne'] at h7
    rw [hg.mid i _ (by linarith) (by linarith), add_sub_cancel_left, ← mul_assoc,
      div_mul_div_cancel₀ h3.ne', div_self h4.ne']
    ring

end Rationals

/-- **Proposition (Automorphisms of the rationals).** Let `a₁ < ... < a_k` and `b₁ < ... < b_k` be
rational numbers with `k ≥ 1`. Define `g : ℚ → ℚ` by `g(x) = x + (b₁ - a₁)` for `x ≤ a₁`, by
`g(x) = x + (b_k - a_k)` for `x ≥ a_k`, and by
`g(x) = b_i + (b_{i+1} - b_i) / (a_{i+1} - a_i) * (x - a_i)` for `a_i ≤ x ≤ a_{i+1}`. Then `g` is an
automorphism of `(ℚ, <)` with `g(a_i) = b_i` for each `i`.

In Lean: the points are `a 0, ..., a k`, so their number is `k + 1`. `FraiPiecewise a b g` says that
`g` is given by the formulas. The first part says that there is one such function `g`, and the
second part says that it is an order isomorphism of `ℚ` with the given values. -/
@[book "prop:frai-extend-automorphism"]
theorem frai_extend_automorphism {k : ℕ} {a b : Fin (k + 1) → ℚ} (ha : StrictMono a)
    (hb : StrictMono b) :
    (∃! g, FraiPiecewise a b g) ∧
      ∀ g, FraiPiecewise a b g → (∃ e : ℚ ≃o ℚ, ⇑e = g) ∧ ∀ i, g (a i) = b i := by
  constructor
  · obtain ⟨g, hg⟩ := frai_piecewise_exists (b := b) ha
    refine ⟨g, hg, fun f hf => funext fun x => ?_⟩
    rcases frai_pieces_cover a x with h | h | ⟨i, h1, h2⟩
    · rw [hf.left x h, hg.left x h]
    · rw [hf.right x h, hg.right x h]
    · rw [hf.mid i x h1 h2, hg.mid i x h1 h2]
  · exact fun g hg => ⟨⟨StrictMono.orderIsoOfSurjective g (frai_piecewise_strictMono ha hb hg)
      (frai_piecewise_surjective ha hb hg), rfl⟩, frai_piecewise_apply ha hg⟩

end Math3.F8
