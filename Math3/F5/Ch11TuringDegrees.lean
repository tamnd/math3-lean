/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F5.Ch08ComputablyEnumerable
import Math3.F5.Ch10ArithmeticalHierarchy

/-!
# F5 Chapter 11: Turing degrees

The statements of Chapter 11 of F5 Computability. The m-degree of a set is Mathlib's
`ManyOneDegree.of`, a class of the quotient by `≡_m`, and the Turing degree of a set is the class
of its indicator function in Mathlib's `TuringDegree`. The join `A ⊕ B` puts `A` on the even
numbers and `B` on the odd numbers.

These statements are not stated here: `prop:tdeg-theory-creative`, `thm:tdeg-myhill-creative`,
`lem:tdeg-injective`, `thm:tdeg-myhill-isomorphism`, `prop:tdeg-creative-iso`,
`thm:tdeg-post-simple`, `prop:tdeg-simple-not-creative`, `prop:tdeg-uncountable`,
`thm:tdeg-kleene-post`, `thm:tdeg-friedberg-muchnik`, `def:tdeg-requirement`,
`prop:tdeg-finite-injury`, `thm:tdeg-sacks` and `thm:tdeg-minimal-pair`. They have a reason in
the handbook.
-/

namespace Math3.F5

/-! ### m-degrees -/

/-- `A ≡_m B`: `A ≤_m B` and `B ≤_m A`. In the same way `A ≡_1 B` is `TdegOneEquiv`. The
m-degree `deg_m(A)` is `tdegMDeg A`, the class of `A` in Mathlib's `ManyOneDegree`, and
`deg_m(A) ≤ deg_m(B)` exactly when `A ≤_m B`. -/
@[book "def:tdeg-m-degree"]
def TdegMEquiv (A B : Set ℕ) : Prop := RiceMReducible A B ∧ RiceMReducible B A

/-- `A ≡_1 B`: `A ≤_1 B` and `B ≤_1 A`. -/
@[book "def:tdeg-m-degree"]
def TdegOneEquiv (A B : Set ℕ) : Prop := RiceOneReducible A B ∧ RiceOneReducible B A

/-- The m-degree `deg_m(A)`. -/
@[book "def:tdeg-m-degree"]
def tdegMDeg (A : Set ℕ) : ManyOneDegree := ManyOneDegree.of A

/-- The join `A ⊕ B = {2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`. -/
def tdegJoin (A B : Set ℕ) : Set ℕ := {n | (n % 2 = 0 ∧ n / 2 ∈ A) ∨ (n % 2 = 1 ∧ n / 2 ∈ B)}

theorem tdegMDeg_le_iff (A B : Set ℕ) : tdegMDeg A ≤ tdegMDeg B ↔ RiceMReducible A B :=
  ManyOneDegree.of_le_of

theorem tdeg_join_left (A B : Set ℕ) : RiceMReducible A (tdegJoin A B) :=
  ⟨fun x => 2 * x, (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp,
    fun x => by
      have h1 : 2 * x % 2 = 0 := by omega
      have h2 : 2 * x / 2 = x := by omega
      simp [tdegJoin, h1, h2]⟩

theorem tdeg_join_right (A B : Set ℕ) : RiceMReducible B (tdegJoin A B) :=
  ⟨fun x => 2 * x + 1, (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    Primrec.id)).to_comp, fun x => by
      have h1 : (2 * x + 1) % 2 = 1 := by omega
      have h2 : (2 * x + 1) / 2 = x := by omega
      simp [tdegJoin, h1, h2]⟩

theorem tdeg_join_le {A B C : Set ℕ} (hA : RiceMReducible A C) (hB : RiceMReducible B C) :
    RiceMReducible (tdegJoin A B) C := by
  obtain ⟨f, hf, hfA⟩ := hA
  obtain ⟨g, hg, hgB⟩ := hB
  have hfA' : ∀ a, a ∈ A ↔ f a ∈ C := hfA
  have hgB' : ∀ a, a ∈ B ↔ g a ∈ C := hgB
  have hd : Computable fun n : ℕ => n / 2 :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  have he : Computable fun n : ℕ => decide (n % 2 = 0) :=
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).to_comp
  refine ⟨fun n => bif decide (n % 2 = 0) then f (n / 2) else g (n / 2),
    Computable.cond he (hf.comp hd) (hg.comp hd), fun n => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [tdegJoin, h, hfA']
  · simp [tdegJoin, h, hgB']

theorem tdeg_le_empty {B : Set ℕ} (h : RiceMReducible B ∅) : B = ∅ := by
  obtain ⟨f, -, hf⟩ := h
  exact Set.eq_empty_of_forall_notMem fun x hx => (hf x).1 hx

theorem tdeg_le_univ {B : Set ℕ} (h : RiceMReducible B Set.univ) : B = Set.univ := by
  obtain ⟨f, -, hf⟩ := h
  exact Set.eq_univ_of_forall fun x => (hf x).2 trivial

theorem tdeg_dec_le {A B : Set ℕ} (hA : ComputablePred (· ∈ A)) (h0 : B ≠ ∅)
    (h1 : B ≠ Set.univ) : RiceMReducible A B := by
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.2 h0
  obtain ⟨b', hb'⟩ := (Set.ne_univ_iff_exists_notMem B).1 h1
  obtain ⟨_, hc⟩ := hA
  refine ⟨fun x => bif decide (x ∈ A) then b else b',
    Computable.cond hc (Computable.const b) (Computable.const b'), fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [hx, hb, hb']

theorem tdeg_ce_of_le {A C : Set ℕ} (h : RiceMReducible A C) (hC : CenumCE C) : CenumCE A := by
  obtain ⟨f, hf, hAC⟩ := h
  have hA : A = f ⁻¹' C := Set.ext hAC
  subst hA
  have hC' := cenumCE_iff_re.1 hC
  refine cenumCE_iff_re.2 ?_
  unfold REPred at hC' ⊢
  exact hC'.comp hf

theorem tdeg_le_K {A : Set ℕ} (hA : CenumCE A) : RiceMReducible A haltK := by
  obtain ⟨g, hg, hgA⟩ := cenumCE_iff_dom.1 hA
  obtain ⟨s, hs, -, hsφ⟩ := rice_smn (g := fun e (_ : ℕ) => g e) (hg.comp Computable.fst)
  refine ⟨s, hs.to_comp, fun x => ?_⟩
  have h : (haltPhi (s x) (s x)).Dom ↔ (g x).Dom := by rw [hsφ]
  exact (hgA x).trans h.symm

/-- The order of the m-degrees: `≤` is a partial order, `A ⊕ B` is the least upper bound,
`deg_m(∅) = {∅}`, `deg_m(ℕ) = {ℕ}`, a decidable set is `≤_m` every set other than `∅` and `ℕ`,
the sets m-equivalent to a c.e. set are c.e., and `K` is the largest c.e. set for `≤_m`. -/
@[book "prop:tdeg-m-order"]
theorem tdeg_m_order :
    ((∀ A B, tdegMDeg A ≤ tdegMDeg B ↔ RiceMReducible A B) ∧
      (∀ A, tdegMDeg A ≤ tdegMDeg A) ∧
      (∀ A B C, tdegMDeg A ≤ tdegMDeg B → tdegMDeg B ≤ tdegMDeg C → tdegMDeg A ≤ tdegMDeg C) ∧
      (∀ A B, tdegMDeg A ≤ tdegMDeg B → tdegMDeg B ≤ tdegMDeg A → tdegMDeg A = tdegMDeg B)) ∧
    (∀ A B, RiceMReducible A (tdegJoin A B) ∧ RiceMReducible B (tdegJoin A B) ∧
      ∀ C, RiceMReducible A C → RiceMReducible B C → RiceMReducible (tdegJoin A B) C) ∧
    ((∀ B, TdegMEquiv B ∅ ↔ B = ∅) ∧ (∀ B, TdegMEquiv B Set.univ ↔ B = Set.univ) ∧
      ∀ A B, ComputablePred (· ∈ A) → B ≠ ∅ → B ≠ Set.univ → RiceMReducible A B) ∧
    ((∀ A C, TdegMEquiv A C → CenumCE C → CenumCE A) ∧ CenumCE haltK ∧
      ∀ A, CenumCE A → RiceMReducible A haltK) := by
  refine ⟨⟨tdegMDeg_le_iff, fun A => le_rfl, fun A B C => le_trans, fun A B => le_antisymm⟩,
    fun A B => ⟨tdeg_join_left A B, tdeg_join_right A B, fun C => tdeg_join_le⟩,
    ⟨fun B => ⟨fun h => tdeg_le_empty h.1, ?_⟩, fun B => ⟨fun h => tdeg_le_univ h.1, ?_⟩,
      fun A B hA h0 h1 => tdeg_dec_le hA h0 h1⟩,
    fun A C h hC => tdeg_ce_of_le h.1 hC, cenum_k_ce.1, fun A hA => tdeg_le_K hA⟩
  · rintro rfl
    exact ⟨manyOneReducible_refl _, manyOneReducible_refl _⟩
  · rintro rfl
    exact ⟨manyOneReducible_refl _, manyOneReducible_refl _⟩

/-! ### Productive and creative sets -/

/-- A set `Y` is productive when a total computable `p` has `p(e) ∈ Y \ W_e` whenever
`W_e ⊆ Y`. A c.e. set `C` is creative when its complement is productive. -/
@[book "def:tdeg-creative"]
def TdegProductive (Y : Set ℕ) : Prop :=
  ∃ p : ℕ → ℕ, Computable p ∧ ∀ e, haltW e ⊆ Y → p e ∈ Y ∧ p e ∉ haltW e

/-- A creative set: a c.e. set with a productive complement. -/
@[book "def:tdeg-creative"]
def TdegCreative (C : Set ℕ) : Prop := CenumCE C ∧ TdegProductive Cᶜ

theorem tdeg_productive_of_le {Y Z : Set ℕ} (hY : TdegProductive Y) (h : RiceMReducible Y Z) :
    TdegProductive Z := by
  obtain ⟨p, hp, hpY⟩ := hY
  obtain ⟨f, hf, hfYZ⟩ := h
  obtain ⟨s, hs, -, hsφ⟩ := rice_smn (g := fun e y => haltPhi e (f y))
    (haltPhi_partrec Computable.fst (hf.comp Computable.snd))
  have hsφ' : ∀ e y, haltPhi (s e) y = haltPhi e (f y) := hsφ
  refine ⟨fun e => f (p (s e)), hf.comp (hp.comp hs.to_comp), fun e he => ?_⟩
  have hsub : haltW (s e) ⊆ Y := fun y hy => by
    have h1 : (haltPhi e (f y)).Dom := by rw [← hsφ' e y]; exact hy
    exact (hfYZ y).2 (he (show f y ∈ haltW e from h1))
  obtain ⟨h1, h2⟩ := hpY (s e) hsub
  refine ⟨(hfYZ _).1 h1, fun h3 => h2 ?_⟩
  change (haltPhi (s e) (p (s e))).Dom
  rw [hsφ' e]
  exact h3

/-- `K` is creative with the productive function `p(e) = e` for `K̄`, productive sets pass up
along `≤_m`, and so a c.e. set above a creative set is creative. -/
@[book "prop:tdeg-k-creative"]
theorem tdeg_k_creative :
    (TdegCreative haltK ∧ ∀ e, haltW e ⊆ haltKᶜ → e ∈ haltKᶜ ∧ e ∉ haltW e) ∧
    (∀ Y Z, TdegProductive Y → RiceMReducible Y Z → TdegProductive Z) ∧
    (∀ C D, TdegCreative C → CenumCE D → RiceMReducible C D → TdegCreative D) := by
  have hK : ∀ e, haltW e ⊆ haltKᶜ → e ∈ haltKᶜ ∧ e ∉ haltW e := by
    intro e he
    have h : e ∉ haltK := fun h => he (show e ∈ haltW e from h) h
    exact ⟨h, fun h' => h h'⟩
  refine ⟨⟨⟨cenum_k_ce.1, id, Computable.id, hK⟩, hK⟩,
    fun Y Z hY h => tdeg_productive_of_le hY h, fun C D hC hD h => ⟨hD, ?_⟩⟩
  exact tdeg_productive_of_le hC.2 ((rice_transitive.2.2.1 C D).1 h)

/-! ### Simple sets -/

/-- A c.e. set `S` is simple when `S̄` is infinite and holds no infinite c.e. set. -/
@[book "def:tdeg-simple"]
def TdegSimple (S : Set ℕ) : Prop :=
  CenumCE S ∧ Sᶜ.Infinite ∧ ∀ W, CenumCE W → W.Infinite → ¬W ⊆ Sᶜ

/-! ### Turing degrees -/

/-- The Turing degree `deg(A)`: the class of `χ_A` in Mathlib's `TuringDegree`, the quotient by
`≡_T`, ordered by `≤_T`. `0 = deg(∅)`, `0' = deg(∅')`, and a degree is c.e. when it holds a c.e.
set. -/
@[book "def:tdeg-turing-degree"]
noncomputable def tdegDeg (A : Set ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible (ahierChi A)

/-- The degree `0 = deg(∅)`. -/
@[book "def:tdeg-turing-degree"]
noncomputable def tdegZero : TuringDegree := tdegDeg ∅

/-- The degree `0' = deg(∅')`. -/
@[book "def:tdeg-turing-degree"]
noncomputable def tdegZeroJump : TuringDegree := tdegDeg (ahierJump ∅)

/-- A c.e. degree: the degree of a c.e. set. -/
@[book "def:tdeg-turing-degree"]
def TdegCEDegree (d : TuringDegree) : Prop := ∃ A, CenumCE A ∧ tdegDeg A = d

end Math3.F5
