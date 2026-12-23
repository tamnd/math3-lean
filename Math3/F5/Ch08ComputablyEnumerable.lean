/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Finite.Basic
import Math3.F5.Ch07Reductions

/-!
# F5 Chapter 8: Computably enumerable sets and the recursion theorem

The statements of Chapter 8 of F5 Computability, with the programs and the function `φ_e` of
Chapter 6. A set `A ⊆ ℕ` is c.e. when it is `W_e` for some `e` (`CenumCE`); `cenumCE_iff_re`
shows that this is Mathlib's `REPred`. A relation on `ℕ` is a predicate on `ℕ × ℕ`, and it is
decidable when Mathlib's `ComputablePred` holds for it.

These statements are not stated here: `thm:cenum-theories`, `prop:cenum-complete-decidable` and
`thm:cenum-rice-shapiro`. They have a reason in the handbook.
-/

namespace Math3.F5

open Nat.Partrec (Code)
open Encodable Denumerable

/-- A set `A ⊆ ℕ` is c.e. when `A = W_e` for some `e`. A set of pairs is c.e. when it is the
domain of a partial computable function of two arguments, `CenumCE₂`. -/
@[book "def:cenum-ce"]
def CenumCE (A : Set ℕ) : Prop := ∃ e, A = haltW e

/-- A set of pairs is c.e.: it is the domain of a partial computable function on `ℕ × ℕ`. -/
def CenumCE₂ (R : ℕ → ℕ → Prop) : Prop :=
  ∃ f : ℕ × ℕ →. ℕ, Partrec f ∧ ∀ x y, R x y ↔ (f (x, y)).Dom

theorem cenumCE_iff_dom {A : Set ℕ} :
    CenumCE A ↔ ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ x, x ∈ A ↔ (f x).Dom := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨haltPhi e, haltPhi_partrec (Computable.const e) Computable.id, fun x => Iff.rfl⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
    refine ⟨encode c, Set.ext fun x => ?_⟩
    simp [haltW, haltPhi, hc, h]

/-- The c.e. sets are Mathlib's `REPred`. -/
theorem cenumCE_iff_re {A : Set ℕ} : CenumCE A ↔ REPred (· ∈ A) := by
  rw [cenumCE_iff_dom]
  constructor
  · rintro ⟨f, hf, h⟩
    exact hf.dom_re.of_eq fun x => (h x).symm
  · intro h
    refine ⟨fun x => (Part.assert (x ∈ A) fun _ => Part.some ()).map fun _ => 0,
      Partrec.map h (Computable.const 0), fun x => ?_⟩
    exact ⟨fun hx => ⟨hx, trivial⟩, fun ⟨hx, _⟩ => hx⟩

/-- A set `{x : ∃ y, R(x, y)}` with `R` decidable is c.e. -/
theorem cenum_of_exists {R : ℕ → ℕ → Prop} (hR : ComputablePred fun p : ℕ × ℕ => R p.1 p.2) :
    CenumCE {x | ∃ y, R x y} := by
  obtain ⟨inst, hR⟩ := hR
  refine cenumCE_iff_dom.2 ⟨fun x => Nat.rfind fun y => Part.some (@decide (R x y) (inst (x, y))),
    Partrec.rfind hR.partrec, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := fun y => @decide (R x y) (inst (x, y)))
      (m := y) (by simpa using hy)
    exact Part.dom_iff_mem.2 ⟨n, hn⟩
  · intro h
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 h
    exact ⟨n, by simpa using Nat.rfind_spec hn⟩

theorem cenum_evaln_isSome (c : Code) (x : ℕ) :
    (c.eval x).Dom ↔ ∃ k, (Code.evaln k c x).isSome = true := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hy
    exact ⟨k, Option.isSome_iff_exists.2 ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨y, Code.evaln_sound hy⟩

theorem cenum_evaln_computable (c : Code) :
    ComputablePred fun p : ℕ × ℕ => (Code.evaln p.2 c p.1).isSome = true :=
  ⟨inferInstance, (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))).to_comp.of_eq fun p => by simp⟩

/-- The four forms of the definition of a c.e. set: the domain of a partial computable function,
the range of one, `∅` or the range of a total computable function, and `{x : ∃ y, R(x, y)}` for a
decidable `R`. -/
@[book "thm:cenum-equivalent-forms"]
theorem cenum_equivalent_forms (A : Set ℕ) :
    (CenumCE A ↔ ∃ f : ℕ →. ℕ, Partrec f ∧ A = {y | ∃ x, y ∈ f x}) ∧
    (CenumCE A ↔ A = ∅ ∨ ∃ f : ℕ → ℕ, Computable f ∧ A = Set.range f) ∧
    (CenumCE A ↔ ∃ R : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) ∧
      A = {x | ∃ y, R x y}) := by
  -- from the range of a partial computable function to a decidable relation
  have h24 : (∃ f : ℕ →. ℕ, Partrec f ∧ A = {y | ∃ x, y ∈ f x}) →
      ∃ R : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) ∧
        A = {x | ∃ y, R x y} := by
    rintro ⟨f, hf, rfl⟩
    obtain ⟨c, rfl⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
    have hd : Primrec₂ fun a b : Option ℕ => decide (a = b) := Primrec.eq.decide
    refine ⟨fun y s => Code.evaln s.unpair.1 c s.unpair.2 = some y,
      ⟨inferInstance, (hd.comp (Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
        (Primrec.option_some.comp Primrec.fst)).to_comp⟩, Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
      exact ⟨Nat.pair k x, by simpa using hk⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.unpair.2, Code.evaln_sound hs⟩
  -- from a decidable relation to c.e.
  have h41 : (∃ R : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) ∧
      A = {x | ∃ y, R x y}) → CenumCE A := by
    rintro ⟨R, hR, rfl⟩
    exact cenum_of_exists hR
  -- from c.e. to a decidable relation
  have h14 : CenumCE A → ∃ R : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) ∧
      A = {x | ∃ y, R x y} := by
    rintro ⟨e, rfl⟩
    exact ⟨fun x k => (Code.evaln k (ofNat Code e) x).isSome = true,
      cenum_evaln_computable _, Set.ext fun x => cenum_evaln_isSome _ x⟩
  -- from c.e. to the range of a total function
  have h13 : CenumCE A → A = ∅ ∨ ∃ f : ℕ → ℕ, Computable f ∧ A = Set.range f := by
    rintro ⟨e, rfl⟩
    rcases Set.eq_empty_or_nonempty (haltW e) with h | ⟨a, ha⟩
    · exact Or.inl h
    refine Or.inr ⟨fun s => bif (Code.evaln s.unpair.1 (ofNat Code e) s.unpair.2).isSome
      then s.unpair.2 else a, Computable.cond ((Primrec.option_isSome.comp
        (Code.primrec_evaln.comp (((Primrec.fst.comp Primrec.unpair).pair
          (Primrec.const _)).pair (Primrec.snd.comp Primrec.unpair)))).to_comp)
        (Primrec.snd.comp Primrec.unpair).to_comp (Computable.const a), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (cenum_evaln_isSome _ x).1 hx
      exact ⟨Nat.pair k x, by simp [hk]⟩
    · rintro ⟨s, rfl⟩
      cases h : (Code.evaln s.unpair.1 (ofNat Code e) s.unpair.2).isSome
      · simpa [h] using ha
      · simp only [h, Bool.cond_true]
        exact (cenum_evaln_isSome _ _).2 ⟨_, h⟩
  -- from the range of a total function to the range of a partial function
  have h32 : (A = ∅ ∨ ∃ f : ℕ → ℕ, Computable f ∧ A = Set.range f) →
      ∃ f : ℕ →. ℕ, Partrec f ∧ A = {y | ∃ x, y ∈ f x} := by
    rintro (rfl | ⟨f, hf, rfl⟩)
    · exact ⟨fun _ => Part.none, Partrec.none, by simp⟩
    · refine ⟨fun x => Part.some (f x), hf.partrec, Set.ext fun y => ?_⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq, Part.mem_some_iff]
      exact exists_congr fun x => eq_comm
  exact ⟨⟨fun h => h32 (h13 h), fun h => h41 (h24 h)⟩, ⟨h13, fun h => h41 (h24 (h32 h))⟩,
    ⟨h14, h41⟩⟩

/-- Closure under union, intersection and preimages under total computable functions; so
`A ≤_m B` with `B` c.e. gives `A` c.e. -/
@[book "prop:cenum-union"]
theorem cenum_union {A B : Set ℕ} :
    (CenumCE A → CenumCE B → CenumCE (A ∪ B)) ∧ (CenumCE A → CenumCE B → CenumCE (A ∩ B)) ∧
    (∀ f : ℕ → ℕ, Computable f → CenumCE B → CenumCE (f ⁻¹' B)) ∧
    (RiceMReducible A B → CenumCE B → CenumCE A) := by
  have hpre : ∀ f : ℕ → ℕ, Computable f → CenumCE B → CenumCE (f ⁻¹' B) := by
    intro f hf hB
    obtain ⟨g, hg, h⟩ := cenumCE_iff_dom.1 hB
    exact cenumCE_iff_dom.2 ⟨fun x => g (f x), hg.comp hf, fun x => h (f x)⟩
  refine ⟨fun hA hB => ?_, fun hA hB => ?_, hpre, fun ⟨f, hf, h⟩ hB => ?_⟩
  · obtain ⟨f, hf, hfA⟩ := cenumCE_iff_dom.1 hA
    obtain ⟨g, hg, hgB⟩ := cenumCE_iff_dom.1 hB
    obtain ⟨k, hk, H⟩ := Partrec.merge' hf hg
    exact cenumCE_iff_dom.2 ⟨k, hk, fun x => by rw [Set.mem_union, (H x).2, ← hfA, ← hgB]⟩
  · obtain ⟨f, hf, hfA⟩ := cenumCE_iff_dom.1 hA
    obtain ⟨g, hg, hgB⟩ := cenumCE_iff_dom.1 hB
    refine cenumCE_iff_dom.2 ⟨fun x => (f x).bind fun _ => g x,
      Partrec.bind hf (hg.comp Computable.fst), fun x => ?_⟩
    simp [Part.bind_dom, hfA, hgB]
  · have hAB : f ⁻¹' B = A := Set.ext fun x => (h x).symm
    have := hpre f hf hB
    rwa [hAB] at this

/-- The projection `{x : ∃ y, R(x, y)}` of a c.e. relation `R` is c.e. -/
@[book "prop:cenum-projection"]
theorem cenum_projection {R : ℕ → ℕ → Prop} (hR : CenumCE₂ R) : CenumCE {x | ∃ y, R x y} := by
  obtain ⟨f, hf, h⟩ := hR
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (hf.comp Computable.unpair))
  have hR' : ∀ x y, R x y ↔ ∃ k, (Code.evaln k c (Nat.pair x y)).isSome = true := by
    intro x y
    rw [h, ← cenum_evaln_isSome, hc]
    simp
  have hd : ComputablePred fun p : ℕ × ℕ =>
      (Code.evaln p.2.unpair.1 c (Nat.pair p.1 p.2.unpair.2)).isSome = true :=
    ⟨inferInstance, (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
        (Primrec₂.natPair.comp Primrec.fst (Primrec.snd.comp
          (Primrec.unpair.comp Primrec.snd)))))).to_comp.of_eq fun p => by simp⟩
  have := cenum_of_exists
    (R := fun x s => (Code.evaln s.unpair.1 c (Nat.pair x s.unpair.2)).isSome = true) hd
  convert this using 1
  ext x
  simp only [Set.mem_ofPred_eq, hR']
  constructor
  · rintro ⟨y, k, hk⟩
    exact ⟨Nat.pair k y, by simpa using hk⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, _, hs⟩

/-- The complement theorem: `A` is decidable exactly when `A` and its complement are c.e. -/
@[book "thm:cenum-complement"]
theorem cenum_complement (A : Set ℕ) : ComputablePred (· ∈ A) ↔ CenumCE A ∧ CenumCE Aᶜ := by
  rw [cenumCE_iff_re, cenumCE_iff_re]
  exact ComputablePred.computable_iff_re_compl_re'

/-- `K` and `K_0` are c.e. and not decidable, so their complements are not c.e. -/
@[book "prop:cenum-k-ce"]
theorem cenum_k_ce :
    CenumCE haltK ∧ CenumCE haltK0 ∧ ¬ComputablePred (· ∈ haltK) ∧
      ¬ComputablePred (· ∈ haltK0) ∧ ¬CenumCE haltKᶜ ∧ ¬CenumCE haltK0ᶜ := by
  have hK : CenumCE haltK := cenumCE_iff_dom.2 ⟨fun e => haltPhi e e,
    haltPhi_partrec Computable.id Computable.id, fun e => Iff.rfl⟩
  have hK0 : CenumCE haltK0 := cenumCE_iff_dom.2 ⟨fun n => haltPhi n.unpair.1 n.unpair.2,
    haltPhi_partrec (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair), fun n => Iff.rfl⟩
  exact ⟨hK, hK0, halt_halting, halt_pairs,
    fun h => halt_halting ((cenum_complement _).2 ⟨hK, h⟩),
    fun h => halt_pairs ((cenum_complement _).2 ⟨hK0, h⟩)⟩

/-- A finite function: a partial function with finite domain. -/
def CenumFinite (θ : ℕ →. ℕ) : Prop := θ.Dom.Finite

/-- `θ ⊆ ψ`: `ψ(x) = θ(x)` for each `x` in the domain of `θ`. -/
def CenumSubset (θ ψ : ℕ →. ℕ) : Prop := ∀ x, (θ x).Dom → ψ x = θ x

/-- A class `C` of partial functions is c.e. when its index set `{e : φ_e ∈ C}` is c.e. Finite
functions are `CenumFinite` and the order on partial functions is `CenumSubset`. -/
@[book "def:cenum-index-ce"]
def CenumCEClass (C : Set (ℕ →. ℕ)) : Prop := CenumCE {e | haltPhi e ∈ C}

/-- The set `E = {e : W_e = ∅}`. -/
def cenumEmpty : Set ℕ := {e | haltW e = ∅}

/-- The set `Fin = {e : W_e is finite}`. -/
def cenumFin : Set ℕ := {e | (haltW e).Finite}

theorem cenum_not_ce_of_reduction {Y : Set ℕ} (h : RiceMReducible haltKᶜ Y) : ¬CenumCE Y :=
  fun hY => (cenum_k_ce).2.2.2.2.1 ((cenum_union (A := haltKᶜ)).2.2.2 h hY)

/-- None of `Tot`, its complement, `E` and `Fin` is c.e. -/
@[book "prop:cenum-tot"]
theorem cenum_tot :
    ¬CenumCE riceTot ∧ ¬CenumCE riceTotᶜ ∧ ¬CenumCE cenumEmpty ∧ ¬CenumCE cenumFin := by
  obtain ⟨s, hs, -, he⟩ := rice_smn (g := fun e _ => haltPhi e e)
    (haltPhi_partrec Computable.fst Computable.fst)
  have hW1 : ∀ e, (haltPhi e e).Dom → haltW (s e) = Set.univ := by
    intro e h
    ext x
    simp [haltW, he, h]
  have hW0 : ∀ e, ¬(haltPhi e e).Dom → haltW (s e) = ∅ := by
    intro e h
    ext x
    simp [haltW, he, h]
  have hK0 : ∀ e, e ∉ haltK ↔ haltW (s e) = ∅ := by
    intro e
    by_cases h : (haltPhi e e).Dom
    · rw [hW1 e h]
      exact ⟨fun h' => absurd h h', fun h' => absurd h' Set.univ_nonempty.ne_empty⟩
    · rw [hW0 e h]
      exact ⟨fun _ => rfl, fun _ => h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : Computable fun p : ℕ × ℕ => (Code.evaln p.2 (ofNat Code p.1) p.1).isSome :=
      (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair Primrec.fst))).to_comp
    obtain ⟨t, ht, -, het⟩ := rice_smn (g := fun e y =>
        bif (Code.evaln y (ofNat Code e) e).isSome then Part.none else Part.some 0)
      (Partrec.cond hd Partrec.none ((Computable.const 0).partrec))
    refine cenum_not_ce_of_reduction ⟨t, ht.to_comp, fun e => ?_⟩
    have : e ∈ haltK ↔ ∃ k, (Code.evaln k (ofNat Code e) e).isSome = true :=
      cenum_evaln_isSome _ e
    simp only [Set.mem_compl_iff, this, riceTot, Set.mem_ofPred_eq, het, not_exists]
    refine forall_congr' fun k => ?_
    cases (Code.evaln k (ofNat Code e) e).isSome <;> simp
  · refine cenum_not_ce_of_reduction ⟨s, hs.to_comp, fun e => ?_⟩
    by_cases h : (haltPhi e e).Dom <;> simp [riceTot, haltK, he, h]
  · exact cenum_not_ce_of_reduction ⟨s, hs.to_comp, fun e => hK0 e⟩
  · refine cenum_not_ce_of_reduction ⟨s, hs.to_comp, fun e => ?_⟩
    change e ∈ haltKᶜ ↔ (haltW (s e)).Finite
    by_cases h : (haltPhi e e).Dom
    · have hn : e ∉ haltKᶜ := fun h' => h' h
      rw [hW1 e h]
      exact ⟨fun h' => absurd h' hn, fun h' => absurd h' Set.infinite_univ⟩
    · rw [hW0 e h]
      exact ⟨fun _ => Set.finite_empty, fun _ => h⟩

/-- Kleene's recursion theorem: for a total computable `f` there is `e` with `φ_{f(e)} = φ_e`. -/
@[book "thm:cenum-recursion"]
theorem cenum_recursion {f : ℕ → ℕ} (hf : Computable f) : ∃ e, haltPhi (f e) = haltPhi e := by
  obtain ⟨c, hc⟩ := Code.fixed_point (f := fun c => ofNat Code (f (encode c)))
    ((Primrec.ofNat Code).to_comp.comp (hf.comp Computable.encode))
  exact ⟨encode c, by simpa [haltPhi] using hc⟩

/-- The recursion theorem with parameters: for a total computable `f` of two arguments there is
a total computable `n` with `φ_{n(y)} = φ_{f(n(y), y)}`. -/
@[book "prop:cenum-parameters"]
theorem cenum_parameters {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ n : ℕ → ℕ, Computable n ∧ ∀ y, haltPhi (n y) = haltPhi (f (n y) y) := by
  have hF : Computable fun p : Code × ℕ => f (encode (Code.curry p.1 p.2.unpair.1)) p.2.unpair.1 :=
    hf.comp (Computable.encode.comp (Code.primrec₂_curry.to_comp.comp Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  obtain ⟨c, hc⟩ := Code.fixed_point₂
    (f := fun c m => haltPhi (f (encode (Code.curry c m.unpair.1)) m.unpair.1) m.unpair.2)
    (haltPhi_partrec hF (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  refine ⟨fun y => encode (Code.curry c y),
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c)
      Computable.id), fun y => funext fun x => ?_⟩
  simp [haltPhi, Code.eval_curry, hc]

/-- A quine: there is `e` with `φ_e(x) = e` for every `x`. -/
@[book "prop:cenum-quine"]
theorem cenum_quine : ∃ e, ∀ x, haltPhi e x = Part.some e := by
  obtain ⟨e, he⟩ := cenum_recursion (f := fun e => encode (Code.const e))
    (Computable.encode.comp Code.primrec_const.to_comp)
  refine ⟨e, fun x => ?_⟩
  rw [← he]
  simp [haltPhi, Code.eval_const]

/-- A decidable set `C` separates disjoint `A` and `B` when `A ⊆ C` and `B ∩ C = ∅`; `A` and `B`
are recursively inseparable when no decidable set separates them. -/
@[book "def:cenum-inseparable"]
def CenumInseparable (A B : Set ℕ) : Prop :=
  ¬∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ A ⊆ C ∧ B ∩ C = ∅

/-- The sets `A = {e : φ_e(e) = 0}` and `B = {e : φ_e(e) = 1}` are c.e., disjoint and recursively
inseparable. -/
@[book "thm:cenum-inseparable"]
theorem cenum_inseparable :
    CenumCE {e | 0 ∈ haltPhi e e} ∧ CenumCE {e | 1 ∈ haltPhi e e} ∧
      {e | 0 ∈ haltPhi e e} ∩ {e | 1 ∈ haltPhi e e} = ∅ ∧
      CenumInseparable {e | 0 ∈ haltPhi e e} {e | 1 ∈ haltPhi e e} := by
  have hv : ∀ v : ℕ, CenumCE {e | v ∈ haltPhi e e} := by
    intro v
    have hd : Primrec₂ fun a b : Option ℕ => decide (a = b) := Primrec.eq.decide
    have := cenum_of_exists (R := fun e k => Code.evaln k (ofNat Code e) e = some v)
      ⟨inferInstance, (hd.comp (Code.primrec_evaln.comp
        ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair Primrec.fst))
        (Primrec.const _)).to_comp⟩
    convert this using 1
    ext e
    exact Code.evaln_complete
  refine ⟨hv 0, hv 1, ?_, ?_⟩
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0 h1
    exact absurd (Part.mem_unique h0 h1) (by decide)
  · rintro ⟨C, ⟨_, hC⟩, hA, hB⟩
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1
      ((Computable.cond hC (Computable.const 1) (Computable.const 0)).partrec))
    by_cases h : encode c ∈ C
    · have h1 : encode c ∈ {e | 1 ∈ haltPhi e e} := by simp [haltPhi, hc, h]
      have : encode c ∈ ({e | 1 ∈ haltPhi e e} ∩ C) := ⟨h1, h⟩
      rw [hB] at this
      exact this
    · have h0 : encode c ∈ {e | 0 ∈ haltPhi e e} := by simp [haltPhi, hc, h]
      exact h (hA h0)

end Math3.F5
