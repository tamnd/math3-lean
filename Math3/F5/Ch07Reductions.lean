/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Math3.F5.Ch06HaltingProblem

/-!
# F5 Chapter 7: Reductions, Rice's theorem and undecidable problems

The statements of Chapter 7 of F5 Computability. Sets of numbers are `Set ℕ`, and the reductions
are Mathlib's `ManyOneReducible` and `OneOneReducible` read on membership. Programs and the
function `φ_e` are those of Chapter 6. An instance of the Post correspondence problem with `k`
dominoes is a function `Fin k → List α × List α`, and a semi-Thue system is a list of rules.

These statements are not stated here: `lem:rice-pcp-run`, `thm:rice-pcp`,
`thm:rice-word-semigroups`, `thm:rice-word-groups`, `thm:rice-tiling`,
`prop:rice-tableau-sentence`, `thm:rice-church` and `thm:rice-mortality`. They have a reason in
the handbook. Of `prop:rice-pcp-unary`, the closing remark that the problem is decidable is not
stated.
-/

namespace Math3.F5

open Nat.Partrec (Code)
open Encodable Denumerable

/-- `A ≤_m B`: a total computable `f` with `x ∈ A ↔ f(x) ∈ B`. The one-one form is
`RiceOneReducible`. -/
@[book "def:rice-many-one"]
def RiceMReducible (A B : Set ℕ) : Prop := ManyOneReducible (· ∈ A) (· ∈ B)

/-- `A ≤_1 B`: an injective many-one reduction. -/
def RiceOneReducible (A B : Set ℕ) : Prop := OneOneReducible (· ∈ A) (· ∈ B)

/-- Reductions are reflexive and transitive, and `A ≤ B` holds exactly when `Aᶜ ≤ Bᶜ`, for `≤_m`
and for `≤_1`. -/
@[book "prop:rice-transitive"]
theorem rice_transitive :
    (∀ A, RiceMReducible A A) ∧
      (∀ A B C, RiceMReducible A B → RiceMReducible B C → RiceMReducible A C) ∧
      (∀ A B, RiceMReducible A B ↔ RiceMReducible Aᶜ Bᶜ) ∧
      (∀ A, RiceOneReducible A A) ∧
      (∀ A B C, RiceOneReducible A B → RiceOneReducible B C → RiceOneReducible A C) ∧
      (∀ A B, RiceOneReducible A B ↔ RiceOneReducible Aᶜ Bᶜ) := by
  refine ⟨fun A => manyOneReducible_refl _, fun A B C => ManyOneReducible.trans,
    fun A B => ⟨?_, ?_⟩, fun A => oneOneReducible_refl _, fun A B C => OneOneReducible.trans,
    fun A B => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun a => not_congr (h a)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun a => not_iff_not.1 (h a)⟩
  · rintro ⟨f, hf, hi, h⟩
    exact ⟨f, hf, hi, fun a => not_congr (h a)⟩
  · rintro ⟨f, hf, hi, h⟩
    exact ⟨f, hf, hi, fun a => not_iff_not.1 (h a)⟩

/-- If `A ≤_m B` and `B` is decidable, then `A` is decidable. -/
@[book "prop:rice-down"]
theorem rice_down {A B : Set ℕ} (h : RiceMReducible A B) (hB : ComputablePred (· ∈ B)) :
    ComputablePred (· ∈ A) :=
  ComputablePred.computable_of_manyOneReducible h hB

/-- A form of the s-m-n theorem: for a partial computable `g(e, y)` there is an injective
primitive recursive `s` with `φ_{s(e)}(y) ≃ g(e, y)`. -/
theorem rice_smn {g : ℕ → ℕ →. ℕ} (hg : Partrec₂ g) :
    ∃ s : ℕ → ℕ, Primrec s ∧ Function.Injective s ∧ ∀ e y, haltPhi (s e) y = g e y := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1
    (hg.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)))
  refine ⟨fun e => encode (Code.curry c e),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id),
    fun e e' h => (Code.curry_inj (encode_injective h)).2, fun e y => ?_⟩
  simp [haltPhi, Code.eval_curry, hc]

/-- `K ≤_1 K_0` and `K_0 ≤_1 K`. -/
@[book "prop:rice-k-k0"]
theorem rice_k_k0 : RiceOneReducible haltK haltK0 ∧ RiceOneReducible haltK0 haltK := by
  refine ⟨⟨fun e => Nat.pair e e, Primrec₂.natPair.to_comp.comp Computable.id Computable.id,
    fun e e' h => (Nat.pair_eq_pair.1 h).1, fun e => by simp [haltK, haltK0]⟩, ?_⟩
  obtain ⟨s, hs, hi, he⟩ := rice_smn (g := fun n _ => haltPhi n.unpair.1 n.unpair.2)
    (haltPhi_partrec ((Computable.fst.comp Computable.unpair).comp Computable.fst)
      ((Computable.snd.comp Computable.unpair).comp Computable.fst))
  exact ⟨s, hs.to_comp, hi, fun n => by simp [haltK, haltK0, he]⟩

/-- The set `Tot = {e : φ_e is total}`. -/
def riceTot : Set ℕ := {e | ∀ x, (haltPhi e x).Dom}

/-- `K ≤_1 Tot`, so `Tot` is not decidable. -/
@[book "prop:rice-totality"]
theorem rice_totality : RiceOneReducible haltK riceTot ∧ ¬ComputablePred (· ∈ riceTot) := by
  obtain ⟨s, hs, hi, he⟩ := rice_smn (g := fun e _ => haltPhi e e)
    (haltPhi_partrec Computable.fst Computable.fst)
  have h : RiceOneReducible haltK riceTot :=
    ⟨s, hs.to_comp, hi, fun e => by simp [haltK, riceTot, he]⟩
  exact ⟨h, fun hT => halt_halting (rice_down (OneOneReducible.to_many_one h) hT)⟩

/-- The set `Eq = {⟨a, b⟩ : φ_a = φ_b}`, with Mathlib's pairing `Nat.pair`. -/
def riceEq : Set ℕ := {n | haltPhi n.unpair.1 = haltPhi n.unpair.2}

theorem rice_map_const_eq_some (P : Part ℕ) : P.map (fun _ => 0) = Part.some 0 ↔ P.Dom := by
  simp [Part.eq_some_iff, Part.dom_iff_mem]

/-- `K ≤_1 Eq`, so `Eq` is not decidable. -/
@[book "prop:rice-equivalence"]
theorem rice_equivalence : RiceOneReducible haltK riceEq ∧ ¬ComputablePred (· ∈ riceEq) := by
  obtain ⟨s, hs, hi, he⟩ := rice_smn (g := fun e _ => (haltPhi e e).map fun _ => 0)
    (Partrec.map (haltPhi_partrec Computable.fst Computable.fst) (Computable.const 0))
  obtain ⟨z, hz⟩ := Code.exists_code.1 (Partrec.nat_iff.1
    ((Computable.const 0).partrec : Partrec fun _ : ℕ => Part.some 0))
  have hz' : haltPhi (encode z) = fun _ => Part.some 0 :=
    (congrArg Code.eval (Denumerable.ofNat_encode z)).trans hz
  have h : RiceOneReducible haltK riceEq := by
    refine ⟨fun e => Nat.pair (s e) (encode z),
      (Primrec₂.natPair.comp hs (Primrec.const _)).to_comp,
      fun e e' h => hi (Nat.pair_eq_pair.1 h).1, fun e => ?_⟩
    change (haltPhi e e).Dom ↔ haltPhi (Nat.pair (s e) (encode z)).unpair.1 =
      haltPhi (Nat.pair (s e) (encode z)).unpair.2
    simp only [Nat.unpair_pair, hz']
    constructor
    · intro hd
      funext y
      rw [he]
      exact (rice_map_const_eq_some _).2 hd
    · intro h
      have := congrFun h 0
      rw [he] at this
      exact (rice_map_const_eq_some _).1 this
  exact ⟨h, fun hE => halt_halting (rice_down (OneOneReducible.to_many_one h) hE)⟩

/-- `A` is an index set: `a ∈ A` and `φ_a = φ_b` give `b ∈ A`. It is trivial when it is `∅` or
`ℕ`. -/
@[book "def:rice-index-set"]
def RiceIndexSet (A : Set ℕ) : Prop := ∀ a b, a ∈ A → haltPhi a = haltPhi b → b ∈ A

theorem riceIndexSet_compl {A : Set ℕ} (hA : RiceIndexSet A) : RiceIndexSet Aᶜ :=
  fun a b ha hab hb => ha (hA b a hb hab.symm)

/-- The main step of Rice's theorem: if `A` is an index set, `a ∈ A`, and an index `b` of the
empty function is not in `A`, then `K ≤_1 A`. -/
theorem rice_step {A : Set ℕ} (hA : RiceIndexSet A) {a b : ℕ} (ha : a ∈ A) (hb : b ∉ A)
    (hb' : haltPhi b = fun _ => Part.none) : RiceOneReducible haltK A := by
  obtain ⟨s, hs, hi, he⟩ := rice_smn (g := fun e y => (haltPhi e e).bind fun _ => haltPhi a y)
    (Partrec.bind (haltPhi_partrec Computable.fst Computable.fst)
      (haltPhi_partrec (Computable.const a) (Computable.snd.comp Computable.fst)))
  refine ⟨s, hs.to_comp, hi, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
    refine hA a (s e) ha (funext fun y => ?_)
    rw [he, Part.eq_some_iff.2 hx, Part.bind_some]
  · by_contra hK
    refine hb (hA (s e) b h (funext fun y => ?_))
    rw [he, hb', Part.eq_none_iff'.2 hK, Part.bind_none]

/-- Rice's theorem: a decidable index set is trivial; more precisely, if `A` is an index set with
`∅ ≠ A ≠ ℕ`, then `K ≤_1 A` or `K ≤_1 ℕ ∖ A`. -/
@[book "thm:rice-rice"]
theorem rice_rice {A : Set ℕ} (hA : RiceIndexSet A) :
    (A ≠ ∅ → A ≠ Set.univ → RiceOneReducible haltK A ∨ RiceOneReducible haltK Aᶜ) ∧
      (ComputablePred (· ∈ A) → A = ∅ ∨ A = Set.univ) := by
  have main : A ≠ ∅ → A ≠ Set.univ → RiceOneReducible haltK A ∨ RiceOneReducible haltK Aᶜ := by
    intro h0 hU
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 h0
    obtain ⟨a', ha'⟩ : ∃ a', a' ∉ A := by
      by_contra h
      exact hU (Set.eq_univ_of_forall fun x => not_not.1 fun hx => h ⟨x, hx⟩)
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1
      (Partrec.none : Partrec fun _ : ℕ => (Part.none : Part ℕ)))
    have hb' : haltPhi (encode c) = fun _ => Part.none :=
      (congrArg Code.eval (Denumerable.ofNat_encode c)).trans hc
    by_cases hb : encode c ∈ A
    · exact Or.inr (rice_step (riceIndexSet_compl hA) ha' (not_not.2 hb) hb')
    · exact Or.inl (rice_step hA ha hb hb')
  refine ⟨main, fun hd => ?_⟩
  by_contra h
  rcases main (fun h0 => h (Or.inl h0)) (fun h1 => h (Or.inr h1)) with h' | h'
  · exact halt_halting (rice_down (OneOneReducible.to_many_one h') hd)
  · exact halt_halting (rice_down (OneOneReducible.to_many_one h') hd.not)

/-- A match of an instance `D` of `k` dominoes: a nonempty list `i_1, …, i_n` of dominoes with
`t_{i_1} ⋯ t_{i_n} = b_{i_1} ⋯ b_{i_n}`. -/
def RicePCPMatch {α : Type*} {k : ℕ} (D : Fin k → List α × List α) (m : List (Fin k)) : Prop :=
  m ≠ [] ∧ (m.map fun i => (D i).1).flatten = (m.map fun i => (D i).2).flatten

/-- The Post correspondence problem: the instance `D` has a match. The modified problem asks for
a match that starts with the first domino, `RiceMPCP`. -/
@[book "def:rice-pcp"]
def RicePCP {α : Type*} {k : ℕ} (D : Fin k → List α × List α) : Prop := ∃ m, RicePCPMatch D m

/-- The modified Post correspondence problem: a match with `i_1 = 1`, the first domino. -/
def RiceMPCP {α : Type*} {k : ℕ} (D : Fin k → List α × List α) : Prop :=
  ∃ m, RicePCPMatch D m ∧ ∀ i ∈ m.head?, (i : ℕ) = 0

theorem rice_unit_list_eq (l₁ l₂ : List Unit) : l₁ = l₂ ↔ l₁.length = l₂.length :=
  ⟨fun h => h ▸ rfl, fun h => List.ext_getElem h fun _ _ _ => Subsingleton.elim _ _⟩

theorem rice_sum_lt {ι : Type*} {f g : ι → ℕ} (h : ∀ i, f i < g i) :
    ∀ m : List ι, m ≠ [] → (m.map f).sum < (m.map g).sum
  | [], hm => absurd rfl hm
  | a :: t, _ => by
    by_cases ht : t = []
    · subst ht
      simpa using h a
    · have := rice_sum_lt h t ht
      simp only [List.map_cons, List.sum_cons]
      have := h a
      omega

/-- The Post correspondence problem over one letter: the dominoes `a^{p_i}/a^{q_i}` have a match
exactly when `p_i = q_i` for some `i`, or `p_i > q_i` and `p_j < q_j` for some `i` and `j`.

Partial: The last sentence, that the problem over one letter is decidable, is left out. It
follows from the statement, since the condition is a finite check on the dominoes. -/
@[book "prop:rice-pcp-unary"]
theorem rice_pcp_unary {k : ℕ} (p q : Fin k → ℕ) :
    RicePCP (fun i => (List.replicate (p i) (), List.replicate (q i) ())) ↔
      (∃ i, p i = q i) ∨ ∃ i j, q i < p i ∧ p j < q j := by
  have key : ∀ m : List (Fin k), RicePCPMatch
      (fun i => (List.replicate (p i) (), List.replicate (q i) ())) m ↔
        m ≠ [] ∧ (m.map p).sum = (m.map q).sum := by
    intro m
    simp [RicePCPMatch, rice_unit_list_eq, List.length_flatten, Function.comp_def]
  simp only [RicePCP, key]
  constructor
  · rintro ⟨m, hm, hs⟩
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    by_cases hlt : ∃ i, q i < p i
    · obtain ⟨i, hi⟩ := hlt
      have hge : ∀ j, q j < p j := fun j => lt_of_le_of_ne (h2 i j hi) (Ne.symm (h1 j))
      exact absurd hs (rice_sum_lt hge m hm).ne'
    · push Not at hlt
      have hle : ∀ j, p j < q j := fun j => lt_of_le_of_ne (hlt j) (h1 j)
      exact absurd hs (rice_sum_lt hle m hm).ne
  · rintro (⟨i, hi⟩ | ⟨i, j, hi, hj⟩)
    · exact ⟨[i], by simp, by simp [hi]⟩
    · refine ⟨List.replicate (q j - p j) i ++ List.replicate (p i - q i) j, ?_, ?_⟩
      · simp only [ne_eq, List.append_eq_nil_iff, List.replicate_eq_nil_iff, not_and]
        omega
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hj.le
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hi.le
        simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
          smul_eq_mul, ha, hb, Nat.add_sub_cancel_left]
        ring

/-- One step of a semi-Thue system with rules `R`: `x u y` rewrites to `x v y` for a rule
`u → v`. -/
def RiceThueStep {α : Type*} (R : List (List α × List α)) (w w' : List α) : Prop :=
  ∃ x y, ∃ r ∈ R, w = x ++ r.1 ++ y ∧ w' = x ++ r.2 ++ y

/-- `x ⇒* y`: `y` comes from `x` by finitely many steps of the semi-Thue system. -/
def RiceThueDerives {α : Type*} (R : List (List α × List α)) : List α → List α → Prop :=
  Relation.ReflTransGen (RiceThueStep R)

/-- Equivalence `x ∼ y` in the Thue system with rules `R`: a chain of steps, each by a rule or by
a rule turned round. The word problem asks, for `R`, `x` and `y`, whether `x ∼ y`. -/
@[book "def:rice-thue-system"]
def RiceThueEquiv {α : Type*} (R : List (List α × List α)) : List α → List α → Prop :=
  Relation.EqvGen (RiceThueStep R)

end Math3.F5
