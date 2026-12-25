/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Math3.Core

/-!
# F5 Chapter 6: Indices, the universal function and the halting problem

The statements of Chapter 6 of F5 Computability. Programs are Mathlib's codes
`Nat.Partrec.Code`, and the program with number `e` is `Denumerable.ofNat Code e`, so that
`φ_e = haltPhi e` is the function that this code computes. Functions of several arguments are
read as functions of one argument through Mathlib's pairing `Nat.pair`; the universal function
and the s-m-n theorem are stated for one argument and for `m = n = 1`. A run that halts within
`t` steps is read as Mathlib's `Code.evaln t`, which gives an answer with at most `t` steps of
fuel.

These statements are not stated here: `thm:halt-busy-beaver` and `prop:halt-dovetail`. They have
a reason in the handbook.
-/

namespace Math3.F5

open Nat.Partrec (Code)
open Encodable Denumerable

/-- The function `φ_e` that the program with number `e` computes. -/
def haltPhi (e : ℕ) : ℕ →. ℕ := (ofNat Code e).eval

/-- The domain `W_e = {x : φ_e(x)↓}` of `φ_e`. -/
def haltW (e : ℕ) : Set ℕ := {x | (haltPhi e x).Dom}

/-- The number `e` is an index of `f` when `φ_e = f`. The domain of `φ_e` is `haltW e`. -/
@[book "def:halt-index"]
def HaltIsIndex (e : ℕ) (f : ℕ →. ℕ) : Prop := haltPhi e = f

/-- The padding function: the program `id ∘ P_e`. -/
def haltPad (e : ℕ) : ℕ := encode (Code.comp Code.id (ofNat Code e))

theorem halt_eval_comp (cf cg : Code) (n : ℕ) :
    (Code.comp cf cg).eval n = (cg.eval n).bind cf.eval :=
  rfl

theorem halt_eval_comp_id (c : Code) : (Code.comp Code.id c).eval = c.eval := by
  have h : Code.eval Code.id = Part.some := funext Code.eval_id
  funext n
  rw [halt_eval_comp, h, Part.bind_some_right]

/-- Padding lemma: `pad` is primitive recursive, `φ_{pad(e)} = φ_e` and `pad(e) > e`. -/
@[book "prop:halt-padding"]
theorem halt_padding :
    Primrec haltPad ∧ ∀ e, haltPhi (haltPad e) = haltPhi e ∧ e < haltPad e := by
  refine ⟨Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const Code.id)
    (Primrec.ofNat Code)), fun e => ⟨?_, ?_⟩⟩
  · simp [haltPhi, haltPad, halt_eval_comp_id]
  · have := (Code.encode_lt_comp Code.id (ofNat Code e)).2
    rwa [encode_ofNat] at this

/-- The universal function `Φ(e, x) ≃ φ_e(x)` of one argument. -/
@[book "def:halt-universal"]
def haltUniversal : ℕ × ℕ →. ℕ := fun p => haltPhi p.1 p.2

/-- The universal function is partial computable. -/
@[book "thm:halt-universal"]
theorem haltUniversal_partrec : Partrec haltUniversal :=
  Code.eval_part.comp ((Primrec.ofNat Code).to_comp.comp Computable.fst) Computable.snd

theorem haltPhi_partrec {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Partrec fun a => haltPhi (f a) (g a) :=
  Code.eval_part.comp ((Primrec.ofNat Code).to_comp.comp hf) hg

/-- The s-m-n theorem for `m = n = 1`: there is a primitive recursive `s` with
`φ_{s(e, a)}(y) ≃ φ_e(⟨a, y⟩)`.

Partial: Only the case `m = n = 1` is stated, and the two arguments of `φ_e` are coded by one
pair `⟨a, y⟩`. The case of any `m` and `n`, with `m + n` arguments, is left out. -/
@[book "thm:halt-smn"]
theorem halt_smn :
    ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ ∀ e a y, haltPhi (s e a) y = haltPhi e (Nat.pair a y) :=
  ⟨fun e a => encode (Code.curry (ofNat Code e) a),
    Primrec.encode.comp (Code.primrec₂_curry.comp ((Primrec.ofNat Code).comp Primrec.fst)
      Primrec.snd),
    fun e a y => by simp [haltPhi, Code.eval_curry]⟩

/-- The halting set `K = {e : φ_e(e)↓}`. -/
@[book "def:halt-halting-set"]
def haltK : Set ℕ := {e | (haltPhi e e).Dom}

/-- The halting set for pairs, `K_0 = {⟨e, x⟩ : φ_e(x)↓}`, with Mathlib's pairing `Nat.pair`. -/
def haltK0 : Set ℕ := {n | (haltPhi n.unpair.1 n.unpair.2).Dom}

/-- The halting set `K` is not decidable. -/
@[book "thm:halt-halting"]
theorem halt_halting : ¬ComputablePred (· ∈ haltK) := by
  rintro ⟨_, hc⟩
  have h0 : Partrec fun _ : ℕ => Part.some 0 := (Computable.const 0).partrec
  obtain ⟨c, hc'⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Partrec.cond hc Partrec.none h0))
  have key : ∀ e, (c.eval e).Dom ↔ e ∉ haltK := by
    intro e
    rw [hc']
    by_cases h : e ∈ haltK <;> simp [h]
  have h2 : encode c ∈ haltK ↔ (c.eval (encode c)).Dom := by
    simp [haltK, haltPhi]
  exact iff_not_self (h2.trans (key _))

/-- The halting set for pairs `K_0` is not decidable. -/
@[book "prop:halt-pairs"]
theorem halt_pairs : ¬ComputablePred (· ∈ haltK0) := fun h =>
  halt_halting (ComputablePred.computable_of_manyOneReducible
    ⟨fun e => Nat.pair e e, Primrec₂.natPair.to_comp.comp Computable.id Computable.id,
      fun e => by simp [haltK, haltK0]⟩ h)

/-- No total computable `b` bounds the time of the runs in `K`: there is no computable `b` such
that for every `e ∈ K` the run of `P_e` on `e` halts within `b(e)` steps. -/
@[book "prop:halt-time-bound"]
theorem halt_time_bound :
    ¬∃ b : ℕ → ℕ, Computable b ∧ ∀ e ∈ haltK, (Code.evaln (b e) (ofNat Code e) e).isSome := by
  rintro ⟨b, hb, hbK⟩
  have hd : Computable fun e => (Code.evaln (b e) (ofNat Code e) e).isSome :=
    Primrec.option_isSome.to_comp.comp (Code.primrec_evaln.to_comp.comp
      ((hb.pair (Primrec.ofNat Code).to_comp).pair Computable.id))
  have key : ∀ e, (Code.evaln (b e) (ofNat Code e) e).isSome = true ↔ e ∈ haltK := fun e =>
    ⟨fun h => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩, hbK e⟩
  classical
  refine halt_halting ⟨inferInstance, hd.of_eq fun e => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact key e

/-- The function `ψ(e) ≃ φ_e(e) + 1`. -/
def haltPsi (e : ℕ) : Part ℕ := (haltPhi e e).map (· + 1)

/-- `ψ(e) ≃ φ_e(e) + 1` is partial computable, its domain is `K`, and no total computable `g`
agrees with `ψ` on `K`. -/
@[book "thm:halt-no-extension"]
theorem halt_no_extension :
    Partrec haltPsi ∧ (∀ e, (haltPsi e).Dom ↔ e ∈ haltK) ∧
      ¬∃ g : ℕ → ℕ, Computable g ∧ ∀ e ∈ haltK, g e ∈ haltPsi e := by
  refine ⟨Partrec.map (haltPhi_partrec Computable.id Computable.id)
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).to_comp.to₂, fun e => by
      simp [haltPsi, haltK], ?_⟩
  rintro ⟨g, hg, hgK⟩
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hg)
  have he : haltPhi (encode c) = fun n => Part.some (g n) := by
    funext n
    simp [haltPhi, hc]
  have hK : encode c ∈ haltK := by
    simp [haltK, he]
  have := hgK _ hK
  simp [haltPsi, he] at this

end Math3.F5
