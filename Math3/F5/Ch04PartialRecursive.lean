/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Order.WellFounded
import Math3.Core

/-!
# F5 Chapter 4: Partial recursive functions

The statements of Chapter 4 of F5 Computability. A partial function of `k` arguments is a
function `(Fin k → ℕ) →. ℕ`, with the last argument put at the end by `Fin.snoc`. The partial
recursive functions are Mathlib's `Nat.Partrec'`, read on vectors, and minimization is Mathlib's
`Nat.rfind`. The search of `prop:murec-one-mu` is stated for functions of one argument, which
are partial computable in Mathlib's sense `Partrec`.

These statements are not stated here: `thm:murec-recursive-computable`, `lem:murec-set`,
`thm:murec-step-primitive`, `def:murec-t-predicate`, `thm:murec-normal-form`,
`thm:murec-equivalence`, `prop:murec-strings` and `def:murec-church-turing`. They have a reason
in the handbook. Of `prop:murec-one-mu`, the closing remark on total functions is not stated.
-/

namespace Math3.F5

open Nat.Partrec (Code)

/-- The minimization `μy [f(x, y) = 0]`: the least `y` with `f(x, y) = 0` such that `f(x, z)`
is defined for every `z < y`. -/
@[book "def:murec-minimization"]
def murecMu {k : ℕ} (f : (Fin (k + 1) → ℕ) →. ℕ) : (Fin k → ℕ) →. ℕ := fun x =>
  Nat.rfind fun y => (f (Fin.snoc (α := fun _ => ℕ) x y)).map fun z => decide (z = 0)

/-- The composite `g ∘ (f_1, …, f_l)` of partial functions: defined when every `f_i(x)` is
defined and `g` is defined at their values. -/
def murecComp {k l : ℕ} (g : (Fin l → ℕ) →. ℕ) (f : Fin l → (Fin k → ℕ) →. ℕ) :
    (Fin k → ℕ) →. ℕ := fun x =>
  Part.assert (∀ i, (f i x).Dom) fun h => g fun i => (f i x).get (h i)

/-- The recursion `h = Rec(f, g)` of partial functions, as a function `h(x, y)` of `x` and `y`:
`h(x, 0) = f(x)` and `h(x, z + 1) = g(x, z, h(x, z))`, defined only when `h(x, z)` is. -/
def murecRec {k : ℕ} (f : (Fin k → ℕ) →. ℕ) (g : (Fin (k + 2) → ℕ) →. ℕ) (x : Fin k → ℕ) :
    ℕ → Part ℕ
  | 0 => f x
  | z + 1 => (murecRec f g x z).bind fun w =>
      g (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) x z) w)

/-- The domain of the recursion: `h(x, y)` is defined exactly when `f(x)` is defined and
`g(x, z, h(x, z))` is defined for every `z < y`. -/
theorem murecRec_dom {k : ℕ} (f : (Fin k → ℕ) →. ℕ) (g : (Fin (k + 2) → ℕ) →. ℕ)
    (x : Fin k → ℕ) (y : ℕ) :
    (murecRec f g x y).Dom ↔ (f x).Dom ∧ ∀ z < y, ∃ hz : (murecRec f g x z).Dom,
      (g (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) x z)
        ((murecRec f g x z).get hz))).Dom := by
  induction y with
  | zero =>
    rw [murecRec]
    exact ⟨fun h => ⟨h, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, fun h => h.1⟩
  | succ y ih =>
    rw [murecRec, Part.bind_dom]
    constructor
    · rintro ⟨hy, hg⟩
      refine ⟨(ih.1 hy).1, fun z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hz with hz | rfl
      · exact (ih.1 hy).2 z hz
      · exact ⟨hy, hg⟩
    · rintro ⟨-, h⟩
      exact h y (Nat.lt_succ_self y)

/-- The domains of the rules: part 1 for composition, part 2 for recursion and part 3 for
minimization. In part 2 the domain of `h(x, ·)` is an initial segment of `ℕ`: if `h(x, y)` is
defined, so is `h(x, z)` for every `z ≤ y`. -/
@[book "prop:murec-composition-partial"]
theorem murec_composition_partial :
    (∀ {k l : ℕ} (g : (Fin l → ℕ) →. ℕ) (f : Fin l → (Fin k → ℕ) →. ℕ) (x : Fin k → ℕ),
      (murecComp g f x).Dom ↔ ∃ h : ∀ i, (f i x).Dom, (g fun i => (f i x).get (h i)).Dom) ∧
    (∀ {k : ℕ} (f : (Fin k → ℕ) →. ℕ) (g : (Fin (k + 2) → ℕ) →. ℕ) (x : Fin k → ℕ) (y : ℕ),
      ((murecRec f g x y).Dom ↔ (f x).Dom ∧ ∀ z < y, ∃ hz : (murecRec f g x z).Dom,
        (g (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) x z)
          ((murecRec f g x z).get hz))).Dom) ∧
      ((murecRec f g x y).Dom → ∀ z ≤ y, (murecRec f g x z).Dom)) ∧
    (∀ {k : ℕ} (f : (Fin (k + 1) → ℕ) →. ℕ) (x : Fin k → ℕ),
      (murecMu f x).Dom ↔ ∃ y, 0 ∈ f (Fin.snoc (α := fun _ => ℕ) x y) ∧
        ∀ z < y, (f (Fin.snoc (α := fun _ => ℕ) x z)).Dom) := by
  refine ⟨fun g f x => Iff.rfl, fun f g x y => ⟨murecRec_dom f g x y, fun h z hz => ?_⟩,
    fun f x => ?_⟩
  · rcases hz.lt_or_eq with hz | rfl
    · exact (((murecRec_dom f g x y).1 h).2 z hz).1
    · exact h
  · unfold murecMu
    refine Nat.rfind_dom.trans ?_
    exact exists_congr fun y => and_congr (by simp)
      ⟨fun h z hz => h hz, fun h z hz => h z hz⟩

/-- The partial recursive functions of `k` arguments: Mathlib's `Nat.Partrec'`, the smallest
class with the initial functions that is closed under composition, primitive recursion and
minimization, read on vectors. -/
@[book "def:murec-partial-recursive"]
def MurecPartialRecursive {k : ℕ} (f : (Fin k → ℕ) →. ℕ) : Prop :=
  Nat.Partrec' fun v : List.Vector ℕ k => f v.get

/-- A total recursive function is a partial recursive function that is total. A predicate is
recursive when its indicator function is total recursive, `MurecRecursivePred`. -/
@[book "def:murec-total-recursive"]
def MurecTotalRecursive {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  MurecPartialRecursive fun x => Part.some (f x)

/-- A recursive predicate: its indicator function is total recursive. -/
def MurecRecursivePred {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P] : Prop :=
  MurecTotalRecursive fun x => if P x then 1 else 0

/-- The inverse `f⁻¹(y) = μx [f(x) = y]` of `f : ℕ → ℕ`. -/
def murecInv (f : ℕ → ℕ) (y : ℕ) : Part ℕ := Nat.rfind fun x => Part.some (decide (f x = y))

/-- The test `∃ x < n, f(x) = y`, by recursion on `n`. -/
def murecRangeTest (f : ℕ → ℕ) (y : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => murecRangeTest f y n || decide (f n = y)

theorem murecRangeTest_iff (f : ℕ → ℕ) (y n : ℕ) :
    murecRangeTest f y n = true ↔ ∃ x < n, f x = y := by
  induction n with
  | zero => simp [murecRangeTest]
  | succ n ih =>
    simp only [murecRangeTest, Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨x, hx, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      · exact Or.inl ⟨x, hx, h⟩
      · exact Or.inr h

theorem murecRangeTest_eq_rec (f : ℕ → ℕ) (y n : ℕ) :
    murecRangeTest f y n =
      Nat.rec (motive := fun _ => Bool) false (fun x acc => acc || decide (f x = y)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [murecRangeTest, ih]

theorem murec_mem_range_iff {f : ℕ → ℕ} (hm : StrictMono f) (y : ℕ) :
    y ∈ Set.range f ↔ murecRangeTest f y (y + 1) = true := by
  rw [murecRangeTest_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, Nat.lt_succ_of_le hm.le_apply, rfl⟩
  · rintro ⟨x, -, h⟩
    exact ⟨x, h⟩

/-- Let `f` be total recursive and strictly increasing. Then `f⁻¹(y) = μx [f(x) = y]` is partial
recursive, defined exactly on the range of `f`, with `f(f⁻¹(y)) = y` there; the range of `f` is
recursive, and primitive recursive when `f` is. -/
@[book "prop:murec-inverse"]
theorem murec_inverse {f : ℕ → ℕ} (hf : Computable f) (hm : StrictMono f) :
    (Partrec (murecInv f) ∧ (∀ y, (murecInv f y).Dom ↔ y ∈ Set.range f) ∧
      ∀ y, ∀ x ∈ murecInv f y, f x = y) ∧
    ComputablePred (· ∈ Set.range f) ∧ (Primrec f → PrimrecPred (· ∈ Set.range f)) := by
  have heq : Primrec₂ fun a b : ℕ => decide (a = b) := Primrec.eq.decide
  refine ⟨⟨Partrec.rfind (heq.to_comp.comp (hf.comp Computable.snd) Computable.fst).partrec,
    fun y => ?_, fun y x hx => ?_⟩, ?_, fun hp => ?_⟩
  · rw [murecInv]
    refine Nat.rfind_dom.trans ?_
    constructor
    · rintro ⟨n, hn, -⟩
      exact ⟨n, of_decide_eq_true (Part.mem_some_iff.1 hn).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Part.mem_some_iff.2 (decide_eq_true hn).symm, fun _ => trivial⟩
  · exact of_decide_eq_true (Part.mem_some_iff.1 (Nat.rfind_spec hx)).symm
  · have hh : Computable₂ fun (y : ℕ) (p : ℕ × Bool) => p.2 || decide (f p.1 = y) :=
      Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
        (heq.to_comp.comp (hf.comp (Computable.fst.comp Computable.snd)) Computable.fst)
    have hd : Computable fun y : ℕ => murecRangeTest f y (y + 1) :=
      (Computable.nat_rec Computable.succ (Computable.const false) hh).of_eq fun y =>
        (murecRangeTest_eq_rec f y (y + 1)).symm
    classical
    refine ⟨inferInstance, hd.of_eq fun y => ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (murec_mem_range_iff hm y).symm
  · have hh : Primrec₂ fun (y : ℕ) (p : ℕ × Bool) => p.2 || decide (f p.1 = y) :=
      Primrec.or.comp (Primrec.snd.comp Primrec.snd)
        (heq.comp (hp.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
    have hd : Primrec fun y : ℕ => murecRangeTest f y (y + 1) :=
      ((Primrec.nat_rec (Primrec.const false) hh).comp Primrec.id Primrec.succ).of_eq fun y =>
        (murecRangeTest_eq_rec f y (y + 1)).symm
    classical
    refine ⟨inferInstance, hd.of_eq fun y => ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (murec_mem_range_iff hm y).symm

/-- The test `g(x, s)` of `prop:murec-one-mu` for the code `c`: `0` when the run of `c` on `x`
gives `s.2` within `s.1` steps, else `1`. -/
def murecOneMuTest (c : Code) (x s : ℕ) : ℕ :=
  bif decide (Code.evaln s.unpair.1 c x = some s.unpair.2) then 0 else 1

theorem murecOneMuTest_eq_zero (c : Code) (x s : ℕ) :
    murecOneMuTest c x s = 0 ↔ Code.evaln s.unpair.1 c x = some s.unpair.2 := by
  unfold murecOneMuTest
  by_cases h : Code.evaln s.unpair.1 c x = some s.unpair.2 <;> simp [h]

/-- One search suffices: every partial computable `f : ℕ →. ℕ` is `f(x) ≃ u(μs [g(x, s) = 0])`
for primitive recursive `g` and `u`. -/
@[book "prop:murec-one-mu"]
theorem murec_one_mu {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ g : ℕ → ℕ → ℕ, ∃ u : ℕ → ℕ, Primrec₂ g ∧ Primrec u ∧
      ∀ x, f x = (Nat.rfind fun s => Part.some (decide (g x s = 0))).map u := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  have hd : Primrec₂ fun a b : Option ℕ => decide (a = b) := Primrec.eq.decide
  refine ⟨murecOneMuTest c, fun s => s.unpair.2, ?_, Primrec.snd.comp Primrec.unpair, fun x => ?_⟩
  · have : Primrec fun p : ℕ × ℕ => murecOneMuTest c p.1 p.2 :=
      Primrec.cond (hd.comp (Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          Primrec.fst)) (Primrec.option_some.comp (Primrec.snd.comp
            (Primrec.unpair.comp Primrec.snd)))) (Primrec.const 0) (Primrec.const 1)
    exact this
  · ext y
    rw [Part.mem_map_iff]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 hy
      have hp : decide (murecOneMuTest c x (Nat.pair k y) = 0) = true := by
        rw [decide_eq_true_iff, murecOneMuTest_eq_zero, Nat.unpair_pair]
        exact Option.mem_def.1 hk
      obtain ⟨s, hs, -⟩ := Nat.rfind_min' (p := fun s => decide (murecOneMuTest c x s = 0)) hp
      have h := (murecOneMuTest_eq_zero c x s).1
        (of_decide_eq_true (Part.mem_some_iff.1 (Nat.rfind_spec hs)).symm)
      exact ⟨s, hs, Part.mem_unique (Code.evaln_sound h) hy⟩
    · rintro ⟨s, hs, rfl⟩
      have h := (murecOneMuTest_eq_zero c x s).1
        (of_decide_eq_true (Part.mem_some_iff.1 (Nat.rfind_spec hs)).symm)
      exact Code.evaln_sound h

end Math3.F5
