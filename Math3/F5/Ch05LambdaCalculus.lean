/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.PFun
import Mathlib.Logic.Relation
import Math3.Core

/-!
# F5 Chapter 5: The λ-calculus

The statements of Chapter 5 of F5 Computability. The λ-terms with named variables are
`LcalcTerm`, with the variables `ℕ`. The book treats α-equivalent terms as equal and reads them
as trees of de Bruijn indices; these are `LcalcDB`, and β-reduction is stated on them, with the
substitution `LcalcDB.subst` that needs no renaming. The terms of combinatory logic are
`LcalcCL`, with the weak steps of `S` and `K`.

These statements are not stated here: `prop:lcalc-substitution`, `thm:lcalc-church-rosser`,
`thm:lcalc-unique-normal-form`, `thm:lcalc-standardization`, `prop:lcalc-arithmetic`,
`prop:lcalc-predecessor`, `lem:lcalc-head`, `prop:lcalc-recursive-definable` and
`thm:lcalc-equivalence`. They have a reason in the handbook. Of `prop:lcalc-y-combinator`,
the claim that `Y g` does not reduce to `g (Y g)` is not stated.
-/

namespace Math3.F5

/-- The λ-terms over the variables `ℕ`: a variable, an application `(M N)`, or an abstraction
`(λx. M)`. -/
@[book "def:lcalc-term"]
inductive LcalcTerm
  | var (x : ℕ)
  | app (M N : LcalcTerm)
  | lam (x : ℕ) (M : LcalcTerm)
  deriving DecidableEq

/-- The free variables `FV(M)` of a named term. -/
def LcalcTerm.fv : LcalcTerm → Finset ℕ
  | var x => {x}
  | app M N => M.fv ∪ N.fv
  | lam x M => M.fv.erase x

/-- The λ-terms up to α-equivalence, as trees of de Bruijn indices: `var n` is bound by the
`n`-th `λ` above it. -/
inductive LcalcDB
  | var (n : ℕ)
  | app (M N : LcalcDB)
  | lam (M : LcalcDB)
  deriving DecidableEq

namespace LcalcDB

/-- Lift the free indices `≥ c` by one, for a term moved under one more `λ`. -/
def lift (c : ℕ) : LcalcDB → LcalcDB
  | var n => if n < c then var n else var (n + 1)
  | app M N => app (lift c M) (lift c N)
  | lam M => lam (lift (c + 1) M)

/-- Put `N` for the index `j` and lower the free indices above `j` by one: the contractum of the
redex `(λ M) N` is `subst 0 N M`. -/
def subst (j : ℕ) (N : LcalcDB) : LcalcDB → LcalcDB
  | var n => if n = j then N else if j < n then var (n - 1) else var n
  | app M M' => app (subst j N M) (subst j N M')
  | lam M => lam (subst (j + 1) (lift 0 N) M)

theorem subst_lift (M N : LcalcDB) (c : ℕ) : subst c N (lift c M) = M := by
  induction M generalizing c N with
  | var n =>
    by_cases h : n < c
    · simp [lift, subst, h, Nat.ne_of_lt h, Nat.not_lt_of_gt h]
    · have h1 : n + 1 ≠ c := by omega
      have h2 : c < n + 1 := by omega
      simp [lift, subst, h, h1, h2]
  | app M M' ihM ihM' => simp [lift, subst, ihM, ihM']
  | lam M ih => simp [lift, subst, ih]

/-- One β-step `P →_β Q`: one redex `(λ M) N` in `P` is replaced by its contractum. -/
@[book "def:lcalc-beta"]
inductive Step : LcalcDB → LcalcDB → Prop
  | beta (M N : LcalcDB) : Step (app (lam M) N) (subst 0 N M)
  | appL {M M' : LcalcDB} (N : LcalcDB) : Step M M' → Step (app M N) (app M' N)
  | appR (M : LcalcDB) {N N' : LcalcDB} : Step N N' → Step (app M N) (app M N')
  | lam {M M' : LcalcDB} : Step M M' → Step (lam M) (lam M')

/-- β-reduction `P ↠_β Q`: the reflexive and transitive closure of `→_β`. -/
@[book "def:lcalc-beta"]
def Reduces : LcalcDB → LcalcDB → Prop := Relation.ReflTransGen Step

/-- β-conversion `P =_β Q`: the least equivalence relation that contains `→_β`. -/
@[book "def:lcalc-beta"]
def Conv : LcalcDB → LcalcDB → Prop := Relation.EqvGen Step

/-- A term is in β-normal form when it contains no redex. -/
@[book "def:lcalc-normal-form"]
def IsNormal : LcalcDB → Prop
  | var _ => True
  | app (lam _) _ => False
  | app M N => IsNormal M ∧ IsNormal N
  | lam M => IsNormal M

/-- `M` has the normal form `N`: `M ↠_β N` and `N` is in β-normal form. -/
@[book "def:lcalc-normal-form"]
def HasNormalForm (M N : LcalcDB) : Prop := Reduces M N ∧ IsNormal N

/-- The term `f^n x`, with `f` the index `1` and `x` the index `0`. -/
def iter : ℕ → LcalcDB
  | 0 => var 0
  | n + 1 => app (var 1) (iter n)

/-- The Church numeral `c_n = λf x. f^n x`. -/
@[book "def:lcalc-church-numeral"]
def church (n : ℕ) : LcalcDB := lam (lam (iter n))

/-- The term is closed when each index `n` sits under more than `n` abstractions, counting from
the depth `d`. -/
def ClosedAt : ℕ → LcalcDB → Prop
  | d, var n => n < d
  | d, app M N => ClosedAt d M ∧ ClosedAt d N
  | d, lam M => ClosedAt (d + 1) M

/-- `F c_{n_1} ⋯ c_{n_k}`. -/
def applyNumerals {k : ℕ} (F : LcalcDB) (n : Fin k → ℕ) : LcalcDB :=
  (List.ofFn fun i => church (n i)).foldl app F

end LcalcDB

open LcalcDB

/-- A partial function `f : ℕ^k ⇀ ℕ` is λ-definable when a closed term `F` has
`F c_n =_β c_m` if `f(n) = m`, and `F c_n` has no β-normal form if `f(n)` is undefined. -/
@[book "def:lcalc-definable"]
def LcalcDefinable {k : ℕ} (f : (Fin k → ℕ) →. ℕ) : Prop :=
  ∃ F : LcalcDB, ClosedAt 0 F ∧ ∀ n : Fin k → ℕ,
    (∀ m ∈ f n, Conv (applyNumerals F n) (church m)) ∧
      (¬(f n).Dom → ∀ N, ¬HasNormalForm (applyNumerals F n) N)

/-- The body `λx. f (x x)` of `Y`, with `f` free. -/
def lcalcYHalf : LcalcDB := lam (app (var 1) (app (var 0) (var 0)))

/-- `Y = λf. (λx. f (x x)) (λx. f (x x))`. -/
def lcalcY : LcalcDB := lam (app lcalcYHalf lcalcYHalf)

/-- The fixed point theorem: for every term `F`, `X = Y F` has `F X =_β X`. -/
@[book "thm:lcalc-fixed-point"]
theorem lcalc_fixed_point (F : LcalcDB) : Conv (app F (app lcalcY F)) (app lcalcY F) := by
  set W := lam (app (lift 0 F) (app (var 0) (var 0)))
  have h1 : Step (app lcalcY F) (app W W) := Step.beta _ _
  have h2 : Step (app W W) (app F (app W W)) := by
    have := Step.beta (app (lift 0 F) (app (var 0) (var 0))) W
    have e : subst 0 W (app (lift 0 F) (app (var 0) (var 0))) = app F (app W W) := by
      simp [subst, subst_lift]
    rwa [e] at this
  have h3 : Step (app F (app lcalcY F)) (app F (app W W)) := Step.appR F h1
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
      (Relation.EqvGen.rel _ _ h2)))

/-- `A = λx f. f (x x f)`. -/
def lcalcTuringA : LcalcDB := lam (lam (app (var 0) (app (app (var 1) (var 1)) (var 0))))

/-- Turing's term `Θ = A A`. -/
def lcalcTheta : LcalcDB := app lcalcTuringA lcalcTuringA

/-- Two fixed point combinators: `Y F =_β F (Y F)` for every term `F`, and `Θ F ↠_β F (Θ F)` in
two steps, for every term `F`.

Partial: That `Y g` does not reduce to `g (Y g)` for a variable `g` is left out. -/
@[book "prop:lcalc-y-combinator"]
theorem lcalc_y_combinator :
    (∀ F, Conv (app F (app lcalcY F)) (app lcalcY F)) ∧
      ∀ F, ∃ M, Step (app lcalcTheta F) M ∧ Step M (app F (app lcalcTheta F)) := by
  refine ⟨lcalc_fixed_point, fun F => ?_⟩
  refine ⟨app (lam (app (var 0) (app lcalcTheta (var 0)))) F, Step.appL F (Step.beta _ _), ?_⟩
  exact Step.beta _ _

/-- The terms of combinatory logic: variables, `S`, `K` and applications. -/
inductive LcalcCL
  | var (x : ℕ)
  | S
  | K
  | app (c d : LcalcCL)
  deriving DecidableEq

namespace LcalcCL

/-- The variable `x` occurs in `c`. -/
def occurs (x : ℕ) : LcalcCL → Bool
  | var y => y == x
  | S => false
  | K => false
  | app c d => occurs x c || occurs x d

/-- The substitution `c[a/x]`. -/
def subst (a : LcalcCL) (x : ℕ) : LcalcCL → LcalcCL
  | var y => if y = x then a else var y
  | S => S
  | K => K
  | app c d => app (subst a x c) (subst a x d)

/-- The weak steps: `K c d → c`, `S c d e → c e (d e)`, inside any application. -/
inductive WeakStep : LcalcCL → LcalcCL → Prop
  | k (c d : LcalcCL) : WeakStep (app (app K c) d) c
  | s (c d e : LcalcCL) : WeakStep (app (app (app S c) d) e) (app (app c e) (app d e))
  | appL {c c' : LcalcCL} (d : LcalcCL) : WeakStep c c' → WeakStep (app c d) (app c' d)
  | appR (c : LcalcCL) {d d' : LcalcCL} : WeakStep d d' → WeakStep (app c d) (app c d')

/-- The bracket abstraction `[x] c`. -/
def bracket (x : ℕ) : LcalcCL → LcalcCL
  | var y => if y = x then app (app S K) K else app K (var y)
  | S => app K S
  | K => app K K
  | app c d => if occurs x (app c d) then app (app S (bracket x c)) (bracket x d)
    else app K (app c d)

theorem subst_of_not_occurs (a : LcalcCL) (x : ℕ) (c : LcalcCL) (h : occurs x c = false) :
    subst a x c = c := by
  induction c with
  | var y =>
    have : y ≠ x := by simpa [occurs] using h
    simp [subst, this]
  | S => rfl
  | K => rfl
  | app c d ihc ihd =>
    simp only [occurs, Bool.or_eq_false_iff] at h
    simp [subst, ihc h.1, ihd h.2]

theorem weak_appL {c c' : LcalcCL} (d : LcalcCL) (h : Relation.ReflTransGen WeakStep c c') :
    Relation.ReflTransGen WeakStep (app c d) (app c' d) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (WeakStep.appL d h)

theorem weak_appR (c : LcalcCL) {d d' : LcalcCL} (h : Relation.ReflTransGen WeakStep d d') :
    Relation.ReflTransGen WeakStep (app c d) (app c d') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (WeakStep.appR c h)

end LcalcCL

open LcalcCL in
/-- Bracket abstraction: `x` does not occur in `[x] c`, and `([x] c) a` reduces by weak steps to
`c[a/x]` for every term `a`. -/
@[book "thm:lcalc-bracket"]
theorem lcalc_bracket (x : ℕ) (c : LcalcCL) :
    occurs x (bracket x c) = false ∧
      ∀ a, Relation.ReflTransGen WeakStep (app (bracket x c) a) (subst a x c) := by
  induction c with
  | var y =>
    by_cases h : y = x
    · have hb : bracket x (var y) = app (app S K) K := by simp [bracket, h]
      have hs : ∀ a, LcalcCL.subst a x (LcalcCL.var y) = a := fun a => by
        simp [LcalcCL.subst, h]
      refine ⟨by rw [hb]; rfl, fun a => ?_⟩
      rw [hb, hs]
      exact (Relation.ReflTransGen.single (WeakStep.s K K a)).tail (WeakStep.k a (app K a))
    · have hb : bracket x (var y) = app K (var y) := by simp [bracket, h]
      have hs : ∀ a, LcalcCL.subst a x (LcalcCL.var y) = LcalcCL.var y := fun a => by
        simp [LcalcCL.subst, h]
      refine ⟨by simp [hb, occurs, h], fun a => ?_⟩
      rw [hb, hs]
      exact Relation.ReflTransGen.single (WeakStep.k (var y) a)
  | S => exact ⟨rfl, fun a => .single (WeakStep.k S a)⟩
  | K => exact ⟨rfl, fun a => .single (WeakStep.k K a)⟩
  | app c d ihc ihd =>
    by_cases h : occurs x (app c d) = true
    · have hb : bracket x (app c d) = app (app S (bracket x c)) (bracket x d) := by
        simp [bracket, h]
      refine ⟨by simp [hb, occurs, ihc.1, ihd.1], fun a => ?_⟩
      rw [hb]
      exact (Relation.ReflTransGen.single (WeakStep.s _ _ a)).trans
        ((weak_appL _ (ihc.2 a)).trans (weak_appR _ (ihd.2 a)))
    · have h' : occurs x (app c d) = false := by simpa using h
      have hb : bracket x (app c d) = app K (app c d) := by simp [bracket, h']
      refine ⟨by simp only [hb, occurs, Bool.false_or]; exact h', fun a => ?_⟩
      rw [hb, subst_of_not_occurs a x (app c d) h']
      exact .single (WeakStep.k _ a)

end Math3.F5
