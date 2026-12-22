/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Filter.Germ.Basic
import Math3.G6.Ch03DifferentialForms
import Math3.G6.Ch05Divisors

/-!
# G6 Chapter 6: The Riemann-Roch theorem

This module states and proves results of Chapter 6 of the volume G6.

* The space `ℛ` of families of germs of meromorphic functions, its subspaces `ℛ(D)`, the
  Laurent tail divisors `𝒯(D) = ℛ/ℛ(D)`, and the first cohomology `H^1(D)`.
* The residue pairing of `ℛ` and the meromorphic differentials.
* Weierstrass gaps and the weight of a point.
* The gaps and the weight from the generators of the semigroup of pole orders.
* The table of `l(D)`, `l(K - D)` and `deg D + 1 - g` for `D = n ∞` on `y^2 = h(x)`.

Not stated here: the Riemann-Roch inequality and theorem, the count of `h^1` when a point is
added, Serre duality, the cubic model of a surface of genus `1`, the gap theorem, and the
Weierstrass points of hyperelliptic surfaces.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

section Germs

/-- A germ at `c` of a function, away from `c`, is the germ of a meromorphic function. -/
def GermMeroBook {c : ℂ} (g : Germ (𝓝[≠] c) ℂ) : Prop :=
  g.liftOn (fun f => MeromorphicAt f c)
    (fun _ _ h => propext ⟨fun hf => hf.congr h, fun hf => hf.congr h.symm⟩)

/-- The order at `c` of a germ at `c`, away from `c`. -/
noncomputable def germOrdBook {c : ℂ} (g : Germ (𝓝[≠] c) ℂ) : WithTop ℤ :=
  g.liftOn (fun f => meromorphicOrderAt f c) (fun _ _ h => meromorphicOrderAt_congr h)

theorem germOrdBook_zero {c : ℂ} : germOrdBook (0 : Germ (𝓝[≠] c) ℂ) = ⊤ :=
  meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)

theorem germMeroBook_zero {c : ℂ} : GermMeroBook (0 : Germ (𝓝[≠] c) ℂ) :=
  analyticAt_const.meromorphicAt

theorem germMeroBook_add {c : ℂ} {g h : Germ (𝓝[≠] c) ℂ} (hg : GermMeroBook g)
    (hh : GermMeroBook h) : GermMeroBook (g + h) := by
  induction g using Germ.inductionOn
  induction h using Germ.inductionOn
  exact MeromorphicAt.add hg hh

theorem germOrdBook_add {c : ℂ} {g h : Germ (𝓝[≠] c) ℂ} (hg : GermMeroBook g)
    (hh : GermMeroBook h) : min (germOrdBook g) (germOrdBook h) ≤ germOrdBook (g + h) := by
  induction g using Germ.inductionOn
  induction h using Germ.inductionOn
  exact meromorphicOrderAt_add hg hh

theorem germMeroBook_smul {c : ℂ} (a : ℂ) {g : Germ (𝓝[≠] c) ℂ} (hg : GermMeroBook g) :
    GermMeroBook (a • g) := by
  induction g using Germ.inductionOn
  exact MeromorphicAt.const_smul hg a

theorem germOrdBook_smul {c : ℂ} (a : ℂ) (g : Germ (𝓝[≠] c) ℂ) :
    germOrdBook g ≤ germOrdBook (a • g) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, germOrdBook_zero]
    exact le_top
  · induction g using Germ.inductionOn
    exact (meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ha).ge

end Germs

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The germs at `p ∈ X`, read in the chart at `p`. -/
abbrev GermAtBook (p : X) : Type := Germ (𝓝[≠] extChartAt 𝓘(ℂ) p p) ℂ

variable (X) in
/-- The space `ℛ` of the families `r = (r_p)_{p ∈ X}` of germs at `p` of meromorphic functions
such that `r_p` is holomorphic at `p` for all but finitely many `p`. -/
def RBook : Submodule ℂ ((p : X) → GermAtBook p) where
  carrier := {r | (∀ p, GermMeroBook (r p)) ∧ {p | germOrdBook (r p) < 0}.Finite}
  add_mem' {r s} hr hs := by
    refine ⟨fun p => germMeroBook_add (hr.1 p) (hs.1 p), (hr.2.union hs.2).subset ?_⟩
    intro p hp
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
    exact (not_lt.2 ((le_min h.1 h.2).trans (germOrdBook_add (hr.1 p) (hs.1 p)))) hp
  zero_mem' := by
    refine ⟨fun _ => germMeroBook_zero, Set.finite_empty.subset ?_⟩
    intro p hp
    simp only [mem_ofPred_eq, Pi.zero_apply, germOrdBook_zero] at hp
    exact absurd hp not_top_lt
  smul_mem' a r hr := by
    refine ⟨fun p => germMeroBook_smul a (hr.1 p), hr.2.subset ?_⟩
    intro p hp
    exact lt_of_le_of_lt (germOrdBook_smul a (r p)) hp

/-- The subspace `ℛ(D) = {r ∈ ℛ : ord_p r_p ≥ -D(p) for each p ∈ X}`. -/
def RDBook (D : X →₀ ℤ) : Submodule ℂ ((p : X) → GermAtBook p) where
  carrier := {r | r ∈ RBook X ∧ ∀ p, ((-D p : ℤ) : WithTop ℤ) ≤ germOrdBook (r p)}
  add_mem' hr hs := ⟨add_mem hr.1 hs.1, fun p =>
    (le_min (hr.2 p) (hs.2 p)).trans (germOrdBook_add (hr.1.1 p) (hs.1.1 p))⟩
  zero_mem' := ⟨zero_mem _, fun p => by
    rw [Pi.zero_apply, germOrdBook_zero]
    exact le_top⟩
  smul_mem' a r hr :=
    ⟨(RBook X).smul_mem a hr.1, fun p => (hr.2 p).trans (germOrdBook_smul a (r p))⟩

/-- **Definition (Laurent tail divisor).** Let `D` be a divisor on `X`. A Laurent tail divisor
for `D` is an element of the quotient space `𝒯(D) = ℛ/ℛ(D)`.

In Lean: `ℛ` is `RBook X`. A germ at `p` is a germ of a function of the coordinate of the chart
at `p`, away from `p`; it is meromorphic if it is the germ of a function that is meromorphic at
`p`, and it is holomorphic at `p` if its order is at least `0`. The subspace `ℛ(D)` is
`RDBook D`, taken inside `ℛ`. -/
@[book "def:rroc-laurent-tail"]
abbrev TailBook (D : X →₀ ℤ) : Type _ :=
  ↥(RBook X) ⧸ (RDBook D).comap (RBook X).subtype

variable (X) in
/-- The germs of a function `f : X → ℂ` at all the points of `X`. -/
noncomputable def germsBook : (X → ℂ) →ₗ[ℂ] ((p : X) → GermAtBook p) where
  toFun f p := ((f ∘ (extChartAt 𝓘(ℂ) p).symm : ℂ → ℂ) : GermAtBook p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Definition (first cohomology).** The first cohomology of a divisor `D` on `X` is the
quotient space `H^1(D) = ℛ/(ℛ(D) + ℳ(X))`, that is, `𝒯(D)` modulo the tails of the meromorphic
functions. Its dimension, which may at first be infinite, is written `h^1(D)`.

In Lean: `ℳ(X)` is the image of `MeroBook X` under `germsBook X`. The fact that this image lies
in `ℛ` (a meromorphic function on a compact surface has finitely many poles) is not proved here,
so the quotient is by the part of `ℛ(D) + ℳ(X)` that lies in `ℛ`. The dimension `h^1(D)` is
`h1Book D`; Mathlib's `finrank` is `0` for a space of infinite dimension. -/
@[book "def:rroc-h1"]
abbrev H1Book (D : X →₀ ℤ) : Type _ :=
  ↥(RBook X) ⧸ (RDBook D ⊔ (MeroBook X).map (germsBook X)).comap (RBook X).subtype

/-- The dimension `h^1(D)`, which is `0` if `H^1(D)` has infinite dimension. -/
noncomputable def h1Book (D : X →₀ ℤ) : ℕ :=
  Module.finrank ℂ (H1Book D)

/-- **Definition (residue pairing).** For `r ∈ ℛ` and a meromorphic differential `ω` on `X` let
`⟨r, ω⟩ = ∑_{p ∈ X} Res_p(r_p ω)`. The residue pairing of `H^1(D)` and `Ω(D)` is the bilinear
map that sends the class of `r` and `ω ∈ Ω(D)` to `⟨r, ω⟩`.

In Lean: partial. This is the sum `⟨r, ω⟩` for a family `r` of germs and a differential `η`.
At `p` the germ `r_p` is given by a chosen function of the coordinate of the chart at `p`, and
`Res_p(r_p η)` is `resDiffBook` of the differential `x ↦ r_p(z(x)) η(x)` at `p` (Chapter 3).
The sum is Mathlib's `finsum`, which is `0` if infinitely many terms are nonzero. The facts that
the sum does not depend on the chosen functions, and that the value only depends on the class of
`r` in `H^1(D)` when `ω ∈ Ω(D)` (this needs the residue theorem), are not proved here, so the
pairing is not given as a bilinear map on `H^1(D) × Ω(D)`. -/
@[book "def:rroc-residue-pairing"]
noncomputable def resPairBook (r : (p : X) → GermAtBook p)
    (η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ) : ℂ :=
  ∑ᶠ p, resDiffBook (fun x => (Quotient.out (r p) : ℂ → ℂ) (extChartAt 𝓘(ℂ) p x) • η x) p

/-- **Definition (gap).** Let `p ∈ X`. An integer `n ≥ 1` is a Weierstrass gap at `p` if
`l(np) = l((n - 1)p)`, that is, if no meromorphic function on `X` has a pole of order exactly `n`
at `p` and no other pole. The increasing list of the gaps at `p` is the gap sequence at `p`.

In Lean: `l` is `lBook`, and the divisor `n p` is `Finsupp.single p n`. The gap sequence is the
set `{n | IsGapBook p n}`, listed in increasing order. -/
@[book "def:rroc-gap"]
def IsGapBook (p : X) (n : ℕ) : Prop :=
  1 ≤ n ∧ lBook (Finsupp.single p (n : ℤ)) = lBook (Finsupp.single p ((n : ℤ) - 1))

/-- **Definition (weight).** Let `n_1 < n_2 < ... < n_g` be the gaps at `p`. The weight of `p` is
`w(p) = ∑_{i=1}^{g} (n_i - i) = ∑_{i=1}^{g} n_i - g(g + 1)/2`.

In Lean: partial. Here `g` is the number of gaps at `p`. The definition is faithful when the set
of gaps is finite, which the gap theorem gives (`g` is then the genus); that theorem is not
proved here. -/
@[book "def:rroc-weight"]
noncomputable def weightBook (p : X) : ℤ :=
  (∑ᶠ n ∈ {n | IsGapBook p n}, (n : ℤ)) -
    ({n | IsGapBook p n}.ncard : ℤ) * ({n | IsGapBook p n}.ncard + 1) / 2

end Surface

/-- Step 1 of the sieve: `0` is reached, and `n ≥ 1` is reached when `n - s_i` is reached for
some `s_i` with `1 ≤ s_i ≤ n`. -/
def reachBook (s : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => s.any fun si => if h : 0 < si ∧ si ≤ n + 1 then reachBook s (n + 1 - si) else false
decreasing_by omega

theorem reachBook_succ (s : List ℕ) (n : ℕ) :
    reachBook s (n + 1) = true ↔
      ∃ si ∈ s, 0 < si ∧ si ≤ n + 1 ∧ reachBook s (n + 1 - si) = true := by
  rw [reachBook, List.any_eq_true]
  constructor
  · rintro ⟨si, hs, h⟩
    by_cases hc : 0 < si ∧ si ≤ n + 1
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h
      exact ⟨si, hs, hc.1, hc.2, h⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at h
      exact absurd h Bool.false_ne_true
  · rintro ⟨si, hs, h1, h2, h⟩
    exact ⟨si, hs, by rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]; exact h⟩

theorem reachBook_add (s : List ℕ) {a : ℕ} (ha : reachBook s a = true) :
    ∀ b, reachBook s b = true → reachBook s (a + b) = true := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    rcases b with _ | m
    · simpa using ha
    · obtain ⟨si, hs, h1, h2, h⟩ := (reachBook_succ s m).1 hb
      have h' := ih (m + 1 - si) (by omega) h
      rw [show a + (m + 1) = (a + m) + 1 by omega, reachBook_succ]
      refine ⟨si, hs, h1, by omega, ?_⟩
      rw [show a + m + 1 - si = a + (m + 1 - si) by omega]
      exact h'

/-- The sieve is right: `n` is reached exactly when it lies in the semigroup generated by the
`s_i`. -/
theorem reachBook_iff (s : List ℕ) (n : ℕ) :
    reachBook s n = true ↔ n ∈ AddSubmonoid.closure {x | x ∈ s} := by
  constructor
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | m
      · exact zero_mem _
      · obtain ⟨si, hs, h1, h2, h⟩ := (reachBook_succ s m).1 hn
        have h3 := add_mem (ih (m + 1 - si) (by omega) h)
          (AddSubmonoid.subset_closure (s := {x | x ∈ s}) hs)
        rwa [Nat.sub_add_cancel h2] at h3
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases x with _ | m
      · simp [reachBook]
      · exact (reachBook_succ s m).2 ⟨m + 1, hx, by omega, le_rfl, by simp [reachBook]⟩
    | zero => simp [reachBook]
    | add a b _ _ ha hb => exact reachBook_add s ha b hb

/-- Steps 1 and 2 of the sieve, from `n` on, with `run` reached numbers in a row before `n`; it
stops after `m` reached numbers in a row, or when the fuel runs out. -/
def gapsAuxBook (s : List ℕ) (m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, n, run =>
    if m ≤ run then []
    else if reachBook s n then gapsAuxBook s m fuel (n + 1) (run + 1)
    else n :: gapsAuxBook s m fuel (n + 1) 0

/-- The gaps: the sieve from `1`, stopping after `min_i s_i` reached numbers in a row. The fuel
`(∑ s_i)^2 + 1` bounds the number of steps. -/
def gapsBook (s : List ℕ) : List ℕ :=
  gapsAuxBook s (s.foldr min (s.headD 0)) (s.sum ^ 2 + 1) 1 0

/-- **Algorithm (gaps and weight from pole orders).** Input: positive integers `s_1, ..., s_k`
with greatest common divisor `1` that generate the semigroup of pole orders at `p`. Output: the
gaps at `p` and the weight of `p`.
1. Let `0` be reached. For `n = 1, 2, ...` let `n` be reached if `n - s_i` is reached for some
   `s_i ≤ n`. Otherwise `n` is a gap.
2. Stop after `min_i s_i` consecutive numbers are reached.
3. Let `g` be the number of gaps. The weight is their sum minus `g(g + 1)/2`.

In Lean: partial. The sieve also stops after `(∑ s_i)^2 + 1` steps, a bound that is not reached
for valid input. `reachBook_iff` gives that step 1 marks as reached exactly the numbers of the
semigroup, and `mem_gapsBook` gives that each output number is a gap: it is at least `1` and is
not in the semigroup. That the output lists all the gaps (the stop rule) is not proved here. -/
@[book "alg:rroc-semigroup"]
def semigroupBook (s : List ℕ) : List ℕ × ℤ :=
  let gaps := gapsBook s
  (gaps, (gaps.sum : ℤ) - (gaps.length * (gaps.length + 1) / 2 : ℕ))

theorem mem_gapsAuxBook (s : List ℕ) (m : ℕ) :
    ∀ fuel n run k, k ∈ gapsAuxBook s m fuel n run → n ≤ k ∧ reachBook s k = false := by
  intro fuel
  induction fuel with
  | zero => intro n run k hk; simp [gapsAuxBook] at hk
  | succ fuel ih =>
    intro n run k hk
    rw [gapsAuxBook] at hk
    by_cases h1 : m ≤ run
    · simp [h1] at hk
    · by_cases h2 : reachBook s n = true
      · simp only [h1, h2, ite_false, ite_true] at hk
        have := ih (n + 1) (run + 1) k hk
        exact ⟨by omega, this.2⟩
      · simp only [h1, h2, ite_false, Bool.false_eq_true, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact ⟨le_rfl, by simpa using h2⟩
        · have := ih (n + 1) 0 k hk
          exact ⟨by omega, this.2⟩

/-- Each number output by the sieve is a gap: it is at least `1` and does not lie in the
semigroup generated by the `s_i`. -/
theorem mem_gapsBook {s : List ℕ} {k : ℕ} (hk : k ∈ gapsBook s) :
    1 ≤ k ∧ k ∉ AddSubmonoid.closure {x | x ∈ s} := by
  obtain ⟨h1, h2⟩ := mem_gapsAuxBook s _ _ _ _ k hk
  refine ⟨h1, fun h => ?_⟩
  rw [← reachBook_iff, h2] at h
  exact Bool.false_ne_true h

/-- The number `l(m)` of the table: the number of the integers from `0` to `m` that are not
gaps of the semigroup generated by `2` and `2g + 1`, and `0` for `m < 0`. -/
def lCountBook (g : ℕ) (m : ℤ) : ℤ :=
  if m < 0 then 0
  else ((List.range (m.toNat + 1)).filter fun k => !(gapsBook [2, 2 * g + 1]).contains k).length

/-- **Algorithm (the table of the theorem).** Input: a genus `g ≥ 0` and an integer `N`. Output:
for `n = 0, 1, ..., N` the numbers `l(D)`, `l(K - D)` and `deg D + 1 - g` for `D = n ∞` on
`y^2 = h(x)`, where `h` has distinct roots and `deg h = 2g + 1`.
1. Find the gaps of the semigroup generated by `2` and `2g + 1` with the sieve.
2. For `m ≥ 0` let `l(m)` be the number of the integers from `0` to `m` that are not gaps. For
   `m < 0` let `l(m) = 0`.
3. For each `n` output `l(n)`, `l(2g - 2 - n)` and `n + 1 - g`.

In Lean: partial. The output is the arithmetic table of steps 1 to 3. That its entries are
`l(D)` and `l(K - D)` on `y^2 = h(x)` needs the Riemann-Roch theorem and is not proved here. -/
@[book "alg:rroc-table"]
def tableBook (g N : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range (N + 1)).map fun n =>
    (lCountBook g n, lCountBook g (2 * g - 2 - n), (n : ℤ) + 1 - g)

end Math3.G6
