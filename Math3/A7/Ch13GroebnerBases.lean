/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Relation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.TFAE
import Math3.A7.Ch06Nullstellensatz

/-!
# A7 Chapter 13: Gröbner bases

The statements of Chapter 13 of A7 Commutative Algebra. A polynomial in `P = k[x₁, …, xₙ]` is an
element of `MvPolynomial σ k`, where `σ` is the set of the variables, and a monomial is given by its
exponent, a function `σ →₀ ℕ`. A monomial order of the book is `GrobOrder`. It is the same as
Mathlib's `MonomialOrder` when there are finitely many variables, by `GrobOrder.toMonomialOrder` and
`grobOrderOf`, and the other statements use `MonomialOrder`. The division algorithm `grobDiv` is the
one of the book, and a Gröbner basis is `GrobBasis`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

open MvPolynomial

universe u v

/-! ### Monomial orders -/

/-- **Definition (monomial order).** A monomial order on `P = k[x₁, …, xₙ]` is a total order on the
monomials of `P` with two properties. If `x^α > x^β`, then `x^α x^γ > x^β x^γ` for every monomial
`x^γ`. And `x^α ≥ 1` for every monomial `x^α`.

In Lean: a monomial is its exponent, a function `σ →₀ ℕ` on the set `σ` of the variables. So the
product of two monomials is the sum of the exponents, and the monomial `1` is `0`. -/
@[book "def:grob-monomial-order"]
structure GrobOrder (σ : Type u) where
  /-- The total order on the exponents. -/
  lin : LinearOrder (σ →₀ ℕ)
  /-- A product with a monomial keeps the order. -/
  add_lt : ∀ a b c : σ →₀ ℕ, lin.lt b a → lin.lt (b + c) (a + c)
  /-- The monomial `1` is the least one. -/
  zero_le : ∀ a : σ →₀ ℕ, lin.le 0 a

namespace GrobOrder

variable {σ : Type u} (O : GrobOrder σ)

theorem add_le {a b : σ →₀ ℕ} (c : σ →₀ ℕ) (h : O.lin.le b a) :
    O.lin.le (b + c) (a + c) := by
  rcases @lt_or_eq_of_le _ O.lin.toPartialOrder _ _ h with h1 | h1
  · exact @le_of_lt _ O.lin.toPreorder _ _ (O.add_lt a b c h1)
  · rw [h1]
    exact O.lin.le_refl _

/-- A multiple of a monomial is not smaller. -/
theorem le_of_le {a b : σ →₀ ℕ} (h : b ≤ a) : O.lin.le b a := by
  have h1 := O.add_le b (O.zero_le (a - b))
  rwa [zero_add, tsub_add_cancel_of_le h] at h1

/-- There is no infinite descent in a monomial order. -/
theorem no_descent [Finite σ] (f : ℕ → σ →₀ ℕ) : ¬∀ n, O.lin.lt (f (n + 1)) (f n) := by
  intro h
  have h1 : ∀ i j, i < j → O.lin.lt (f j) (f i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact h i
    | succ j _ ih => exact @lt_trans _ O.lin.toPreorder _ _ _ (h j) ih
  have hw : WellQuasiOrdered (fun a b : σ →₀ ℕ => a ≤ b) := wellQuasiOrdered_le
  obtain ⟨i, j, hij, hle⟩ := hw f
  exact @lt_irrefl _ O.lin.toPreorder _
    (@lt_of_lt_of_le _ O.lin.toPreorder _ _ _ (h1 i j hij) (O.le_of_le hle))

theorem wellFounded [Finite σ] : WellFounded O.lin.lt := by
  let _ := O.lin
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun f => ?_⟩
  exact O.no_descent f.1 f.2

end GrobOrder

/-- **Proposition (a monomial order is a well-order).** Fix a monomial order on `P`. Every nonempty
set of monomials has a least element. So there is no infinite sequence
`x^α(1) > x^α(2) > ⋯`.

In Lean: `P` has finitely many variables, so the set `σ` is finite. -/
@[book "prop:grob-well-ordered"]
theorem grob_well_ordered {σ : Type u} [Finite σ] (O : GrobOrder σ) :
    (∀ M : Set (σ →₀ ℕ), M.Nonempty → ∃ a ∈ M, ∀ b ∈ M, O.lin.le a b) ∧
      ¬∃ f : ℕ → σ →₀ ℕ, ∀ n, O.lin.lt (f (n + 1)) (f n) := by
  refine ⟨fun M hM => ?_, fun ⟨f, hf⟩ => O.no_descent f hf⟩
  let _ := O.lin
  refine ⟨O.wellFounded.min M hM, O.wellFounded.min_mem M hM, fun b hb => ?_⟩
  exact (@not_lt _ O.lin _ _).mp (O.wellFounded.not_lt_min M hb)

/-- The exponents with a monomial order of the book, as a type of its own. -/
def GrobOrder.Syn {σ : Type u} (_ : GrobOrder σ) : Type u := σ →₀ ℕ

noncomputable instance {σ : Type u} (O : GrobOrder σ) : AddCommMonoid O.Syn :=
  inferInstanceAs (AddCommMonoid (σ →₀ ℕ))

noncomputable instance {σ : Type u} (O : GrobOrder σ) : LinearOrder O.Syn :=
  O.lin

instance {σ : Type u} (O : GrobOrder σ) : IsOrderedAddMonoid O.Syn where
  add_le_add_left _ _ h c := O.add_le c h

instance {σ : Type u} [Finite σ] (O : GrobOrder σ) : WellFoundedLT O.Syn :=
  ⟨O.wellFounded.apply⟩

/-- A monomial order of the book gives a monomial order of Mathlib. -/
noncomputable def GrobOrder.toMonomialOrder {σ : Type u} [Finite σ] (O : GrobOrder σ) :
    MonomialOrder σ where
  syn := O.Syn
  toSyn := { toEquiv := Equiv.refl (σ →₀ ℕ), map_add' := fun _ _ => rfl }
  toSyn_monotone := fun _ _ h => O.le_of_le h

theorem GrobOrder.toMonomialOrder_lt {σ : Type u} [Finite σ] (O : GrobOrder σ) (a b : σ →₀ ℕ) :
    O.toMonomialOrder.toSyn a < O.toMonomialOrder.toSyn b ↔ O.lin.lt a b :=
  Iff.rfl

/-- A monomial order of Mathlib gives a monomial order of the book. -/
noncomputable def grobOrderOf {σ : Type u} (m : MonomialOrder σ) : GrobOrder σ where
  lin := LinearOrder.lift' m.toSyn m.toSyn.injective
  add_lt a b c h := by
    change m.toSyn (b + c) < m.toSyn (a + c)
    rw [map_add, map_add]
    exact add_lt_add_left (show m.toSyn b < m.toSyn a from h) _
  zero_le a := by
    change m.toSyn 0 ≤ m.toSyn a
    rw [map_zero]
    exact m.zero_le _

/-! ### Leading terms -/

section Basics

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

/-- **Definition (leading term).** Fix a monomial order, and let `f` in `P` be nonzero. The leading
term of a polynomial `f` is its term with the largest monomial. We write it as
`LT(f) = LC(f) LM(f)`, where the leading monomial `LM(f)` has the coefficient `1` and the leading
coefficient `LC(f)` in `k` is not zero.

In Lean: `LM(f)` is given by its exponent `m.degree f`, and `LC(f)` is `m.leadingCoeff f`. The
polynomial `0` gets the leading term `0`. -/
@[book "def:grob-leading-term"]
noncomputable def grobLT (f : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f) (m.leadingCoeff f)

/-- The leading monomial, with the coefficient `1`. -/
noncomputable def grobLM (f : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f) 1

/-- The leading term of `f ≠ 0` is a term of `f`, its monomial is the largest one, its coefficient
is not zero, and `LT(f) = LC(f) LM(f)`. -/
theorem grob_leading_term {f : MvPolynomial σ k} (hf : f ≠ 0) :
    m.degree f ∈ f.support ∧ (∀ c ∈ f.support, m.toSyn c ≤ m.toSyn (m.degree f)) ∧
      m.leadingCoeff f = f.coeff (m.degree f) ∧ m.leadingCoeff f ≠ 0 ∧
        grobLT m f = C (m.leadingCoeff f) * grobLM m f := by
  refine ⟨m.degree_mem_support hf, fun c hc => m.le_degree hc, rfl,
    m.leadingCoeff_ne_zero_iff.mpr hf, ?_⟩
  rw [grobLT, grobLM, C_mul_monomial, mul_one]

/-- The size of a polynomial: the leading monomial in the order, and `⊥` for `0`. -/
noncomputable def grobDeg (f : MvPolynomial σ k) : WithBot m.syn :=
  m.toWithBotSyn (m.withBotDegree f)

@[simp]
theorem grob_deg_zero : grobDeg m (0 : MvPolynomial σ k) = ⊥ := by
  simp [grobDeg]

theorem grob_deg_of_ne {f : MvPolynomial σ k} (hf : f ≠ 0) :
    grobDeg m f = (m.toSyn (m.degree f) : WithBot m.syn) := by
  rw [grobDeg, (m.withBotDegree_eq_coe_degree_iff f).mpr hf]
  rfl

theorem grob_deg_eq_bot {f : MvPolynomial σ k} : grobDeg m f = ⊥ ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    rw [grob_deg_of_ne m hf] at h
    exact WithBot.coe_ne_bot h
  · rintro rfl
    exact grob_deg_zero m

theorem grob_deg_mul (f g : MvPolynomial σ k) :
    grobDeg m (f * g) = grobDeg m f + grobDeg m g := by
  rw [grobDeg, m.withBotDegree_mul, map_add]
  rfl

theorem grob_deg_add (f g : MvPolynomial σ k) :
    grobDeg m (f + g) ≤ max (grobDeg m f) (grobDeg m g) :=
  m.withBotDegree_add_le f g

theorem grob_deg_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    grobDeg m (∑ i ∈ s, f i) ≤ s.sup fun i => grobDeg m (f i) :=
  m.withBotDegree_sum_le

theorem grob_deg_neg (f : MvPolynomial σ k) : grobDeg m (-f) = grobDeg m f := by
  rw [grobDeg, m.withBotDegree_neg]
  rfl

theorem grob_deg_sub (f g : MvPolynomial σ k) :
    grobDeg m (f - g) ≤ max (grobDeg m f) (grobDeg m g) := by
  rw [sub_eq_add_neg, ← grob_deg_neg m g]
  exact grob_deg_add m f (-g)

theorem grob_deg_monomial (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    grobDeg m (monomial d c) = (m.toSyn d : WithBot m.syn) := by
  classical
  rw [grob_deg_of_ne m (by rwa [Ne, monomial_eq_zero]), m.degree_monomial, ite_eq_right hc]

theorem grob_deg_monomial_le (d : σ →₀ ℕ) (c : k) :
    grobDeg m (monomial d c) ≤ (m.toSyn d : WithBot m.syn) := by
  by_cases hc : c = 0
  · rw [hc, monomial_zero, grob_deg_zero]
    exact bot_le
  · exact (grob_deg_monomial m d hc).le

theorem grob_coe_le_deg {f : MvPolynomial σ k} {c : σ →₀ ℕ} (hc : c ∈ f.support) :
    (m.toSyn c : WithBot m.syn) ≤ grobDeg m f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hc
  rw [grob_deg_of_ne m hf]
  exact WithBot.coe_le_coe.mpr (m.le_degree hc)

/-- If the term with the exponent `d` is missing and `f` is not larger, then `f` is smaller. -/
theorem grob_deg_lt_of_coeff {f : MvPolynomial σ k} {d : σ →₀ ℕ}
    (h : grobDeg m f ≤ (m.toSyn d : WithBot m.syn)) (h0 : f.coeff d = 0) :
    grobDeg m f < (m.toSyn d : WithBot m.syn) := by
  refine lt_of_le_of_ne h fun he => ?_
  by_cases hf : f = 0
  · rw [hf, grob_deg_zero] at he
    exact WithBot.bot_ne_coe he
  · rw [grob_deg_of_ne m hf, WithBot.coe_inj, m.toSyn.injective.eq_iff] at he
    exact m.leadingCoeff_ne_zero_iff.mpr hf (by rw [MonomialOrder.leadingCoeff, he, h0])

/-- Two polynomials with the same leading term: the difference is smaller. -/
theorem grob_deg_sub_lt {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : m.degree g = m.degree f) (hc : m.leadingCoeff g = m.leadingCoeff f) :
    grobDeg m (f - g) < grobDeg m f := by
  rw [grob_deg_of_ne m hf]
  refine grob_deg_lt_of_coeff m ?_ ?_
  · refine (grob_deg_sub m f g).trans (max_le (grob_deg_of_ne m hf).le ?_)
    rw [grob_deg_of_ne m hg, hd]
  · have h1 : g.coeff (m.degree f) = f.coeff (m.degree f) := by
      rw [← hd]
      change m.leadingCoeff g = _
      rw [hc, hd]
      rfl
    rw [coeff_sub, h1, sub_self]

/-! ### Division -/

variable {s : ℕ}

open Classical in
/-- The indices `i` for which `LM(g i)` divides `LM(p)`. -/
noncomputable def grobIdx (g : Fin s → MvPolynomial σ k) (p : MvPolynomial σ k) : Finset (Fin s) :=
  Finset.univ.filter fun i => g i ≠ 0 ∧ m.degree (g i) ≤ m.degree p

theorem grob_mem_idx {g : Fin s → MvPolynomial σ k} {p : MvPolynomial σ k} {i : Fin s} :
    i ∈ grobIdx m g p ↔ g i ≠ 0 ∧ m.degree (g i) ≤ m.degree p := by
  simp [grobIdx]

/-- The term `LT(p) / LT(g)`. -/
noncomputable def grobQuo (p g : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree p - m.degree g) (m.leadingCoeff p * (m.leadingCoeff g)⁻¹)

theorem grob_quo_mul {p g : MvPolynomial σ k} (hp : p ≠ 0) (hg : g ≠ 0)
    (h : m.degree g ≤ m.degree p) :
    grobQuo m p g * g ≠ 0 ∧ m.degree (grobQuo m p g * g) = m.degree p ∧
      m.leadingCoeff (grobQuo m p g * g) = m.leadingCoeff p := by
  classical
  have hp' := m.leadingCoeff_ne_zero_iff.mpr hp
  have hg' := m.leadingCoeff_ne_zero_iff.mpr hg
  have hc : m.leadingCoeff p * (m.leadingCoeff g)⁻¹ ≠ 0 := mul_ne_zero hp' (inv_ne_zero hg')
  have hq : grobQuo m p g ≠ 0 := by rwa [grobQuo, Ne, monomial_eq_zero]
  refine ⟨mul_ne_zero hq hg, ?_, ?_⟩
  · rw [m.degree_mul hq hg, grobQuo, m.degree_monomial, ite_eq_right hc, tsub_add_cancel_of_le h]
  · rw [m.leadingCoeff_mul, grobQuo, m.leadingCoeff_monomial, inv_mul_cancel_right₀ hg']

theorem grob_deg_sub_quo {p g : MvPolynomial σ k} (hp : p ≠ 0) (hg : g ≠ 0)
    (h : m.degree g ≤ m.degree p) : grobDeg m (p - grobQuo m p g * g) < grobDeg m p := by
  obtain ⟨h1, h2, h3⟩ := grob_quo_mul m hp hg h
  exact grob_deg_sub_lt m hp h1 h2 h3

theorem grob_deg_sub_LT {p : MvPolynomial σ k} (hp : p ≠ 0) :
    grobDeg m (p - grobLT m p) < grobDeg m p :=
  grob_deg_sub_lt m hp ((m.leadingTerm_eq_zero_iff p).not.mpr hp) (m.degree_leadingTerm p)
    (m.leadingCoeff_leadingTerm p)

open Classical in
/-- The division algorithm in several variables of the book. It returns the quotients and the
remainder of `p` on division by the list `g`. While `p ≠ 0`, it takes the first `i` such that
`LM(g i)` divides `LM(p)`, and subtracts a multiple of `g i`. If there is no such `i`, it moves the
leading term of `p` to the remainder. A polynomial `g i = 0` is never used. -/
noncomputable def grobDiv (g : Fin s → MvPolynomial σ k) (p : MvPolynomial σ k) :
    (Fin s → MvPolynomial σ k) × MvPolynomial σ k :=
  if hp : p = 0 then (0, 0)
  else if h : (grobIdx m g p).Nonempty then
    let i := (grobIdx m g p).min' h
    let d := grobDiv g (p - grobQuo m p (g i) * g i)
    (d.1 + Pi.single i (grobQuo m p (g i)), d.2)
  else
    let d := grobDiv g (p - grobLT m p)
    (d.1, d.2 + grobLT m p)
termination_by wellFounded_lt.wrap (grobDeg m p)
decreasing_by
  · have h1 := (grob_mem_idx m).mp ((grobIdx m g p).min'_mem h)
    exact grob_deg_sub_quo m hp h1.1 h1.2
  · exact grob_deg_sub_LT m hp

/-- The remainder of `f` on division by the list `g`. -/
noncomputable def grobRem (g : Fin s → MvPolynomial σ k) (f : MvPolynomial σ k) :
    MvPolynomial σ k :=
  (grobDiv m g f).2

theorem grob_div_spec (g : Fin s → MvPolynomial σ k) (f : MvPolynomial σ k) :
    f = ∑ i, (grobDiv m g f).1 i * g i + (grobDiv m g f).2 ∧
      (∀ c ∈ (grobDiv m g f).2.support, ∀ i, g i ≠ 0 → ¬m.degree (g i) ≤ c) ∧
        (∀ i, grobDeg m ((grobDiv m g f).1 i * g i) ≤ grobDeg m f) ∧
          grobDeg m (grobDiv m g f).2 ≤ grobDeg m f := by
  classical
  induction hd : grobDeg m f using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  subst hd
  rw [grobDiv]
  split_ifs with hp h
  · subst hp
    simp
  · have h1 := (grob_mem_idx m).mp ((grobIdx m g f).min'_mem h)
    set i := (grobIdx m g f).min' h
    set p' := f - grobQuo m f (g i) * g i with hp'
    have hlt : grobDeg m p' < grobDeg m f := grob_deg_sub_quo m hp h1.1 h1.2
    obtain ⟨a1, a2, a3, a4⟩ := ih _ hlt p' rfl
    refine ⟨?_, a2, fun j => ?_, a4.trans hlt.le⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ j, (Pi.single i (grobQuo m f (g i)) : Fin s → MvPolynomial σ k) j * g j =
          grobQuo m f (g i) * g i := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [h2, add_right_comm, ← a1, hp', sub_add_cancel]
    · simp only [Pi.add_apply, add_mul]
      refine (grob_deg_add m _ _).trans (max_le ((a3 j).trans hlt.le) ?_)
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        obtain ⟨b1, b2, -⟩ := grob_quo_mul m hp h1.1 h1.2
        rw [grob_deg_of_ne m b1, b2, grob_deg_of_ne m hp]
      · rw [Pi.single_eq_of_ne hj, zero_mul, grob_deg_zero]
        exact bot_le
  · have hlt : grobDeg m (f - grobLT m f) < grobDeg m f := grob_deg_sub_LT m hp
    obtain ⟨a1, a2, a3, a4⟩ := ih _ hlt _ rfl
    refine ⟨?_, ?_, fun j => (a3 j).trans hlt.le, ?_⟩
    · rw [← add_assoc, ← a1, sub_add_cancel]
    · intro c hc i hi hle
      rcases Finset.mem_union.mp (support_add hc) with h3 | h3
      · exact a2 c h3 i hi hle
      · have h4 : c = m.degree f :=
          Finset.mem_singleton.mp (support_monomial_subset h3)
        exact h ⟨i, (grob_mem_idx m).mpr ⟨hi, h4 ▸ hle⟩⟩
    · refine (grob_deg_add m _ _).trans (max_le (a4.trans hlt.le) ?_)
      rw [grob_deg_of_ne m hp]
      exact grob_deg_monomial_le m _ _

/-- **Theorem (division in several variables).** Let `f` be in `P`, and let `f₁, …, fₛ` be nonzero
polynomials in `P`, with `s ≥ 0`. There are `q₁, …, qₛ, r` in `P` with
`f = q₁ f₁ + ⋯ + qₛ fₛ + r` such that no term of `r` is divisible by any of `LM(f₁), …, LM(fₛ)`, and
such that `LM(qᵢ fᵢ) ≤ LM(f)` for every `i` with `qᵢ ≠ 0`, and `LM(r) ≤ LM(f)` if `r ≠ 0`.

In Lean: the statement holds for the quotients and the remainder of the division algorithm of the
book, `grobDiv`. A monomial `x^d` divides `x^c` when `d ≤ c` for the exponents. -/
@[book "thm:grob-division"]
theorem grob_division (g : Fin s → MvPolynomial σ k) (hg : ∀ i, g i ≠ 0) (f : MvPolynomial σ k) :
    f = ∑ i, (grobDiv m g f).1 i * g i + (grobDiv m g f).2 ∧
      (∀ c ∈ (grobDiv m g f).2.support, ∀ i, ¬m.degree (g i) ≤ c) ∧
        (∀ i, (grobDiv m g f).1 i ≠ 0 →
          m.toSyn (m.degree ((grobDiv m g f).1 i * g i)) ≤ m.toSyn (m.degree f)) ∧
          ((grobDiv m g f).2 ≠ 0 →
            m.toSyn (m.degree (grobDiv m g f).2) ≤ m.toSyn (m.degree f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := grob_div_spec m g f
  have key : ∀ p : MvPolynomial σ k, p ≠ 0 → grobDeg m p ≤ grobDeg m f →
      m.toSyn (m.degree p) ≤ m.toSyn (m.degree f) := by
    intro p hp hle
    have hf : f ≠ 0 := by
      rintro rfl
      rw [grob_deg_zero, le_bot_iff, grob_deg_eq_bot] at hle
      exact hp hle
    rw [grob_deg_of_ne m hp, grob_deg_of_ne m hf] at hle
    exact WithBot.coe_le_coe.mp hle
  exact ⟨h1, fun c hc i => h2 c hc i (hg i),
    fun i hi => key _ (mul_ne_zero hi (hg i)) (h3 i), fun hr => key _ hr h4⟩

/-! ### The initial ideal and Gröbner bases -/

/-- **Definition (initial ideal).** Fix a monomial order, and let `I` be an ideal of `P`. The
initial ideal `in(I)` is the monomial ideal generated by the monomials `LM(f)` with `f` in `I`
nonzero. -/
@[book "def:grob-initial-ideal"]
noncomputable def grobIn (I : Ideal (MvPolynomial σ k)) : Ideal (MvPolynomial σ k) :=
  Ideal.span (grobLM m '' {f | f ∈ I ∧ f ≠ 0})

theorem grob_mem_span_LM {G : Set (MvPolynomial σ k)} {p : MvPolynomial σ k} :
    p ∈ Ideal.span (grobLM m '' G) ↔ ∀ c ∈ p.support, ∃ g ∈ G, m.degree g ≤ c := by
  have h : grobLM m '' G = (fun d => monomial d (1 : k)) '' (m.degree '' G) := by
    rw [Set.image_image]
    rfl
  rw [h, mem_ideal_span_monomial_image]
  simp

theorem grob_monomial_mem_span {G : Set (MvPolynomial σ k)} {d : σ →₀ ℕ} :
    monomial d (1 : k) ∈ Ideal.span (grobLM m '' G) ↔ ∃ g ∈ G, m.degree g ≤ d := by
  classical
  rw [grob_mem_span_LM, support_monomial, ite_eq_right one_ne_zero]
  simp

theorem grob_monomial_mem_in {I : Ideal (MvPolynomial σ k)} {d : σ →₀ ℕ} :
    monomial d (1 : k) ∈ grobIn m I ↔ ∃ f ∈ I, f ≠ 0 ∧ m.degree f ≤ d := by
  rw [grobIn, grob_monomial_mem_span]
  simp only [Set.mem_ofPred_eq, and_assoc]

/-- **Definition (Gröbner basis).** Fix a monomial order, and let `I` be an ideal of `P`. A Gröbner
basis of `I` is a finite set `G` of nonzero elements of `I` whose leading monomials generate
`in(I)`. -/
@[book "def:grob-basis"]
structure GrobBasis (I : Ideal (MvPolynomial σ k)) (G : Set (MvPolynomial σ k)) : Prop where
  finite : G.Finite
  subset : G ⊆ I
  ne_zero : ∀ g ∈ G, g ≠ 0
  span_eq : Ideal.span (grobLM m '' G) = grobIn m I

variable {m}

theorem GrobBasis.exists_le {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (hG : GrobBasis m I G) {f : MvPolynomial σ k} (hf : f ∈ I) (h0 : f ≠ 0) :
    ∃ g ∈ G, m.degree g ≤ m.degree f := by
  rw [← grob_monomial_mem_span (k := k), hG.span_eq, grob_monomial_mem_in]
  exact ⟨f, hf, h0, le_rfl⟩

theorem grob_basis_of {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (h1 : G.Finite) (h2 : G ⊆ I) (h3 : ∀ g ∈ G, g ≠ 0)
    (h4 : ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, m.degree g ≤ m.degree f) : GrobBasis m I G := by
  refine ⟨h1, h2, h3, le_antisymm (Ideal.span_mono (Set.image_mono ?_)) (Ideal.span_le.mpr ?_)⟩
  · exact fun g hg => ⟨h2 hg, h3 g hg⟩
  · rintro _ ⟨f, ⟨hf, h0⟩, rfl⟩
    exact (grob_monomial_mem_span m).mpr (h4 f hf h0)

/-- The remainder on division by a Gröbner basis has the two properties of the book. -/
theorem GrobBasis.rem_spec {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) (f : MvPolynomial σ k) :
    f - grobRem m g f ∈ I ∧
      ∀ c ∈ (grobRem m g f).support, monomial c (1 : k) ∉ grobIn m I := by
  obtain ⟨h1, h2, -, -⟩ := grob_div_spec m g f
  constructor
  · have h3 : f - grobRem m g f = ∑ i, (grobDiv m g f).1 i * g i := by
      rw [grobRem]
      nth_rewrite 1 [h1]
      rw [add_sub_cancel_right]
    rw [h3]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hG.subset ⟨i, rfl⟩)
  · intro c hc hin
    rw [← hG.span_eq, grob_monomial_mem_span] at hin
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hin
    exact h2 c hc i (hG.ne_zero _ ⟨i, rfl⟩) hle

/-- Two remainders modulo `I` of the same polynomial are equal. -/
theorem grob_rem_unique {I : Ideal (MvPolynomial σ k)} {f r r' : MvPolynomial σ k}
    (h : f - r ∈ I) (hr : ∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I)
    (h' : f - r' ∈ I) (hr' : ∀ c ∈ r'.support, monomial c (1 : k) ∉ grobIn m I) : r = r' := by
  classical
  by_contra hne
  have h0 : r - r' ≠ 0 := sub_ne_zero.mpr hne
  have h1 : r - r' ∈ I := by
    have h2 := I.sub_mem h' h
    rwa [sub_sub_sub_cancel_left] at h2
  have h2 : monomial (m.degree (r - r')) (1 : k) ∈ grobIn m I :=
    (grob_monomial_mem_in m).mpr ⟨_, h1, h0, le_rfl⟩
  rcases Finset.mem_union.mp (support_sub σ r r' (m.degree_mem_support h0)) with h3 | h3
  · exact hr _ h3 h2
  · exact hr' _ h3 h2

theorem GrobBasis.span_range {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) : Ideal.span (Set.range g) = I := by
  refine le_antisymm (Ideal.span_le.mpr hG.subset) fun f hf => ?_
  obtain ⟨h1, h2, -, -⟩ := grob_div_spec m g f
  obtain ⟨h3, h4⟩ := hG.rem_spec f
  have h5 : grobRem m g f = 0 := by
    refine grob_rem_unique h3 h4 (by rwa [sub_zero]) ?_
    simp
  rw [h1]
  change _ + grobRem m g f ∈ _
  rw [h5, add_zero]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- A finite set is the set of the elements of a list. -/
theorem grob_exists_range {α : Type*} {G : Set α} (hG : G.Finite) :
    ∃ (s : ℕ) (g : Fin s → α), Set.range g = G := by
  obtain ⟨s, g, -, hg⟩ := hG.fin_param
  exact ⟨s, g, hg⟩

/-- The least exponents of a set of exponents are finitely many. -/
theorem grob_minimal_finite [Finite σ] (D : Set (σ →₀ ℕ)) :
    {d | Minimal (· ∈ D) d}.Finite :=
  (setOfPred_minimal_antichain (· ∈ D)).finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE _)

theorem grob_exists_minimal [Finite σ] {D : Set (σ →₀ ℕ)} {d : σ →₀ ℕ} (hd : d ∈ D) :
    ∃ e ≤ d, Minimal (· ∈ D) e :=
  exists_minimal_le_of_wellFoundedLT (· ∈ D) d hd

/-- **Proposition (every ideal has a Gröbner basis).** Fix a monomial order, and let `I` be an ideal
of `P`. Then `I` has a Gröbner basis, and every Gröbner basis of `I` generates `I`. -/
@[book "prop:grob-exists"]
theorem grob_exists [Finite σ] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    (∃ G, GrobBasis m I G) ∧ ∀ G, GrobBasis m I G → Ideal.span G = I := by
  constructor
  · let D : Set (σ →₀ ℕ) := m.degree '' {f | f ∈ I ∧ f ≠ 0}
    have hD : ∀ d, Minimal (· ∈ D) d → ∃ f, (f ∈ I ∧ f ≠ 0) ∧ m.degree f = d :=
      fun d hd => hd.prop
    choose! F hF1 hF2 using hD
    refine ⟨F '' {d | Minimal (· ∈ D) d}, grob_basis_of ((grob_minimal_finite D).image F)
      ?_ ?_ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact (hF1 d hd).1
    · rintro _ ⟨d, hd, rfl⟩
      exact (hF1 d hd).2
    · intro f hf h0
      obtain ⟨e, he, hm⟩ := grob_exists_minimal (D := D) ⟨f, ⟨hf, h0⟩, rfl⟩
      exact ⟨F e, ⟨e, hm, rfl⟩, by rwa [hF2 e hm]⟩
  · intro G hG
    obtain ⟨s, g, rfl⟩ := grob_exists_range hG.finite
    exact hG.span_range

/-- **Proposition (the remainder is unique).** Fix a monomial order. Let `G` be a Gröbner basis of
an ideal `I`, and let `f` be in `P`. There is exactly one `r` in `P` such that `f - r` is in `I` and
no term of `r` lies in `in(I)`. This `r` is the remainder of `f` on division by `G`, with the
elements of `G` in any order.

In Lean: an order of `G` is any list `g` whose set of values is `G`. -/
@[book "prop:grob-unique-remainder"]
theorem grob_unique_remainder {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (hG : GrobBasis m I G) (f : MvPolynomial σ k) :
    (∃! r : MvPolynomial σ k, f - r ∈ I ∧
        ∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I) ∧
      ∀ (s : ℕ) (g : Fin s → MvPolynomial σ k), Set.range g = G →
        f - grobRem m g f ∈ I ∧
          (∀ c ∈ (grobRem m g f).support, monomial c (1 : k) ∉ grobIn m I) ∧
          ∀ r : MvPolynomial σ k, f - r ∈ I →
            (∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I) → r = grobRem m g f := by
  constructor
  · obtain ⟨s, g, rfl⟩ := grob_exists_range hG.finite
    exact ⟨grobRem m g f, hG.rem_spec f, fun r hr =>
      grob_rem_unique hr.1 hr.2 (hG.rem_spec f).1 (hG.rem_spec f).2⟩
  · rintro s g rfl
    exact ⟨(hG.rem_spec f).1, (hG.rem_spec f).2, fun r h1 h2 =>
      grob_rem_unique h1 h2 (hG.rem_spec f).1 (hG.rem_spec f).2⟩

/-- **Corollary (membership).** Let `G` be a Gröbner basis of `I`, and let `f, f'` be in `P`. Then
`f` is in `I` exactly when its remainder on division by `G` is `0`. More generally, `f - f'` is in
`I` exactly when `f` and `f'` have the same remainder. -/
@[book "cor:grob-membership"]
theorem grob_membership {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) (f f' : MvPolynomial σ k) :
    (f ∈ I ↔ grobRem m g f = 0) ∧ (f - f' ∈ I ↔ grobRem m g f = grobRem m g f') := by
  obtain ⟨a1, a2⟩ := hG.rem_spec f
  obtain ⟨b1, b2⟩ := hG.rem_spec f'
  constructor
  · constructor
    · intro hf
      exact grob_rem_unique a1 a2 (by rwa [sub_zero]) (by simp)
    · intro h
      rwa [h, sub_zero] at a1
  · constructor
    · intro h
      refine grob_rem_unique a1 a2 ?_ b2
      have := I.add_mem h b1
      rwa [sub_add_sub_cancel] at this
    · intro h
      rw [← h] at b1
      have := I.sub_mem a1 b1
      rwa [sub_sub_sub_cancel_right] at this

end Basics

/-! ### Representations with bounded products -/

section Rep

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

theorem grob_deg_lt_iff {f : MvPolynomial σ k} {d : σ →₀ ℕ} :
    grobDeg m f < (m.toSyn d : WithBot m.syn) ↔
      f = 0 ∨ m.toSyn (m.degree f) < m.toSyn d := by
  by_cases hf : f = 0
  · simp [hf, WithBot.bot_lt_coe]
  · rw [grob_deg_of_ne m hf, WithBot.coe_lt_coe]
    simp [hf]

theorem grob_deg_C_mul_le (c : k) (f : MvPolynomial σ k) :
    grobDeg m (C c * f) ≤ grobDeg m f := by
  rw [grob_deg_mul]
  have h : grobDeg m (C c : MvPolynomial σ k) ≤ 0 := by
    refine (grob_deg_monomial_le m 0 c).trans ?_
    rw [map_zero, WithBot.coe_zero]
  calc grobDeg m (C c : MvPolynomial σ k) + grobDeg m f ≤ 0 + grobDeg m f := add_le_add h le_rfl
    _ = grobDeg m f := zero_add _

theorem grob_deg_mul_lt {a b g : MvPolynomial σ k} (hg : g ≠ 0)
    (h : grobDeg m a < grobDeg m b) : grobDeg m (a * g) < grobDeg m (b * g) := by
  rw [grob_deg_mul, grob_deg_mul]
  exact WithBot.add_lt_add_right ((grob_deg_eq_bot m).not.mpr hg) h

variable {m} in
theorem grob_coeff_of_lt {f : MvPolynomial σ k} {d : σ →₀ ℕ}
    (h : grobDeg m f < (m.toSyn d : WithBot m.syn)) : f.coeff d = 0 := by
  by_contra hd
  exact absurd (grob_coe_le_deg m (mem_support_iff.mpr hd)) (not_le.mpr h)

theorem grob_deg_sum_lt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k)
    {d : WithBot m.syn} (hd : ⊥ < d) (h : ∀ i ∈ s, grobDeg m (f i) < d) :
    grobDeg m (∑ i ∈ s, f i) < d :=
  (grob_deg_sum m s f).trans_lt ((Finset.sup_lt_iff hd).mpr h)

variable {ι : Type*} [Fintype ι]

/-- An equation `f = ∑ hᵢ gᵢ` in which the size of every product lies in the set `D`. -/
def GrobRep (g : ι → MvPolynomial σ k) (D : Set (WithBot m.syn)) (f : MvPolynomial σ k) : Prop :=
  ∃ h : ι → MvPolynomial σ k, f = ∑ i, h i * g i ∧ ∀ i, grobDeg m (h i * g i) ∈ D

/-- A standard representation of `f ≠ 0` by nonzero `g₁, …, gₛ` is an equation `f = ∑ hᵢ gᵢ` with
`LM(hᵢ gᵢ) ≤ LM(f)` whenever `hᵢ ≠ 0`. For `f = 0` all `hᵢ` are `0`. -/
def GrobStandard (g : ι → MvPolynomial σ k) (f : MvPolynomial σ k) : Prop :=
  GrobRep m g (Set.Iic (grobDeg m f)) f

variable {m} {g : ι → MvPolynomial σ k} {D : Set (WithBot m.syn)}

theorem GrobRep.zero (hb : ⊥ ∈ D) : GrobRep m g D 0 :=
  ⟨0, by simp, fun i => by simpa using hb⟩

theorem GrobRep.add (hD : IsLowerSet D) {f f' : MvPolynomial σ k} (h : GrobRep m g D f)
    (h' : GrobRep m g D f') : GrobRep m g D (f + f') := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨a + b, ?_, fun i => ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm
  · rw [Pi.add_apply, add_mul]
    rcases max_choice (grobDeg m (a i * g i)) (grobDeg m (b i * g i)) with e | e
    · exact hD ((grob_deg_add m _ _).trans_eq e) (ha i)
    · exact hD ((grob_deg_add m _ _).trans_eq e) (hb i)

theorem GrobRep.sum (hb : ⊥ ∈ D) (hD : IsLowerSet D) {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial σ k) (h : ∀ j ∈ s, GrobRep m g D (F j)) :
    GrobRep m g D (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact GrobRep.zero hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hD
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem GrobRep.single (hb : ⊥ ∈ D) (i : ι) (a : MvPolynomial σ k)
    (h : grobDeg m (a * g i) ∈ D) : GrobRep m g D (a * g i) := by
  classical
  refine ⟨Pi.single i a, ?_, fun j => ?_⟩
  · rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · by_cases hj : j = i
    · subst hj
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, zero_mul, grob_deg_zero]
      exact hb

theorem GrobRep.mul {D' : Set (WithBot m.syn)} (a : MvPolynomial σ k)
    (hD : ∀ d ∈ D, grobDeg m a + d ∈ D') {f : MvPolynomial σ k} (h : GrobRep m g D f) :
    GrobRep m g D' (a * f) := by
  obtain ⟨b, rfl, hb⟩ := h
  refine ⟨fun i => a * b i, ?_, fun i => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · rw [mul_assoc, grob_deg_mul]
    exact hD _ (hb i)

/-- A representation stays one when the list grows. -/
theorem GrobRep.map (hb : ⊥ ∈ D) (hD : IsLowerSet D) {κ : Type*} [Fintype κ] (φ : ι → κ)
    {g' : κ → MvPolynomial σ k} (hg : ∀ i, g' (φ i) = g i) {f : MvPolynomial σ k}
    (h : GrobRep m g D f) : GrobRep m g' D f := by
  obtain ⟨a, rfl, ha⟩ := h
  refine GrobRep.sum hb hD _ _ fun i _ => ?_
  rw [← hg i]
  refine GrobRep.single hb (φ i) (a i) ?_
  rw [hg i]
  exact ha i

theorem GrobStandard.neg {f : MvPolynomial σ k} (h : GrobStandard m g f) :
    GrobStandard m g (-f) := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨-a, ?_, fun i => ?_⟩
  · nth_rewrite 1 [h1]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_mul _ _).symm
  · rw [Pi.neg_apply, neg_mul, grob_deg_neg, grob_deg_neg]
    exact h2 i

end Rep

/-! ### S-polynomials -/

section SPoly

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

/-- **Definition (S-polynomial).** Fix a monomial order. Let `f, g` in `P` be nonzero, and let `L`
be the least common multiple of `LM(f)` and `LM(g)`. The S-polynomial of `f` and `g` is
`S(f, g) = (L / LT(f)) f - (L / LT(g)) g`.

In Lean: the exponent of `L` is the supremum of the two exponents. -/
@[book "def:grob-s-polynomial"]
noncomputable def grobS (f g : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f ⊔ m.degree g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
    monomial (m.degree f ⊔ m.degree g - m.degree g) (m.leadingCoeff g)⁻¹ * g

theorem grob_S_neg (f g : MvPolynomial σ k) : grobS m f g = -grobS m g f := by
  rw [grobS, grobS, neg_sub, sup_comm]

theorem grob_S_mem {I : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} (hf : f ∈ I)
    (hg : g ∈ I) : grobS m f g ∈ I :=
  I.sub_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hg)

variable {m}

theorem grob_S_eq {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    grobS m f g = C ((m.leadingCoeff f)⁻¹ * (m.leadingCoeff g)⁻¹) * m.sPolynomial f g := by
  have hf' := m.leadingCoeff_ne_zero_iff.mpr hf
  have hg' := m.leadingCoeff_ne_zero_iff.mpr hg
  rw [m.sPolynomial_def, mul_sub, ← mul_assoc, ← mul_assoc, C_mul_monomial, C_mul_monomial, grobS,
    inv_mul_cancel_right₀ hg', mul_right_comm, inv_mul_cancel₀ hf', one_mul]

/-- The leading terms cancel in an S-polynomial. -/
theorem grob_S_lt {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    grobDeg m (grobS m f g) < (m.toSyn (m.degree f ⊔ m.degree g) : WithBot m.syn) := by
  rw [grob_S_eq hf hg]
  refine (grob_deg_C_mul_le m _ _).trans_lt ((grob_deg_lt_iff m).mpr ?_)
  by_cases h : m.sPolynomial f g = 0
  · exact Or.inl h
  · exact Or.inr (m.degree_sPolynomial_lt_sup_degree h)

/-- Part 1 of the cancellation lemma, for a finite set of indices and any index `e` in it. -/
theorem grob_cancel_sum {ι : Type*} [DecidableEq ι] {δ : σ →₀ ℕ} (J : Finset ι)
    (p : ι → MvPolynomial σ k) (c : ι → k) (hp : ∀ j ∈ J, p j ≠ 0 ∧ m.degree (p j) = δ)
    (h : grobDeg m (∑ j ∈ J, C (c j) * p j) < (m.toSyn δ : WithBot m.syn)) {e : ι} (he : e ∈ J) :
    ∃ b : ι → k, ∑ j ∈ J, C (c j) * p j = ∑ j ∈ J.erase e, C (b j) * grobS m (p j) (p e) := by
  have hlc : ∀ j ∈ J, (p j).coeff δ = m.leadingCoeff (p j) := fun j hj => by
    rw [← (hp j hj).2]
    rfl
  have h1 : ∑ j ∈ J, c j * m.leadingCoeff (p j) = 0 := by
    have h2 := grob_coeff_of_lt h
    rw [coeff_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j hj => by rw [coeff_C_mul, hlc j hj]
  have h3 : ∑ j ∈ J.erase e, c j * m.leadingCoeff (p j) = -(c e * m.leadingCoeff (p e)) := by
    rw [← Finset.add_sum_erase J _ he] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have he' := m.leadingCoeff_ne_zero_iff.mpr (hp e he).1
  refine ⟨fun j => c j * m.leadingCoeff (p j), ?_⟩
  have h4 : ∀ j ∈ J.erase e, C (c j * m.leadingCoeff (p j)) * grobS m (p j) (p e) =
      C (c j) * p j -
        C (c j * m.leadingCoeff (p j)) * (C (m.leadingCoeff (p e))⁻¹ * p e) := by
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    have hj0 := m.leadingCoeff_ne_zero_iff.mpr (hp j hj').1
    rw [grobS, (hp j hj').2, (hp e he).2, sup_idem, tsub_self, mul_sub]
    congr 1
    rw [← mul_assoc]
    change C _ * C _ * _ = _
    rw [← C_mul, mul_inv_cancel_right₀ hj0]
  rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, h3,
    ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel_right₀ he', C_neg, neg_mul, sub_neg_eq_add,
    ← Finset.sum_erase_add J _ he]

theorem grob_S_side {f : MvPolynomial σ k} {u L δ : σ →₀ ℕ} (c : k) (hL : L ≤ δ)
    (hf : m.degree f ≤ L) (hu : u + m.degree f = δ) :
    monomial (δ - δ) c * (monomial u 1 * f) =
      monomial (δ - L) 1 * (monomial (L - m.degree f) c * f) := by
  rw [← mul_assoc, ← mul_assoc, monomial_mul_monomial, monomial_mul_monomial, tsub_self, zero_add,
    mul_one, one_mul, tsub_add_tsub_cancel hL hf, eq_tsub_of_add_eq hu]

/-- Part 2 of the cancellation lemma. -/
theorem grob_S_shift {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) {u v δ : σ →₀ ℕ}
    (hu : u + m.degree f = δ) (hv : v + m.degree g = δ) :
    m.degree f ⊔ m.degree g ≤ δ ∧ grobS m (monomial u 1 * f) (monomial v 1 * g) =
      monomial (δ - m.degree f ⊔ m.degree g) 1 * grobS m f g := by
  classical
  have hL : m.degree f ⊔ m.degree g ≤ δ :=
    sup_le (hu ▸ le_add_self) (hv ▸ le_add_self)
  have key : ∀ (w : σ →₀ ℕ) {p : MvPolynomial σ k}, p ≠ 0 → w + m.degree p = δ →
      m.degree (monomial w 1 * p) = δ ∧
        m.leadingCoeff (monomial w 1 * p) = m.leadingCoeff p := by
    intro w p hp hw
    have h1 : (monomial w (1 : k)) ≠ 0 := by simp
    constructor
    · rw [m.degree_mul h1 hp, m.degree_monomial, ite_eq_right one_ne_zero, hw]
    · rw [m.leadingCoeff_mul, m.leadingCoeff_monomial, one_mul]
  refine ⟨hL, ?_⟩
  rw [grobS, (key u hf hu).1, (key u hf hu).2, (key v hg hv).1, (key v hg hv).2, sup_idem,
    grob_S_side _ hL le_sup_left hu, grob_S_side _ hL le_sup_right hv, ← mul_sub]
  rfl

variable (m) in
/-- **Lemma (cancellation).** Fix a monomial order, and let `x^δ` be a monomial.

1. Let `p₁, …, pₑ` in `P` be nonzero with `LM(pⱼ) = x^δ` for all `j`, and let `c₁, …, cₑ` be in `k`.
   Suppose that `∑ cⱼ pⱼ` is `0` or has a leading monomial smaller than `x^δ`. Then `∑ cⱼ pⱼ` is a
   linear combination over `k` of `S(p₁, pₑ), …, S(pₑ₋₁, pₑ)`. Each of these is `0` or has a leading
   monomial smaller than `x^δ`.
2. Let `f, g` in `P` be nonzero, and let `u, v` be monomials with `u LM(f) = v LM(g) = x^δ`. Then
   the least common multiple `L` of `LM(f)` and `LM(g)` divides `x^δ`, and
   `S(uf, vg) = (x^δ / L) S(f, g)`.

In Lean: the list of the `pⱼ` has `e + 1` elements, since there is nothing to say for an empty
list. -/
@[book "lem:grob-cancellation"]
theorem grob_cancellation (δ : σ →₀ ℕ) :
    (∀ (e : ℕ) (p : Fin (e + 1) → MvPolynomial σ k) (c : Fin (e + 1) → k),
      (∀ j, p j ≠ 0 ∧ m.degree (p j) = δ) →
      (∑ j, C (c j) * p j = 0 ∨ m.toSyn (m.degree (∑ j, C (c j) * p j)) < m.toSyn δ) →
        (∃ b : Fin e → k, ∑ j, C (c j) * p j =
          ∑ j : Fin e, C (b j) * grobS m (p j.castSucc) (p (Fin.last e))) ∧
        ∀ j : Fin e, grobS m (p j.castSucc) (p (Fin.last e)) = 0 ∨
          m.toSyn (m.degree (grobS m (p j.castSucc) (p (Fin.last e)))) < m.toSyn δ) ∧
    ∀ (f g : MvPolynomial σ k) (u v : σ →₀ ℕ), f ≠ 0 → g ≠ 0 → u + m.degree f = δ →
      v + m.degree g = δ → m.degree f ⊔ m.degree g ≤ δ ∧
        grobS m (monomial u 1 * f) (monomial v 1 * g) =
          monomial (δ - m.degree f ⊔ m.degree g) 1 * grobS m f g := by
  refine ⟨fun e p c hp h => ⟨?_, fun j => ?_⟩, fun f g u v hf hg hu hv => grob_S_shift hf hg hu hv⟩
  · obtain ⟨b, hb⟩ := grob_cancel_sum Finset.univ p c (fun j _ => hp j)
      ((grob_deg_lt_iff m).mpr h) (Finset.mem_univ (Fin.last e))
    refine ⟨fun j => b j.castSucc, hb.trans ?_⟩
    have h1 := Finset.sum_erase_add Finset.univ
      (fun j => C (b j) * grobS m (p j) (p (Fin.last e))) (Finset.mem_univ (Fin.last e))
    rw [Fin.sum_univ_castSucc] at h1
    exact add_right_cancel h1
  · have h1 := grob_S_lt (m := m) (hp j.castSucc).1 (hp (Fin.last e)).1
    rw [(hp j.castSucc).2, (hp (Fin.last e)).2, sup_idem] at h1
    exact (grob_deg_lt_iff m).mp h1

/-! ### Buchberger's criterion -/

/-- The main step of the criterion. If all S-polynomials have standard representations, then some
leading monomial of the list divides the leading monomial of `f`. -/
theorem grob_criterion_aux {ι : Type*} [Fintype ι] {g : ι → MvPolynomial σ k}
    (hg : ∀ i, g i ≠ 0) (H : ∀ i j, i ≠ j → GrobStandard m g (grobS m (g i) (g j)))
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span (Set.range g)) (h0 : f ≠ 0) :
    ∃ i, m.degree (g i) ≤ m.degree f := by
  classical
  let A : Set (WithBot m.syn) := {d | GrobRep m g (Set.Iic d) f}
  have hA : A.Nonempty := by
    obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
    exact ⟨Finset.univ.sup fun i => grobDeg m (h i * g i), h, hh.symm, fun i =>
      Finset.le_sup (f := fun i => grobDeg m (h i * g i)) (Finset.mem_univ i)⟩
  obtain ⟨d, hd, hmin⟩ := wellFounded_lt.has_min A hA
  obtain ⟨h, hh, hle⟩ := hd
  have hle' : ∀ i, grobDeg m (h i * g i) ≤ d := hle
  have hbf : ⊥ < grobDeg m f := bot_lt_iff_ne_bot.mpr ((grob_deg_eq_bot m).not.mpr h0)
  have hfd : grobDeg m f ≤ d := by
    rw [hh]
    exact (grob_deg_sum m _ _).trans (Finset.sup_le fun i _ => hle' i)
  have hbd : ⊥ < d := hbf.trans_le hfd
  have key : ¬GrobRep m g (Set.Iio d) f := by
    rintro ⟨h', e, hl⟩
    refine hmin (Finset.univ.sup fun i => grobDeg m (h' i * g i)) ⟨h', e, fun i =>
      Finset.le_sup (f := fun i => grobDeg m (h' i * g i)) (Finset.mem_univ i)⟩ ?_
    exact (Finset.sup_lt_iff hbd).mpr fun i _ => hl i
  rcases hfd.eq_or_lt with he | hlt
  · by_cases hex : ∃ i, grobDeg m (h i * g i) = d
    · obtain ⟨i, hi⟩ := hex
      have h1 : h i * g i ≠ 0 := by
        intro hz
        rw [hz, grob_deg_zero] at hi
        exact hbd.ne hi
      rw [← he, grob_deg_of_ne m h1, grob_deg_of_ne m h0, WithBot.coe_inj,
        m.toSyn.injective.eq_iff, m.degree_mul (left_ne_zero_of_mul h1) (hg i)] at hi
      exact ⟨i, hi ▸ le_add_self⟩
    · exact absurd ⟨h, hh, fun i => lt_of_le_of_ne (hle' i) fun e => hex ⟨i, e⟩⟩ key
  · exfalso
    apply key
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbd.ne'
    obtain ⟨δ, rfl⟩ := m.toSyn.surjective x
    let J : Finset ι := Finset.univ.filter fun i => grobDeg m (h i * g i) = d
    have hJ : ∀ i, i ∈ J ↔ grobDeg m (h i * g i) = d := fun i => by simp [J]
    let p : ι → MvPolynomial σ k := fun i => monomial (m.degree (h i)) 1 * g i
    have hpJ : ∀ i ∈ J, h i ≠ 0 ∧ m.degree (h i) + m.degree (g i) = δ := by
      intro i hi
      have h1 := (hJ i).mp hi
      have h2 : h i * g i ≠ 0 := by
        intro hz
        rw [hz, grob_deg_zero] at h1
        exact hbd.ne h1
      have h3 := left_ne_zero_of_mul h2
      rw [← hx, grob_deg_of_ne m h2, WithBot.coe_inj, m.toSyn.injective.eq_iff,
        m.degree_mul h3 (hg i)] at h1
      exact ⟨h3, h1⟩
    have hp : ∀ i ∈ J, p i ≠ 0 ∧ m.degree (p i) = δ := by
      intro i hi
      have h1 : (monomial (m.degree (h i)) (1 : k)) ≠ 0 := by simp
      refine ⟨mul_ne_zero h1 (hg i), ?_⟩
      rw [m.degree_mul h1 (hg i), m.degree_monomial, ite_eq_right one_ne_zero, (hpJ i hi).2]
    let R : ι → MvPolynomial σ k := fun i => h i - if i ∈ J then grobLT m (h i) else 0
    have hsplit : f = ∑ i ∈ J, C (m.leadingCoeff (h i)) * p i + ∑ i, R i * g i := by
      have h1 : ∑ i ∈ J, C (m.leadingCoeff (h i)) * p i =
          ∑ i, (if i ∈ J then grobLT m (h i) else 0) * g i := by
        rw [← Finset.sum_subset (Finset.subset_univ J)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_left hi, grobLT, ← mul_assoc, C_mul_monomial, mul_one]
        · intro i _ hi
          rw [ite_eq_right hi, zero_mul]
      rw [h1, ← Finset.sum_add_distrib, hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul, add_sub_cancel]
    have hR : ∀ i, grobDeg m (R i * g i) < d := by
      intro i
      by_cases hi : i ∈ J
      · have h1 : R i = h i - grobLT m (h i) := by simp only [R, ite_eq_left hi]
        rw [h1, ← (hJ i).mp hi]
        exact grob_deg_mul_lt m (hg i) (grob_deg_sub_LT m (hpJ i hi).1)
      · have h1 : R i = h i := by simp only [R, ite_eq_right hi, sub_zero]
        rw [h1]
        exact lt_of_le_of_ne (hle' i) fun e => hi ((hJ i).mpr e)
    have hsum : grobDeg m (∑ i ∈ J, C (m.leadingCoeff (h i)) * p i) < d := by
      rw [eq_sub_of_add_eq hsplit.symm]
      exact (grob_deg_sub m _ _).trans_lt
        (max_lt hlt (grob_deg_sum_lt m _ _ hbd fun i _ => hR i))
    rw [hsplit]
    refine GrobRep.add (IsLowerSet.Iio d) ?_ ⟨R, rfl, hR⟩
    rcases J.eq_empty_or_nonempty with hJe | ⟨e, he⟩
    · rw [hJe, Finset.sum_empty]
      exact GrobRep.zero hbd
    · rw [← hx] at hsum
      obtain ⟨b, hb⟩ := grob_cancel_sum J p _ hp hsum he
      rw [hb]
      refine GrobRep.sum hbd (IsLowerSet.Iio d) _ _ fun j hj => ?_
      have hj' := Finset.mem_of_mem_erase hj
      have h1 := (grob_S_shift (hg j) (hg e) (hpJ j hj').2 (hpJ e he).2).2
      have h2 := grob_S_lt (m := m) (hp j hj').1 (hp e he).1
      rw [(hp j hj').2, (hp e he).2, sup_idem, hx] at h2
      change GrobRep m g _ (C (b j) * grobS m (monomial (m.degree (h j)) 1 * g j)
        (monomial (m.degree (h e)) 1 * g e))
      change grobDeg m (grobS m (monomial (m.degree (h j)) 1 * g j)
        (monomial (m.degree (h e)) 1 * g e)) < d at h2
      rw [h1] at h2 ⊢
      rw [← mul_assoc]
      refine GrobRep.mul _ (fun x hx' => ?_) (H j e (Finset.ne_of_mem_erase hj))
      have hx'' : x ≤ grobDeg m (grobS m (g j) (g e)) := hx'
      refine lt_of_le_of_lt (add_le_add le_rfl hx'') ?_
      rw [← grob_deg_mul, mul_assoc]
      exact (grob_deg_C_mul_le m _ _).trans_lt h2

theorem grob_basis_of_standard {ι : Type*} [Fintype ι] {g : ι → MvPolynomial σ k}
    (hg : ∀ i, g i ≠ 0) (H : ∀ i j, i ≠ j → GrobStandard m g (grobS m (g i) (g j))) :
    GrobBasis m (Ideal.span (Set.range g)) (Set.range g) := by
  classical
  refine grob_basis_of (Set.finite_range g) Ideal.subset_span ?_ fun f hf h0 => ?_
  · rintro _ ⟨i, rfl⟩
    exact hg i
  · obtain ⟨i, hi⟩ := grob_criterion_aux hg H hf h0
    exact ⟨g i, ⟨i, rfl⟩, hi⟩

theorem grob_basis_of_standard_lt {s : ℕ} {g : Fin s → MvPolynomial σ k} (hg : ∀ i, g i ≠ 0)
    (H : ∀ i j, i < j → GrobStandard m g (grobS m (g i) (g j))) :
    GrobBasis m (Ideal.span (Set.range g)) (Set.range g) := by
  refine grob_basis_of_standard hg fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · rw [grob_S_neg]
    exact (H j i h).neg

/-- A division with the remainder `0` gives a standard representation. -/
theorem grob_standard_of_rem {s : ℕ} {g : Fin s → MvPolynomial σ k} {f : MvPolynomial σ k}
    (h : grobRem m g f = 0) : GrobStandard m g f := by
  obtain ⟨h1, -, h3, -⟩ := grob_div_spec m g f
  change (grobDiv m g f).2 = 0 at h
  refine ⟨(grobDiv m g f).1, ?_, h3⟩
  rwa [h, add_zero] at h1

variable (m) in
/-- **Theorem (Buchberger's criterion).** Fix a monomial order. Let `g₁, …, gₛ` in `P` be nonzero,
and let `I = (g₁, …, gₛ)`. The following are equivalent.

1. The set `{g₁, …, gₛ}` is a Gröbner basis of `I`.
2. For all `i < j` the remainder of `S(gᵢ, gⱼ)` on division by the list `g₁, …, gₛ` is `0`.
3. For all `i < j` the polynomial `S(gᵢ, gⱼ)` has a standard representation by `g₁, …, gₛ`. -/
@[book "thm:grob-criterion"]
theorem grob_criterion {s : ℕ} (g : Fin s → MvPolynomial σ k) (hg : ∀ i, g i ≠ 0) :
    List.TFAE [GrobBasis m (Ideal.span (Set.range g)) (Set.range g),
      ∀ i j, i < j → grobRem m g (grobS m (g i) (g j)) = 0,
      ∀ i j, i < j → GrobStandard m g (grobS m (g i) (g j))] := by
  tfae_have 1 → 2 := fun h i j _ =>
    (grob_membership h _ 0).1.mp
      (grob_S_mem m (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩))
  tfae_have 2 → 3 := fun h i j hij => grob_standard_of_rem (h i j hij)
  tfae_have 3 → 1 := grob_basis_of_standard_lt hg
  tfae_finish

/-! ### Buchberger's algorithm -/

/-- A state of Buchberger's algorithm: the list `G`, and the pairs of positions in the list that
still have to be treated. -/
structure GrobState (σ : Type u) (k : Type v) [Field k] where
  /-- The list `G`. -/
  list : List (MvPolynomial σ k)
  /-- The pairs of positions that are left. -/
  pairs : Finset (ℕ × ℕ)

variable (m) in
/-- The remainder of the S-polynomial of a pair on division by the list `G`. -/
noncomputable def grobPairRem (G : List (MvPolynomial σ k)) (p : ℕ × ℕ) : MvPolynomial σ k :=
  grobRem m G.get (grobS m (G.getD p.1 0) (G.getD p.2 0))

variable (m) in
/-- One step of Buchberger's algorithm. It takes any pair that is left and computes the remainder
`r` of its S-polynomial on division by `G`. If `r = 0`, the pair is done. If `r ≠ 0`, then `r` is
appended to `G`, and the pairs of `r` with the earlier elements are added. -/
inductive GrobStep : GrobState σ k → GrobState σ k → Prop
  | drop (G : List (MvPolynomial σ k)) (B : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ B)
      (h : grobPairRem m G p = 0) : GrobStep ⟨G, B⟩ ⟨G, B.erase p⟩
  | append (G : List (MvPolynomial σ k)) (B : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ B)
      (h : grobPairRem m G p ≠ 0) :
      GrobStep ⟨G, B⟩ ⟨G ++ [grobPairRem m G p],
        B.erase p ∪ (Finset.range G.length).image fun i => (i, G.length)⟩

open Classical in
/-- The start of Buchberger's algorithm: the nonzero polynomials of the list, with all pairs. -/
noncomputable def grobStart (F : List (MvPolynomial σ k)) : GrobState σ k where
  list := F.filter fun f => f ≠ 0
  pairs := (Finset.range (F.filter fun f => f ≠ 0).length ×ˢ
    Finset.range (F.filter fun f => f ≠ 0).length).filter fun p => p.1 < p.2

variable (m) in
/-- The ideal of the leading monomials of a state. It grows when an element is appended. -/
noncomputable def grobLead (T : GrobState σ k) : Ideal (MvPolynomial σ k) :=
  Ideal.span (grobLM m '' {g | g ∈ T.list ∧ g ≠ 0})

theorem grob_step_lead {T T' : GrobState σ k} (h : GrobStep m T T') :
    grobLead m T < grobLead m T' ∨
      grobLead m T = grobLead m T' ∧ T'.pairs.card < T.pairs.card := by
  cases h with
  | drop G B p hp h => exact Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hp⟩
  | append G B p hp h =>
    left
    have h1 : grobLead m ⟨G, B⟩ ≤ grobLead m ⟨G ++ [grobPairRem m G p],
        B.erase p ∪ (Finset.range G.length).image fun i => (i, G.length)⟩ :=
      Ideal.span_mono (Set.image_mono fun g hg => ⟨List.mem_append_left _ hg.1, hg.2⟩)
    refine lt_of_le_of_ne h1 fun he => ?_
    have h2 : grobLM m (grobPairRem m G p) ∈ grobLead m ⟨G, B⟩ := by
      rw [he]
      exact Ideal.subset_span ⟨_, ⟨List.mem_append_right _ (List.mem_singleton_self _), h⟩, rfl⟩
    obtain ⟨g, ⟨hg, hg0⟩, hle⟩ := (grob_monomial_mem_span m).mp h2
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact (grob_div_spec m G.get _).2.1 _ (m.degree_mem_support h) i hg0 hle

/-- There is no infinite run of the algorithm. -/
theorem grob_no_run [Finite σ] (S : ℕ → GrobState σ k) :
    ¬∀ n, GrobStep m (S n) (S (n + 1)) := by
  intro hS
  have hN : WellFoundedGT (Ideal (MvPolynomial σ k)) :=
    isNoetherian_iff.mp (inferInstanceAs (IsNoetherianRing (MvPolynomial σ k)))
  have hw : WellFounded (Prod.Lex (fun a b : Ideal (MvPolynomial σ k) => b < a)
      (fun a b : ℕ => a < b)) := WellFounded.prod_lex wellFounded_gt wellFounded_lt
  refine (wellFounded_iff_isEmpty_descending_chain.mp hw).false
    ⟨fun n => (grobLead m (S n), (S n).pairs.card), fun n => ?_⟩
  rcases grob_step_lead (hS n) with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · change Prod.Lex _ _ (grobLead m (S (n + 1)), _) (grobLead m (S n), _)
    rw [h1]
    exact Prod.Lex.right _ h2

variable (m) in
/-- What holds all the time in the algorithm. The elements of the list are not `0`, the list
generates `I`, and every pair that is not left has a standard representation. -/
structure GrobInv (I : Ideal (MvPolynomial σ k)) (T : GrobState σ k) : Prop where
  ne_zero : ∀ g ∈ T.list, g ≠ 0
  span_eq : Ideal.span {g | g ∈ T.list} = I
  standard : ∀ i j, i < j → j < T.list.length → (i, j) ∈ T.pairs ∨
    GrobStandard m T.list.get (grobS m (T.list.getD i 0) (T.list.getD j 0))

theorem grob_inv_start (F : List (MvPolynomial σ k)) :
    GrobInv m (Ideal.span {f | f ∈ F}) (grobStart F) := by
  classical
  refine ⟨fun g hg => ?_, le_antisymm (Ideal.span_mono fun g hg => ?_)
    (Ideal.span_le.mpr fun g hg => ?_), fun i j hij hj => Or.inl ?_⟩
  · simpa using (List.mem_filter.mp hg).2
  · exact (List.mem_filter.mp hg).1
  · by_cases h : g = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span (List.mem_filter.mpr ⟨hg, by simpa using h⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hij.trans hj), Finset.mem_range.mpr hj⟩, hij⟩

theorem grob_getD_mem {I : Ideal (MvPolynomial σ k)} {G : List (MvPolynomial σ k)}
    (h : ∀ g ∈ G, g ∈ I) (i : ℕ) : G.getD i 0 ∈ I := by
  by_cases hi : i < G.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact I.zero_mem

/-- A representation by `G` is one by a longer list. -/
theorem grob_rep_append {D : Set (WithBot m.syn)} (hb : ⊥ ∈ D) (hD : IsLowerSet D)
    {G : List (MvPolynomial σ k)} (r : MvPolynomial σ k) {f : MvPolynomial σ k}
    (h : GrobRep m G.get D f) : GrobRep m (G ++ [r]).get D f := by
  refine h.map hb hD (Fin.castLE (by simp)) fun i => ?_
  simp

theorem grob_inv_step {I : Ideal (MvPolynomial σ k)} {T T' : GrobState σ k}
    (h : GrobStep m T T') (hT : GrobInv m I T) : GrobInv m I T' := by
  obtain ⟨h1, h2, h3⟩ := hT
  cases h with
  | drop G B p hp h =>
    refine ⟨h1, h2, fun i j hij hj => ?_⟩
    by_cases hpe : (i, j) = p
    · subst hpe
      exact Or.inr (grob_standard_of_rem h)
    · exact (h3 i j hij hj).imp_left fun h4 => Finset.mem_erase.mpr ⟨hpe, h4⟩
  | append G B p hp h =>
    set r := grobPairRem m G p with hr
    set S := grobS m (G.getD p.1 0) (G.getD p.2 0) with hS
    obtain ⟨a1, -, a3, a4⟩ := grob_div_spec m G.get S
    change S = _ + r at a1
    have hGI : ∀ g ∈ G, g ∈ I := fun g hg => h2 ▸ Ideal.subset_span hg
    have hrI : r ∈ I := by
      rw [← sub_eq_iff_eq_add'.mpr a1]
      exact I.sub_mem (grob_S_mem m (grob_getD_mem hGI _) (grob_getD_mem hGI _))
        (I.sum_mem fun i _ => I.mul_mem_left _ (hGI _ (G.get_mem i)))
    have hstd : GrobStandard m (G ++ [r]).get S := by
      have h4 : GrobRep m G.get (Set.Iic (grobDeg m S))
          (∑ i, (grobDiv m G.get S).1 i * G.get i) := ⟨_, rfl, a3⟩
      have h5 : GrobRep m (G ++ [r]).get (Set.Iic (grobDeg m S)) r := by
        have h6 : (G ++ [r]).get ⟨G.length, by simp⟩ = r := by simp
        have h7 := GrobRep.single (m := m) (g := (G ++ [r]).get)
          (D := Set.Iic (grobDeg m S)) (Set.mem_Iic.mpr bot_le) ⟨G.length, by simp⟩ 1 (by
            rw [h6, one_mul]
            exact a4)
        rwa [h6, one_mul] at h7
      have h8 := (grob_rep_append (Set.mem_Iic.mpr bot_le) (IsLowerSet.Iic _) r h4).add
        (IsLowerSet.Iic _) h5
      rw [← a1] at h8
      exact h8
    refine ⟨fun g hg => ?_, le_antisymm (Ideal.span_le.mpr fun g hg => ?_) ?_,
      fun i j hij hj => ?_⟩
    · rcases List.mem_append.mp hg with h4 | h4
      · exact h1 g h4
      · rw [List.mem_singleton.mp h4]
        exact h
    · rcases List.mem_append.mp hg with h4 | h4
      · exact hGI g h4
      · rw [List.mem_singleton.mp h4]
        exact hrI
    · rw [← h2]
      exact Ideal.span_mono fun g hg => List.mem_append_left _ hg
    · change j < (G ++ [r]).length at hj
      rw [List.length_append, List.length_singleton] at hj
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj' | rfl
      · change (i, j) ∈ _ ∨ GrobStandard m (G ++ [r]).get
          (grobS m ((G ++ [r]).getD i 0) ((G ++ [r]).getD j 0))
        rw [List.getD_append _ _ _ _ (hij.trans hj'), List.getD_append _ _ _ _ hj']
        by_cases hpe : (i, j) = p
        · subst hpe
          exact Or.inr hstd
        · exact (h3 i j hij hj').imp
            (fun h4 => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpe, h4⟩))
            (fun h4 => grob_rep_append (Set.mem_Iic.mpr bot_le) (IsLowerSet.Iic _) r h4)
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩))

theorem GrobInv.basis {I : Ideal (MvPolynomial σ k)} {T : GrobState σ k} (hT : GrobInv m I T)
    (h : T.pairs = ∅) : GrobBasis m I {g | g ∈ T.list} := by
  have h1 : Set.range T.list.get = {g | g ∈ T.list} := Set.range_list_get _
  have h2 : GrobBasis m (Ideal.span (Set.range T.list.get)) (Set.range T.list.get) := by
    refine grob_basis_of_standard_lt (fun i => hT.ne_zero _ (T.list.get_mem i)) fun i j hij => ?_
    have h3 := hT.standard i j hij j.2
    rw [h, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h3
    exact h3.resolve_left (Finset.notMem_empty _)
  rwa [h1, hT.span_eq] at h2

variable (m) in
/-- **Theorem (Buchberger's algorithm).** Fix a monomial order, and let `f₁, …, fₛ` be in `P`. Let
`G` be the list of those `fᵢ` that are not `0`. Go through all pairs of elements of `G`, in any
order. For each pair compute the remainder `r` of its S-polynomial on division by `G`. If `r ≠ 0`,
append `r` to `G`, so that the pairs of `r` with the earlier elements must be treated too. This
procedure stops, and at the end `G` is a Gröbner basis of `(f₁, …, fₛ)`.

In Lean: a step is the relation `GrobStep` between states, and any pair that is left may be taken.
There is no infinite run. A state with a pair left has a next step, and a state without a pair left
gives a Gröbner basis. -/
@[book "thm:grob-algorithm"]
theorem grob_algorithm [Finite σ] (F : List (MvPolynomial σ k)) :
    (¬∃ S : ℕ → GrobState σ k, S 0 = grobStart F ∧ ∀ n, GrobStep m (S n) (S (n + 1))) ∧
      ∀ T, Relation.ReflTransGen (GrobStep m) (grobStart F) T →
        (T.pairs.Nonempty → ∃ T', GrobStep m T T') ∧
          (T.pairs = ∅ → GrobBasis m (Ideal.span {f | f ∈ F}) {g | g ∈ T.list}) := by
  refine ⟨fun ⟨S, _, hS⟩ => grob_no_run S hS, fun T hT => ⟨fun ⟨p, hp⟩ => ?_, fun h => ?_⟩⟩
  · by_cases h : grobPairRem m T.list p = 0
    · exact ⟨_, GrobStep.drop T.list T.pairs p hp h⟩
    · exact ⟨_, GrobStep.append T.list T.pairs p hp h⟩
  · refine GrobInv.basis ?_ h
    clear h
    induction hT with
    | refl => exact grob_inv_start F
    | tail _ h ih => exact grob_inv_step h ih

/-! ### Reduced bases -/

variable (m) in
/-- **Definition (reduced Gröbner basis).** A Gröbner basis `G` is a reduced Gröbner basis when
`LC(g) = 1` for every `g` in `G`, and no term of `g` is divisible by `LM(g')` for any `g'` in `G`
with `g' ≠ g`. -/
@[book "def:grob-reduced"]
structure GrobReduced (I : Ideal (MvPolynomial σ k)) (G : Set (MvPolynomial σ k)) : Prop where
  basis : GrobBasis m I G
  monic : ∀ g ∈ G, m.leadingCoeff g = 1
  reduced : ∀ g ∈ G, ∀ g' ∈ G, g' ≠ g → ∀ c ∈ g.support, ¬m.degree g' ≤ c

theorem GrobReduced.subset_of {I : Ideal (MvPolynomial σ k)} {G G' : Set (MvPolynomial σ k)}
    (h : GrobReduced m I G) (h' : GrobReduced m I G') : G ⊆ G' := by
  classical
  intro g hg
  have hg0 := h.basis.ne_zero g hg
  obtain ⟨g', hg', hle⟩ := h'.basis.exists_le (h.basis.subset hg) hg0
  have hg0' := h'.basis.ne_zero g' hg'
  obtain ⟨g'', hg'', hle'⟩ := h.basis.exists_le (h'.basis.subset hg') hg0'
  have h1 : g'' = g := by
    by_contra hne
    exact h.reduced g hg g'' hg'' hne _ (m.degree_mem_support hg0) (hle'.trans hle)
  rw [h1] at hle'
  have hdeg : m.degree g' = m.degree g := le_antisymm hle hle'
  suffices h2 : g - g' = 0 by
    rw [sub_eq_zero.mp h2]
    exact hg'
  by_contra hne
  have hlt : grobDeg m (g - g') < grobDeg m g :=
    grob_deg_sub_lt m hg0 hg0' hdeg (by rw [h.monic g hg, h'.monic g' hg'])
  have hlt' : m.toSyn (m.degree (g - g')) < m.toSyn (m.degree g) := by
    rwa [grob_deg_of_ne m hne, grob_deg_of_ne m hg0, WithBot.coe_lt_coe] at hlt
  have hI : g - g' ∈ I := I.sub_mem (h.basis.subset hg) (h'.basis.subset hg')
  rcases Finset.mem_union.mp (support_sub σ g g' (m.degree_mem_support hne)) with hc | hc
  · obtain ⟨a, ha, hale⟩ := h.basis.exists_le hI hne
    by_cases hag : a = g
    · rw [hag] at hale
      exact absurd (m.toSyn_monotone hale) (not_le.mpr hlt')
    · exact h.reduced g hg a ha hag _ hc hale
  · obtain ⟨a, ha, hale⟩ := h'.basis.exists_le hI hne
    by_cases hag : a = g'
    · rw [hag, hdeg] at hale
      exact absurd (m.toSyn_monotone hale) (not_le.mpr hlt')
    · exact h'.reduced g' hg' a ha hag _ hc hale

theorem grob_reduced_exists [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    ∃ G, GrobReduced m I G := by
  classical
  obtain ⟨G₀, hG₀⟩ := (grob_exists m I).1
  have hrem := fun d : σ →₀ ℕ => (grob_unique_remainder hG₀ (monomial d (1 : k))).1.exists
  choose r hr1 hr2 using hrem
  let D : Set (σ →₀ ℕ) := {d | monomial d (1 : k) ∈ grobIn m I}
  have hup : ∀ d ∈ D, ∀ e, d ≤ e → e ∈ D := by
    intro d hd e hde
    obtain ⟨f, hf, h0, hle⟩ := (grob_monomial_mem_in m).mp hd
    exact (grob_monomial_mem_in m).mpr ⟨f, hf, h0, hle.trans hde⟩
  let F : (σ →₀ ℕ) → MvPolynomial σ k := fun d => monomial d 1 - r d
  have hcoeff : ∀ d ∈ D, (F d).coeff d = 1 := by
    intro d hd
    have h1 : (r d).coeff d = 0 := by
      by_contra h
      exact hr2 d d (mem_support_iff.mpr h) hd
    simp only [F, coeff_sub, h1, sub_zero, coeff_monomial, ite_true]
  have hsupp : ∀ d, ∀ c ∈ (F d).support, c = d ∨ c ∉ D := by
    intro d c hc
    rcases Finset.mem_union.mp (support_sub σ _ _ hc) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (support_monomial_subset h))
    · exact Or.inr (hr2 d c h)
  have hF0 : ∀ d ∈ D, F d ≠ 0 := by
    intro d hd h
    have h1 := hcoeff d hd
    rw [h] at h1
    exact zero_ne_one h1
  have hdeg : ∀ d ∈ D, m.degree (F d) = d := by
    intro d hd
    refine (hsupp d _ (m.degree_mem_support (hF0 d hd))).resolve_right (not_not.mpr ?_)
    exact (grob_monomial_mem_in m).mpr ⟨F d, hr1 d, hF0 d hd, le_rfl⟩
  refine ⟨F '' {d | Minimal (· ∈ D) d}, grob_basis_of ((grob_minimal_finite D).image F)
    ?_ ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact hr1 d
  · rintro _ ⟨d, hd, rfl⟩
    exact hF0 d hd.prop
  · intro f hf h0
    obtain ⟨e, he, hm⟩ := grob_exists_minimal (D := D) (d := m.degree f)
      ((grob_monomial_mem_in m).mpr ⟨f, hf, h0, le_rfl⟩)
    exact ⟨F e, ⟨e, hm, rfl⟩, by rwa [hdeg e hm.prop]⟩
  · rintro _ ⟨d, hd, rfl⟩
    change (F d).coeff (m.degree (F d)) = 1
    rw [hdeg d hd.prop, hcoeff d hd.prop]
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ hne c hc hle
    rw [hdeg e he.prop] at hle
    rcases hsupp d c hc with rfl | h
    · exact hne (congrArg F (hd.eq_of_le he.prop hle))
    · exact h (hup e he.prop c hle)

variable (m) in
/-- **Theorem (existence and uniqueness of the reduced basis).** Fix a monomial order. Every ideal
`I` of `P` has exactly one reduced Gröbner basis. -/
@[book "thm:grob-reduced"]
theorem grob_reduced [Finite σ] (I : Ideal (MvPolynomial σ k)) : ∃! G, GrobReduced m I G := by
  obtain ⟨G, hG⟩ := grob_reduced_exists (m := m) I
  exact ⟨G, hG, fun G' hG' => (hG'.subset_of hG).antisymm (hG.subset_of hG')⟩

end SPoly

/-! ### Elimination -/

section Elim

variable {k : Type v} [Field k] {l r : ℕ}

/-- **Definition (elimination ideal).** Let `I` be an ideal of `P = k[x₁, …, xₙ]`, and let
`0 ≤ l < n`. The `l`-th elimination ideal of `I` is the intersection of `I` with
`k[x_{l+1}, …, xₙ]`. It is an ideal of `k[x_{l+1}, …, xₙ]`.

In Lean: `n = l + r`, and the last `r` variables have their own polynomial ring in `r` variables.
The inclusion of this ring in `P` sends the variable `i` to the variable `l + i`, and the
elimination ideal is the preimage of `I`. The case `r = 0` is allowed too. -/
@[book "def:grob-elimination-ideal"]
noncomputable def grobElim (l : ℕ) {r : ℕ} (I : Ideal (MvPolynomial (Fin (l + r)) k)) :
    Ideal (MvPolynomial (Fin r) k) :=
  I.comap (rename (R := k) (Fin.natAdd l : Fin r → Fin (l + r)))

theorem grob_mem_elim {I : Ideal (MvPolynomial (Fin (l + r)) k)} {f : MvPolynomial (Fin r) k} :
    f ∈ grobElim l I ↔ rename (Fin.natAdd l) f ∈ I :=
  Iff.rfl

theorem grob_natAdd_injective : Function.Injective (Fin.natAdd l : Fin r → Fin (l + r)) :=
  Fin.natAdd_injective r l

theorem grob_mem_range_natAdd {v : Fin (l + r)} :
    v ∈ Set.range (Fin.natAdd l : Fin r → Fin (l + r)) ↔ l ≤ (v : ℕ) := by
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    exact ⟨⟨v - l, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The lex order on the last variables is the restriction of the lex order. -/
theorem grob_lex_strictMono : StrictMono fun a : Lex (Fin r →₀ ℕ) =>
    toLex (Finsupp.mapDomain (Fin.natAdd l : Fin r → Fin (l + r)) (ofLex a)) := by
  intro a b h
  obtain ⟨i, h1, h2⟩ := Finsupp.Lex.lt_iff.mp h
  refine Finsupp.Lex.lt_iff.mpr ⟨Fin.natAdd l i, fun j hj => ?_, ?_⟩
  · simp only [ofLex_toLex]
    by_cases hr : j ∈ Set.range (Fin.natAdd l : Fin r → Fin (l + r))
    · obtain ⟨j', rfl⟩ := hr
      rw [Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
        Finsupp.mapDomain_apply_of_injective grob_natAdd_injective]
      exact h1 j' ((Fin.natAdd_lt_natAdd_iff l).mp hj)
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hr, Finsupp.mapDomain_of_notMem_range _ _ hr]
  · simp only [ofLex_toLex]
    rw [Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
      Finsupp.mapDomain_apply_of_injective grob_natAdd_injective]
    exact h2

theorem grob_lex_degree_rename (f : MvPolynomial (Fin r) k) :
    MonomialOrder.lex.degree (rename (Fin.natAdd l : Fin r → Fin (l + r)) f) =
      Finsupp.mapDomain (Fin.natAdd l) (MonomialOrder.lex.degree f) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  apply MonomialOrder.lex.toSyn.injective
  apply le_antisymm
  · refine MonomialOrder.lex.degree_le_iff.mpr fun c hc => ?_
    rw [support_rename_of_injective grob_natAdd_injective] at hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact grob_lex_strictMono.monotone (MonomialOrder.lex.le_degree hd)
  · refine MonomialOrder.lex.le_degree ?_
    rw [support_rename_of_injective grob_natAdd_injective]
    exact Finset.mem_image_of_mem _ (MonomialOrder.lex.degree_mem_support hf)

/-- A polynomial whose leading monomial in lex has only the last variables is a polynomial in the
last variables. -/
theorem grob_lex_late {g : MvPolynomial (Fin (l + r)) k}
    (h : ∀ v : Fin (l + r), (v : ℕ) < l → MonomialOrder.lex.degree g v = 0) :
    ∃ q : MvPolynomial (Fin r) k, rename (Fin.natAdd l) q = g := by
  classical
  refine exists_rename_eq_of_vars_subset_range g _ grob_natAdd_injective fun v hv => ?_
  rw [grob_mem_range_natAdd]
  by_contra hlt
  obtain ⟨c, hc, hvc⟩ := (mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
  have hne : c.support.Nonempty := ⟨v, hvc⟩
  set i := c.support.min' hne with hi
  have hil : (i : ℕ) < l := lt_of_le_of_lt (c.support.min'_le v hvc) (not_le.mp hlt)
  have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp (c.support.min'_mem hne)
  have h1 : toLex (MonomialOrder.lex.degree g) < toLex c := by
    refine Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj => ?_, ?_⟩
    · simp only [ofLex_toLex]
      rw [h j (lt_trans hj hil)]
      by_contra h2
      exact absurd (c.support.min'_le j (Finsupp.mem_support_iff.mpr (Ne.symm h2)))
        (not_le.mpr hj)
    · simp only [ofLex_toLex]
      rw [h i hil]
      exact Nat.pos_of_ne_zero hci
  exact absurd (MonomialOrder.lex.le_degree hc) (not_le.mpr h1)

/-- **Theorem (elimination).** Let `G` be a Gröbner basis of `I` in lex with `x₁ > x₂ > ⋯ > xₙ`, and
let `0 ≤ l < n`. Then the set `G_l` of the elements of `G` in `k[x_{l+1}, …, xₙ]` is a Gröbner basis
of `I_l` in lex with `x_{l+1} > ⋯ > xₙ`. If `G` is reduced, then `G_l` is reduced.

In Lean: `n = l + r`, and `G_l` is the preimage of `G` under the inclusion of the polynomial ring in
the last `r` variables. Mathlib's order `MonomialOrder.lex` has the first variable as the largest
one. -/
@[book "thm:grob-elimination"]
theorem grob_elimination (I : Ideal (MvPolynomial (Fin (l + r)) k))
    (G : Set (MvPolynomial (Fin (l + r)) k)) :
    (GrobBasis MonomialOrder.lex I G →
      GrobBasis MonomialOrder.lex (grobElim l I)
        (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G)) ∧
      (GrobReduced MonomialOrder.lex I G →
        GrobReduced MonomialOrder.lex (grobElim l I)
          (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G)) := by
  classical
  have hinj := rename_injective (R := k) _ (grob_natAdd_injective (l := l) (r := r))
  have key : GrobBasis MonomialOrder.lex I G →
      GrobBasis MonomialOrder.lex (grobElim l I)
        (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G) := by
    intro hG
    refine grob_basis_of (hG.finite.preimage hinj.injOn) (fun g hg => hG.subset hg) ?_ ?_
    · rintro g hg rfl
      exact hG.ne_zero _ hg (map_zero _)
    · intro f hf h0
      obtain ⟨g, hg, hle⟩ := hG.exists_le hf ((map_ne_zero_iff _ hinj).mpr h0)
      rw [grob_lex_degree_rename] at hle
      obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial (Fin r) k, rename (Fin.natAdd l) q = g := by
        refine grob_lex_late fun v hv => ?_
        have h1 := hle v
        rw [Finsupp.mapDomain_of_notMem_range _ _
          (fun h => absurd (grob_mem_range_natAdd.mp h) (not_le.mpr hv))] at h1
        exact Nat.le_zero.mp h1
      refine ⟨q, hg, fun i => ?_⟩
      have h1 := hle (Fin.natAdd l i)
      rwa [grob_lex_degree_rename, Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
        Finsupp.mapDomain_apply_of_injective grob_natAdd_injective] at h1
  refine ⟨key, fun hG => ⟨key hG.basis, fun g hg => ?_, fun g hg g' hg' hne c hc hle => ?_⟩⟩
  · have h1 := hG.monic _ hg
    rw [MonomialOrder.leadingCoeff, grob_lex_degree_rename,
      coeff_rename_mapDomain _ grob_natAdd_injective] at h1
    exact h1
  · refine hG.reduced _ hg _ hg' (fun h => hne (hinj h))
      (Finsupp.mapDomain (Fin.natAdd l) c) ?_ ?_
    · rw [support_rename_of_injective grob_natAdd_injective]
      exact Finset.mem_image_of_mem _ hc
    · rw [grob_lex_degree_rename]
      exact Finsupp.mapDomain_mono hle

end Elim

/-! ### Standard monomials -/

section Standard

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

/-- **Definition (standard monomial).** Fix a monomial order, and let `I` be an ideal of `P`. A
standard monomial of `I` is a monomial of `P` that does not lie in `in(I)`.

In Lean: this is the set of the exponents of the standard monomials. -/
@[book "def:grob-standard-monomial"]
def grobStd (I : Ideal (MvPolynomial σ k)) : Set (σ →₀ ℕ) :=
  {d | monomial d (1 : k) ∉ grobIn m I}

/-- The class map of `P/I` on the polynomials with exponents in the set `D`. -/
noncomputable def grobClass (I : Ideal (MvPolynomial σ k)) (D : Set (σ →₀ ℕ)) :
    restrictSupport k D →ₗ[k] MvPolynomial σ k ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (restrictSupport k D).subtype

theorem grob_class_injective (I : Ideal (MvPolynomial σ k)) {D : Set (σ →₀ ℕ)}
    (hD : D ⊆ grobStd m I) : Function.Injective (grobClass I D) := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
  have h1 : (r : MvPolynomial σ k) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
  have h2 : ∀ c ∈ (r : MvPolynomial σ k).support, monomial c (1 : k) ∉ grobIn m I :=
    fun c hc => hD ((mem_restrictSupport_iff k).mp r.2 hc)
  exact Subtype.ext (grob_rem_unique (f := (r : MvPolynomial σ k)) (by simp) h2
    (by simpa using h1) (by simp))

/-- Every polynomial is equal modulo `I` to one whose monomials are standard. -/
theorem grob_exists_std [Finite σ] (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    ∃ r : MvPolynomial σ k, f - r ∈ I ∧ r ∈ restrictSupport k (grobStd m I) := by
  obtain ⟨G, hG⟩ := (grob_exists m I).1
  obtain ⟨r, h1, h2⟩ := (grob_unique_remainder hG f).1.exists
  exact ⟨r, h1, (mem_restrictSupport_iff k).mpr fun c hc => h2 c hc⟩

theorem grob_class_surjective [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    Function.Surjective (grobClass I (grobStd m I)) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, h1, h2⟩ := grob_exists_std m I f
  exact ⟨⟨r, h2⟩, (Ideal.Quotient.eq.mpr h1).symm⟩

theorem grob_basisRestrictSupport_apply (D : Set (σ →₀ ℕ)) (d : D) :
    (basisRestrictSupport k D d : MvPolynomial σ k) = monomial d.1 1 := by
  have h : basisRestrictSupport k D d =
      ⟨monomial d.1 1, (monomial_mem_restrictSupport k).mpr (Or.inl d.2)⟩ := by
    apply (basisRestrictSupport k D).repr.injective
    rw [Module.Basis.repr_self]
    ext e
    change _ = (monomial d.1 (1 : k)).coeff e.1
    classical
    rw [coeff_monomial, Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  rw [h]

/-- The part of degree `d` of `P/I`: the classes of the homogeneous polynomials of degree `d`. -/
noncomputable def grobPart (I : Ideal (MvPolynomial σ k)) (d : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (homogeneousSubmodule σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- The value at `d` of the Hilbert function of `P/I` for a homogeneous ideal `I`: the dimension of
the part of degree `d`. -/
noncomputable def grobHilb (I : Ideal (MvPolynomial σ k)) (d : ℕ) : ℕ :=
  Module.finrank k (grobPart I d)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem grob_hilb_eq [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (d : ℕ) :
    grobHilb I d = {c | c ∈ grobStd m I ∧ c.degree = d}.ncard := by
  set D : Set (σ →₀ ℕ) := {c | c ∈ grobStd m I ∧ c.degree = d} with hD
  have hinj := grob_class_injective m I (D := D) fun c hc => hc.1
  have h1 : grobPart I d = LinearMap.range (grobClass I D) := by
    rw [grobPart, grobClass, LinearMap.range_comp, Submodule.range_subtype]
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨r, hr1, hr2⟩ := grob_exists_std m I f
      refine ⟨homogeneousComponent d r, (mem_restrictSupport_iff k).mpr fun c hc => ?_, ?_⟩
      · rw [Finset.mem_coe, mem_support_iff, coeff_homogeneousComponent] at hc
        split_ifs at hc with hcd
        · exact ⟨(mem_restrictSupport_iff k).mp hr2 (mem_support_iff.mpr hc), hcd⟩
        · exact absurd rfl hc
      · have h2 := homogeneousComponent_mem_of_mem hI hr1 d
        rw [map_sub, homogeneousComponent_of_mem hf, ite_eq_left rfl] at h2
        exact (Ideal.Quotient.eq.mpr h2).symm
    · refine Submodule.map_mono fun f hf => ?_
      rw [mem_homogeneousSubmodule]
      intro c hc
      have h2 : c.degree = d := ((mem_restrictSupport_iff k).mp hf (mem_support_iff.mpr hc)).2
      rwa [Finsupp.degree_eq_weight_one] at h2
  rw [grobHilb, h1, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport k D)]
  rfl

theorem grob_std_in (I : Ideal (MvPolynomial σ k)) : grobStd m (grobIn m I) = grobStd m I := by
  classical
  ext d
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, h0, hle⟩ := (grob_monomial_mem_in m).mp h
    obtain ⟨g, hg, hle'⟩ := (grob_mem_span_LM m).mp hf _ (m.degree_mem_support h0)
    exact (grob_monomial_mem_in m).mpr ⟨g, hg.1, hg.2, hle'.trans hle⟩
  · refine (grob_monomial_mem_in m).mpr ⟨_, h, ?_, ?_⟩
    · rw [Ne, monomial_eq_zero]
      exact one_ne_zero
    · rw [m.degree_monomial, ite_eq_right one_ne_zero]

/-- The initial ideal is homogeneous, since monomials generate it. -/
theorem grob_in_homogeneous (I : Ideal (MvPolynomial σ k)) :
    (grobIn m I).IsHomogeneous (homogeneousSubmodule σ k) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨f, -, rfl⟩
  exact ⟨(m.degree f).degree, isHomogeneous_monomial 1 rfl⟩

/-- **Proposition (standard monomials form a basis).** Fix any monomial order, and let `I` be an
ideal of `P`. The classes of the standard monomials of `I` form a basis of the `k`-vector space
`P/I`. If `I` is homogeneous, then `H_{P/I}(d) = H_{P/in(I)}(d)` for every `d ≥ 0`, and both count
the standard monomials of degree `d`.

In Lean: `in(I)` is a homogeneous ideal by `grob_in_homogeneous`, and `grobHilb` is the Hilbert
function. -/
@[book "prop:grob-macaulay"]
theorem grob_macaulay [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    (∃ b : Module.Basis (grobStd m I) k (MvPolynomial σ k ⧸ I),
        ∀ d, b d = Ideal.Quotient.mk I (monomial d.1 1)) ∧
      (I.IsHomogeneous (homogeneousSubmodule σ k) → ∀ d : ℕ,
        grobHilb I d = grobHilb (grobIn m I) d ∧
          grobHilb I d = {c | c ∈ grobStd m I ∧ c.degree = d}.ncard) := by
  constructor
  · let e := LinearEquiv.ofBijective (grobClass I (grobStd m I))
      ⟨grob_class_injective m I subset_rfl, grob_class_surjective m I⟩
    refine ⟨(basisRestrictSupport k (grobStd m I)).map e, fun d => ?_⟩
    rw [Module.Basis.map_apply, ← grob_basisRestrictSupport_apply]
    rfl
  · intro hI d
    refine ⟨?_, grob_hilb_eq m hI d⟩
    rw [grob_hilb_eq m hI d, grob_hilb_eq m (grob_in_homogeneous m I) d, grob_std_in]

end Standard

/-! ### Radical membership and intersections -/

section Decide

variable {k : Type u} [Field k]

/-- The basis `{1}` belongs exactly to the unit ideal. -/
theorem grob_reduced_one {σ : Type v} (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ k)) :
    GrobReduced m J {1} ↔ (1 : MvPolynomial σ k) ∈ J := by
  constructor
  · exact fun h => h.basis.subset rfl
  · intro h
    refine ⟨grob_basis_of (Set.finite_singleton 1) (Set.singleton_subset_iff.mpr h) ?_ ?_, ?_, ?_⟩
    · rintro g rfl
      exact one_ne_zero
    · intro f _ _
      exact ⟨1, rfl, by rw [m.degree_one]; exact zero_le⟩
    · rintro g rfl
      exact m.leadingCoeff_one
    · rintro g rfl g' rfl hne
      exact absurd rfl hne

theorem grob_option_rename {σ : Type v} (f : MvPolynomial σ k) :
    optionEquivLeft k σ (rename some f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C, optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, optionEquivLeft_X_some, Polynomial.C_mul]

theorem grob_radical_aux {R S : Type*} [CommRing R] [CommRing S] (e : S ≃+* Polynomial R)
    (i : R →+* S) (t : S) (h1 : ∀ x, e (i x) = Polynomial.C x) (h2 : e t = Polynomial.X) {s : ℕ}
    (g : Fin s → R) (f : R) :
    (1 : S) ∈ Ideal.span (Set.range (fun j => i (g j)) ∪ {1 - t * i f}) ↔
      (1 : Polynomial R) ∈ (Ideal.span (Set.range g)).map Polynomial.C ⊔
        Ideal.span {1 - Polynomial.X * Polynomial.C f} := by
  set J := Ideal.span (Set.range (fun j => i (g j)) ∪ {1 - t * i f}) with hJ
  set K := (Ideal.span (Set.range g)).map Polynomial.C ⊔
    Ideal.span {1 - Polynomial.X * Polynomial.C f} with hK
  constructor
  · have h3 : J ≤ K.comap e := by
      rw [hJ, Ideal.span_le]
      rintro _ (⟨j, rfl⟩ | rfl)
      · change e (i (g j)) ∈ K
        rw [h1]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
      · change e (1 - t * i f) ∈ K
        rw [map_sub, map_one, map_mul, h1, h2]
        exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    intro h
    have h4 : e 1 ∈ K := h3 h
    rwa [map_one] at h4
  · have h3 : K ≤ J.comap e.symm := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨j, rfl⟩
        change e.symm (Polynomial.C (g j)) ∈ J
        rw [← h1, e.symm_apply_apply]
        exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
      · rintro _ rfl
        change e.symm (1 - Polynomial.X * Polynomial.C f) ∈ J
        rw [← h1, ← h2, ← map_mul, ← map_one e, ← map_sub, e.symm_apply_apply]
        exact Ideal.subset_span (Or.inr rfl)
    intro h
    have h4 : e.symm 1 ∈ J := h3 h
    rwa [map_one] at h4

/-- **Proposition (radical membership).** Let `I = (f₁, …, fₛ)` be an ideal of `P`, let `f` be in
`P`, and let `t` be a new variable. Fix any monomial order on `P[t]`. Then `f` is in `rad(I)`
exactly when the reduced Gröbner basis of `(f₁, …, fₛ, 1 - t f)` in `P[t]` is `{1}`.

In Lean: the variables of `P[t]` are the members of `Option (Fin n)`, and `t` is the variable
`none`. -/
@[book "prop:grob-radical-membership"]
theorem grob_radical_membership {n s : ℕ} (m : MonomialOrder (Option (Fin n)))
    (g : Fin s → MvPolynomial (Fin n) k) (f : MvPolynomial (Fin n) k) :
    f ∈ prspRadical (Ideal.span (Set.range g)) ↔
      GrobReduced m (Ideal.span (Set.range (fun i => rename some (g i)) ∪
        {1 - X none * rename some f})) {1} := by
  rw [nlst_rabinowitsch, grob_reduced_one]
  exact (grob_radical_aux (optionEquivLeft k (Fin n)).toRingEquiv (rename some).toRingHom (X none)
    grob_option_rename (optionEquivLeft_X_none k (Fin n)) g f).symm

/-- **Proposition (intersection of ideals).** Let `I = (f₁, …, fₛ)` and `J = (h₁, …, hₘ)` be ideals
of `P`, and let `t` be a new variable. Let `U` be the ideal of `P[t]` generated by all `t fᵢ` and
all `(1 - t) hⱼ`. Then the intersection of `I` and `J` is the intersection of `U` and `P`.

In Lean: the variables of `P[t]` are the members of `Option σ`, and `t` is the variable `none`. The
intersection of `U` and `P` is the preimage of `U` under the inclusion of `P`. -/
@[book "prop:grob-intersection"]
theorem grob_intersection {σ : Type v} {s s' : ℕ} (f : Fin s → MvPolynomial σ k)
    (h : Fin s' → MvPolynomial σ k) :
    Ideal.span (Set.range f) ⊓ Ideal.span (Set.range h) =
      (Ideal.span (Set.range (fun i => X none * rename some (f i)) ∪
        Set.range fun j => (1 - X none) * rename some (h j))).comap
          (rename (R := k) (some : σ → Option σ)) := by
  set U : Ideal (MvPolynomial (Option σ) k) :=
    Ideal.span (Set.range (fun i => X none * rename some (f i)) ∪
      Set.range fun j => (1 - X none) * rename some (h j)) with hU
  have key : ∀ (a : MvPolynomial (Option σ) k) {s : ℕ} (p : Fin s → MvPolynomial σ k),
      (∀ i, a * rename some (p i) ∈ U) → ∀ x ∈ Ideal.span (Set.range p),
        a * rename some x ∈ U := by
    intro a s p hp x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hp i
    | zero => rw [map_zero, mul_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact U.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, mul_left_comm]
      exact U.mul_mem_left _ hx
  let ρ : MvPolynomial σ k → MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k :=
    fun c => aeval fun o => o.elim c X
  have hρ : ∀ c x, ρ c (rename some x) = x := by
    intro c x
    simp only [ρ]
    rw [aeval_rename]
    exact aeval_X_left_apply x
  have hρX : ∀ c, ρ c (X none) = c := fun c => by simp [ρ]
  apply le_antisymm
  · rintro x ⟨hx1, hx2⟩
    have h1 := key (X none) f (fun i => Ideal.subset_span (Or.inl ⟨i, rfl⟩)) x hx1
    have h2 := key (1 - X none) h (fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)) x hx2
    have h3 := U.add_mem h1 h2
    rwa [← add_mul, add_sub_cancel, one_mul] at h3
  · intro x hx
    have h1 : U ≤ (Ideal.span (Set.range f)).comap (ρ 1) := by
      rw [hU, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change ρ 1 (X none * rename some (f i)) ∈ Ideal.span (Set.range f)
        rw [map_mul, hρX, hρ, one_mul]
        exact Ideal.subset_span ⟨i, rfl⟩
      · change ρ 1 ((1 - X none) * rename some (h j)) ∈ Ideal.span (Set.range f)
        rw [map_mul, map_sub, map_one, hρX, sub_self, zero_mul]
        exact Submodule.zero_mem _
    have h2 : U ≤ (Ideal.span (Set.range h)).comap (ρ 0) := by
      rw [hU, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change ρ 0 (X none * rename some (f i)) ∈ Ideal.span (Set.range h)
        rw [map_mul, hρX, zero_mul]
        exact Submodule.zero_mem _
      · change ρ 0 ((1 - X none) * rename some (h j)) ∈ Ideal.span (Set.range h)
        rw [map_mul, map_sub, map_one, hρX, hρ, sub_zero, one_mul]
        exact Ideal.subset_span ⟨j, rfl⟩
    have h3 := h1 hx
    have h4 := h2 hx
    rw [Ideal.mem_comap] at h3 h4
    change ρ 1 (rename some x) ∈ _ at h3
    change ρ 0 (rename some x) ∈ _ at h4
    rw [hρ] at h3 h4
    exact ⟨h3, h4⟩

end Decide

end Math3.A7
