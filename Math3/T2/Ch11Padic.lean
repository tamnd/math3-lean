/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Algebra.Polynomial.Identities
import Math3.T2.Ch08Quadratic
import Math3.Core

/-!
# p-adic numbers

This file states the chapter on absolute values and p-adic numbers. An absolute value on a
field is a real function with the rules of the usual one, and two of them are equivalent when
one is a positive power of the other. Ostrowski's theorem lists the absolute values on `ℚ`, and
the product formula ties them together. The completion `ℚ_p` of `ℚ` for `|x|_p` has the ring
`ℤ_p` of the `x` with `|x|_p ≤ 1`, a compact discrete valuation ring. Hensel's lemma lifts
roots of polynomials from approximate to exact ones, and a series in `ℚ_p` converges when its
terms tend to `0`. For a number field `K` the product formula holds over all places.

Not stated here: the rule that `|n| ≤ 1` for all integers `n` gives the ultrametric
inequality (a binomial estimate; Mathlib has no such lemma), the expansion of a p-adic number
in digits (the bijection between digit sequences and `ℤ_[p]` is not in Mathlib; it needs a
limit construction with `appr`), the periodic expansions of the rationals (stated through
those digits), Newton's iteration modulo `pⁿ` as an algorithm (its spec is the quadratic
convergence; Mathlib's `hensels_lemma` gives only the root), the square classes of `ℚ_[p]`
(Hensel's lemma with case work at `2`, long), the roots of unity in `ℚ_p` (Mathlib has no
Teichmüller lift; the count of the roots of `x^(p-1) = 1` via Hensel is long), Strassmann's
theorem (not in Mathlib; it needs Weierstrass preparation for power series), Nagell's theorem
(its proof uses Strassmann's theorem), the theorem on ternary forms and Legendre's algorithm
(they rest on Legendre's theorem of the quadratic fields chapter), the theorem of Hasse and
Minkowski (it needs Dirichlet's theorem and the theory of quadratic forms over `ℚ_p`, not in
Mathlib), the local degree `[K_p : ℚ_p] = e f` and the factors of `p` read off from the
completions (they need the completion of a Dedekind ring at a prime; Mathlib has
`adicCompletion` but not this degree), and the homeomorphism of `ℤ₂` with the Cantor set (it
needs the digit expansion and a topology argument). Within the stated results the following
parts are left out: the form of equivalence by sequences that tend to `0`, the uniqueness of
the extension to the completion, the valuation and the count of certain digits in arithmetic
with stated precision, the bound for Newton's sequence in Hensel's lemma, the exchange of the
order in double series, and the list of the places of a number field.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Filter Topology NumberField

namespace Math3.T2

/-- **Absolute value.** Let $F$ be a field. An **absolute value on a field** $F$ is a function
that gives each $x \in F$ a real number $\lvert x \rvert \geq 0$ such that for all
$x, y \in F$: $\lvert x \rvert = 0$ exactly when $x = 0$;
$\lvert xy \rvert = \lvert x \rvert \lvert y \rvert$;
$\lvert x + y \rvert \leq \lvert x \rvert + \lvert y \rvert$. It is *trivial* if
$\lvert x \rvert = 1$ for all $x \neq 0$. It is a **nonarchimedean absolute value** if it
satisfies the stronger rule $\lvert x + y \rvert \leq \max(\lvert x \rvert, \lvert y \rvert)$.
Otherwise it is *archimedean*.

In Lean: Mathlib's `AbsoluteValue F ℝ`, whose fields give `abv x ≥ 0`, `abv x = 0 ↔ x = 0`,
`abv (x * y) = abv x * abv y` and `abv (x + y) ≤ abv x + abv y`. An absolute value `v` is
trivial when `¬ v.IsNontrivial`, and nonarchimedean when `IsNonarchimedean v`. -/
@[book "def:padl-absolute-value"]
abbrev AbsoluteValueBook (F : Type*) [Field F] : Type _ :=
  AbsoluteValue F ℝ

/-- Two real absolute values are equivalent in Mathlib's sense `IsEquiv` exactly when one is a
positive power of the other. -/
theorem isEquiv_iff_rpow_book {F : Type*} [Field F] {v w : AbsoluteValue F ℝ} :
    v.IsEquiv w ↔ ∃ s : ℝ, 0 < s ∧ ∀ x, v x = w x ^ s := by
  constructor
  · intro h
    obtain ⟨c, hc, hcw⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 h.symm
    exact ⟨c, hc, fun x => (congrFun hcw x).symm⟩
  · rintro ⟨c, hc, h⟩
    exact (AbsoluteValue.isEquiv_iff_exists_rpow_eq.2
      ⟨c, hc, funext fun x => (h x).symm⟩).symm

/-- Equivalence of absolute values as a relation on the nontrivial absolute values of `K`. -/
def placeSetoidBook (K : Type*) [Field K] :
    Setoid {v : AbsoluteValue K ℝ // v.IsNontrivial} where
  r v w := v.1.IsEquiv w.1
  iseqv := ⟨fun v => AbsoluteValue.IsEquiv.refl v.1, fun h => h.symm,
    fun h₁ h₂ => h₁.trans h₂⟩

/-- **Equivalent absolute values, places.** Two absolute values on $F$ are *equivalent* if
there is $s > 0$ with $\lvert x \rvert_1 = \lvert x \rvert_2^s$ for all $x \in F$. Let $K$ be a
number field. A **place of a number field** $K$ is a class of equivalent nontrivial absolute
values on $K$.

In Lean: the quotient of the nontrivial `AbsoluteValue K ℝ` by `placeSetoidBook K`, which is
Mathlib's `IsEquiv`. The theorem `placeBook_mk_eq_iff` shows that two absolute values give the
same place exactly when one is a positive power of the other. The definition is made for any
field `K`. -/
@[book "def:padl-place"]
def PlaceBook (K : Type*) [Field K] : Type _ :=
  Quotient (placeSetoidBook K)

theorem placeBook_mk_eq_iff {K : Type*} [Field K]
    (v w : {v : AbsoluteValue K ℝ // v.IsNontrivial}) :
    Quotient.mk (placeSetoidBook K) v = Quotient.mk (placeSetoidBook K) w ↔
      ∃ s : ℝ, 0 < s ∧ ∀ x, v.1 x = w.1 x ^ s := by
  rw [Quotient.eq]
  exact isEquiv_iff_rpow_book

/-- **Equivalence by the unit ball.** For two nontrivial absolute values $\lvert x \rvert_1$ and
$\lvert x \rvert_2$ on a field $F$ the following are equivalent: (1) they are equivalent;
(2) a sequence in $F$ converges to $0$ for the first exactly when it converges to $0$ for the
second; (3) for every $x \in F$ with $\lvert x \rvert_1 < 1$ we have $\lvert x \rvert_2 < 1$.

In Lean: (1) and (3) are equivalent, with (1) in the form `v x = w x ^ s` for some `s > 0`.
Only `v` needs to be nontrivial. Partial: the form (2) with sequences is left out. -/
@[book "prop:padl-equivalent"]
theorem absoluteValue_equivalent_book {F : Type*} [Field F] {v w : AbsoluteValue F ℝ}
    (hv : v.IsNontrivial) :
    (∃ s : ℝ, 0 < s ∧ ∀ x, v x = w x ^ s) ↔ ∀ x, v x < 1 → w x < 1 := by
  rw [← isEquiv_iff_rpow_book]
  exact ⟨fun h x => (h.lt_one_iff (x := x)).1, AbsoluteValue.isEquiv_of_lt_one_imp hv⟩

/-- **Ostrowski.** Let $\lvert x \rvert$ be a nontrivial absolute value on $\mathbb{Q}$. Then
exactly one of the following holds: (1) there is $s$ with $0 < s \leq 1$ and
$\lvert x \rvert = \lvert x \rvert_\infty^s$ for all $x \in \mathbb{Q}$; (2) there are one
prime $p$ and one $s > 0$ with $\lvert x \rvert = \lvert x \rvert_p^s$ for all
$x \in \mathbb{Q}$. So the places of $\mathbb{Q}$ are $\infty$ and the primes.

In Lean: the first part is the disjunction, with `∃!` for the prime `p`, and the second part
says that the two cases do not both hold. Here `|x|_p` is `padicNorm p x`. The last sentence is
read off the disjunction and is not stated with `PlaceBook`. -/
@[book "thm:padl-ostrowski"]
theorem ostrowski_book (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    ((∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ x : ℚ, f x = |(x : ℝ)| ^ s) ∨
      ∃! p : ℕ, p.Prime ∧ ∃ s : ℝ, 0 < s ∧ ∀ x : ℚ, f x = (padicNorm p x : ℝ) ^ s) ∧
    ¬ ((∃ s : ℝ, 0 < s ∧ ∀ x : ℚ, f x = |(x : ℝ)| ^ s) ∧
      ∃ p : ℕ, p.Prime ∧ ∃ s : ℝ, 0 < s ∧ ∀ x : ℚ, f x = (padicNorm p x : ℝ) ^ s) := by
  have key : ∀ g : AbsoluteValue ℚ ℝ, f.IsEquiv g ↔ ∃ s : ℝ, 0 < s ∧ ∀ x, f x = g x ^ s :=
    fun g => isEquiv_iff_rpow_book
  have hr : ∀ x : ℚ, Rat.AbsoluteValue.real x = |(x : ℝ)| := fun x => by simp
  have hreal : f.IsEquiv Rat.AbsoluteValue.real ↔
      ∃ s : ℝ, 0 < s ∧ ∀ x : ℚ, f x = |(x : ℝ)| ^ s := by
    rw [key]
    simp only [hr]
  have hpad : ∀ p : ℕ, (∃ _ : Fact p.Prime, f ≈ Rat.AbsoluteValue.padic p) ↔
      (p.Prime ∧ ∃ s : ℝ, 0 < s ∧ ∀ x : ℚ, f x = (padicNorm p x : ℝ) ^ s) := by
    intro p
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp.out, by simpa only [Rat.AbsoluteValue.padic_eq_padicNorm] using (key _).1 h⟩
    · rintro ⟨hp, hs⟩
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨this, (key _).2 (by simpa only [Rat.AbsoluteValue.padic_eq_padicNorm] using hs)⟩
  constructor
  · rcases Rat.AbsoluteValue.equiv_real_or_padic f hf with h | h
    · obtain ⟨s, hs, hfs⟩ := hreal.1 h
      refine Or.inl ⟨s, hs, ?_, hfs⟩
      have h2 : f 2 ≤ 2 := by
        calc f 2 = f (1 + 1) := by norm_num
          _ ≤ f 1 + f 1 := f.add_le 1 1
          _ = 2 := by rw [f.map_one]; norm_num
      have e : f 2 = (2 : ℝ) ^ s := by
        rw [hfs]
        norm_num
      exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (by rw [Real.rpow_one, ← e]; exact h2)
    · exact Or.inr ((existsUnique_congr hpad).1 h)
  · rintro ⟨h1, p, hp, h2⟩
    have : Fact p.Prime := ⟨hp⟩
    have e1 := hreal.2 h1
    have e2 : f.IsEquiv (Rat.AbsoluteValue.padic p) :=
      (key _).2 (by simpa only [Rat.AbsoluteValue.padic_eq_padicNorm] using h2)
    exact Rat.AbsoluteValue.not_real_isEquiv_padic p (e1.symm.trans e2)

/-- For `n ≠ 0` and a finite set `T` of primes that contains all primes below some `m > n`,
the product of `n` and of the `|n|_q` over `q ∈ T` is `1`. -/
theorem natCast_mul_prod_padicNorm_book {n m : ℕ} (hn : n ≠ 0) (hnm : n < m) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime) (hTm : ∀ q, q < m → q.Prime → q ∈ T) :
    (n : ℚ) * ∏ q ∈ T, padicNorm q (n : ℚ) = 1 := by
  have h1 : ∀ q ∈ T, padicNorm q (n : ℚ) = ((q : ℚ) ^ multiplicity q n)⁻¹ := by
    intro q hq
    have : Fact q.Prime := ⟨hT q hq⟩
    rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.2 hn), padicValRat.of_nat, zpow_neg,
      zpow_natCast]
  have hsub : (Finset.range m).filter Nat.Prime ⊆ T := fun q hq => by
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact hTm q hq.1 hq.2
  have h2 : ∏ q ∈ T, (q : ℚ) ^ multiplicity q n = n := by
    rw [← Finset.prod_subset hsub ?_]
    · exact_mod_cast Nat.prod_pow_prime_multiplicity n hn m hnm
    · intro q hqT hqP
      have hq := hT q hqT
      have hqm : m ≤ q := by
        by_contra hc
        exact hqP (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩)
      have hnd : ¬ q ∣ n := fun hd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
        omega
      rw [multiplicity_eq_zero_of_not_dvd hnd, pow_zero]
  rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib, h2]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)

/-- **Product formula.** Let $x$ be a nonzero rational number. Then $\lvert x \rvert_p = 1$
for all primes $p$ but finitely many, and
$\lvert x \rvert_\infty \cdot \prod_p \lvert x \rvert_p = 1$.

In Lean: `|x|_p` is `padicNorm p x`, and the product over all primes is the product over any
finite set `S` of primes that holds every `p` with `|x|_p ≠ 1`. -/
@[book "prop:padl-product"]
theorem product_formula_book {x : ℚ} (hx : x ≠ 0) :
    {q : ℕ | q.Prime ∧ padicNorm q x ≠ 1}.Finite ∧
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∀ q, q.Prime → padicNorm q x ≠ 1 → q ∈ S) →
      |x| * ∏ q ∈ S, padicNorm q x = 1 := by
  have ha0 : x.num.natAbs ≠ 0 := by simp [hx]
  have hb0 : x.den ≠ 0 := x.den_nz
  have hnum : ∀ q : ℕ, q.Prime →
      padicNorm q (x.num : ℚ) = padicNorm q (x.num.natAbs : ℚ) := by
    intro q hq
    have : Fact q.Prime := ⟨hq⟩
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (x.num : ℚ) with h | h
    · rw [h]
    · rw [h, padicNorm.neg]
  have hsplit : ∀ q : ℕ, q.Prime →
      padicNorm q x = padicNorm q (x.num.natAbs : ℚ) / padicNorm q (x.den : ℚ) := by
    intro q hq
    have : Fact q.Prime := ⟨hq⟩
    conv_lhs => rw [← Rat.num_div_den x]
    rw [padicNorm.div, hnum q hq]
  have habs : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  have hfin : ∀ q : ℕ, q.Prime → x.num.natAbs + x.den + 1 ≤ q → padicNorm q x = 1 := by
    intro q hq hqm
    have : Fact q.Prime := ⟨hq⟩
    rw [hsplit q hq, (padicNorm.nat_eq_one_iff _).2, (padicNorm.nat_eq_one_iff _).2, div_one]
    · intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hd
      omega
    · intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
      omega
  refine ⟨?_, ?_⟩
  · refine (Finset.range (x.num.natAbs + x.den + 1)).finite_toSet.subset ?_
    rintro q ⟨hq, hq1⟩
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hq1 (hfin q hq (not_lt.1 hc))
  · intro S hS hS1
    set T := S ∪ (Finset.range (x.num.natAbs + x.den + 1)).filter Nat.Prime with hTdef
    have hsub : S ⊆ T := Finset.subset_union_left
    have hTp : ∀ q ∈ T, q.Prime := by
      intro q hq
      rcases Finset.mem_union.1 hq with h | h
      · exact hS q h
      · exact (Finset.mem_filter.1 h).2
    have hTm : ∀ q, q < x.num.natAbs + x.den + 1 → q.Prime → q ∈ T := fun q hq hqp =>
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hqp⟩)
    have hone : ∀ q ∈ T, q ∉ S → padicNorm q x = 1 := fun q hq hqS => by
      by_contra hne
      exact hqS (hS1 q (hTp q hq) hne)
    rw [Finset.prod_subset hsub hone, Finset.prod_congr rfl (fun q hq => hsplit q (hTp q hq)),
      Finset.prod_div_distrib, habs, div_mul_div_comm,
      natCast_mul_prod_padicNorm_book ha0 (by omega) hTp hTm,
      natCast_mul_prod_padicNorm_book hb0 (by omega) hTp hTm, div_one]

/-- **Completion of a field.** Let $F$ be a field with an absolute value, and let $\hat F$ be
its completion as a metric space. The sum, the product and the absolute value of $F$ extend to
$\hat F$ by limits, and they make $\hat F$ a field with an absolute value. If the absolute value
of $F$ is nonarchimedean, so is the one of $\hat F$.

In Lean: Mathlib's `v.Completion`, the completion of `F` with the metric of `v` (the type
`WithAbs v`), is a complete normed field. The map from `WithAbs v` keeps sums, products and the
absolute value and has dense image, and the norm of the completion is nonarchimedean when `v`
is. Partial: that the extension is unique is left out. -/
@[book "lem:padl-completion"]
theorem completion_book {F : Type*} [Field F] (v : AbsoluteValue F ℝ) :
    CompleteSpace v.Completion ∧
    (∀ x y : WithAbs v, ((x + y : WithAbs v) : v.Completion) = x + y ∧
      ((x * y : WithAbs v) : v.Completion) = x * y) ∧
    (∀ x : WithAbs v, ‖(x : v.Completion)‖ = v x.ofAbs) ∧
    DenseRange ((↑) : WithAbs v → v.Completion) ∧
    (IsNonarchimedean v → IsNonarchimedean (fun x : v.Completion => ‖x‖)) := by
  refine ⟨inferInstance, fun x y => ⟨AbsoluteValue.Completion.coe_add x y,
    AbsoluteValue.Completion.coe_mul x y⟩, AbsoluteValue.Completion.norm_coe,
    AbsoluteValue.Completion.denseRange_coe v, fun h x y => ?_⟩
  beta_reduce
  refine AbsoluteValue.Completion.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a => ?_)
  refine AbsoluteValue.Completion.induction_on y
    (isClosed_le (by fun_prop) (by fun_prop)) (fun b => ?_)
  rw [← AbsoluteValue.Completion.coe_add, AbsoluteValue.Completion.norm_coe,
    AbsoluteValue.Completion.norm_coe, AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_add]
  exact h a.ofAbs b.ofAbs

variable {p : ℕ} [Fact p.Prime]

/-- **The p-adic integers as a ring.** The **ring of p-adic integers** is
$\mathbb{Z}_p = \{x \in \mathbb{Q}_p : \lvert x \rvert_p \leq 1\}$.

In Lean: Mathlib's `ℤ_[p]`, the subtype of the `x : ℚ_[p]` with `‖x‖ ≤ 1`. -/
@[book "def:padl-integers"]
abbrev PadicIntegersBook (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p]

/-- **The ring $\mathbb{Z}_p$.** (1) $\mathbb{Z}_p$ is a discrete valuation ring with
uniformizer $p$ and field of fractions $\mathbb{Q}_p$. Its units are the $x$ with
$\lvert x \rvert_p = 1$, and its nonzero ideals are $p^k\mathbb{Z}_p$ for $k \geq 0$.
(2) For $k \geq 0$ the inclusion $\mathbb{Z} \to \mathbb{Z}_p$ gives an isomorphism
$\mathbb{Z}/p^k\mathbb{Z} \cong \mathbb{Z}_p/p^k\mathbb{Z}_p$. In particular $\mathbb{Z}$ is
dense in $\mathbb{Z}_p$, and the residue field is $\mathbb{F}_p$.

In Lean: the uniformizer is the irreducible element `p`. For (2), the map
`ℤ → ℤ_[p] ⧸ (p^k)` is onto with kernel `(p^k)`, and the residue field is given by a ring
isomorphism with `ZMod p`. -/
@[book "prop:padl-ring"]
theorem padicInt_ring_book :
    (IsDiscreteValuationRing ℤ_[p] ∧ Irreducible (p : ℤ_[p]) ∧ IsFractionRing ℤ_[p] ℚ_[p] ∧
      (∀ x : ℤ_[p], IsUnit x ↔ ‖x‖ = 1) ∧
      ∀ s : Ideal ℤ_[p], s ≠ ⊥ → ∃ k : ℕ, s = Ideal.span {(p : ℤ_[p]) ^ k}) ∧
    (∀ k : ℕ,
      Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k})).comp (Int.castRingHom ℤ_[p])) ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k})).comp
        (Int.castRingHom ℤ_[p])) = Ideal.span {(p : ℤ) ^ k}) ∧
    DenseRange (Int.cast : ℤ → ℤ_[p]) ∧
    Nonempty (IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p) := by
  refine ⟨⟨inferInstance, PadicInt.irreducible_p, inferInstance, fun x => PadicInt.isUnit_iff,
    fun s hs => PadicInt.ideal_eq_span_pow_p hs⟩, fun k => ⟨?_, ?_⟩,
    PadicInt.denseRange_intCast, ⟨PadicInt.residueField⟩⟩
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(y.appr k : ℤ), ?_⟩
    rw [RingHom.comp_apply, eq_intCast, Int.cast_natCast, Ideal.Quotient.eq]
    have := neg_mem (PadicInt.appr_spec k y)
    rwa [neg_sub] at this
  · ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Int.coe_castRingHom,
      Ideal.Quotient.eq_zero_iff_mem, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton, Nat.cast_pow]

/-- **Compactness.** The space $\mathbb{Z}_p$ is compact. So every closed ball of
$\mathbb{Q}_p$ is compact, and every bounded sequence in $\mathbb{Q}_p$ has a convergent
subsequence.

In Lean: `CompactSpace ℤ_[p]`, compact closed balls in `ℚ_[p]`, and a strictly increasing
`φ` with `u ∘ φ` convergent for a sequence `u` with bounded range. -/
@[book "prop:padl-compact"]
theorem padic_compact_book :
    CompactSpace ℤ_[p] ∧ (∀ (x : ℚ_[p]) (r : ℝ), IsCompact (Metric.closedBall x r)) ∧
    ∀ u : ℕ → ℚ_[p], Bornology.IsBounded (Set.range u) →
      ∃ c : ℚ_[p], ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 c) := by
  refine ⟨inferInstance, fun x r => isCompact_closedBall x r, fun u hu => ?_⟩
  obtain ⟨c, -, φ, hφ, h⟩ := tendsto_subseq_of_bounded hu (fun n => Set.mem_range_self n)
  exact ⟨c, φ, hφ, h⟩

/-- **Arithmetic with stated precision.** Input: two $p$-adic numbers $p^v(u + O(p^n))$ in the
form of the type `Num`. Output: their sum and their product with the digits that are certain.

In Lean: the step on the digits, for two numbers known modulo `p^n`, gives their sum and their
product modulo `p^n`. The theorem `padicArithModBook_spec` says that this gives the classes
modulo `p^n` of the sum and the product in `ℤ_[p]`, through Mathlib's ring map
`PadicInt.toZModPow`. Partial: the shift by the valuations `v` and the count of the certain
digits of a sum or product of numbers with different `v` and `n` are left out. -/
@[book "alg:padl-arithmetic"]
def padicArithModBook (p n : ℕ) (a b : ZMod (p ^ n)) : ZMod (p ^ n) × ZMod (p ^ n) :=
  (a + b, a * b)

theorem padicArithModBook_spec (n : ℕ) (x y : ℤ_[p]) :
    padicArithModBook p n (PadicInt.toZModPow n x) (PadicInt.toZModPow n y) =
      (PadicInt.toZModPow n (x + y), PadicInt.toZModPow n (x * y)) := by
  simp only [padicArithModBook, map_add, map_mul]

/-- **Hensel's lemma.** Let $f(x) \in \mathbb{Z}_p[x]$ and $a \in \mathbb{Z}_p$ with
$\lvert f(a) \rvert_p < \lvert f'(a) \rvert_p^2$. Then there is exactly one root
$\xi \in \mathbb{Z}_p$ of $f(x)$ with $\lvert \xi - a \rvert_p < \lvert f'(a) \rvert_p$. It
satisfies $\lvert \xi - a \rvert_p = \lvert f(a)/f'(a) \rvert_p$ and
$\lvert f'(\xi) \rvert_p = \lvert f'(a) \rvert_p$. Let
$t = \lvert f(a) \rvert_p/\lvert f'(a) \rvert_p^2 < 1$. The sequence $a_0 = a$,
$a_{n + 1} = a_n - f(a_n)/f'(a_n)$ is defined, and
$\lvert \xi - a_n \rvert_p \leq \lvert f'(a) \rvert_p\, t^{2^n}$ for all $n$.

In Lean: from Mathlib's `hensels_lemma`, with the distance `‖ξ - a‖` computed from a Taylor
expansion of `f` at `a`. Partial: the bound for Newton's sequence `a_n` is left out. -/
@[book "thm:padl-hensel"]
theorem hensel_book {F : Polynomial ℤ_[p]} {a : ℤ_[p]}
    (h : ‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2) :
    ∃ ξ : ℤ_[p], F.eval ξ = 0 ∧ ‖ξ - a‖ < ‖F.derivative.eval a‖ ∧
      (∀ η : ℤ_[p], F.eval η = 0 → ‖η - a‖ < ‖F.derivative.eval a‖ → η = ξ) ∧
      ‖ξ - a‖ = ‖F.eval a‖ / ‖F.derivative.eval a‖ ∧
      ‖F.derivative.eval ξ‖ = ‖F.derivative.eval a‖ := by
  have h' : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using h
  obtain ⟨z, hz, hlt, hder, huniq⟩ := hensels_lemma h'
  simp only [Polynomial.coe_aeval_eq_eval] at hz hlt hder huniq
  refine ⟨z, hz, hlt, huniq, ?_, hder⟩
  have hsq : 0 < ‖F.derivative.eval a‖ ^ 2 := (norm_nonneg _).trans_lt h
  have hd0 : 0 < ‖F.derivative.eval a‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at hsq
    simp at hsq
  rw [eq_div_iff hd0.ne']
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion F a (z - a)
  have haz : a + (z - a) = z := by ring
  rw [haz, hz] at hk
  have hfa : F.eval a = -(F.derivative.eval a * (z - a) + k * (z - a) ^ 2) := by
    linear_combination -hk
  rcases eq_or_ne (z - a) 0 with he | he
  · rw [he, norm_zero, zero_mul, hfa, he]
    simp
  · have he0 : 0 < ‖z - a‖ := norm_pos_iff.2 he
    have hsmall : ‖k * (z - a) ^ 2‖ < ‖F.derivative.eval a * (z - a)‖ := by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖k‖ * ‖z - a‖ ^ 2 ≤ 1 * ‖z - a‖ ^ 2 := by
            gcongr
            exact PadicInt.norm_le_one k
        _ = ‖z - a‖ * ‖z - a‖ := by ring
        _ < ‖F.derivative.eval a‖ * ‖z - a‖ := mul_lt_mul_of_pos_right hlt he0
    rw [hfa, norm_neg, PadicInt.norm_add_eq_max_of_ne hsmall.ne', max_eq_left hsmall.le,
      norm_mul, mul_comm]

/-- **Terms that tend to 0.** A series $a_0 + a_1 + a_2 + \cdots$ in $\mathbb{Q}_p$ converges
exactly when $a_n \to 0$. Then
$\bigl\lvert \sum a_n \bigr\rvert_p \leq \max_n \lvert a_n \rvert_p$. If the numbers $b_{kj}$
for $k, j \geq 0$ satisfy $\lvert b_{kj} \rvert_p \leq \varepsilon_{\max(k, j)}$ with
$\varepsilon_n \to 0$, then $\sum_k\sum_j b_{kj} = \sum_j\sum_k b_{kj}$.

In Lean: the partial sums converge exactly when `a n → 0`, and so does Mathlib's `Summable a`;
the bound is `‖∑' n, a n‖ ≤ ⨆ n, ‖a n‖`. Partial: the exchange of the order in the double
series is left out. -/
@[book "lem:padl-terms"]
theorem padic_series_book (a : ℕ → ℚ_[p]) :
    ((∃ s : ℚ_[p], Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 s)) ↔
      Tendsto a atTop (𝓝 0)) ∧
    (Summable a ↔ Tendsto a atTop (𝓝 0)) ∧
    ‖∑' n, a n‖ ≤ ⨆ n, ‖a n‖ := by
  have hs : Summable a ↔ Tendsto a atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero a
  refine ⟨⟨?_, fun h => ⟨_, (hs.2 h).hasSum.tendsto_sum_nat⟩⟩, hs,
    IsUltrametricDist.norm_tsum_le a⟩
  rintro ⟨s, h⟩
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h1
  refine h1.congr fun n => ?_
  simp [Finset.sum_range_succ]

/-- **The places of $K$ and the product formula.** (1) Every nontrivial absolute value on $K$
is equivalent to $\lvert x \rvert_{\mathfrak{p}}$ for one prime $\mathfrak{p}$, or to
$\lvert \sigma(x) \rvert$ for one embedding $\sigma$, which is unique up to conjugation.
(2) Let $x \in K^\times$. Then $\lvert x \rvert_v = 1$ for all but finitely many places $v$,
and $\prod_v \lvert x \rvert_v = 1$. Here $v$ runs through the primes and through the
embeddings up to conjugation.

In Lean: part (2), with the places of `K` given as Mathlib's `InfinitePlace K` and
`FinitePlace K`; a complex place enters the product with the power `w.mult = 2`. Partial: the
list of the places in part (1) is left out. -/
@[book "thm:padl-places"]
theorem places_product_formula_book {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) :
    (Function.mulSupport fun w : FinitePlace K => w x).Finite ∧
    (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ w : FinitePlace K, w x = 1 :=
  ⟨FinitePlace.hasFiniteMulSupport hx, prod_abs_eq_one hx⟩

end Math3.T2
