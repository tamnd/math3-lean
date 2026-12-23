/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.FieldTheory.Finite.Basic
import Math3.Core

/-!
# T5 Local Fields, Chapter 1: absolute values

This file states the chapter on absolute values and valued fields. It covers:

* valued fields and places;
* fields of characteristic `p`, whose absolute values are nonarchimedean, and finite fields,
  whose absolute values are trivial;
* discs in a nonarchimedean field: each point is a center, two discs are nested or disjoint,
  discs are open and closed, and two disjoint discs have a fixed distance;
* the valuation ring, the maximal ideal and the residue field;
* subgroups of `ℝ`, which are discrete or dense;
* the valuation ring decides a nonarchimedean absolute value;
* an element that is large at one place and small at the others, weak approximation, and the
  density of a field in the product of its completions;
* Ostrowski's theorem for `k(t)`, in the form of valuations;
* the product formula for a polynomial, as the sum of the degrees of its prime factors;
* the Gauss norm on polynomials and the integrality of monic factors.

Not stated here: the archimedean part of the result on the characteristic, the factor two
lemma, Ostrowski's theorem on complete archimedean fields in the form with an exponent, and
archimedean places as embeddings into `ℂ`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Filter Topology Metric Polynomial

namespace Math3.T5

/-- **Valued field.** A **valued field** is a field $K$ together with an absolute value
$\lvert x \rvert$ on $K$. It is called nonarchimedean, archimedean, trivial or complete if its
absolute value has this property.

In Lean: the type of the absolute values `AbsoluteValue K ℝ` of a field `K`. The field with the
metric of `v` is Mathlib's `WithAbs v`, and its completion is `v.Completion`. -/
@[book "def:labs-valued-field"]
abbrev ValuedFieldBook (K : Type*) [Field K] : Type _ :=
  AbsoluteValue K ℝ

/-- Equivalence of absolute values as a relation on the nontrivial absolute values of `K`. -/
def placeSetoidBook (K : Type*) [Field K] :
    Setoid {v : AbsoluteValue K ℝ // v.IsNontrivial} where
  r v w := v.1.IsEquiv w.1
  iseqv := ⟨fun v => AbsoluteValue.IsEquiv.refl v.1, fun h => h.symm,
    fun h₁ h₂ => h₁.trans h₂⟩

/-- **Place.** A **place of a field** $K$ is a class of equivalent nontrivial absolute values on
$K$.

In Lean: the quotient of the nontrivial `AbsoluteValue K ℝ` by Mathlib's `IsEquiv`. -/
@[book "def:labs-place"]
def PlaceBook (K : Type*) [Field K] : Type _ :=
  Quotient (placeSetoidBook K)

/-- **Absolute values and the characteristic.** (1) Every absolute value on a field of
characteristic $p > 0$ is nonarchimedean. (2) Let $K$ be an algebraic extension of a finite
field. Then $K$ has only the trivial absolute value.

In Lean: (1) for a normed field `K` of characteristic `p`, whose metric is then ultrametric,
from `isUltrametricDist_iff_forall_norm_natCast_le_one`; (2) for a finite field. Partial: part
(2) for infinite algebraic extensions and part (3) on archimedean fields are left out. -/
@[book "prop:labs-characteristic-p"]
theorem labs_characteristic_p :
    (∀ (K : Type*) [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p], IsUltrametricDist K) ∧
      ∀ (K : Type*) [Field K] [Fintype K] (v : AbsoluteValue K ℝ) (x : K), x ≠ 0 → v x = 1 := by
  refine ⟨fun K _ p hp _ => ?_, fun K _ _ v x hx => ?_⟩
  · rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
    intro n
    have hmap : (ZMod.castHom (dvd_refl p) K) (n : ZMod p) = n := map_natCast _ n
    by_cases h0 : (n : ZMod p) = 0
    · rw [← hmap, h0, map_zero, norm_zero]
      exact zero_le_one
    · have h1 : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
      have h2 : (n : K) ^ (p - 1) = 1 := by rw [← hmap, ← map_pow, h1, map_one]
      have h3 : ‖(n : K)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
      have hp : p - 1 ≠ 0 := by have := hp.out.two_le; omega
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).1 h3).le
  · have h1 : x ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
    have h2 : v x ^ (Fintype.card K - 1) = 1 := by rw [← map_pow, h1, map_one]
    have hq : Fintype.card K - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := K); omega
    exact (pow_eq_one_iff_of_nonneg (v.nonneg x) hq).1 h2

/-- **Discs in a nonarchimedean field.** Let $K$ be a nonarchimedean valued field. (1) Every
point of a disc is a center: if $b \in D(a, r)$, then $D(b, r) = D(a, r)$. The same holds for
open discs. (2) Two discs, open or closed, are disjoint, or one of them contains the other.
(3) Every disc, open or closed, is both an open set and a closed set of $K$. (4) Let $A$ and $B$
be disjoint discs. Then $\lvert a - b \rvert$ is the same number for all $a \in A$ and
$b \in B$.

In Lean: `K` is a normed field with an ultrametric distance, `D(a, r)` is `closedBall a r` and
the open disc is `ball a r`, with `r > 0`. Partial: part (2) is stated for two closed or two
open discs, and part (4) for two closed discs. -/
@[book "prop:labs-discs"]
theorem labs_discs {K : Type*} [NormedField K] [IsUltrametricDist K] :
    (∀ (a b : K) (r : ℝ), b ∈ closedBall a r → closedBall b r = closedBall a r) ∧
    (∀ (a b : K) (r : ℝ), b ∈ ball a r → ball b r = ball a r) ∧
    (∀ (a b : K) (r s : ℝ), closedBall a r ⊆ closedBall b s ∨ closedBall b s ⊆ closedBall a r ∨
      Disjoint (closedBall a r) (closedBall b s)) ∧
    (∀ (a b : K) (r s : ℝ), ball a r ⊆ ball b s ∨ ball b s ⊆ ball a r ∨
      Disjoint (ball a r) (ball b s)) ∧
    (∀ (a : K) (r : ℝ), 0 < r → IsClopen (closedBall a r) ∧ IsClopen (ball a r)) ∧
    (∀ (a b : K) (r s : ℝ), Disjoint (closedBall a r) (closedBall b s) →
      ∀ x ∈ closedBall a r, ∀ y ∈ closedBall b s, dist x y = dist a b) := by
  refine ⟨fun a b r h => (IsUltrametricDist.closedBall_eq_of_mem h).symm,
    fun a b r h => (IsUltrametricDist.ball_eq_of_mem h).symm,
    fun a b r s => IsUltrametricDist.closedBall_subset_trichotomy a b r s,
    fun a b r s => IsUltrametricDist.ball_subset_trichotomy a b r s,
    fun a r hr => ⟨IsUltrametricDist.isClopen_closedBall a hr.ne',
      IsUltrametricDist.isClopen_ball a r⟩, ?_⟩
  intro a b r s hd x hx y hy
  rw [mem_closedBall] at hx hy
  have hr0 : 0 ≤ r := dist_nonneg.trans hx
  have hs0 : 0 ≤ s := dist_nonneg.trans hy
  have hab : r < dist a b := by
    by_contra! h
    exact Set.disjoint_left.1 hd (mem_closedBall.2 (by rwa [dist_comm] at h))
      (mem_closedBall_self hs0)
  have hba : s < dist a b := by
    by_contra! h
    exact Set.disjoint_left.1 hd (mem_closedBall_self hr0) (mem_closedBall.2 h)
  apply le_antisymm
  · calc dist x y ≤ max (dist x a) (dist a y) := IsUltrametricDist.dist_triangle_max _ _ _
      _ ≤ max (dist x a) (max (dist a b) (dist b y)) :=
          max_le_max le_rfl (IsUltrametricDist.dist_triangle_max _ _ _)
      _ ≤ dist a b := by
          rw [dist_comm b y]
          exact max_le (hx.trans hab.le) (max_le le_rfl (hy.trans hba.le))
  · by_contra! h
    have h1 : dist a b ≤ max (dist a x) (dist x b) := IsUltrametricDist.dist_triangle_max _ _ _
    have h2 : dist x b ≤ max (dist x y) (dist y b) := IsUltrametricDist.dist_triangle_max _ _ _
    rw [dist_comm a x] at h1
    have : dist a b ≤ max (dist x a) (max (dist x y) (dist y b)) :=
      h1.trans (max_le_max le_rfl h2)
    have h3 : max (dist x a) (max (dist x y) (dist y b)) < dist a b :=
      max_lt (hx.trans_lt hab) (max_lt h (hy.trans_lt hba))
    exact absurd this (not_le.2 h3)

/-- The valuation ring `{x | ‖x‖ ≤ 1}` of a field with an ultrametric norm. -/
def integerRingBook (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

/-- The maximal ideal `{x | ‖x‖ < 1}` of the valuation ring. -/
def maxIdealBook (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Ideal (integerRingBook K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : K)‖ * ‖(x : K)‖ ≤ 1 * ‖(x : K)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

/-- **Residue field.** Let $K$ be a nonarchimedean valued field. The ring $\mathcal{O}_K$ is the
valuation ring of $K$. The field $k = \mathcal{O}_K/\mathfrak{m}_K$ is the **residue field of a
valued field** $K$.

In Lean: `K` is a normed field with an ultrametric norm, `integerRingBook K` is the subring of
the `x` with `‖x‖ ≤ 1`, and `maxIdealBook K` is the ideal of the `x` with `‖x‖ < 1`. The
residue field is the quotient. -/
@[book "def:labs-residue-field"]
abbrev ResidueFieldBook (K : Type*) [NormedField K] [IsUltrametricDist K] : Type _ :=
  integerRingBook K ⧸ maxIdealBook K

/-- **Discrete or dense.** Let $\Gamma \subseteq \mathbb{R}$ be a subgroup of the additive
group. Then either $\Gamma = a\mathbb{Z}$ for some $a \geq 0$, or $\Gamma$ is dense in
$\mathbb{R}$.

In Lean: from `AddSubgroup.dense_or_isCyclic`, with the generator taken to be `≥ 0`. Partial:
the uniqueness of `a` is left out. -/
@[book "prop:labs-value-group"]
theorem labs_value_group (Γ : AddSubgroup ℝ) :
    (∃ a : ℝ, 0 ≤ a ∧ Γ = AddSubgroup.zmultiples a) ∨ Dense (Γ : Set ℝ) := by
  rcases AddSubgroup.dense_or_isCyclic Γ with h | h
  · exact Or.inr h
  · left
    obtain ⟨a, ha⟩ := (Γ.isAddCyclic_iff_exists_zmultiples_eq).1 h
    rcases le_total 0 a with h0 | h0
    · exact ⟨a, h0, ha.symm⟩
    · refine ⟨-a, neg_nonneg.2 h0, ?_⟩
      rw [AddSubgroup.zmultiples_neg, ha]

/-- **The ring decides.** Let $\lvert x \rvert_1$ and $\lvert x \rvert_2$ be nonarchimedean
absolute values on a field $K$, with the valuation rings $\mathcal{O}_1$ and $\mathcal{O}_2$.
(1) If $\mathcal{O}_1 \subseteq \mathcal{O}_2$ and $\mathcal{O}_2 \neq K$, then the two
absolute values are equivalent, and $\mathcal{O}_1 = \mathcal{O}_2$. (2) The two absolute
values are equivalent exactly when $\mathcal{O}_1 = \mathcal{O}_2$.

In Lean: the ring of `v` is the set of the `x` with `v x ≤ 1`, and equivalence is Mathlib's
`IsEquiv`. The proof does not use that the absolute values are nonarchimedean. -/
@[book "prop:labs-same-ring"]
theorem labs_same_ring {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    (({x | v x ≤ 1} ⊆ {x | w x ≤ 1}) → {x | w x ≤ 1} ≠ Set.univ →
      v.IsEquiv w ∧ {x | v x ≤ 1} = {x | w x ≤ 1}) ∧
    (v.IsEquiv w ↔ {x | v x ≤ 1} = {x | w x ≤ 1}) := by
  have key : ({x | v x ≤ 1} ⊆ {x | w x ≤ 1}) → {x | w x ≤ 1} ≠ Set.univ → v.IsEquiv w := by
    intro hs hne
    obtain ⟨y, hy⟩ : ∃ y, 1 < w y := by
      by_contra! h
      exact hne (Set.eq_univ_of_forall h)
    have hv : v.IsNontrivial := by
      by_contra hv
      have : ∀ x, v x ≤ 1 := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · exact (AbsoluteValue.not_isNontrivial_iff v |>.1 hv x hx).le
      exact absurd (hs (this y)) (not_le.2 hy)
    refine AbsoluteValue.isEquiv_of_lt_one_imp hv fun x hx => ?_
    have hw1 : w x ≤ 1 := hs hx.le
    refine lt_of_le_of_ne hw1 fun hw => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (v y)⁻¹ by
      have : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; linarith
      exact inv_pos.2 (v.pos this)) hx
    have h1 : v (x ^ n * y) ≤ 1 := by
      have hy0 : 0 < v y := v.pos (by rintro rfl; rw [map_zero] at hy; linarith)
      rw [map_mul, map_pow]
      calc v x ^ n * v y ≤ (v y)⁻¹ * v y := by gcongr
        _ = 1 := inv_mul_cancel₀ hy0.ne'
    have h2 := hs h1
    simp only [Set.mem_ofPred_eq, map_mul, map_pow, hw, one_pow, one_mul] at h2
    exact absurd h2 (not_le.2 hy)
  have ring_eq : v.IsEquiv w → {x | v x ≤ 1} = {x | w x ≤ 1} := fun h => by
    ext x
    exact h.le_one_iff
  refine ⟨fun hs hne => ⟨key hs hne, ring_eq (key hs hne)⟩, ⟨ring_eq, fun h => ?_⟩⟩
  by_cases hne : {x | w x ≤ 1} = Set.univ
  · have triv : ∀ u : AbsoluteValue K ℝ, {x | u x ≤ 1} = Set.univ →
        ∀ x, x ≠ 0 → u x = 1 := by
      intro u hu x hx
      have h1 : u x ≤ 1 := (Set.eq_univ_iff_forall.1 hu) x
      have h2 : u x⁻¹ ≤ 1 := (Set.eq_univ_iff_forall.1 hu) x⁻¹
      rw [map_inv₀] at h2
      have hpos : 0 < u x := u.pos hx
      exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
    have hv := triv v (h.trans hne)
    have hw := triv w hne
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, hv, hw]
  · exact key h.le hne

/-- **An element for one place.** Let $\lvert x \rvert_1, \dots, \lvert x \rvert_n$ be
nontrivial absolute values on a field $K$, no two of them equivalent. Then there is $a \in K$
with $\lvert a \rvert_1 > 1$ and $\lvert a \rvert_i < 1$ for $i = 2, \dots, n$.

In Lean: Mathlib's `AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv`, for a finite family
`v : ι → AbsoluteValue K ℝ` and any index `i`. -/
@[book "lem:labs-separate"]
theorem labs_separate {K ι : Type*} [Field K] [Finite ι] {v : ι → AbsoluteValue K ℝ}
    (h : ∀ i, (v i).IsNontrivial) (hv : Pairwise fun i j => ¬(v i).IsEquiv (v j)) (i : ι) :
    ∃ a : K, 1 < v i a ∧ ∀ j ≠ i, v j a < 1 :=
  AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv h hv i

/-- **Weak approximation.** Let $K$ be a field, let
$\lvert x \rvert_1, \dots, \lvert x \rvert_n$ be nontrivial absolute values on $K$, no two of
them equivalent, and let $a_1, \dots, a_n \in K$. For each $\varepsilon > 0$ there is $x \in K$
with $\lvert x - a_i \rvert_i < \varepsilon$ for $i = 1, \dots, n$.

In Lean: from Mathlib's `AbsoluteValue.denseRange_algebraMap_pi`. -/
@[book "thm:labs-weak-approximation"]
theorem labs_weak_approximation {K ι : Type*} [Field K] [Finite ι]
    {v : ι → AbsoluteValue K ℝ} (h : ∀ i, (v i).IsNontrivial)
    (hv : Pairwise fun i j => ¬(v i).IsEquiv (v j)) (a : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  have := Fintype.ofFinite ι
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (AbsoluteValue.denseRange_algebraMap_pi h hv)
    (fun i => WithAbs.toAbs (v i) (a i)) ε hε
  refine ⟨y, fun i => ?_⟩
  have := (dist_pi_lt_iff hε).1 hy i
  rw [dist_comm, dist_eq_norm] at this
  have e : algebraMap K ((i : ι) → WithAbs (v i)) y i - WithAbs.toAbs (v i) (a i) =
      WithAbs.toAbs (v i) (y - a i) := rfl
  rwa [e, WithAbs.norm_toAbs_eq] at this

/-- **The field is dense in the product.** Let $v_1, \dots, v_n$ be different places of $K$,
with the completions $K_1, \dots, K_n$. Then the image of $K$ under
$x \mapsto (x, \dots, x)$ is dense in $K_1 \times \dots \times K_n$.

In Lean: the completions are `(v i).Completion`, and the map sends `x` to the family of its
images. The proof composes weak approximation with the density of each field in its
completion. -/
@[book "cor:labs-dense"]
theorem labs_dense {K ι : Type*} [Field K] [Finite ι] {v : ι → AbsoluteValue K ℝ}
    (h : ∀ i, (v i).IsNontrivial) (hv : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
    DenseRange fun (x : K) (i : ι) =>
      ((WithAbs.toAbs (v i) x : WithAbs (v i)) : (v i).Completion) := by
  have h1 : DenseRange (Pi.map fun i (y : WithAbs (v i)) => (y : (v i).Completion)) :=
    DenseRange.piMap fun i => AbsoluteValue.Completion.denseRange_coe (v i)
  have h2 := AbsoluteValue.denseRange_algebraMap_pi h hv
  have hc : Continuous (Pi.map fun i (y : WithAbs (v i)) => (y : (v i).Completion)) :=
    continuous_pi fun i => (AbsoluteValue.Completion.continuous_coe (v i)).comp
      (continuous_apply i)
  exact h1.comp h2 hc

open IsDedekindDomain in
/-- **The places of $k(t)$ that are trivial on $k$.** Let $k$ be a field, and let
$\lvert f \rvert$ be a nontrivial absolute value on $k(t)$ with $\lvert a \rvert = 1$ for all
$a \in k^\times$. Then exactly one of the following holds: (1) $\lvert f \rvert$ is equivalent
to $\lvert f \rvert_P$ for exactly one monic irreducible polynomial $P \in k[t]$; (2)
$\lvert f \rvert$ is equivalent to $\lvert f \rvert_\infty$.

In Lean: Mathlib's `RatFunc.valuation_isEquiv_infty_or_adic`, stated for a valuation `v` on
`k(t)` that is trivial on `k`, with values in any ordered group. The monic irreducible `P` is a
height one prime of `k[t]`. Partial: the residue fields are left out. -/
@[book "thm:labs-rational-places"]
theorem labs_rational_places {k Γ : Type*} [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq (RatFunc k)] (v : Valuation (RatFunc k) Γ) [v.IsNontrivial] [v.IsTrivialOn k] :
    Xor (v.IsEquiv (RatFunc.inftyValuation k))
      (∃! u : HeightOneSpectrum k[X], v.IsEquiv (u.valuation (RatFunc k))) :=
  RatFunc.valuation_isEquiv_infty_or_adic

/-- **Product formula for $k(t)$.** Let $f \in k(t)^\times$. Then $\operatorname{ord}_P(f) = 0$
for all but finitely many $P$, and
$\operatorname{ord}_\infty(f) + \sum_P \deg(P)\operatorname{ord}_P(f) = 0$, where $P$ runs
through the monic irreducible polynomials in $k[t]$.

In Lean: for a polynomial `f ≠ 0`, where `ord_∞ f = -deg f`, the formula says that the degree
of `f` is the sum of the degrees of its monic prime factors, counted with multiplicity
(`normalizedFactors f`). Partial: the step to quotients `f = g / h` is left out. -/
@[book "prop:labs-product-formula"]
theorem labs_product_formula {k : Type*} [Field k] [DecidableEq k] {f : k[X]} (hf : f ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors f).map natDegree).sum = f.natDegree := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf
  have h0 : (0 : k[X]) ∉ UniqueFactorizationMonoid.normalizedFactors f :=
    UniqueFactorizationMonoid.zero_notMem_normalizedFactors f
  rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc),
    natDegree_multiset_prod _ h0]

/-- **Gauss norm.** Let $K$ be a nonarchimedean valued field and $r > 0$. (1) We have
$\lVert gh \rVert_r = \lVert g \rVert_r \lVert h \rVert_r$ and
$\lVert g + h \rVert_r \leq \max(\lVert g \rVert_r, \lVert h \rVert_r)$ for all
$g, h \in K[x]$. It extends the absolute value of $K$, and $\lVert x \rVert_r = r$.

In Lean: `‖g‖_r` is Mathlib's `g.gaussNorm v r`, the largest `v (g i) * r ^ i`. Partial: the
extension to `K(x)`, the bound in part (2) and the residue field in part (3) are left out. -/
@[book "thm:labs-gauss-norm"]
theorem labs_gauss_norm {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) :
    (∀ g h : K[X], (g * h).gaussNorm v r = g.gaussNorm v r * h.gaussNorm v r) ∧
    (∀ g h : K[X], (g + h).gaussNorm v r ≤ max (g.gaussNorm v r) (h.gaussNorm v r)) ∧
    IsAbsoluteValue (gaussNorm v r) ∧
    (∀ a : K, (C a).gaussNorm v r = v a) ∧ (X : K[X]).gaussNorm v r = r := by
  refine ⟨gaussNorm_mul hna hr, isNonarchimedean_gaussNorm v hna hr.le,
    gaussNorm_isAbsoluteValue hna hr, fun a => gaussNorm_C v r a, ?_⟩
  rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]

/-- **Monic factors are integral.** Let $K$ be a nonarchimedean valued field, let
$g \in \mathcal{O}_K[x]$ be monic, and let $g = g_1g_2$ with monic $g_1, g_2 \in K[x]$. Then
$g_1$ and $g_2$ have coefficients in $\mathcal{O}_K$.

In Lean: the coefficients of `g` have `v ≤ 1`, and the conclusion is the same for `g₁` and
`g₂`. The proof uses the Gauss norm for `r = 1`. -/
@[book "cor:labs-monic-factors"]
theorem labs_monic_factors {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hna : IsNonarchimedean v) {g g₁ g₂ : K[X]} (hg : ∀ i, v (g.coeff i) ≤ 1)
    (h₁ : g₁.Monic) (h₂ : g₂.Monic) (hfac : g = g₁ * g₂) :
    (∀ i, v (g₁.coeff i) ≤ 1) ∧ ∀ i, v (g₂.coeff i) ≤ 1 := by
  have hg1 : g.gaussNorm v 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := exists_eq_gaussNorm v 1 g
    rw [hi, one_pow, mul_one]
    exact hg i
  have hmul := gaussNorm_mul hna one_pos g₁ g₂
  have hge : ∀ q : K[X], q.Monic → 1 ≤ q.gaussNorm v 1 := fun q hq => by
    have := le_gaussNorm v q zero_le_one q.natDegree
    rwa [one_pow, mul_one, ← leadingCoeff, hq.leadingCoeff, map_one] at this
  have hle : ∀ q : K[X], q.gaussNorm v 1 ≤ 1 → ∀ i, v (q.coeff i) ≤ 1 := fun q hq i => by
    have := le_gaussNorm v q zero_le_one i
    rw [one_pow, mul_one] at this
    exact this.trans hq
  rw [← hfac] at hmul
  have e1 := hge g₁ h₁
  have e2 := hge g₂ h₂
  refine ⟨hle g₁ ?_, hle g₂ ?_⟩ <;> nlinarith

end Math3.T5
