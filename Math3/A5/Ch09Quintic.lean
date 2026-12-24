/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Math3.Core

/-!
# A5 Galois Theory, Chapter 9: the quintic

This file states the chapter on the quintic. It covers:

* the general polynomial;
* the three real roots of $x^5 - 4x + 2$ and its Galois group $S_5$;
* complex conjugation in the Galois group, and a $p$-cycle with a transposition;
* polynomials of prime degree with exactly two nonreal roots;
* transitive subgroups, Tschirnhaus transformations and Bring's form.

The proofs about $x^5 - 4x + 2$ follow the file `Archive/Wiedijk100Theorems/AbelRuffini.lean`
of Mathlib, by Thomas Browning.

Not stated here: the Galois group of the general polynomial, the Abel-Ruffini theorem for the
general polynomial, the construction of polynomials with group $S_p$, the transitive subgroups of
$S_5$, solvable quintics, and the criterion of Galois for degree 5. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial IntermediateField

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace Math3.A5

/-- **General polynomial.** Let $K$ be a field and let $s_1, \dots, s_n$ be indeterminates. The
**general polynomial** of degree $n$ over $K$ is
$$ g = x^n - s_1x^{n-1} + s_2x^{n-2} - \dots + (-1)^ns_n $$
in $K(s_1, \dots, s_n)[x]$.

In Lean: $K(s_1, \dots, s_n)$ is the fraction field of `MvPolynomial (Fin n) K`, and
$s_{i+1}$ is the variable `X i`. -/
@[book "def:quin-general-polynomial"]
noncomputable def generalPolynomialBook (K : Type u) [Field K] (n : ℕ) :
    (FractionRing (MvPolynomial (Fin n) K))[X] :=
  X ^ n + ∑ i : Fin n,
    C ((-1) ^ (i.val + 1) *
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.X i)) * X ^ (n - (i.val + 1))

/-- The quintic $x^5 - ax + b$, for natural numbers $a$ and $b$. -/
noncomputable def quinPhi (R : Type*) [CommRing R] (a b : ℕ) : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

/-- The quintic $x^5 - ax + b$ maps to the same quintic. -/
@[simp]
theorem quinPhi_map {R S : Type*} [CommRing R] [CommRing S] (a b : ℕ) (f : R →+* S) :
    (quinPhi R a b).map f = quinPhi S a b := by
  simp [quinPhi]

/-- The constant coefficient of $x^5 - ax + b$. -/
@[simp]
theorem quinPhi_coeff_zero {R : Type*} [CommRing R] (a b : ℕ) :
    (quinPhi R a b).coeff 0 = (b : R) := by
  simp [quinPhi, coeff_X_pow]

/-- The leading coefficient of $x^5 - ax + b$, at degree 5. -/
@[simp]
theorem quinPhi_coeff_five {R : Type*} [CommRing R] (a b : ℕ) :
    (quinPhi R a b).coeff 5 = 1 := by
  simp [quinPhi, -map_natCast]

/-- The degree of $x^5 - ax + b$ is 5. -/
theorem quinPhi_degree {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [quinPhi, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

/-- The natural degree of $x^5 - ax + b$ is 5. -/
theorem quinPhi_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (quinPhi_degree a b)

/-- The quintic $x^5 - ax + b$ is monic. -/
theorem quinPhi_monic {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).Monic := by
  rw [Monic, Polynomial.leadingCoeff, quinPhi_natDegree, quinPhi_coeff_five]

/-- Eisenstein's criterion for $x^5 - ax + b$. -/
theorem quinPhi_irreducible (a b p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hp2b : ¬p ^ 2 ∣ b) : Irreducible (quinPhi ℚ a b) := by
  rw [← quinPhi_map a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero),
        Int.prime_iff_natAbs_prime]
    · rw [(quinPhi_monic a b).leadingCoeff, Ideal.mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [Ideal.mem_span_singleton]
      rw [quinPhi_degree] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [quinPhi, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, ite_true, coeff_C_mul, ite_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [quinPhi_degree, ← WithBot.coe_zero]
      decide
    · rw [quinPhi_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (quinPhi_monic a b)

attribute [local simp] map_ofNat in
/-- By Rolle's theorem, $x^5 - ax + b$ has at most three real roots. -/
theorem quinPhi_real_roots_le (a b : ℕ) : Fintype.card ((quinPhi ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← quinPhi_map a b (algebraMap ℤ ℚ), quinPhi, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

/-- The quintic $x^5 - ax + b$ has five complex roots when it is separable. -/
theorem quinPhi_complex_roots (a b : ℕ) (h : (quinPhi ℚ a b).Separable) :
    Fintype.card ((quinPhi ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (quinPhi_natDegree a b)

/-- **Three real roots.** The polynomial $f = x^5 - 4x + 2$ has exactly three real roots, one in
each of the intervals $(-2, -1)$, $(0, 1)$ and $(1, 2)$. -/
@[book "prop:quin-real-roots"]
theorem quin_real_roots :
    Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ) = 3 ∧
      (∃ x ∈ Set.Ioo (-2 : ℝ) (-1), x ^ 5 - 4 * x + 2 = 0) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 5 - 4 * x + 2 = 0) ∧
      (∃ x ∈ Set.Ioo (1 : ℝ) 2, x ^ 5 - 4 * x + 2 = 0) := by
  have hc : ∀ s : Set ℝ, ContinuousOn (fun x : ℝ => x ^ 5 - 4 * x + 2) s :=
    fun s => by fun_prop
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  refine ⟨?_, ⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩, ⟨z, hz, hfz⟩⟩
  have hΦ : (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = quinPhi ℚ 4 2 := by simp [quinPhi]
  rw [hΦ]
  refine le_antisymm (quinPhi_real_roots_le 4 2) ?_
  have hne : quinPhi ℚ 4 2 ≠ 0 := (quinPhi_monic 4 2).ne_zero
  have key : ↑({x, y, z} : Finset ℝ) ⊆ (quinPhi ℚ 4 2).rootSet ℝ := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff, mem_rootSet_of_ne hne]
    simp only [quinPhi, map_add, map_sub, map_mul, map_pow, aeval_X, Nat.cast_ofNat,
      map_ofNat]
    exact ⟨hfx, hfy, hfz⟩
  have hxy : x ≠ y := ne_of_lt (by linarith [hx.2, hy.1])
  have hxz : x ≠ z := ne_of_lt (by linarith [hx.2, hz.1])
  have hyz : y ≠ z := ne_of_lt (by linarith [hy.2, hz.1])
  have h3 : ({x, y, z} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, h3]

/-- The element of the Galois group of $f$ given by complex conjugation. -/
noncomputable def conjGalBook (f : ℚ[X]) : f.Gal :=
  Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)

/-- **Complex conjugation in the Galois group.** Let $f \in \mathbb{Q}[x]$ be separable, with
splitting field $L \subseteq \mathbb{C}$. Then complex conjugation maps $L$ onto itself, and its
restriction $c$ to $L$ lies in $\operatorname{Gal}(L/\mathbb{Q})$. As a permutation of the roots,
$c$ fixes the real roots and swaps each nonreal root with its conjugate. If $f$ has exactly two
nonreal roots, then $c$ is a transposition.

In Lean: $c$ is `conjGalBook f`, the restriction of complex conjugation to the splitting field
`f.SplittingField`, which acts on the complex roots through `Gal.galActionHom`. "Exactly two
nonreal roots" says that there are two more complex roots than real roots. Separability is not
needed. -/
@[book "prop:quin-conjugation"]
theorem quin_conjugation (f : ℚ[X]) :
    (∀ x : f.rootSet ℂ, (Gal.galActionHom f ℂ (conjGalBook f) x : ℂ) = (starRingEnd ℂ) x) ∧
      (∀ x : f.rootSet ℂ, Gal.galActionHom f ℂ (conjGalBook f) x = x ↔ (x : ℂ).im = 0) ∧
      (Fintype.card (f.rootSet ℂ) = Fintype.card (f.rootSet ℝ) + 2 →
        (Gal.galActionHom f ℂ (conjGalBook f)).IsSwap) := by
  have h1 : ∀ x : f.rootSet ℂ,
      (Gal.galActionHom f ℂ (conjGalBook f) x : ℂ) = (starRingEnd ℂ) x := fun x => by
    rw [conjGalBook, Gal.galActionHom_restrict]
    rfl
  refine ⟨h1, fun x => ?_, fun h => ?_⟩
  · rw [Subtype.ext_iff, h1]
    exact Complex.conj_eq_iff_im
  · rw [← Equiv.Perm.card_support_eq_two]
    apply Nat.add_left_cancel
    rw [← h, ← Set.toFinset_card (f.rootSet ℝ), ← Set.toFinset_card (f.rootSet ℂ)]
    exact (Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f).symm

/-- **A $p$-cycle and a transposition generate $S_p$.** Let $p$ be a prime. A $p$-cycle and any
transposition generate $S_p$.

In Lean: $S_p$ is the group of permutations of `Fin p`, and a $p$-cycle is a cycle whose support
has $p$ elements. -/
@[book "prop:quin-cycle-transposition"]
theorem quin_cycle_transposition {p : ℕ} (hp : p.Prime) {σ τ : Equiv.Perm (Fin p)}
    (hσ : σ.IsCycle) (hσp : σ.support.card = p) (hτ : τ.IsSwap) :
    Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin p))) = ⊤ :=
  Equiv.Perm.closure_prime_cycle_swap (by rwa [Fintype.card_fin]) hσ
    (Finset.eq_univ_of_card _ (by rw [hσp, Fintype.card_fin])) hτ

/-- The Galois group of $x^5 - ax + b$ is $S_5$ when $b < a$ and the quintic is irreducible. -/
theorem quinPhi_gal (a b : ℕ) (hab : b < a) (h_irred : Irreducible (quinPhi ℚ a b)) :
    Function.Bijective (Gal.galActionHom (quinPhi ℚ a b) ℂ) := by
  apply Gal.galActionHom_bijective_of_prime_degree' h_irred
  · simp only [quinPhi_natDegree]; decide
  · rw [quinPhi_complex_roots a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (quinPhi_real_roots_le a b).trans (Nat.le_succ 3)
  · simp_rw [quinPhi_complex_roots a b h_irred.separable, Nat.succ_le_succ_iff]
    have q_ne_zero : quinPhi ℚ a b ≠ 0 := (quinPhi_monic a b).ne_zero
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : ℝ, x ≠ y ∧ aeval x (quinPhi ℚ a b) = 0 ∧
        aeval y (quinPhi ℚ a b) = 0 := by
      let f : ℝ → ℝ := fun x : ℝ => aeval x (quinPhi ℚ a b)
      have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, quinPhi]
      have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (quinPhi ℚ a b).continuousOn_aeval
      have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
      have hle : (0 : ℝ) ≤ 1 := zero_le_one
      have hf0 : 0 ≤ f 0 := by simp [hf]
      by_cases hb : (1 : ℝ) - a + b < 0
      · have hf1 : f 1 < 0 := by simp [hf, hb]
        have hfa : 0 ≤ f a := by
          simp_rw [hf, ← sq]
          refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
        obtain ⟨x, ⟨-, hx1⟩, hx2⟩ :=
          intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
        obtain ⟨y, ⟨hy1, -⟩, hy2⟩ :=
          intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
        exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
      · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
        have hf1 : f 1 = 0 := by simp [hf, hb]
        have hfa :=
          calc
            f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
              norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
            _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
            _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
            _ ≤ 0 := by nlinarith
        have ha' := neg_nonpos.mpr (hle.trans ha)
        obtain ⟨x, ⟨-, hx1⟩, hx2⟩ :=
          intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
        exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩
    have key : ↑({x, y} : Finset ℝ) ⊆ (quinPhi ℚ a b).rootSet ℝ := by
      simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
    convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
    simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
      Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

/-- **The Galois group of x⁵ − 4x + 2.** The Galois group of $f = x^5 - 4x + 2$ over
$\mathbb{Q}$ is $S_5$, acting on the five roots by all permutations. So $f$ is not solvable by
radicals over $\mathbb{Q}$.

In Lean: the action of the Galois group on the complex roots is a bijection onto all
permutations, and no complex root of $f$ lies in the field `solvableByRad ℚ ℂ` of numbers
expressible by radicals. -/
@[book "thm:quin-example"]
theorem quin_example :
    Function.Bijective (Gal.galActionHom (X ^ 5 - C 4 * X + C 2 : ℚ[X]) ℂ) ∧
      ∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 → x ∉ solvableByRad ℚ ℂ := by
  have hΦ : (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = quinPhi ℚ 4 2 := by simp [quinPhi]
  rw [hΦ]
  have hirr := quinPhi_irreducible 4 2 2 Nat.prime_two (by decide) (by decide) (by decide)
  have hbij := quinPhi_gal 4 2 (by decide) hirr
  refine ⟨hbij, fun x hx hrad => ?_⟩
  have := isSolvable_gal_of_irreducible hrad hirr hx
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_) (Group.isSolvable_of_surjective hbij.2)
  rw_mod_cast [Cardinal.mk_fintype, quinPhi_complex_roots 4 2 hirr.separable]

/-- **Prime degree with exactly two nonreal roots.** Let $p$ be a prime and let
$f \in \mathbb{Q}[x]$ be irreducible of degree $p$, with exactly two nonreal roots in
$\mathbb{C}$. Then the Galois group of $f$ over $\mathbb{Q}$ is $S_p$. If $p \ge 5$, then $f$ is
not solvable by radicals.

In Lean: "exactly two nonreal roots" says that there are two more complex roots than real roots.
The Galois group is $S_p$ when its action on the complex roots is a bijection onto all
permutations, and "not solvable by radicals" says that no complex root of $f$ lies in the field
`solvableByRad ℚ ℂ`. -/
@[book "thm:quin-prime-two-nonreal"]
theorem quin_prime_two_nonreal {p : ℕ} (hp : p.Prime) {f : ℚ[X]} (hirr : Irreducible f)
    (hdeg : f.natDegree = p)
    (hroots : Fintype.card (f.rootSet ℂ) = Fintype.card (f.rootSet ℝ) + 2) :
    Function.Bijective (Gal.galActionHom f ℂ) ∧
      (5 ≤ p → ∀ x : ℂ, aeval x f = 0 → x ∉ solvableByRad ℚ ℂ) := by
  have hbij := Gal.galActionHom_bijective_of_prime_degree hirr (by rw [hdeg]; exact hp) hroots
  refine ⟨hbij, fun h5 x hx hrad => ?_⟩
  have := isSolvable_gal_of_irreducible hrad hirr hx
  have hcard : Fintype.card (f.rootSet ℂ) = p := by
    rw [card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _), hdeg]
  refine Equiv.Perm.not_isSolvable (f.rootSet ℂ) ?_ (Group.isSolvable_of_surjective hbij.2)
  rw [Cardinal.mk_fintype, hcard]
  exact_mod_cast h5

/-- **Transitive subgroup.** A subgroup $G$ of $S_n$ is a **transitive subgroup** when it acts
transitively on $\{1, \dots, n\}$: for all $i$ and $j$ some $\sigma \in G$ has $\sigma(i) = j$.

In Lean: $S_n$ is the group of permutations of `Fin n`, whose elements are $0, \dots, n - 1$. -/
@[book "def:quin-transitive-subgroup"]
def IsTransitiveSubgroupBook {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ σ ∈ G, σ i = j

/-- The roots in $L$ of the minimal polynomial of an element of a normal intermediate field $E$
lie in $E$. -/
theorem rootSet_minpoly_subset {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) [Normal K E] {γ : L} (hγ : γ ∈ E) :
    (minpoly K γ).rootSet L ⊆ E := by
  intro r hr
  rw [mem_rootSet] at hr
  have hs := (inferInstance : Normal K E).splits ⟨γ, hγ⟩
  rw [IntermediateField.minpoly_eq] at hs
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hr.1) (i := algebraMap E L)
    (x := r) (by rw [IsRoot.def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      eval_map_algebraMap]; exact hr.2)
  rw [← hy]
  exact y.2

/-- **Tschirnhaus transformations keep the splitting field.** Let $K$ be a field of
characteristic 0, let $f \in K[x]$ be irreducible of degree $n$ with a root $\alpha$, and let
$g \in K[x]$. If $\beta = g(\alpha)$ has degree $n$ over $K$, then $K(\beta) = K(\alpha)$, and the
minimal polynomial of $\beta$ has the same splitting field over $K$ as $f$.

In Lean: $\alpha$ lies in a field $L$ in which $f$ splits, and the two splitting fields are the
subfields of $L$ generated by the roots. No hypothesis on the characteristic is needed. -/
@[book "prop:quin-bring"]
theorem quin_bring {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) {α : L} (hα : aeval α f = 0)
    (hsplit : (f.map (algebraMap K L)).Splits) (g : K[X])
    (hdeg : (minpoly K (aeval α g)).natDegree = f.natDegree) :
    K⟮aeval α g⟯ = K⟮α⟯ ∧
      adjoin K ((minpoly K (aeval α g)).rootSet L) = adjoin K (f.rootSet L) := by
  set β := aeval α g
  have hαint : IsIntegral K α := IsAlgebraic.isIntegral ⟨f, hf.ne_zero, hα⟩
  have hfin : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hαint
  have hβmem : β ∈ K⟮α⟯ := by
    have : β = (K⟮α⟯.val) (aeval (AdjoinSimple.gen K α) g) := by
      rw [← aeval_algHom_apply]
      rfl
    rw [this]
    exact Subtype.mem _
  have hβint : IsIntegral K β :=
    (IsIntegral.of_finite K (⟨β, hβmem⟩ : K⟮α⟯)).map K⟮α⟯.val
  have hmin : f * C f.leadingCoeff⁻¹ = minpoly K α := minpoly.eq_of_irreducible hf hα
  have hdegα : (minpoly K α).natDegree = f.natDegree := by
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))]
  have heq : K⟮β⟯ = K⟮α⟯ := by
    apply IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hβmem)
    rw [adjoin.finrank hβint, adjoin.finrank hαint, hdeg, hdegα]
  refine ⟨heq, ?_⟩
  set A := adjoin K (f.rootSet L)
  have : IsSplittingField K A f := adjoin_rootSet_isSplittingField hsplit
  have hA : Normal K A := Normal.of_isSplittingField f
  have hαA : α ∈ A := subset_adjoin _ _ (mem_rootSet.mpr ⟨hf.ne_zero, hα⟩)
  have hβA : β ∈ A := adjoin_simple_le_iff.mpr hαA hβmem
  have hqA : (minpoly K β).rootSet L ⊆ A := rootSet_minpoly_subset A hβA
  have hqsplit : ((minpoly K β).map (algebraMap K L)).Splits := by
    have hs := hA.splits ⟨β, hβA⟩
    rw [IntermediateField.minpoly_eq] at hs
    have := hs.map (algebraMap A L)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  set B := adjoin K ((minpoly K β).rootSet L)
  have : IsSplittingField K B (minpoly K β) := adjoin_rootSet_isSplittingField hqsplit
  have hB : Normal K B := Normal.of_isSplittingField (minpoly K β)
  have hβB : β ∈ B :=
    subset_adjoin _ _ (mem_rootSet.mpr ⟨minpoly.ne_zero hβint, minpoly.aeval K β⟩)
  have hαB : α ∈ B := by
    have : α ∈ K⟮β⟯ := heq ▸ mem_adjoin_simple_self K α
    exact adjoin_simple_le_iff.mpr hβB this
  have hfB : f.rootSet L ⊆ B := by
    intro r hr
    apply rootSet_minpoly_subset B hαB
    rw [mem_rootSet] at hr ⊢
    refine ⟨minpoly.ne_zero hαint, ?_⟩
    rw [← hmin, aeval_mul, hr.2, zero_mul]
  exact le_antisymm (adjoin_le_iff.mpr hqA) (adjoin_le_iff.mpr hfB)

/-- **Bring's form.** A quintic is in **Bring's form** when it is $x^5 + x + a$ for a constant
$a$. -/
@[book "def:quin-bring-form"]
def IsBringFormBook {K : Type u} [Field K] (f : K[X]) : Prop :=
  ∃ a : K, f = X ^ 5 + X + C a

end Math3.A5
