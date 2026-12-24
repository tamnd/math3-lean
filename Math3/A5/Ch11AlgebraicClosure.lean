/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Math3.Core

/-!
# A5 Galois Theory, Chapter 11: algebraic closure

This file states the chapter on algebraically closed fields and transcendence. It covers:

* algebraically closed fields and the four equivalent forms of the definition;
* the algebraic closure, its existence and its uniqueness up to isomorphism;
* the subfields of the algebraic closure of $\mathbb{F}_p$;
* the countability of the algebraic numbers and Liouville's theorem;
* algebraic independence, transcendence bases and the transcendence degree;
* the classification of algebraically closed fields;
* rational functions, Lüroth's theorem and the rational parametrization of the circle.

Not stated here: the transcendence of $e$ and $\pi$. The handbook gives the reason.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v w

open Polynomial IntermediateField

namespace Math3.A5

/-- **Algebraically closed field.** A field $F$ is an algebraically closed field when every
polynomial in $F[x]$ of degree at least 1 has a root in $F$.

In Lean: the degree condition is written `0 < p.degree`. The theorem `aclo_closed_equiv` shows
that this is Mathlib's `IsAlgClosed F`. -/
@[book "def:aclo-closed"]
def IsAlgClosedBook (F : Type u) [Field F] : Prop :=
  ∀ p : F[X], 0 < p.degree → ∃ x, p.IsRoot x

/-- The book's definition of an algebraically closed field is Mathlib's `IsAlgClosed`. -/
theorem isAlgClosedBook_iff (F : Type u) [Field F] : IsAlgClosedBook F ↔ IsAlgClosed F := by
  constructor
  · intro H
    exact IsAlgClosed.of_exists_root F fun p _ hirr => H p (degree_pos_of_irreducible hirr)
  · intro H p hp
    exact IsAlgClosed.exists_root p hp.ne'

/-- **Four forms of algebraic closedness.** For a field $F$ the following are equivalent.

1. Every polynomial in $F[x]$ of degree at least 1 has a root in $F$.
2. Every polynomial in $F[x]$ of degree at least 1 is a constant times a product of linear
   factors in $F[x]$.
3. The irreducible polynomials in $F[x]$ are exactly the polynomials of degree 1.
4. If $E/F$ is an algebraic extension, then $E = F$.

In Lean: `List.TFAE`. In form 4 the extension $E$ lies in the same universe as $F$, and
$E = F$ says that the map `algebraMap F E` is bijective. -/
@[book "thm:aclo-closed-equiv"]
theorem aclo_closed_equiv (F : Type u) [Field F] :
    List.TFAE [IsAlgClosedBook F,
      ∀ p : F[X], 0 < p.degree →
        ∃ s : Multiset F, p = C p.leadingCoeff * (s.map fun a => X - C a).prod,
      ∀ p : F[X], Irreducible p ↔ p.degree = 1,
      ∀ (E : Type u) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E],
        Function.Bijective (algebraMap F E)] := by
  have h1 := isAlgClosedBook_iff F
  tfae_have 1 → 2 := fun H p _ => by
    have := h1.mp H
    exact ⟨p.roots, (IsAlgClosed.splits p).eq_prod_roots⟩
  tfae_have 2 → 1 := fun H p hp => by
    obtain ⟨s, hs⟩ := H p hp
    have hsplit : p.Splits := splits_iff_exists_multiset.mpr ⟨s, hs⟩
    exact hsplit.exists_eval_eq_zero hp.ne'
  tfae_have 1 → 3 := fun H p => by
    have := h1.mp H
    exact ⟨IsAlgClosed.degree_eq_one_of_irreducible F, irreducible_of_degree_eq_one⟩
  tfae_have 3 → 1 := fun H => h1.mpr (IsAlgClosed.of_exists_root F fun p _ hirr =>
    exists_root_of_degree_eq_one ((H p).mp hirr))
  tfae_have 1 → 4 := fun H E _ _ _ => by
    have := h1.mp H
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  tfae_have 4 → 1 := fun H p hp => by
    have hp0 : p ≠ 0 := ne_zero_of_degree_gt hp
    have hu : ¬IsUnit p := fun hu => by
      rw [degree_eq_zero_of_isUnit hu] at hp
      exact lt_irrefl _ hp
    obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hu hp0
    have := Fact.mk hq
    have : Module.Finite F (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
    obtain ⟨x, hx⟩ := (H (AdjoinRoot q)).2 (AdjoinRoot.root q)
    have h2 : aeval (AdjoinRoot.root q) q = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [← hx, aeval_algebraMap_apply, coe_aeval_eq_eval] at h2
    have hq0 : q.eval x = 0 :=
      (algebraMap F (AdjoinRoot q)).injective (h2.trans (map_zero _).symm)
    obtain ⟨r, rfl⟩ := hqp
    exact ⟨x, by simp [IsRoot, eval_mul, hq0]⟩
  tfae_finish

/-- **The algebraic elements of an algebraically closed field.** Let $L/K$ be an extension with
$L$ algebraically closed, and let $K'$ be the set of the elements of $L$ that are algebraic over
$K$. Then $K'$ is a field, and it is algebraically closed. In particular $\overline{\mathbb{Q}}$
is algebraically closed.

In Lean: $K'$ is the intermediate field `algebraicClosure K L`, and $\overline{\mathbb{Q}}$ is
`algebraicClosure ℚ ℂ`. -/
@[book "prop:aclo-qbar-closed"]
theorem aclo_qbar_closed (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] :
    (∀ x : L, x ∈ algebraicClosure K L ↔ IsAlgebraic K x) ∧
      IsAlgClosed (algebraicClosure K L) ∧ IsAlgClosed (algebraicClosure ℚ ℂ) := by
  refine ⟨fun _ => mem_algebraicClosure_iff, ?_, ?_⟩
  · have h : IsAlgClosure K (algebraicClosure K L) := inferInstance
    exact h.isAlgClosed
  · have h : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := inferInstance
    exact h.isAlgClosed

/-- **Algebraic closure.** Let $K$ be a field. An algebraic closure of $K$ is an extension $L/K$
such that $L$ is algebraic over $K$ and $L$ is algebraically closed. We write $\overline{K}$ for
an algebraic closure of $K$.

In Lean: the two conditions; Mathlib's class is `IsAlgClosure K L`. -/
@[book "def:aclo-closure"]
def IsAlgClosureBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  Algebra.IsAlgebraic K L ∧ IsAlgClosed L

/-- **Every field has an algebraic closure.** Let $K$ be a field. Then $K$ has an algebraic
closure.

In Lean: Mathlib's `AlgebraicClosure K` is one. -/
@[book "thm:aclo-existence"]
theorem aclo_existence (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosureBook K L :=
  ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Extension of embeddings and uniqueness.** Let $L/K$ be an algebraic extension, let $C$ be
an algebraically closed field, and let $\sigma \colon K \to C$ be a field homomorphism.

1. There is a homomorphism $\tau \colon L \to C$ with $\tau(c) = \sigma(c)$ for all $c \in K$.
2. If moreover $L$ is algebraically closed and $C$ is algebraic over $\sigma(K)$, then every such
   $\tau$ is an isomorphism.

In particular, if $L$ and $L'$ are two algebraic closures of $K$, there is an isomorphism
$L \to L'$ that is the identity on $K$.

In Lean: `IsAlgClosed.lift`, `IsAlgClosed.algebraMap_bijective_of_isIntegral` and
`IsAlgClosure.equiv`. "$C$ is algebraic over $\sigma(K)$" is `Algebra.IsAlgebraic K C` for the
algebra structure that $\sigma$ gives, and "an isomorphism" is a bijective homomorphism. -/
@[book "thm:aclo-uniqueness"]
theorem aclo_uniqueness {K : Type u} {L : Type v} {C : Type w} [Field K] [Field L] [Field C]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed C] (σ : K →+* C) :
    (∃ τ : L →+* C, τ.comp (algebraMap K L) = σ) ∧
      (∀ τ : L →+* C, τ.comp (algebraMap K L) = σ → IsAlgClosed L →
        (letI := σ.toAlgebra; Algebra.IsAlgebraic K C) → Function.Bijective τ) ∧
      (∀ (L' : Type w) [Field L'] [Algebra K L'], IsAlgClosed L → IsAlgClosureBook K L' →
        Nonempty (L ≃ₐ[K] L')) := by
  refine ⟨?_, ?_, ?_⟩
  · let := σ.toAlgebra
    refine ⟨(IsAlgClosed.lift (R := K) (S := L) (M := C)).toRingHom, ?_⟩
    ext x
    exact (IsAlgClosed.lift (R := K) (S := L) (M := C)).commutes x
  · intro τ hτ hL hC
    let := σ.toAlgebra
    have hC' : Algebra.IsAlgebraic K C := hC
    let := τ.toAlgebra
    have : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq' hτ.symm
    have : Algebra.IsAlgebraic L C := Algebra.IsAlgebraic.tower_top (K := K) L
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := C)
  · intro L' _ _ hL h'
    have : IsAlgClosure K L := ⟨hL, inferInstance⟩
    have : IsAlgClosure K L' := ⟨h'.2, h'.1⟩
    exact ⟨IsAlgClosure.equiv K L L'⟩

/-- **The algebraic closure of $\mathbb{F}_p$.** Let $\Omega$ be an algebraic closure of
$\mathbb{F}_p$.

1. For each $m \geq 1$, $\Omega$ has exactly one subfield with $p^m$ elements, the set of the
   roots of $x^{p^m} - x$. Call it $\mathbb{F}_{p^m}$.
2. $\mathbb{F}_{p^m} \subseteq \mathbb{F}_{p^n}$ exactly when $m \mid n$.
3. $\Omega$ is the union of the chain
   $\mathbb{F}_{p^{1!}} \subset \mathbb{F}_{p^{2!}} \subset \mathbb{F}_{p^{3!}} \subset \cdots$.

In Lean: part 1, for any algebraically closed field $\Omega$ of characteristic $p$.

Partial: Parts 2 and 3, on the inclusions between the subfields and on the union of the chain,
are left out. -/
@[book "prop:aclo-fpbar"]
theorem aclo_fpbar (p : ℕ) [hp : Fact p.Prime] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [CharP Ω p] (m : ℕ) (hm : 1 ≤ m) :
    ∃ E : Subfield Ω, (∀ x, x ∈ E ↔ x ^ p ^ m = x) ∧ Nat.card E = p ^ m ∧
      ∀ E' : Subfield Ω, Nat.card E' = p ^ m → E' = E := by
  have hq0 : p ^ m ≠ 0 := (pow_pos hp.out.pos m).ne'
  have hq1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.out.one_lt
  let E : Subfield Ω :=
    { carrier := {x | x ^ p ^ m = x}
      mul_mem' := fun {a b} (ha : a ^ p ^ m = a) (hb : b ^ p ^ m = b) =>
        show (a * b) ^ p ^ m = a * b by rw [mul_pow, ha, hb]
      one_mem' := show (1 : Ω) ^ p ^ m = 1 from one_pow _
      add_mem' := fun {a b} (ha : a ^ p ^ m = a) (hb : b ^ p ^ m = b) =>
        show (a + b) ^ p ^ m = a + b by rw [add_pow_char_pow, ha, hb]
      zero_mem' := show (0 : Ω) ^ p ^ m = 0 from zero_pow hq0
      neg_mem' := fun {a} (ha : a ^ p ^ m = a) =>
        show (-a) ^ p ^ m = -a by rw [neg_eq_zero_sub, sub_pow_char_pow, ha, zero_pow hq0]
      inv_mem' := fun a (ha : a ^ p ^ m = a) =>
        show a⁻¹ ^ p ^ m = a⁻¹ by rw [inv_pow, ha] }
  have hsep : (X ^ p ^ m - X : Ω[X]).Separable :=
    galois_poly_separable p (p ^ m) (dvd_pow_self p (by omega))
  have hset : (E : Set Ω) = (X ^ p ^ m - X : Ω[X]).rootSet Ω := by
    ext x
    rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero]
    exact ⟨fun h => ⟨hsep.ne_zero, h⟩, fun h => h.2⟩
  have hdeg : (X ^ p ^ m - X : Ω[X]).natDegree = p ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hq1),
      natDegree_X_pow]
  have hcard : Nat.card E = p ^ m := by
    rw [show Nat.card E = Nat.card ((X ^ p ^ m - X : Ω[X]).rootSet Ω) by rw [← hset]; rfl,
      Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
  refine ⟨E, fun x => Iff.rfl, hcard, fun E' hE' => ?_⟩
  have : Finite E' := Nat.finite_of_card_ne_zero (by rw [hE']; exact hq0)
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq0)
  let : Fintype E' := Fintype.ofFinite E'
  have h1 : Fintype.card E' = p ^ m := by rw [← Nat.card_eq_fintype_card, hE']
  have hsub : (E' : Set Ω) ⊆ E := by
    intro x hx
    have h := congrArg ((↑) : E' → Ω) (FiniteField.pow_card (⟨x, hx⟩ : E'))
    rw [h1] at h
    change x ^ p ^ m = x
    simpa using h
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_coe_iff.mp ‹Finite E›)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact le_of_eq (hcard.trans hE'.symm)

/-- **Transcendental number.** A complex number is a transcendental number when it is not
algebraic over $\mathbb{Q}$, that is, when it is a root of no nonzero polynomial with rational
coefficients.

In Lean: `¬ IsAlgebraic ℚ z`, which is Mathlib's `Transcendental ℚ z`. -/
@[book "def:aclo-transcendental"]
def IsTranscendentalNumberBook (z : ℂ) : Prop :=
  ¬IsAlgebraic ℚ z

/-- **The algebraic numbers are countable.** The field $\overline{\mathbb{Q}}$ is countable. So
the set of real transcendental numbers is uncountable, and in particular it is not empty.

In Lean: $\overline{\mathbb{Q}}$ is the set of the complex numbers that are algebraic over
$\mathbb{Q}$. -/
@[book "prop:aclo-countable"]
theorem aclo_countable :
    {z : ℂ | IsAlgebraic ℚ z}.Countable ∧ ¬{x : ℝ | Transcendental ℚ x}.Countable ∧
      {x : ℝ | Transcendental ℚ x}.Nonempty := by
  have hT : ¬{x : ℝ | Transcendental ℚ x}.Countable := by
    intro hT
    apply Cardinal.not_countable_real
    have hU : (Set.univ : Set ℝ) = {x | IsAlgebraic ℚ x} ∪ {x | Transcendental ℚ x} := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Transcendental, true_iff]
      exact em _
    rw [hU]
    exact (Algebraic.countable ℚ ℝ).union hT
  refine ⟨Algebraic.countable ℚ ℂ, hT, ?_⟩
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact hT (h ▸ Set.countable_empty)

/-- **Liouville's theorem.** Let $\alpha$ be a real algebraic number of degree $d \geq 1$. Then
there is a constant $c > 0$ such that
$$ \Big|\alpha - \frac pq\Big| \geq \frac{c}{q^d} $$
for all integers $p$ and $q \geq 1$ with $p/q \neq \alpha$.

In Lean: the degree $d$ is the degree of the minimal polynomial of $\alpha$ over $\mathbb{Q}$.
The proof uses `exists_pos_real_of_irrational_root` for an irrational $\alpha$; a rational
$\alpha$ is done by hand. -/
@[book "thm:aclo-liouville"]
theorem aclo_liouville (α : ℝ) (hα : IsAlgebraic ℚ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → (p / q : ℝ) ≠ α →
      c / (q : ℝ) ^ (minpoly ℚ α).natDegree ≤ |α - p / q| := by
  set d := (minpoly ℚ α).natDegree with hd
  have hd1 : 0 < d := minpoly.natDegree_pos hα.isIntegral
  by_cases hirr : Irrational α
  · -- An integer polynomial with the same degree as the minimal polynomial.
    obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (M := nonZeroDivisors ℤ)
      (p := minpoly ℚ α)
    set f : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
    have hf0 : f ≠ 0 := by
      rw [Ne, IsFractionRing.integerNormalization_eq_zero_iff]
      exact minpoly.ne_zero hα.isIntegral
    have hfa : aeval α f = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero (M := nonZeroDivisors ℤ) (minpoly ℚ α)
        (minpoly.aeval ℚ α)
    have hfd : f.natDegree = d := by
      have hcoeff : ∀ i, f.coeff i = 0 ↔ (minpoly ℚ α).coeff i = 0 := by
        intro i
        have h := congrArg (fun P => P.coeff i) hb
        simp only [coeff_map, AddMonoidAlgebra.coeff_smul_apply] at h
        have hb0' : b ≠ 0 := nonZeroDivisors.ne_zero hb0
        constructor
        · intro h0
          rw [h0, map_zero, eq_comm, smul_eq_zero] at h
          exact h.resolve_left hb0'
        · intro h0
          rw [h0, smul_zero] at h
          exact (algebraMap ℤ ℚ).injective_int (h.trans (map_zero _).symm)
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        exact (hcoeff i).mpr (coeff_eq_zero_of_natDegree_lt hi)
      · apply le_natDegree_of_ne_zero
        rw [Ne, hcoeff]
        intro h0
        exact minpoly.ne_zero hα.isIntegral (leadingCoeff_eq_zero.mp h0)
    have hfa' : eval α (map (algebraMap ℤ ℝ) f) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map] at hfa
    obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0 hfa'
    refine ⟨1 / A, by positivity, fun p q hq _ => ?_⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h' := h p (q - 1)
    rw [show ((q - 1 : ℕ) : ℝ) + 1 = q by rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel],
      hfd] at h'
    rw [div_div, div_le_iff₀ (by positivity)]
    have e : (q : ℝ) ^ d * (|α - p / q| * A) = |α - p / q| * (A * (q : ℝ) ^ d) := by ring
    linarith
  · obtain ⟨r, hr⟩ : α ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hirr
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    refine ⟨1 / r.den, div_pos one_pos hden, fun p q hq hne => ?_⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hr' : α = r.num / r.den := by rw [← hr, Rat.cast_def]
    have hN : (r.num * q - p * r.den : ℤ) ≠ 0 := by
      intro h0
      apply hne
      rw [hr', div_eq_div_iff hq'.ne' hden.ne']
      have := sub_eq_zero.mp h0
      exact_mod_cast this.symm
    have h1 : (1 : ℝ) ≤ |((r.num * q - p * r.den : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hN
    have heq : α - p / q = ((r.num * q - p * r.den : ℤ) : ℝ) / (r.den * q) := by
      rw [hr', div_sub_div _ _ hden.ne' hq'.ne']
      push_cast
      ring
    have hqd : (q : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow hd1.ne' q
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den * q), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul h1 (mul_le_mul_of_nonneg_left hqd hden.le) (by positivity)
      (by positivity)]

/-- **Liouville number.** A real number $x$ is a Liouville number when for every $n \geq 1$ there
are integers $p$ and $q \geq 2$ with
$$ 0 < \Big|x - \frac pq\Big| < \frac{1}{q^n} . $$

In Lean: the condition as stated. The theorem `isLiouvilleBook_iff` shows that it is Mathlib's
`Liouville x`. -/
@[book "def:aclo-liouville"]
def IsLiouvilleBook (x : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p q : ℤ, 2 ≤ q ∧ 0 < |x - p / q| ∧ |x - p / q| < 1 / (q : ℝ) ^ n

/-- The book's Liouville numbers are Mathlib's `Liouville` numbers. -/
theorem isLiouvilleBook_iff (x : ℝ) : IsLiouvilleBook x ↔ Liouville x := by
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨p, q, hq, h0, h1⟩ := h 1 le_rfl
      refine ⟨p, q, by omega, fun he => by simp [he] at h0, ?_⟩
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      calc |x - p / q| < 1 / (q : ℝ) ^ 1 := h1
        _ ≤ 1 / (q : ℝ) ^ 0 := by
          rw [pow_one, pow_zero, div_one]
          exact (div_le_one (by linarith)).mpr (by linarith)
    · obtain ⟨p, q, hq, h0, h1⟩ := h n hn
      exact ⟨p, q, by omega, fun he => by simp [he] at h0, h1⟩
  · intro h n _
    obtain ⟨p, q, hq, hne, h1⟩ := h n
    exact ⟨p, q, by omega, abs_pos.mpr (sub_ne_zero.mpr hne), h1⟩

/-- **Liouville numbers are transcendental.** Every Liouville number is transcendental.

In Lean: `Liouville.transcendental`, which gives transcendence over $\mathbb{Z}$, moved to
$\mathbb{Q}$ and to the complex number $x$. -/
@[book "cor:aclo-liouville-transcendental"]
theorem aclo_liouville_transcendental (x : ℝ) (hx : IsLiouvilleBook x) :
    IsTranscendentalNumberBook (x : ℂ) := by
  have h := ((isLiouvilleBook_iff x).mp hx).transcendental
  intro halg
  apply h
  have hR : IsAlgebraic ℚ x :=
    (isAlgebraic_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mp halg
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hR

/-- **Algebraically independent elements.** Let $L/K$ be an extension. Elements
$t_1, \dots, t_n \in L$ are algebraically independent over $K$ when the only polynomial
$f \in K[x_1, \dots, x_n]$ with $f(t_1, \dots, t_n) = 0$ is $f = 0$. Otherwise they are
algebraically dependent. A subset $S \subseteq L$ is algebraically independent when every finite
list of distinct elements of $S$ is.

In Lean: a family `t : ι → L`; a list is the case `ι = Fin n`, and a subset $S$ is the family
`(↑) : S → L`, where a polynomial in the variables of $S$ uses only finitely many of them. The
theorem `algIndependentBook_iff` shows that this is Mathlib's `AlgebraicIndependent K t`. -/
@[book "def:aclo-independent"]
def AlgIndependentBook (K : Type u) {L : Type v} {ι : Type w} [Field K] [Field L] [Algebra K L]
    (t : ι → L) : Prop :=
  ∀ f : MvPolynomial ι K, MvPolynomial.aeval t f = 0 → f = 0

/-- The book's algebraic independence is Mathlib's `AlgebraicIndependent`. -/
theorem algIndependentBook_iff (K : Type u) {L : Type v} {ι : Type w} [Field K] [Field L]
    [Algebra K L] (t : ι → L) : AlgIndependentBook K t ↔ AlgebraicIndependent K t :=
  algebraicIndependent_iff.symm

/-- **Adjoining a transcendental element.** Let $S \subseteq L$ be algebraically independent
over $K$, and let $t \in L \setminus S$. Then $S \cup \{t\}$ is algebraically independent over
$K$ exactly when $t$ is transcendental over $K(S)$.

In Lean: `AlgebraicIndepOn.insert_iff` and `IntermediateField.transcendental_adjoin_iff`. -/
@[book "lem:aclo-adjoin"]
theorem aclo_adjoin {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (S : Set L)
    (hS : AlgebraicIndependent K ((↑) : S → L)) (t : L) (ht : t ∉ S) :
    AlgebraicIndependent K ((↑) : ↥(insert t S) → L) ↔
      Transcendental (IntermediateField.adjoin K S) t := by
  have h := AlgebraicIndepOn.insert_iff (R := K) (x := id) ht
  rw [Set.image_id] at h
  rw [IntermediateField.transcendental_adjoin_iff]
  exact h.trans (and_iff_right hS)

/-- **Exchange lemma.** Let $S \subseteq L$, let $s \in S$, and let $S' = S \setminus \{s\}$.
Suppose that $t \in L$ is algebraic over $K(S)$ and transcendental over $K(S')$. Then $s$ is
algebraic over $K(S' \cup \{t\})$.

In Lean: the exchange property `Matroid.closure_exchange` of the algebraic matroid, whose
closure is described by `AlgebraicIndependent.matroid_closure_eq`. -/
@[book "prop:aclo-exchange"]
theorem aclo_exchange {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (S : Set L)
    (s : L) (hs : s ∈ S) (t : L) (ht : IsAlgebraic (IntermediateField.adjoin K S) t)
    (ht' : Transcendental (IntermediateField.adjoin K (S \ {s})) t) :
    IsAlgebraic (IntermediateField.adjoin K (insert t (S \ {s}))) s := by
  have hS : insert s (S \ {s}) = S := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]
  have key := Matroid.closure_exchange (M := AlgebraicIndependent.matroid K L) (e := t) (f := s)
    (X := S \ {s}) ⟨?_, ?_⟩
  · have h := key.1
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure] at h
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr h
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, hS]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp ht
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure]
    exact fun h => ht' (IntermediateField.isAlgebraic_adjoin_iff.mpr h)

/-- **Transcendence basis and transcendence degree.** Let $L/K$ be an extension. A transcendence
basis of $L/K$ is a subset $B \subseteq L$ that is algebraically independent over $K$ and such
that $L$ is algebraic over $K(B)$. The transcendence degree of $L/K$, written
$\operatorname{trdeg}_K L$, is the cardinality of a transcendence basis.

In Lean: the two conditions on $B$. The theorem `isTranscendenceBasisBook_iff` shows that this is
Mathlib's `IsTranscendenceBasis`, and the transcendence degree is Mathlib's `Algebra.trdeg K L`,
which `aclo_degree_invariant` shows to be the cardinality of every transcendence basis. -/
@[book "def:aclo-basis"]
def IsTranscendenceBasisBook (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (B : Set L) : Prop :=
  AlgebraicIndependent K ((↑) : B → L) ∧ Algebra.IsAlgebraic (IntermediateField.adjoin K B) L

/-- The book's transcendence bases are Mathlib's `IsTranscendenceBasis`. -/
theorem isTranscendenceBasisBook_iff (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (B : Set L) : IsTranscendenceBasisBook K B ↔ IsTranscendenceBasis K ((↑) : B → L) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, Subtype.range_coe,
    IsTranscendenceBasisBook, IntermediateField.isAlgebraic_adjoin_iff_top]

/-- **Transcendence bases exist and have the same size.** Let $L/K$ be an extension.

1. Let $S \subseteq T \subseteq L$, with $S$ algebraically independent over $K$ and $L$ algebraic
   over $K(T)$. Then there is a transcendence basis $B$ with $S \subseteq B \subseteq T$. In
   particular $L/K$ has a transcendence basis.
2. Any two transcendence bases of $L/K$ have the same cardinality.

In Lean: `exists_isTranscendenceBasis_between`, `exists_isTranscendenceBasis` and
`IsTranscendenceBasis.cardinalMk_eq_trdeg`; the common cardinality is `Algebra.trdeg K L`. -/
@[book "thm:aclo-degree-invariant"]
theorem aclo_degree_invariant (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] :
    (∀ S T : Set L, S ⊆ T → AlgebraicIndependent K ((↑) : S → L) →
      Algebra.IsAlgebraic (IntermediateField.adjoin K T) L →
        ∃ B, S ⊆ B ∧ B ⊆ T ∧ IsTranscendenceBasisBook K B) ∧
      (∃ B : Set L, IsTranscendenceBasisBook K B) ∧
      ∀ B : Set L, IsTranscendenceBasisBook K B → Cardinal.mk B = Algebra.trdeg K L := by
  refine ⟨fun S T hST hS hT => ?_, ?_, fun B hB => ?_⟩
  · rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hT
    obtain ⟨B, h1, h2, h3⟩ := exists_isTranscendenceBasis_between (R := K) S T hST hS
    exact ⟨B, h1, h2, (isTranscendenceBasisBook_iff K B).mpr h3⟩
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K L
    exact ⟨B, (isTranscendenceBasisBook_iff K B).mpr hB⟩
  · exact ((isTranscendenceBasisBook_iff K B).mp hB).cardinalMk_eq_trdeg

/-- **Classification of algebraically closed fields.** Let $L$ and $L'$ be algebraically closed
fields with the same characteristic, and let $k$ be their common prime field, $\mathbb{Q}$ or
$\mathbb{F}_p$. If $\operatorname{trdeg}_k L = \operatorname{trdeg}_k L'$, then $L \cong L'$.

In Lean: `IsAlgClosed.equivOfTranscendenceBasis`, for any field $k$ that both $L$ and $L'$ are
algebras over; the prime field is such a $k$ exactly when the characteristics agree. -/
@[book "prop:aclo-closed-isomorphic"]
theorem aclo_closed_isomorphic (k : Type u) (L L' : Type v) [Field k] [Field L] [Field L']
    [Algebra k L] [Algebra k L'] [IsAlgClosed L] [IsAlgClosed L']
    (h : Algebra.trdeg k L = Algebra.trdeg k L') : Nonempty (L ≃+* L') := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis k L'
  have hc : Cardinal.mk B = Cardinal.mk B' := by
    rw [hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  exact ⟨IsAlgClosed.equivOfTranscendenceBasis (v := ((↑) : B → L)) (w := ((↑) : B' → L')) e
    hB hB'⟩

/-- **Purely transcendental extension.** An extension $L/K$ is a purely transcendental extension
when $L = K(B)$ for a set $B$ that is algebraically independent over $K$.

In Lean: there is such a set $B$ with `IntermediateField.adjoin K B = ⊤`. -/
@[book "def:aclo-pure"]
def IsPurelyTranscendentalBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    Prop :=
  ∃ B : Set L, AlgebraicIndependent K ((↑) : B → L) ∧ IntermediateField.adjoin K B = ⊤

open scoped algebraAdjoinAdjoin in
/-- **The degree of a rational function.** Let $t$ be transcendental over $K$, and let
$u = f(t)/g(t)$ with $f, g \in K[t]$ coprime and $u \notin K$. Then $u$ is transcendental over
$K$, and
$$ [K(t) : K(u)] = \max(\deg f, \deg g) . $$
The minimal polynomial of $t$ over $K(u)$ is $f(X) - u\,g(X)$, divided by its leading
coefficient.

In Lean: $K(t)$ is the field `RatFunc K` and $t$ is `RatFunc.X`; the proof uses
`RatFunc.transcendental_of_ne_C`, `RatFunc.finrank_eq_max_natDegree` and
`RatFunc.irreducible_minpolyX`. -/
@[book "lem:aclo-rational-degree"]
theorem aclo_rational_degree {K : Type u} [Field K] (f g : K[X]) (hg : g ≠ 0)
    (hfg : IsCoprime f g) (u : RatFunc K)
    (hu : u = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hK : ¬∃ c : K, u = RatFunc.C c) :
    Transcendental K u ∧
      Module.finrank K⟮u⟯ (RatFunc K) = max f.natDegree g.natDegree ∧
      minpoly K⟮u⟯ (RatFunc.X : RatFunc K) =
        (f.map (algebraMap K K⟮u⟯) - C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)) *
          C (f.map (algebraMap K K⟮u⟯) -
            C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)).leadingCoeff⁻¹ := by
  classical
  have hgcd : GCDMonoid.gcd f g = 1 := by
    have hunit : IsUnit (GCDMonoid.gcd f g) := gcd_isUnit_iff_isRelPrime.mpr hfg.isRelPrime
    rw [← normalize_gcd, normalize_eq_one.mpr hunit]
  have hc0 : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  have hnum : u.num = C g.leadingCoeff⁻¹ * f := by
    rw [hu, RatFunc.num_div, hgcd, EuclideanDomain.div_one, EuclideanDomain.div_one]
  have hden : u.denom = C g.leadingCoeff⁻¹ * g := by
    rw [hu, RatFunc.denom_div f hg, hgcd, EuclideanDomain.div_one]
  refine ⟨u.transcendental_of_ne_C hK, ?_, ?_⟩
  · rw [u.finrank_eq_max_natDegree, hnum, hden, natDegree_C_mul hc0, natDegree_C_mul hc0]
  · set P : K⟮u⟯[X] :=
      f.map (algebraMap K K⟮u⟯) - C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)
    set k : K⟮u⟯ := algebraMap K K⟮u⟯ g.leadingCoeff⁻¹
    have hk : k ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    have hX : u.minpolyX K⟮u⟯ = C k * P := by
      have : algebraMap (Algebra.adjoin K {u}) K⟮u⟯ ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ =
          AdjoinSimple.gen K u := rfl
      simp only [RatFunc.minpolyX, hnum, hden, Polynomial.map_mul, Polynomial.map_C, P, k, this]
      ring
    rw [← minpoly.eq_of_irreducible (u.irreducible_minpolyX hK) u.minpolyX_aeval_X, hX,
      leadingCoeff_mul, leadingCoeff_C, mul_inv, C_mul]
    have hk1 : C k * C k⁻¹ = (1 : K⟮u⟯[X]) := by rw [← C_mul, mul_inv_cancel₀ hk, C_1]
    linear_combination (P * C P.leadingCoeff⁻¹) * hk1

/-- **Lüroth's theorem.** Let $t$ be transcendental over $K$, and let $M$ be a field with
$K \subsetneq M \subseteq K(t)$. Then $M = K(u)$ for some $u \in M$. So $M$ is purely
transcendental of transcendence degree 1 over $K$.

In Lean: $K(t)$ is the field `RatFunc K`, and $K \subsetneq M$ is `M ≠ ⊥`. The generator comes
from `RatFunc.Luroth.eq_adjoin_generator`, and it is transcendental by
`RatFunc.Luroth.transcendental_generator`. -/
@[book "thm:aclo-luroth"]
theorem aclo_luroth {K : Type u} [Field K] (M : IntermediateField K (RatFunc K)) (hM : M ≠ ⊥) :
    ∃ u ∈ M, M = K⟮u⟯ ∧ Transcendental K u := by
  have h : M = K⟮RatFunc.Luroth.generator M⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hmem := mem_adjoin_simple_self K (RatFunc.Luroth.generator M)
  rw [← h] at hmem
  exact ⟨_, hmem, h, RatFunc.Luroth.transcendental_generator hM⟩

/-- **The circle is rational.** Let $K$ be a field of characteristic not 2, and let $K(x, y)$ be
the function field of the circle $x^2 + y^2 = 1$. Let $t = y/(1 + x)$. Then $K(x, y) = K(t)$,
$t$ is transcendental over $K$, and
$$ x = \frac{1 - t^2}{1 + t^2} , \qquad y = \frac{2t}{1 + t^2} . $$

In Lean: $x$ and $y$ are elements of an extension $L$ of $K$ with $x^2 + y^2 = 1$ and $x$
transcendental over $K$; the function field of the circle is such an $L$. -/
@[book "prop:aclo-circle"]
theorem aclo_circle {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (h2 : (2 : L) ≠ 0) (x y : L) (hxy : x ^ 2 + y ^ 2 = 1) (hx : Transcendental K x) :
    (1 + (y / (1 + x)) ^ 2 ≠ 0 ∧
      x = (1 - (y / (1 + x)) ^ 2) / (1 + (y / (1 + x)) ^ 2) ∧
      y = 2 * (y / (1 + x)) / (1 + (y / (1 + x)) ^ 2)) ∧
      IntermediateField.adjoin K {x, y} = K⟮y / (1 + x)⟯ ∧ Transcendental K (y / (1 + x)) := by
  have h1x : 1 + x ≠ 0 := by
    intro h
    apply hx
    rw [show x = algebraMap K L (-1) by rw [map_neg, map_one]; linear_combination h]
    exact isAlgebraic_algebraMap _
  set t := y / (1 + x) with ht
  have hty : y = t * (1 + x) := by rw [ht, div_mul_cancel₀ _ h1x]
  have ht2 : t ^ 2 * (1 + x) = 1 - x :=
    mul_right_cancel₀ h1x (by linear_combination hxy - (y + t * (1 + x)) * hty)
  have hden : (1 + t ^ 2) * (1 + x) = 2 := by linear_combination ht2
  have hden0 : 1 + t ^ 2 ≠ 0 := fun h => h2 (by rw [← hden, h, zero_mul])
  have hxt : x = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [eq_div_iff hden0]
    linear_combination ht2
  have hyt : y = 2 * t / (1 + t ^ 2) := by
    rw [eq_div_iff hden0]
    linear_combination (1 + t ^ 2) * hty + t * hden
  have htm := mem_adjoin_simple_self K t
  have hxmem : x ∈ K⟮t⟯ := by
    rw [hxt]
    exact div_mem (sub_mem (one_mem _) (pow_mem htm 2)) (add_mem (one_mem _) (pow_mem htm 2))
  have hymem : y ∈ K⟮t⟯ := by
    rw [hyt]
    have h2m : (2 : L) ∈ K⟮t⟯ := by
      rw [show (2 : L) = 1 + 1 by norm_num]
      exact add_mem (one_mem _) (one_mem _)
    exact div_mem (mul_mem h2m htm) (add_mem (one_mem _) (pow_mem htm 2))
  refine ⟨⟨hden0, hxt, hyt⟩, ?_, ?_⟩
  · apply le_antisymm
    · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hxmem, hymem⟩
    · rw [adjoin_simple_le_iff]
      have hxm : x ∈ IntermediateField.adjoin K {x, y} :=
        subset_adjoin K _ (Set.mem_insert x {y})
      have hym : y ∈ IntermediateField.adjoin K {x, y} :=
        subset_adjoin K _ (Set.mem_insert_of_mem x rfl)
      exact div_mem hym (add_mem (one_mem _) hxm)
  · intro halg
    apply hx
    have : Algebra.IsAlgebraic K K⟮t⟯ := isAlgebraic_adjoin_simple halg.isIntegral
    have h := Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hxmem⟩ : K⟮t⟯)
    exact (IntermediateField.isAlgebraic_iff (x := (⟨x, hxmem⟩ : K⟮t⟯))).mp h

end Math3.A5
