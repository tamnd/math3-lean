/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 8: solution by radicals

This file states the chapter on solution by radicals. It covers:

* Cardano's formula, radical extensions and solvability by radicals;
* pure equations and Kummer extensions, Lagrange resolvents and cyclic extensions;
* the norm and the trace by conjugates, Hilbert's Theorem 90 and the rational points of the
  circle;
* the cubic and the quartic by resolvents.

Not stated here: the Galois group of $x^5 - 2$, Artin-Schreier extensions, the normal closure of
a radical extension, and Galois's criterion. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial Module IntermediateField

namespace Math3.A5

/-- The expansion of a product of three linear factors. -/
theorem prod_three_linear {M : Type v} [Field M] (a b c : M) :
    (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X + C (-(a * b * c)) := by
  simp only [map_neg, map_add, map_mul]
  ring

/-- The relations between the roots and the coefficients of a depressed cubic. -/
theorem vieta_depressed_cubic {M : Type v} [Field M] {p q a b c : M}
    (h : (X ^ 3 + C p * X + C q : M[X]) = (X - C a) * (X - C b) * (X - C c)) :
    a + b + c = 0 ∧ a * b + a * c + b * c = p ∧ a * b * c = -q := by
  rw [prod_three_linear] at h
  have h2 := congrArg (fun P => P.coeff 2) h
  have h1 := congrArg (fun P => P.coeff 1) h
  have h0 := congrArg (fun P => P.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨by grind, by grind, by grind⟩

/-- A primitive cube root of unity satisfies $\omega^2 + \omega + 1 = 0$. -/
theorem cube_root_sum {M : Type v} [Field M] {ω : M} (hω : IsPrimitiveRoot ω 3) :
    ω ^ 2 + ω + 1 = 0 := by
  have h3 := hω.pow_eq_one
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by norm_num))
  have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left h1

/-- **Cardano's formula.** Let $p, q \in \mathbb{C}$, not both 0. Choose a square root $d$ of
$q^2/4 + p^3/27$ with $-q/2 + d \neq 0$, and a cube root $u$ of $-q/2 + d$. Put
$v = -p/(3u)$. Then the roots of $x^3 + px + q$, with multiplicity, are
$u + v$, $\omega u + \omega^2 v$ and $\omega^2 u + \omega v$.

In Lean: $\omega$ is a primitive cube root of unity, and the claim is the factorization of
$x^3 + px + q$. The condition that $p$ and $q$ are not both 0 is not needed. -/
@[book "prop:kumm-cardano"]
theorem kumm_cardano {p q d u v ω : ℂ} (hd : d ^ 2 = q ^ 2 / 4 + p ^ 3 / 27)
    (hd0 : -q / 2 + d ≠ 0) (hu : u ^ 3 = -q / 2 + d) (hv : v = -p / (3 * u))
    (hω : IsPrimitiveRoot ω 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  have hω1 := cube_root_sum hω
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hd0 (by rw [← hu]; ring)
  have huv : 3 * u * v = -p := by
    rw [hv]
    field_simp
  have hv3 : v ^ 3 = -q / 2 - d := by
    have h : (-q / 2 + d) * (v ^ 3 - (-q / 2 - d)) = 0 := by
      linear_combination (1 / 27 * (9 * u ^ 2 * v ^ 2 - 3 * u * v * p + p ^ 2)) * huv -
        v ^ 3 * hu + hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
  rw [prod_three_linear]
  have e1 : -(u + v + (ω * u + ω ^ 2 * v) + (ω ^ 2 * u + ω * v)) = 0 := by
    linear_combination (-(u + v)) * hω1
  have e2 : (u + v) * (ω * u + ω ^ 2 * v) + (u + v) * (ω ^ 2 * u + ω * v) +
      (ω * u + ω ^ 2 * v) * (ω ^ 2 * u + ω * v) = p := by
    linear_combination ((u ^ 2 + v ^ 2) * ω + u * v * (ω * (ω - 1) + 3)) * hω1 - huv
  have e3 : -((u + v) * (ω * u + ω ^ 2 * v) * (ω ^ 2 * u + ω * v)) = q := by
    linear_combination (-((u + v) * ((ω - 1) * (u ^ 2 + v ^ 2) + (ω ^ 2 - ω + 1) * u * v))) *
      hω1 - hu - hv3
  rw [e1, e2, e3, C_0, zero_mul, add_zero]

/-- A field $E$ between $K$ and $L$ is the top of a radical tower over $K$: it is reached from
$K$ by adjoining, one at a time, elements $\alpha$ with $\alpha^n$ in the field before. -/
inductive IsRadicalTowerBook (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] :
    IntermediateField K L → Prop
  /-- The tower of length 0. -/
  | base : IsRadicalTowerBook K ⊥
  /-- One more step $E \subseteq E(\alpha)$ with $\alpha^n \in E$. -/
  | step {E : IntermediateField K L} (α : L) (n : ℕ) (hn : 0 < n) (hα : α ^ n ∈ E) :
      IsRadicalTowerBook K E → IsRadicalTowerBook K (E ⊔ K⟮α⟯)

/-- **Radical extension.** Let $K$ be a field of characteristic 0. A radical tower over $K$ is
a chain of fields $K = K_0 \subseteq K_1 \subseteq \dots \subseteq K_r$ with
$K_i = K_{i-1}(\alpha_i)$ and $\alpha_i^{n_i} \in K_{i-1}$ for some integer $n_i \geq 1$, for
each $i$. An extension $L/K$ is a radical extension when $L = K_r$ for some radical tower over
$K$.

In Lean: $L$ itself, as the top intermediate field, is the top of a radical tower. The
characteristic is arbitrary. -/
@[book "def:kumm-radical-extension"]
def IsRadicalExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  IsRadicalTowerBook K (⊤ : IntermediateField K L)

/-- **Solvable by radicals.** Let $K$ be a field of characteristic 0. A polynomial
$f \in K[x]$ is solvable by radicals over $K$ when there are a radical extension $R/K$ and a
splitting field $L$ of $f$ over $K$ with $L \subseteq R$.

In Lean: $L$ is an intermediate field of $R/K$. -/
@[book "def:kumm-solvable-radicals"]
def SolvableByRadBook (K : Type u) [Field K] (f : K[X]) : Prop :=
  ∃ (R : Type u) (_ : Field R) (_ : Algebra K R),
    IsRadicalExtBook K R ∧ ∃ L : IntermediateField K R, IsSplittingField K L f

/-- **Pure equations over a field with the roots of unity.** Let $K$ be a field of
characteristic 0 that contains a primitive $n$-th root of unity $\zeta$. Let $a \in K$,
$a \neq 0$, and let $L = K(\alpha)$ with $\alpha^n = a$. Then:

1. $L$ is a splitting field of $x^n - a$, and $L/K$ is Galois.
2. For each $\sigma \in \operatorname{Gal}(L/K)$ there is a unique $k_\sigma \in \mathbb{Z}/n$
   with $\sigma(\alpha) = \zeta^{k_\sigma}\alpha$. The map $\sigma \mapsto k_\sigma$ is an
   injective homomorphism $\operatorname{Gal}(L/K) \to \mathbb{Z}/n$.
3. So $\operatorname{Gal}(L/K)$ is cyclic of some order $d$ dividing $n$, $[L : K] = d$, and
   $\alpha^d \in K$. In particular $d = n$ exactly when $x^n - a$ is irreducible over $K$.

In Lean: $L = K(\alpha)$ is `K⟮α⟯ = ⊤`, $\mathbb{Z}/n$ is written multiplicatively, and
$\zeta^{k}$ is $\zeta$ to the power of the residue of $k$. -/
@[book "thm:kumm-pure"]
theorem kumm_pure {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L] [Algebra K L]
    {n : ℕ} (hn : 0 < n) {ζ a : K} (hζ : IsPrimitiveRoot ζ n) (ha : a ≠ 0) {α : L}
    (hα : α ^ n = algebraMap K L a) (htop : K⟮α⟯ = ⊤) :
    (IsSplittingField K L (X ^ n - C a) ∧ IsGalois K L) ∧
      (∃ φ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n), Function.Injective φ ∧
        ∀ (σ : L ≃ₐ[K] L) (k : ZMod n),
          σ α = algebraMap K L ζ ^ k.val * α ↔ φ σ = Multiplicative.ofAdd k) ∧
      (IsCyclic (L ≃ₐ[K] L) ∧ Nat.card (L ≃ₐ[K] L) ∣ n ∧
        finrank K L = Nat.card (L ≃ₐ[K] L) ∧
        α ^ Nat.card (L ≃ₐ[K] L) ∈ Set.range (algebraMap K L) ∧
        (Nat.card (L ≃ₐ[K] L) = n ↔ Irreducible (X ^ n - C a))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hζ' := hζ.map_of_injective (algebraMap K L).injective
  set ζ' := algebraMap K L ζ
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', eq_comm, map_eq_zero] at hα
    exact ha hα
  have halg : IsAlgebraic K α :=
    ⟨X ^ n - C a, X_pow_sub_C_ne_zero hn a, by simp [hα]⟩
  have hadj : Algebra.adjoin K {α} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic halg, htop, top_toSubalgebra]
  -- part 1
  have hspl : IsSplittingField K L (X ^ n - C a) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ' hα
    · rw [eq_top_iff, ← hadj]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero hn a), aeval_def,
        eval₂_sub, eval₂_X_pow, eval₂_C, hα, sub_self]
  have hfin : FiniteDimensional K L := IsSplittingField.finiteDimensional L (X ^ n - C a)
  have hsep : (X ^ n - C a).Separable :=
    separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hn.ne') ha
  have hgal : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  -- part 2
  have hpowval : ∀ m : ℕ, ζ' ^ (m % n) = ζ' ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hζ'.pow_eq_one, one_pow, mul_one]
  have key : ∀ σ : L ≃ₐ[K] L, ∃ k : ZMod n, σ α = ζ' ^ k.val * α := fun σ => by
    have hroot : (σ α / α) ^ n = 1 := by
      rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, div_self ((_root_.map_ne_zero _).mpr ha)]
    obtain ⟨i, hi, e⟩ := hζ'.eq_pow_of_pow_eq_one hroot
    refine ⟨i, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e, div_mul_cancel₀ _ hα0]
  have uniq : ∀ k m : ZMod n, ζ' ^ k.val * α = ζ' ^ m.val * α → k = m := fun k m h =>
    ZMod.val_injective n (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel₀ hα0 h))
  choose k hk using key
  have hmul : ∀ σ τ : L ≃ₐ[K] L, k (σ * τ) = k σ + k τ := fun σ τ => by
    apply uniq
    rw [← hk, AlgEquiv.mul_apply, hk τ, map_mul, map_pow, AlgEquiv.commutes, hk σ,
      ZMod.val_add, hpowval, pow_add]
    ring
  have hone : k 1 = 0 := by
    apply uniq
    rw [← hk, AlgEquiv.one_apply, ZMod.val_zero, pow_zero, one_mul]
  let φ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n) :=
    { toFun := fun σ => Multiplicative.ofAdd (k σ)
      map_one' := by rw [hone]; rfl
      map_mul' := fun σ τ => by rw [hmul]; rfl }
  have hinj : Function.Injective φ := fun σ τ h => by
    have hkk : k σ = k τ := Multiplicative.ofAdd.injective h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change σ α = τ α
    rw [hk σ, hk τ, hkk]
  have hφ : ∀ (σ : L ≃ₐ[K] L) (m : ZMod n),
      σ α = ζ' ^ m.val * α ↔ φ σ = Multiplicative.ofAdd m := fun σ m => by
    constructor
    · intro h
      exact congrArg Multiplicative.ofAdd (uniq _ _ ((hk σ).symm.trans h))
    · intro h
      rw [hk σ, Multiplicative.ofAdd.injective h]
  -- part 3
  have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_injective φ hinj
  have hdvd : Nat.card (L ≃ₐ[K] L) ∣ n := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    have := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  have hrank : finrank K L = Nat.card (L ≃ₐ[K] L) := (IsGalois.card_aut_eq_finrank K L).symm
  set d := Nat.card (L ≃ₐ[K] L)
  have hfix : α ^ d ∈ Set.range (algebraMap K L) := by
    rw [← IntermediateField.mem_bot,
      ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    rintro ⟨σ, -⟩
    change σ (α ^ d) = α ^ d
    have h1 : (φ σ) ^ d = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    have h2 : (d * (k σ).val : ZMod n) = 0 := by
      have : d • k σ = 0 := by
        rw [← ofAdd_eq_one, ofAdd_nsmul]
        exact h1
      rwa [nsmul_eq_mul, ← ZMod.natCast_zmod_val (k σ)] at this
    have h3 : n ∣ d * (k σ).val := by
      rw [← Nat.cast_mul] at h2
      exact (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [map_pow, hk σ, mul_pow, ← pow_mul, mul_comm (k σ).val d,
      (hζ'.pow_eq_one_iff_dvd _).mpr h3, one_mul]
  refine ⟨⟨hspl, hgal⟩, ⟨φ, hinj, hφ⟩, hcyc, hdvd, hrank, hfix, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hfix
    have := irreducible_X_pow_sub_C_of_root_adjoin_eq_top (K := K) (a := a)
      (by rw [hrank, h, hα]) htop
    rwa [hrank, h] at this
  · have hint : IsIntegral K α := halg.isIntegral
    have hmin : X ^ n - C a = minpoly K α :=
      minpoly.eq_of_irreducible_of_monic h (by simp [hα]) (monic_X_pow_sub_C a hn.ne')
    have := adjoin.finrank hint
    rw [htop, finrank_top', ← hmin, natDegree_X_pow_sub_C, hrank] at this
    exact this

/-- **Kummer extension.** Let $K$ be a field of characteristic 0 that contains a primitive
$n$-th root of unity. An extension $K(\alpha)/K$ with $\alpha^n \in K$ is a Kummer extension
of exponent $n$.

In Lean: $L = K(\alpha)$ is `K⟮α⟯ = ⊤`; the characteristic is arbitrary. -/
@[book "def:kumm-kummer"]
def IsKummerExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Prop :=
  (∃ ζ : K, IsPrimitiveRoot ζ n) ∧
    ∃ α : L, α ^ n ∈ Set.range (algebraMap K L) ∧ K⟮α⟯ = ⊤

/-- **Lagrange resolvent.** Let $L/K$ be a Galois extension whose group is cyclic of order $n$,
generated by $\sigma$. Let $\zeta \in K$ with $\zeta^n = 1$, and let $\theta \in L$. The
Lagrange resolvent of $\theta$ with respect to $\zeta$ is
$(\zeta, \theta) = \theta + \zeta\sigma(\theta) + \zeta^2\sigma^2(\theta) + \dots +
\zeta^{n-1}\sigma^{n-1}(\theta)$.

In Lean: the sum is defined for every automorphism $\sigma$, every $n$ and every $\zeta$. -/
@[book "def:kumm-resolvent"]
def lagrangeResolventBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (n : ℕ) (ζ : K) (θ : L) : L :=
  ∑ i ∈ Finset.range n, algebraMap K L ζ ^ i * (σ ^ i) θ

/-- **Cyclic extensions.** Let $K$ be a field of characteristic 0 that contains a primitive
$n$-th root of unity $\zeta$. Let $L/K$ be a Galois extension with cyclic group of order $n$.
Then $L = K(\beta)$ for some $\beta \in L$ with $\beta^n \in K$.

In Lean: `exists_root_adjoin_eq_top_of_isCyclic`; the characteristic is arbitrary. -/
@[book "thm:kumm-cyclic"]
theorem kumm_cyclic {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hcard : Nat.card (L ≃ₐ[K] L) = n) :
    ∃ β : L, β ^ n ∈ Set.range (algebraMap K L) ∧ K⟮β⟯ = ⊤ := by
  have hf : finrank K L = n := (IsGalois.card_aut_eq_finrank K L).symm.trans hcard
  subst hf
  exact exists_root_adjoin_eq_top_of_isCyclic K L ⟨ζ, (mem_primitiveRoots finrank_pos).mpr hζ⟩

/-- **The norm and the trace by conjugates.** Let $L/K$ be a Galois extension with group $G$,
and let $\beta \in L$. Then $N_{L/K}(\beta) = \prod_{\tau \in G} \tau(\beta)$ and
$\operatorname{Tr}_{L/K}(\beta) = \sum_{\tau \in G} \tau(\beta)$.

In Lean: `Algebra.norm_eq_prod_automorphisms` and `trace_eq_sum_automorphisms`, with
the norm and the trace mapped into $L$. -/
@[book "prop:kumm-norm-product"]
theorem kumm_norm_product {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (β : L) :
    algebraMap K L (Algebra.norm K β) = ∏ τ : L ≃ₐ[K] L, τ β ∧
      algebraMap K L (Algebra.trace K L β) = ∑ τ : L ≃ₐ[K] L, τ β :=
  ⟨Algebra.norm_eq_prod_automorphisms K β, trace_eq_sum_automorphisms β⟩

/-- **Hilbert's Theorem 90.** Let $L/K$ be a Galois extension, of any characteristic, whose
group is cyclic of order $n$ and generated by $\sigma$. Let $\beta \in L$.

1. $N_{L/K}(\beta) = 1$ exactly when $\beta = \gamma/\sigma(\gamma)$ for some
   $\gamma \in L^\times$.
2. $\operatorname{Tr}_{L/K}(\beta) = 0$ exactly when $\beta = \gamma - \sigma(\gamma)$ for some
   $\gamma \in L$.

In Lean: part 1, with `exists_div_of_norm_eq_one` for the hard direction. Mathlib states it for
fields in the lowest universe.
Partial: Part 2, the additive form with the trace, is left out. -/
@[book "thm:kumm-hilbert90"]
theorem kumm_hilbert90 {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (β : L) :
    Algebra.norm K β = 1 ↔ ∃ γ : L, γ ≠ 0 ∧ β = γ / σ γ := by
  have : IsCyclic (L ≃ₐ[K] L) := ⟨σ, hσ⟩
  constructor
  · intro h
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ h
    exact ⟨y, y.ne_zero, hy.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hn : Algebra.norm K (σ γ) = Algebra.norm K γ := by
      apply (algebraMap K L).injective
      rw [Algebra.norm_eq_prod_automorphisms, Algebra.norm_eq_prod_automorphisms]
      exact Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun τ => rfl
    have hσγ : σ γ ≠ 0 := (map_ne_zero σ).mpr hγ
    have h2 := congrArg (Algebra.norm K) (div_mul_cancel₀ γ hσγ)
    rw [map_mul, hn] at h2
    exact mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hγ) (h2.trans (one_mul _).symm)

/-- **Rational points of the circle.** Every point $(x, y)$ with $x, y \in \mathbb{Q}$ and
$x^2 + y^2 = 1$ has the form $x = (m^2 - n^2)/(m^2 + n^2)$, $y = 2mn/(m^2 + n^2)$ for coprime
integers $m, n$. So every triple of positive integers with $a^2 + b^2 = c^2$ is proportional to
$(m^2 - n^2, 2mn, m^2 + n^2)$ for some such $m, n$.

In Lean: coprime means `Int.gcd m n = 1`, and proportional means equal after a rational
factor $t$. -/
@[book "prop:kumm-pythagorean"]
theorem kumm_pythagorean :
    (∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      x = (m ^ 2 - n ^ 2) / (m ^ 2 + n ^ 2) ∧ y = 2 * m * n / (m ^ 2 + n ^ 2)) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      ∃ t : ℚ, (a : ℚ) = t * (m ^ 2 - n ^ 2) ∧ (b : ℚ) = t * (2 * m * n) ∧
        (c : ℚ) = t * (m ^ 2 + n ^ 2)) := by
  have circle : ∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      x = (m ^ 2 - n ^ 2) / (m ^ 2 + n ^ 2) ∧ y = 2 * m * n / (m ^ 2 + n ^ 2) := by
    intro x y h
    by_cases hx : x = -1
    · have hy : y = 0 := by
        subst hx
        have : y ^ 2 = 0 := by linear_combination h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨0, 1, by simp, ?_, ?_⟩ <;> simp [hx, hy]
    have h1x : 1 + x ≠ 0 := fun h0 => hx (by linear_combination h0)
    set t : ℚ := y / (1 + x) with ht
    have htdef : t * (1 + x) = y := by rw [ht]; field_simp
    have keyx : x * (1 + t ^ 2) = 1 - t ^ 2 := by
      have e : (1 + x) * (x * (1 + t ^ 2) - (1 - t ^ 2)) = 0 := by
        linear_combination h + (t * (1 + x) + y) * htdef
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h1x)
    have keyy : y * (1 + t ^ 2) = 2 * t := by
      have e : (1 + x) * (y * (1 + t ^ 2) - 2 * t) = 0 := by
        linear_combination (y * t - 2 - (x - 1)) * htdef + t * h
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h1x)
    have hnum : (t.num : ℚ) = t * t.den := t.mul_den_eq_num.symm
    have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
    refine ⟨t.den, t.num, ?_, ?_, ?_⟩
    · rw [Int.gcd_comm]
      exact t.reduced
    · push_cast
      rw [eq_div_iff (by positivity), hnum]
      linear_combination (t.den : ℚ) ^ 2 * keyx
    · push_cast
      rw [eq_div_iff (by positivity), hnum]
      linear_combination (t.den : ℚ) ^ 2 * keyy
  refine ⟨circle, fun a b c ha hb hc habc => ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := by positivity
  have hq : ((a : ℚ) / c) ^ 2 + ((b : ℚ) / c) ^ 2 = 1 := by
    have : ((a : ℚ)) ^ 2 + (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast habc
    field_simp
    linear_combination this
  obtain ⟨m, n, hmn, hxa, hyb⟩ := circle _ _ hq
  have hs : ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) ≠ 0 := by
    intro h0
    rw [h0, div_zero, div_eq_zero_iff] at hxa
    rcases hxa with h | h
    · exact ha.ne' (by exact_mod_cast h)
    · exact hc0 h
  refine ⟨m, n, hmn, c / (m ^ 2 + n ^ 2), ?_, ?_, ?_⟩
  · rw [div_eq_iff hc0] at hxa
    rw [hxa]
    field_simp
  · rw [div_eq_iff hc0] at hyb
    rw [hyb]
    field_simp
  · field_simp

/-- **The cubic by resolvents.** Let $K$ have characteristic 0, and let
$f = x^3 + px + q \in K[x]$ have distinct roots $x_1, x_2, x_3$ in a field that contains
$\omega$. Put $r_1 = x_1 + \omega x_2 + \omega^2 x_3$ and $r_2 = x_1 + \omega^2 x_2 + \omega x_3$.
Then:

1. $r_1 r_2 = -3p$, $r_1^3 + r_2^3 = -27q$ and $r_1^3 - r_2^3 = 3(\omega - \omega^2)\delta$;
2. $\delta^2 = -4p^3 - 27q^2$, which lies in $K$;
3. $x_1 = (r_1 + r_2)/3$, $x_2 = (\omega^2 r_1 + \omega r_2)/3$ and
   $x_3 = (\omega r_1 + \omega^2 r_2)/3$.

In Lean: the roots lie in an extension $M$ of $K$, $\delta = (x_1 - x_2)(x_1 - x_3)(x_2 - x_3)$,
and $\omega$ is a primitive cube root of unity in $M$. The roots need not be distinct. -/
@[book "thm:kumm-cubic"]
theorem kumm_cubic {K : Type u} {M : Type v} [Field K] [CharZero K] [Field M] [Algebra K M]
    (p q : K) {ω x₁ x₂ x₃ r₁ r₂ δ : M} (hω : IsPrimitiveRoot ω 3)
    (hf : (X ^ 3 + C p * X + C q).map (algebraMap K M) =
      (X - C x₁) * (X - C x₂) * (X - C x₃))
    (hr₁ : r₁ = x₁ + ω * x₂ + ω ^ 2 * x₃) (hr₂ : r₂ = x₁ + ω ^ 2 * x₂ + ω * x₃)
    (hδ : δ = (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) :
    (r₁ * r₂ = -3 * algebraMap K M p ∧ r₁ ^ 3 + r₂ ^ 3 = -27 * algebraMap K M q ∧
      r₁ ^ 3 - r₂ ^ 3 = 3 * (ω - ω ^ 2) * δ) ∧
      δ ^ 2 = algebraMap K M (-4 * p ^ 3 - 27 * q ^ 2) ∧
      x₁ = (r₁ + r₂) / 3 ∧ x₂ = (ω ^ 2 * r₁ + ω * r₂) / 3 ∧ x₃ = (ω * r₁ + ω ^ 2 * r₂) / 3 := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hω1 := cube_root_sum hω
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] at hf
  obtain ⟨e1, e2, e3⟩ := vieta_depressed_cubic hf
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]
  subst hr₁ hr₂ hδ
  refine ⟨⟨by grind, by grind, by grind⟩, by grind, by grind, by grind, by grind⟩

/-- The relations between the roots and the coefficients of a depressed quartic. -/
theorem vieta_depressed_quartic {M : Type v} [Field M] {p q r a b c d : M}
    (h : (X ^ 4 + C p * X ^ 2 + C q * X + C r : M[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    a + b + c + d = 0 ∧ a * b + a * c + a * d + b * c + b * d + c * d = p ∧
      a * b * c + a * b * d + a * c * d + b * c * d = -q ∧ a * b * c * d = r := by
  have e : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + C (-(a + b + c + d)) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 +
        C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * X + C (a * b * c * d) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [e] at h
  have h3 := congrArg (fun P => P.coeff 3) h
  have h2 := congrArg (fun P => P.coeff 2) h
  have h1 := congrArg (fun P => P.coeff 1) h
  have h0 := congrArg (fun P => P.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  clear h e
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- **The quartic by a cubic.** Let $K$ have characteristic 0, and let
$f = x^4 + px^2 + qx + r \in K[x]$ have distinct roots $x_1, \dots, x_4$. Put
$\theta_i = -s_i^2$, so that $\theta_1 = (x_1 + x_2)(x_3 + x_4)$,
$\theta_2 = (x_1 + x_3)(x_2 + x_4)$ and $\theta_3 = (x_1 + x_4)(x_2 + x_3)$. Then:

1. $\theta_1, \theta_2, \theta_3$ are distinct, and they are the roots of the cubic
   $R(z) = z^3 - 2pz^2 + (p^2 - 4r)z + q^2$;
2. $s_1s_2s_3 = -q$;
3. $x_1 = (s_1 + s_2 + s_3)/2$, $x_2 = (s_1 - s_2 - s_3)/2$, $x_3 = (-s_1 + s_2 - s_3)/2$ and
   $x_4 = (-s_1 - s_2 + s_3)/2$;
4. every permutation in $V_4$ fixes each $\theta_i$, and $S_4$ permutes the $\theta_i$ through a
   surjective homomorphism $S_4 \to S_3$ with kernel $V_4$.

In Lean: the roots lie in an extension $M$ of $K$, with $s_1 = x_1 + x_2$, $s_2 = x_1 + x_3$
and $s_3 = x_1 + x_4$; that the $\theta_i$ are the roots of $R$ is the factorization of $R$.
Partial: Part 4, on the action of $S_4$ on the $\theta_i$, is left out. -/
@[book "thm:kumm-quartic"]
theorem kumm_quartic {K : Type u} {M : Type v} [Field K] [CharZero K] [Field M] [Algebra K M]
    (p q r : K) {x₁ x₂ x₃ x₄ : M}
    (hf : (X ^ 4 + C p * X ^ 2 + C q * X + C r).map (algebraMap K M) =
      (X - C x₁) * (X - C x₂) * (X - C x₃) * (X - C x₄))
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄) (h₂₃ : x₂ ≠ x₃) (h₂₄ : x₂ ≠ x₄)
    (h₃₄ : x₃ ≠ x₄) :
    let s₁ := x₁ + x₂
    let s₂ := x₁ + x₃
    let s₃ := x₁ + x₄
    ((-s₁ ^ 2 ≠ -s₂ ^ 2 ∧ -s₁ ^ 2 ≠ -s₃ ^ 2 ∧ -s₂ ^ 2 ≠ -s₃ ^ 2) ∧
      -s₁ ^ 2 = (x₁ + x₂) * (x₃ + x₄) ∧ -s₂ ^ 2 = (x₁ + x₃) * (x₂ + x₄) ∧
      -s₃ ^ 2 = (x₁ + x₄) * (x₂ + x₃) ∧
      (X ^ 3 - C (2 * p) * X ^ 2 + C (p ^ 2 - 4 * r) * X + C (q ^ 2)).map (algebraMap K M) =
        (X - C (-s₁ ^ 2)) * (X - C (-s₂ ^ 2)) * (X - C (-s₃ ^ 2))) ∧
      s₁ * s₂ * s₃ = -algebraMap K M q ∧
      x₁ = (s₁ + s₂ + s₃) / 2 ∧ x₂ = (s₁ - s₂ - s₃) / 2 ∧ x₃ = (-s₁ + s₂ - s₃) / 2 ∧
      x₄ = (-s₁ - s₂ + s₃) / 2 := by
  intro s₁ s₂ s₃
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] at hf ⊢
  obtain ⟨e1, e2, e3, e4⟩ := vieta_depressed_quartic hf
  have hx₄ : x₄ = -(x₁ + x₂ + x₃) := by linear_combination e1
  have hp : algebraMap K M p = x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ :=
    e2.symm
  have hq : algebraMap K M q = -(x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) := by
    linear_combination e3
  have hr : algebraMap K M r = x₁ * x₂ * x₃ * x₄ := e4.symm
  have d12 : -s₁ ^ 2 - -s₂ ^ 2 = (x₁ - x₄) * (x₃ - x₂) := by
    simp only [s₁, s₂]; rw [hx₄]; ring
  have d13 : -s₁ ^ 2 - -s₃ ^ 2 = (x₁ - x₃) * (x₄ - x₂) := by
    simp only [s₁, s₃]; rw [hx₄]; ring
  have d23 : -s₂ ^ 2 - -s₃ ^ 2 = (x₁ - x₂) * (x₄ - x₃) := by
    simp only [s₂, s₃]; rw [hx₄]; ring
  refine ⟨⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := d12; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₄ (sub_eq_zero.mp h')
    · exact h₂₃ (sub_eq_zero.mp h').symm
  · have := d13; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₃ (sub_eq_zero.mp h')
    · exact h₂₄ (sub_eq_zero.mp h').symm
  · have := d23; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₂ (sub_eq_zero.mp h')
    · exact h₃₄ (sub_eq_zero.mp h').symm
  · simp only [s₁]; rw [hx₄]; ring
  · simp only [s₂]; rw [hx₄]; ring
  · simp only [s₃]; rw [hx₄]; ring
  · rw [prod_three_linear]
    have c2 : -(-s₁ ^ 2 + -s₂ ^ 2 + -s₃ ^ 2) = -(2 * algebraMap K M p) := by
      simp only [s₁, s₂, s₃]; rw [hp, hx₄]; ring
    have c1 : -s₁ ^ 2 * -s₂ ^ 2 + -s₁ ^ 2 * -s₃ ^ 2 + -s₂ ^ 2 * -s₃ ^ 2 =
        algebraMap K M p ^ 2 - 4 * algebraMap K M r := by
      simp only [s₁, s₂, s₃]; rw [hp, hr, hx₄]; ring
    have c0 : -(-s₁ ^ 2 * -s₂ ^ 2 * -s₃ ^ 2) = algebraMap K M q ^ 2 := by
      simp only [s₁, s₂, s₃]; rw [hq, hx₄]; ring
    rw [c2, c1, c0]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_neg]
    ring
  · simp only [s₁, s₂, s₃]; rw [hq, hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring

end Math3.A5
