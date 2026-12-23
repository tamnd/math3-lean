/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.Flat.TorsionFree
import Math3.Core

/-!
# Ramification

This file states the fourth chapter on how a prime of a number field factors in a larger field.
A prime over a prime has a ramification index and a residue degree, and the products of the two
add up to the degree of the extension, so the norm of an extended ideal is a power. Split, inert,
ramified and totally ramified primes, the conductor of an order and the theorem of Kummer and
Dedekind on the primes over `p` come next, then Dedekind's discriminant theorem. The dual of the
ring of integers, the different, its generator from a derivative, its norm, its exponents and
its behaviour in a tower follow. For a Galois extension the primes over a prime are conjugate,
the decomposition and inertia groups have the orders `ef` and `e`, a Frobenius element exists,
the primes of a cyclotomic field are described, and quadratic reciprocity closes the chapter.

Not stated here: the lemma on the primes away from the conductor, the primes of a quadratic
field, the algorithm for the primes over a prime number, Dedekind's criterion, Dedekind's cubic
field with no power integral basis, complete splitting in a subfield, the cycles of a Frobenius
element and its algorithm, and the result that complete splitting is no congruence in a
nonabelian field. Mathlib does not state the conductor lemma or Dedekind's criterion in this
form, has no theory of the primes of a quadratic field, of the splitting of a prime in a
subfield, or of Frobenius cycles on the roots of a polynomial, and the last result needs
Chebotarev's density theorem, which is not in Mathlib. Within the stated results the following
parts are left out: the consequences of each kind of splitting, the factorization of `p𝒪_K`
in the theorem of Kummer and Dedekind, the finiteness of the set of ramified primes, the exact
exponent of the different when the characteristic does not divide `e`, the cyclic quotient
`D/I` and parts 2 and 3 on the decomposition and inertia fields, the uniqueness of the
Frobenius element, the equality `Frob_p = σ_p` for a cyclotomic field, and the form with `q*`
of quadratic reciprocity.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Module NumberField Polynomial
open scoped nonZeroDivisors Pointwise

namespace Math3.T2

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Let the prime $\mathfrak{P}$ of $L$ lie over the prime $\mathfrak{p}$ of $K$. The
**ramification index of a prime ideal** $\mathfrak{P}$ over $\mathfrak{p}$ is the exponent
$e(\mathfrak{P}/\mathfrak{p}) = v_{\mathfrak{P}}(\mathfrak{p}\mathcal{O}_L) \geq 1$.

In Lean: the ramification index of `P` over `𝓞 K`, which Mathlib defines from the prime of
`𝓞 K` below `P`. The theorem `ramificationIdxBook_spec` shows that it is the exponent of `P` in
`p𝓞 L` and that it is at least `1`. -/
@[book "def:ramk-ef"]
noncomputable abbrev ramificationIdxBook (P : Ideal (𝓞 L)) : ℕ :=
  P.ramificationIdx (𝓞 K)

/-- The **residue degree** of $\mathfrak{P}$ over $\mathfrak{p}$ is the degree
$f(\mathfrak{P}/\mathfrak{p}) = [\mathcal{O}_L/\mathfrak{P} : \mathcal{O}_K/\mathfrak{p}]$.

In Lean: the inertia degree of `P` over `𝓞 K`. The theorem `ramificationIdxBook_spec` shows that
it is the degree of `𝓞 L ⧸ P` over `𝓞 K ⧸ p`. -/
@[book "def:ramk-ef"]
noncomputable abbrev inertiaDegBook (P : Ideal (𝓞 L)) : ℕ :=
  P.inertiaDeg (𝓞 K)

/-- The ramification index is the exponent of `P` in `p𝓞 L` and is positive, and the residue
degree is the degree of the residue fields. -/
theorem ramificationIdxBook_spec (p : Ideal (𝓞 K)) (hp : p ≠ ⊥) [hpP : p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    ramificationIdxBook K L P = multiplicity P (p.map (algebraMap (𝓞 K) (𝓞 L))) ∧
      0 < ramificationIdxBook K L P ∧
      inertiaDegBook K L P = finrank (𝓞 K ⧸ p) (𝓞 L ⧸ P) := by
  have : p.IsMaximal := hpP.isMaximal hp
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  exact ⟨Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P
      (Ideal.map_ne_bot_of_ne_bot hp),
    Ideal.ramificationIdx_pos_of_isDedekindDomain' P hp, Ideal.inertiaDeg_eq_of_isMaximal p P⟩

/-- Let $K \subseteq L$ be number fields and $\mathfrak{p}$ a prime of $K$. Let
$\mathfrak{P}_1, \dots, \mathfrak{P}_g$ be the primes of $L$ over $\mathfrak{p}$, with
$e_i = e(\mathfrak{P}_i/\mathfrak{p})$ and $f_i = f(\mathfrak{P}_i/\mathfrak{p})$. Then
$\sum_{i=1}^{g} e_if_i = [L : K]$.

In Lean: for a maximal ideal `p` of `𝓞 K`, which is the same as a nonzero prime, the sum over
the primes of `𝓞 L` over `p` of `e * f` is `finrank K L`. -/
@[book "thm:ramk-fundamental"]
theorem sum_ramificationIdx_mul_inertiaDeg (p : Ideal (𝓞 K)) [p.IsMaximal] :
    ∑ P : p.primesOver (𝓞 L), P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) =
      finrank K L := by
  rw [Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)]
  exact (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

/-- Let $\mathfrak{a}$ be a nonzero ideal of $\mathcal{O}_K$. Then
$\operatorname{N}(\mathfrak{a}\mathcal{O}_L) = (\operatorname{N}\mathfrak{a})^{[L : K]}$.

In Lean: the absolute norm of the extension of `a` to `𝓞 L` is the norm of `a` to the power
`finrank K L`. The hypothesis that `a` is nonzero is dropped. -/
@[book "cor:ramk-norm-extension"]
theorem absNorm_map_algebraMap (a : Ideal (𝓞 K)) :
    Ideal.absNorm (a.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm a ^ finrank K L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

/-- 1. $\mathfrak{p}$ is a **prime that splits completely** in $L$ if $g = [L : K]$.

In Lean: the number of primes of `𝓞 L` over `p` is `finrank K L`. Partial: the consequence that
all `e` and `f` are `1` is left out. -/
@[book "def:ramk-splitting"]
def SplitsCompletelyBook (p : Ideal (𝓞 K)) : Prop :=
  Nat.card (p.primesOver (𝓞 L)) = finrank K L

/-- 2. $\mathfrak{p}$ is an **inert prime** in $L$ if $\mathfrak{p}\mathcal{O}_L$ is a prime of
$L$.

In Lean: the extension of `p` to `𝓞 L` is a prime ideal. Partial: the consequences `g = 1`,
`e = 1` and `f = [L : K]` are left out. -/
@[book "def:ramk-splitting"]
def InertBook (p : Ideal (𝓞 K)) : Prop :=
  (p.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime

/-- 3. $\mathfrak{p}$ is a **ramified prime** in $L$ if some $e_i$ is greater than $1$.

In Lean: some prime of `𝓞 L` over `p` has ramification index greater than `1`. -/
@[book "def:ramk-splitting"]
def RamifiedBook (p : Ideal (𝓞 K)) : Prop :=
  ∃ P ∈ p.primesOver (𝓞 L), 1 < P.ramificationIdx (𝓞 K)

/-- 3. It is *unramified* in $L$ if all $e_i$ are $1$.

In Lean: every prime of `𝓞 L` over `p` has ramification index `1`. -/
@[book "def:ramk-splitting"]
def UnramifiedBook (p : Ideal (𝓞 K)) : Prop :=
  ∀ P ∈ p.primesOver (𝓞 L), P.ramificationIdx (𝓞 K) = 1

/-- 4. $\mathfrak{p}$ is *totally ramified* in $L$ if $g = 1$ and $e_1 = [L : K]$.

In Lean: there is one prime of `𝓞 L` over `p`, and its ramification index is `finrank K L`.
Partial: the consequence `f = 1` is left out. -/
@[book "def:ramk-splitting"]
def TotallyRamifiedBook (p : Ideal (𝓞 K)) : Prop :=
  Nat.card (p.primesOver (𝓞 L)) = 1 ∧
    ∀ P ∈ p.primesOver (𝓞 L), P.ramificationIdx (𝓞 K) = finrank K L

/-- Let $R$ be an order in the number field $K$. The **conductor of an order** $R$ is
$\mathfrak{f} = \{x \in \mathcal{O}_K : x\mathcal{O}_K \subseteq R\}$.

In Lean: for a subring `R` of `K`, the ideal of the `x` in `𝓞 K` with `x * y` in `R` for every
`y` in `𝓞 K`. The definition does not need `R` to be an order. -/
@[book "def:ramk-conductor"]
def conductorBook (R : Subring K) : Ideal (𝓞 K) where
  carrier := {x | ∀ y : 𝓞 K, algebraMap (𝓞 K) K (x * y) ∈ R}
  zero_mem' := fun y => by
    rw [zero_mul, map_zero]
    exact R.zero_mem
  add_mem' := fun {a b} ha hb y => by
    rw [add_mul, map_add]
    exact R.add_mem (ha y) (hb y)
  smul_mem' := fun c x hx y => by
    have h : c * x * y = x * (c * y) := by ring
    rw [smul_eq_mul, h]
    exact hx (c * y)

omit [NumberField K] in
variable {K} in
/-- If `p` does not divide the index of `ℤ[θ]` in `𝓞 K`, then `p` does not divide the exponent
of the conductor of `θ`. -/
theorem not_dvd_exponent_of_not_dvd_index {θ : 𝓞 K} {p : ℕ} [hp' : Fact p.Prime]
    (hp : ¬ p ∣ (Subalgebra.toSubmodule (Algebra.adjoin ℤ {θ})).toAddSubgroup.index) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ := by
  rw [NumberField.RingOfIntegers.not_dvd_exponent_iff, codisjoint_iff, Ideal.eq_top_iff_one]
  have hm : ((Subalgebra.toSubmodule (Algebra.adjoin ℤ {θ})).toAddSubgroup.index : 𝓞 K) ∈
      conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro b
    have h := AddSubgroup.nsmul_index_mem
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {θ})).toAddSubgroup b
    rw [nsmul_eq_mul] at h
    exact h
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr
    ((Nat.Prime.coprime_iff_not_dvd hp'.out).mpr hp).symm
  rw [← huv]
  refine Submodule.add_mem_sup (Ideal.mul_mem_left _ u ?_)
    (Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_singleton _)))
  rw [Ideal.mem_comap, eq_intCast, Int.cast_natCast]
  exact hm

/-- Suppose that $p$ does not divide the index $[\mathcal{O}_K : \mathbb{Z}[a]]$. Then the
ideals $\mathfrak{p}_i = (p, h_i(a))$, $i = 1, \dots, r$, are the primes of $K$ over $p$, and
they are different. The ramification index of $\mathfrak{p}_i$ is $e_i$, and its residue degree
is the degree of $h_i(x)$. So $p\mathcal{O}_K = \mathfrak{p}_1^{e_1} \cdots
\mathfrak{p}_r^{e_r}$, $\operatorname{N}\mathfrak{p}_i = p^{\deg h_i}$.

In Lean: if `p` does not divide the index of `ℤ[θ]` in `𝓞 K`, there is a bijection from the
primes of `𝓞 K` over `p` to the monic irreducible factors of the minimal polynomial of `θ`
modulo `p`. The prime of a factor that lifts to `Q` is the span of `p` and `Q(θ)`, its
ramification index is the multiplicity of the factor, its residue degree is the degree of the
factor, and its norm is `p` to that degree. Partial: the factorization of `p𝒪_K` as a product
is left out. -/
@[book "thm:ramk-kummer-dedekind"]
theorem kummer_dedekind (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ (Subalgebra.toSubmodule (Algebra.adjoin ℤ {θ})).toAddSubgroup.index) :
    ∃ e : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ≃
        NumberField.RingOfIntegers.monicFactorsMod θ p,
      (∀ (Q : ℤ[X]) (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
          NumberField.RingOfIntegers.monicFactorsMod θ p),
        (e.symm ⟨_, hQ⟩ : Ideal (𝓞 K)) = Ideal.span {(p : 𝓞 K), aeval θ Q}) ∧
      ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (P : Ideal (𝓞 K)).ramificationIdx ℤ =
          multiplicity (e P : (ZMod p)[X]) ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) ∧
        (P : Ideal (𝓞 K)).inertiaDeg ℤ = (e P : (ZMod p)[X]).natDegree ∧
        Ideal.absNorm (P : Ideal (𝓞 K)) = p ^ (e P : (ZMod p)[X]).natDegree := by
  have h := not_dvd_exponent_of_not_dvd_index hp
  refine ⟨Ideal.primesOverSpanEquivMonicFactorsMod h,
    fun Q hQ => Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span h hQ,
    fun P => ⟨Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply h P,
      Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply h P, ?_⟩⟩
  rw [← Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply h P]
  exact (Ideal.pow_inertiaDeg p P.1).symm

/-- A prime $p$ is ramified in $K$ exactly when $p$ divides $d_K$.

In Lean: the prime number `p` divides the discriminant of `K` if and only if some maximal ideal
of `𝓞 K` over `p` has ramification index greater than `1`. Partial: the remark that only
finitely many primes are ramified is left out. -/
@[book "thm:ramk-discriminant"]
theorem dvd_discr_iff_ramified (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ discr K ↔ ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      1 < P.ramificationIdx ℤ := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  rw [← not_iff_not, NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hpz]
  simp only [not_exists, not_and, not_lt]
  refine forall_congr' fun P => forall_congr' fun hPm => forall_congr' fun hPl => ?_
  have : P.IsPrime := hPm.isPrime
  rw [← Ideal.ramificationIdx_eq_one_iff]
  have hpos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos_of_isDedekindDomain' P hp0
  constructor <;> intro h <;> omega

/-- The set $\mathcal{O}_L^{\vee}$ is a fractional ideal of $\mathcal{O}_L$ that contains
$\mathcal{O}_L$.

In Lean: the dual of `1` as a fractional ideal of `𝓞 L` has the trace dual of `𝓞 L` as its
submodule, and it contains `1`. -/
@[book "lem:ramk-dual"]
theorem dual_one_spec :
    ((FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) =
      Submodule.traceDual (𝓞 K) K 1) ∧
      (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ FractionalIdeal.dual (𝓞 K) K 1 :=
  ⟨FractionalIdeal.coeToSubmodule_dual_one .., FractionalIdeal.one_le_dual_one ..⟩

/-- The *different* of $L$ over $K$ is the ideal
$\mathfrak{D}_{L/K} = (\mathcal{O}_L^{\vee})^{-1}$ of $\mathcal{O}_L$.

In Lean: the different ideal of `𝓞 L` over `𝓞 K`. The theorem `differentBook_spec` shows that
as a fractional ideal it is the inverse of the dual of `1`. -/
@[book "def:ramk-different"]
noncomputable abbrev differentBook : Ideal (𝓞 L) :=
  differentIdeal (𝓞 K) (𝓞 L)

/-- For $K = \mathbb{Q}$ it is the **different of a number field** $L$, and we write
$\mathfrak{D}_L$.

In Lean: the different ideal of `𝓞 K` over `ℤ`. -/
@[book "def:ramk-different"]
noncomputable abbrev differentRatBook : Ideal (𝓞 K) :=
  differentIdeal ℤ (𝓞 K)

/-- The different is the inverse of the dual of `1`. -/
theorem differentBook_spec :
    (differentBook K L : FractionalIdeal (𝓞 L)⁰ L) =
      (FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ :=
  coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L)

/-- Let $\mathcal{O}_K = \mathbb{Z}[a]$, and let $f(x)$ be the minimal polynomial of $a$. Then
$\mathfrak{D}_K = f'(a)\mathcal{O}_K$.

In Lean: if `ℤ[a]` is all of `𝓞 K`, then the different of `𝓞 K` over `ℤ` is the span of the
derivative of the minimal polynomial of `a` over `ℤ`, evaluated at `a`. -/
@[book "prop:ramk-different-derivative"]
theorem different_eq_span_derivative (a : 𝓞 K) (ha : Algebra.adjoin ℤ {a} = ⊤) :
    differentIdeal ℤ (𝓞 K) = Ideal.span {aeval a (derivative (minpoly ℤ a))} := by
  have key : ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ Algebra.adjoin ℚ {algebraMap (𝓞 K) K a} := by
    intro y
    have hy : y ∈ Algebra.adjoin ℤ {a} := by
      rw [ha]
      exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, eq_intCast]
      exact intCast_mem _ r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have hx : Algebra.adjoin ℚ {algebraMap (𝓞 K) K a} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxs : x ∈ Submodule.span ℚ (Set.range (integralBasis K)) := by
      rw [(integralBasis K).span_eq]
      exact Submodule.mem_top
    refine (Submodule.span_le (p := Subalgebra.toSubmodule
      (Algebra.adjoin ℚ {algebraMap (𝓞 K) K a}))).mpr ?_ hxs
    rintro _ ⟨i, rfl⟩
    rw [integralBasis_apply]
    exact key _
  rw [← conductor_mul_differentIdeal ℤ ℚ K a hx, conductor_eq_top_of_adjoin_eq_top ha,
    Ideal.top_mul]

/-- For every number field $K$, $\operatorname{N}\mathfrak{D}_K = \lvert d_K \rvert$.

In Lean: the absolute norm of the different of `𝓞 K` over `ℤ` is the absolute value of the
discriminant of `K`. -/
@[book "thm:ramk-different-norm"]
theorem absNorm_different : Ideal.absNorm (differentIdeal ℤ (𝓞 K)) = (discr K).natAbs :=
  absNorm_differentIdeal K (𝓞 K)

attribute [local instance] FractionRing.liftAlgebra in
/-- Let $\mathfrak{P}$ be a prime of $L$ over the prime $\mathfrak{p}$ of $K$, with
ramification index $e$. Then $\mathfrak{P}^{e-1}$ divides $\mathfrak{D}_{L/K}$.

In Lean: for a nonzero maximal ideal `p` of `𝓞 K` and a prime `P` of `𝓞 L` over it, `P` to the
power `e - 1` divides the different of `𝓞 L` over `𝓞 K`. Partial: the statement that the exponent
is exactly `e - 1` when the characteristic of `𝓞 K ⧸ p` does not divide `e` is left out; it is
not in Mathlib. -/
@[book "thm:ramk-different-exponent"]
theorem pow_sub_one_dvd_different (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P ^ (P.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P (Ideal.map_ne_bot_of_ne_bot hp)]
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) P _ hp (pow_multiplicity_dvd ..)

attribute [local instance] FractionRing.liftAlgebra in
/-- Let $F \subseteq K \subseteq L$ be number fields. Then
$\mathfrak{D}_{L/F} = \mathfrak{D}_{L/K} \cdot \mathfrak{D}_{K/F}\mathcal{O}_L$ and
$\lvert d_L \rvert = \lvert d_K \rvert^{[L : K]} \cdot \operatorname{N}\mathfrak{D}_{L/K}$. So
$d_K^{[L : K]}$ divides $d_L$.

In Lean: the different of `𝓞 L` over `𝓞 F` is the product of the different over `𝓞 K` and the
extension of the different of `𝓞 K` over `𝓞 F`; the absolute value of the discriminant of `L`
is that of `K` to the power `finrank K L` times the norm of the different of `𝓞 L` over `𝓞 K`;
and `discr K ^ finrank K L` divides `discr L`. -/
@[book "cor:ramk-tower"]
theorem different_tower (F : Type*) [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] :
    differentIdeal (𝓞 F) (𝓞 L) =
        differentIdeal (𝓞 K) (𝓞 L) * (differentIdeal (𝓞 F) (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) ∧
      (discr L).natAbs =
        (discr K).natAbs ^ finrank K L * Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∧
      discr K ^ finrank K L ∣ discr L := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  refine ⟨differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 F) (𝓞 K) (𝓞 L),
    by rw [h, mul_comm], ?_⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, h]
  exact Dvd.intro_left _ rfl

section Galois

variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G (𝓞 L)]
  [IsGaloisGroup G (𝓞 K) (𝓞 L)]

/-- Let $L/K$ be a Galois extension with the group $G$, and let $\mathfrak{p}$ be a prime of
$K$. For any two primes $\mathfrak{P}$ and $\mathfrak{P}'$ of $L$ over $\mathfrak{p}$ there is
$\sigma \in G$ with $\sigma\mathfrak{P} = \mathfrak{P}'$. All primes over $\mathfrak{p}$ have
the same ramification index $e$ and the same residue degree $f$. If their number is $g$, then
$efg = [L : K]$.

In Lean: `G` is a finite group that acts on `𝓞 L` as a Galois group over `𝓞 K`; the Galois
group of `L` over `K` acting on `𝓞 L` is one such group. For a maximal ideal `p` of `𝓞 K`, any
two primes over `p` are conjugate by `G` and have the same `e` and `f`, and the number of
primes over `p` times `e * f` is `finrank K L`. -/
@[book "thm:ramk-transitive"]
theorem primesOver_conjugate (p : Ideal (𝓞 K)) [p.IsMaximal] :
    (∀ P Q : p.primesOver (𝓞 L), (∃ σ : G, σ • P.1 = Q.1) ∧
      P.1.ramificationIdx (𝓞 K) = Q.1.ramificationIdx (𝓞 K) ∧
      P.1.inertiaDeg (𝓞 K) = Q.1.inertiaDeg (𝓞 K)) ∧
    ∀ P : p.primesOver (𝓞 L), (p.primesOver (𝓞 L)).ncard *
      (P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K)) = finrank K L := by
  refine ⟨fun P Q => ⟨Ideal.exists_smul_eq_of_isGaloisGroup p P.1 Q.1 G,
    Ideal.ramificationIdx_eq_of_isGaloisGroup p P.1 Q.1 G,
    Ideal.inertiaDeg_eq_of_isGaloisGroup p P.1 Q.1 G⟩, fun P => ?_⟩
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P.1 G,
    ← Ideal.inertiaDegIn_eq_inertiaDeg p P.1 G,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 L) G,
    IsGaloisGroup.card_eq_finrank' G (𝓞 K) (𝓞 L), IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

/-- Let $L/K$ be Galois with the group $G$, and let $\mathfrak{P}$ be a prime of $L$ over
$\mathfrak{p}$. The **decomposition group** of $\mathfrak{P}$ is
$D(\mathfrak{P}) = \{\sigma \in G : \sigma\mathfrak{P} = \mathfrak{P}\}$.

In Lean: the stabilizer of `P` in `G`. -/
@[book "def:ramk-decomposition"]
abbrev decompositionGroupBook (P : Ideal (𝓞 L)) : Subgroup G :=
  MulAction.stabilizer G P

/-- The **inertia group of a prime** $\mathfrak{P}$ is
$I(\mathfrak{P}) = \{\sigma \in G : \sigma(x) \equiv x \pmod{\mathfrak{P}}
\text{ for all } x \in \mathcal{O}_L\}$.

In Lean: the subgroup of the `σ` in `G` with `σ • x - x` in `P` for every `x` in `𝓞 L`. -/
@[book "def:ramk-decomposition"]
abbrev inertiaGroupBook (P : Ideal (𝓞 L)) : Subgroup G :=
  P.inertia G

/-- Let $D = D(\mathfrak{P})$ and $I = I(\mathfrak{P})$, and let $e$ and $f$ belong to
$\mathfrak{P}$ over $\mathfrak{p}$. 1. The homomorphism $D \to \operatorname{Gal}(\ell/k)$ is
surjective. So $\lvert D \rvert = ef$, $\lvert I \rvert = e$, and $D/I$ is cyclic of order $f$.

In Lean: for a maximal ideal `p` of `𝓞 K` and a prime `P` of `𝓞 L` over it, the map from the
stabilizer of `P` to the automorphisms of `𝓞 L ⧸ P` over `𝓞 K ⧸ p` is surjective, the
stabilizer has `e * f` elements, and the inertia group has `e` elements. Partial: the cyclic
quotient `D/I`, and parts 2 and 3 on the fixed fields of `D` and `I`, are left out. -/
@[book "prop:ramk-decomposition"]
theorem decomposition_inertia_card (p : Ideal (𝓞 K)) [p.IsMaximal] (P : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] :
    Function.Surjective (Ideal.Quotient.stabilizerHom P p G) ∧
      Nat.card (MulAction.stabilizer G P) = P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) ∧
      Nat.card (P.inertia G) = P.ramificationIdx (𝓞 K) := by
  refine ⟨Ideal.Quotient.stabilizerHom_surjective G p P, ?_, ?_⟩
  · rw [Ideal.card_stabilizer_eq (G := G) p P, Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
      Ideal.inertiaDegIn_eq_inertiaDeg p P G]
  · rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P G]

/-- The **Frobenius element** $\operatorname{Frob}_{\mathfrak{P}}$ is the unique element
$\sigma$ of $D(\mathfrak{P})$ with
$\sigma(x) \equiv x^{\operatorname{N}\mathfrak{p}} \pmod{\mathfrak{P}}$ for all
$x \in \mathcal{O}_L$.

In Lean: `σ` is in the stabilizer of `P` and `σ • x - x ^ q` is in `P` for every `x`, where `q`
is the number of elements of `𝓞 K` modulo the prime below `P`. The theorem
`exists_isFrobeniusBook` gives such a `σ` for a nonzero prime `P`. Partial: the uniqueness of
`σ` is left out. -/
@[book "def:ramk-frobenius"]
def IsFrobeniusBook (σ : G) (P : Ideal (𝓞 L)) : Prop :=
  σ ∈ MulAction.stabilizer G P ∧ IsArithFrobAt (𝓞 K) σ P

omit [NumberField K] in
/-- Every nonzero prime of `𝓞 L` has a Frobenius element in `G`. -/
theorem exists_isFrobeniusBook (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ σ : G, IsFrobeniusBook K L G σ P := by
  have : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) G P
  exact ⟨σ, hσ.mem_stabilizer, hσ⟩

end Galois

/-- Let $p$ be a prime that does not divide $n$. Then $p$ is unramified in
$\mathbb{Q}(\zeta_n)$. The residue degree $f$ is the order of $p$ modulo $n$, and there are
$g = \varphi(n)/f$ primes over $p$. In particular, $p$ splits completely exactly when
$p \equiv 1 \pmod n$.

In Lean: for `K` a cyclotomic field of level `m` and a prime `p` that does not divide `m`, every
prime of `𝓞 K` over `p` has ramification index `1` and residue degree the order of `p` in
`ZMod m`; the number of these primes times that order is `φ m`; and the number is `φ m` exactly
when `p` is `1` in `ZMod m`. Partial: the equality `Frob_p = σ_p` is left out. -/
@[book "thm:ramk-cyclotomic"]
theorem cyclotomic_primes (m p : ℕ) [NeZero m] [Fact p.Prime] [IsCyclotomicExtension {m} ℚ K]
    (hm : ¬ p ∣ m) :
    (∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ = 1 ∧ P.1.inertiaDeg ℤ = orderOf (p : ZMod m)) ∧
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) * orderOf (p : ZMod m) = m.totient ∧
    (Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = m.totient ↔ (p : ZMod m) = 1) := by
  have hef : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ = 1 ∧ P.1.inertiaDeg ℤ = orderOf (p : ZMod m) := fun P =>
    ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P.1 hm,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P.1 hm⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hterm : ∀ P ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = orderOf (p : ZMod m) := fun P _ => by
    rw [(hef P).1, (hef P).2, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    RingOfIntegers.rank,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))]
    at hsum
  have hgf : Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) * orderOf (p : ZMod m) =
      m.totient := by
    rw [Nat.card_eq_fintype_card]
    exact hsum
  refine ⟨hef, hgf, ⟨fun hg => ?_, fun h1 => ?_⟩⟩
  · have hpos : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
    rw [hg] at hgf
    exact orderOf_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left hpos (hgf.trans (mul_one _).symm))
  · rw [orderOf_eq_one_iff.mpr h1, mul_one] at hgf
    exact hgf

/-- Let $q$ be an odd prime, $q^* = (-1)^{(q-1)/2}q$, and $p \neq q$ a prime. If $p$ is odd,
then $\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) =
(-1)^{\frac{p-1}{2}\cdot\frac{q-1}{2}}$. Also, $2$ is a square modulo $q$ exactly when
$q \equiv \pm 1 \pmod 8$.

In Lean: for distinct odd primes `p` and `q` the product of the two Legendre symbols is `-1` to
the power `p / 2 * (q / 2)`, which for odd numbers is `(p - 1) / 2 * ((q - 1) / 2)`, and `2` is
a square in `ZMod q` exactly when `q % 8` is `1` or `7`. Partial: the form
`(p/q) = (q*/p)` is left out. -/
@[book "thm:ramk-reciprocity"]
theorem quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) ∧
      (IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7) :=
  ⟨legendreSym.quadratic_reciprocity hp hq hpq, ZMod.exists_sq_eq_two_iff hq⟩

end Math3.T2
