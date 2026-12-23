/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Nat.Multiplicity
import Math3.Core

/-!
# T5 Local Fields, Chapter 4: Complete discrete valuation rings

This file states the chapter on complete discrete valuation rings. It covers:

* the `p`-th power improves a congruence;
* the multiplicative representatives of Teichmüller;
* the first quotient of the filtration of the units;
* the valuation of `n!`.

Not stated here: the lifting of generators, the local fields that contain `ℚ_p`, the basis from
digits and powers, the finite residue fields, the case of equal characteristic, the other
quotients of the filtration, the `p`-th power on the levels, the roots of unity of order `p`,
the logarithm and the exponential, the principal units as a `ℤ_p`-module, the structure of the
units, the index of the `m`-th powers, the square classes and the classification of local
fields. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.T5

/-- **The $p$-th power improves a congruence.** Let $k$ have characteristic $p > 0$, and let
$x, y \in \mathcal{O}_K$ with $x \equiv y \pmod{\pi^n}$ for some $n \geq 1$. Then
$x^{p^s} \equiv y^{p^s} \pmod{\pi^{n + s}}$ for all $s \geq 0$.

In Lean: in any commutative ring with an ideal `I` that contains `p`, for the ideal `I` in the
place of $\pi\mathcal{O}_K$. From Mathlib's `SModEq.pow_add_one`. -/
@[book "lem:lcdv-congruence"]
theorem lcdv_congruence {R : Type*} [CommRing R] {I : Ideal R} {p : ℕ} (hp : (p : R) ∈ I)
    {x y : R} {n : ℕ} (hn : n ≠ 0) (h : x ≡ y [SMOD I ^ n]) (s : ℕ) :
    x ^ p ^ s ≡ y ^ p ^ s [SMOD I ^ (n + s)] := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ, pow_mul, pow_mul, ← add_assoc]
    exact SModEq.pow_add_one hp (by omega) ih

/-- **Multiplicative representatives.** Let $k$ be perfect of characteristic $p > 0$.
(1) There is exactly one map $k \to \mathcal{O}_K$, written $a \mapsto [a]$, such that $[a]$
lies in the class $a$ and $[ab] = [a][b]$ for all $a, b \in k$. (2) If $x_n \in \mathcal{O}_K$
is any element in the class of $a^{1/p^n}$, then $x_n^{p^n} \equiv [a] \pmod{\pi^{n + 1}}$ and
$[a] = \lim_{n \to \infty} x_n^{p^n}$. (3) An element $x \in \mathcal{O}_K$ has the form $[a]$
if and only if $x$ is a $p^n$-th power in $\mathcal{O}_K$ for each $n$. (4) If $K$ has
characteristic $p$, then also $[a + b] = [a] + [b]$.

In Lean: for a ring `R` that is complete for an ideal `I` with `R ⧸ I` of characteristic `p`,
from Mathlib's `Perfection.teichmuller₀`, a map from the perfection of `R ⧸ I` to `R`. For a
perfect field `k` the perfection is `k` itself, and the `n`-th coordinate of `a` is
$a^{1/p^n}$. Stated: the map lies over the class, is multiplicative, and satisfies the
congruences of part 2. Partial: the uniqueness, the limit, part 3 and part 4 are left out. -/
@[book "thm:lcdv-teichmuller"]
theorem lcdv_teichmuller {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
    [CharP (R ⧸ I) p] [IsAdicComplete I R] :
    (∀ a : Perfection (R ⧸ I) p,
        Ideal.Quotient.mk I (Perfection.teichmuller₀ p I a) = Perfection.coeff _ p 0 a) ∧
      (∀ a b : Perfection (R ⧸ I) p, Perfection.teichmuller₀ p I (a * b) =
        Perfection.teichmuller₀ p I a * Perfection.teichmuller₀ p I b) ∧
      ∀ (a : Perfection (R ⧸ I) p) (n : ℕ) (x : R),
        Ideal.Quotient.mk I x = Perfection.coeff _ p n a →
          x ^ p ^ n ≡ Perfection.teichmuller₀ p I a [SMOD I ^ (n + 1)] :=
  ⟨fun a => Perfection.mk_teichmuller₀ a, fun a b => map_mul _ a b,
    fun _ _ _ h => (Perfection.teichmuller₀_sModEq h).symm⟩

/-- **The quotients of the filtration.** (1) The reduction gives an isomorphism
$U_K/U_K^{(1)} \cong k^\times$. (2) For $n \geq 1$ the map $1 + \pi^nx \mapsto \bar x$ gives
an isomorphism of $U_K^{(n)}/U_K^{(n + 1)}$ with the additive group $k$. (3) If $k$ has $q$
elements, then $U_K^{(n)}$ has the index $(q - 1)q^{n - 1}$ in $U_K$ for $n \geq 1$. (4) If
$u_j \in U_K^{(n_j)}$ with $n_j \to \infty$, then the product $\prod_j u_j$ converges in $U_K$.
(5) If $k$ is perfect of characteristic $p$, then $U_K$ is the product of the group of all
$[a]$ with $a \in k^\times$ and of $U_K^{(1)}$.

In Lean: part 1 for any valuation ring `A` of a field `K`, with the unit group `A.unitGroup`
and the principal units `A.principalUnitGroup`, from Mathlib's
`ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits`. Partial: parts 2 to 5 are
left out. -/
@[book "prop:lcdv-filtration"]
theorem lcdv_filtration {K : Type*} [Field K] (A : ValuationSubring K) :
    Nonempty (A.unitGroup ⧸ A.principalUnitGroup.comap A.unitGroup.subtype ≃*
      (IsLocalRing.ResidueField A)ˣ) :=
  ⟨A.unitsModPrincipalUnitsEquivResidueFieldUnits⟩

/-- **Valuations of $n$ and $n!$.** For each integer $n \geq 1$,
$v(n) \leq \frac{e(n - 1)}{p - 1}$, $v(n!) = \frac{e(n - s_p(n))}{p - 1} \leq
\frac{e(n - 1)}{p - 1}$ and $v(n) \leq e\log_p n$. Here $s_p(n) \geq 1$ is the sum of the
digits of $n$ in base $p$, and $\log_p$ is the real logarithm in base $p$.

In Lean: the formula for $v(n!)$ in the case $e = 1$, where $v$ is the multiplicity of `p`,
from Mathlib's `Nat.Prime.sub_one_mul_multiplicity_factorial`. Partial: the bounds and the
general `e` are left out. -/
@[book "lem:lcdv-denominators"]
theorem lcdv_denominators {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * multiplicity p n.factorial = n - (p.digits n).sum :=
  hp.sub_one_mul_multiplicity_factorial

end Math3.T5
