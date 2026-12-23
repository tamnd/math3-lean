/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Math3.Core

/-!
# T5 Local Fields, Chapter 6: Unramified and totally ramified extensions

This file states the chapter on unramified and totally ramified extensions. It covers:

* unramified, totally ramified and tamely ramified extensions, through the rings of integers;
* towers of unramified extensions;
* Eisenstein polynomials, and the irreducibility of an Eisenstein polynomial;
* the cyclotomic polynomial of order `p^n` after the shift `x ↦ x + 1` is Eisenstein.

Not stated here: the unramified extensions and their residue fields, their uniqueness and
automorphisms, the unramified extension of each degree, the norms of units, the composites, the
largest unramified part, the maximal unramified extension and its Galois group, the two steps,
the totally ramified tame extensions and their number, the group of a tame extension, the
maximal tame extension, the finiteness of the extensions of a given degree, the quadratic
extensions, the number `d(L)`, Serre's mass formula, the other cyclotomic fields and the field
of the `p`-th roots of unity. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial IsLocalRing

namespace Math3.T5

/-- **Unramified extension.** A finite extension $L/K$ is an **unramified extension** if
$e(L/K) = 1$ and the residue extension $\ell/k$ is separable. An algebraic extension of $K$ is
unramified if each finite extension of $K$ in it is unramified.

In Lean: for the local rings `A` and `B` in the place of $\mathcal{O}_K$ and $\mathcal{O}_L$.
For discrete valuation rings, $e(L/K) = 1$ says that the maximal ideal of `A` generates the
maximal ideal of `B`. Partial: the algebraic extensions of infinite degree are left out. -/
@[book "def:lunr-unramified"]
def IsUnramifiedBook (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A]
    [IsLocalRing B] [IsLocalHom (algebraMap A B)] : Prop :=
  (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ∧
    Algebra.IsSeparable (ResidueField A) (ResidueField B)

/-- For an extension of finite type, the definition agrees with Mathlib's
`Algebra.FormallyUnramified`, by `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`. -/
theorem isUnramifiedBook_iff (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B] :
    IsUnramifiedBook A B ↔ Algebra.FormallyUnramified A B :=
  ⟨fun h => Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.2 ⟨h.2, h.1⟩,
    fun h => ⟨(Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.1 h).2,
      (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.1 h).1⟩⟩

/-- **Towers and composites.** Let $K$ be complete with a discrete valuation, and let all
fields be finite extensions of $K$ in $\bar K$. (1) Let $K \subseteq L \subseteq M$. Then
$M/K$ is unramified if and only if $L/K$ and $M/L$ are unramified. (2) If $L/K$ is
unramified, then $LM/M$ is unramified for each $M$. (3) If $L/K$ and $L'/K$ are unramified,
then $LL'/K$ is unramified.

In Lean: for rings `A`, `B` and `C` in the place of the rings of integers, with Mathlib's
`Algebra.FormallyUnramified`. Stated: if `B/A` and `C/B` are unramified then so is `C/A`, and
if `C/A` is unramified then so is `C/B`. From `Algebra.FormallyUnramified.comp` and
`Algebra.FormallyUnramified.of_restrictScalars`. Partial: that `B/A` is unramified if `C/A`
is, and parts 2 and 3, are left out. -/
@[book "prop:lunr-composite"]
theorem lunr_composite (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    (Algebra.FormallyUnramified A B → Algebra.FormallyUnramified B C →
        Algebra.FormallyUnramified A C) ∧
      (Algebra.FormallyUnramified A C → Algebra.FormallyUnramified B C) :=
  ⟨fun _ _ => Algebra.FormallyUnramified.comp A B C,
    fun _ => Algebra.FormallyUnramified.of_restrictScalars A B C⟩

/-- **Totally ramified extension.** A finite extension $L/K$ of complete fields with a discrete
valuation is a **totally ramified extension** if $f(L/K) = 1$. Then $e(L/K) = [L : K]$.

In Lean: for the local rings `A` and `B` in the place of $\mathcal{O}_K$ and $\mathcal{O}_L$,
the residue extension has degree `1`. Partial: the consequence $e(L/K) = [L : K]$ is left
out. -/
@[book "def:lunr-totally-ramified"]
def IsTotallyRamifiedBook (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] : Prop :=
  Module.finrank (ResidueField A) (ResidueField B) = 1

/-- **Eisenstein polynomial over a valued field.** An **Eisenstein polynomial** over $K$ is a
monic polynomial $g(x) = x^n + a_{n - 1}x^{n - 1} + \dots + a_1x + a_0$ with
$v_K(a_i) \geq 1$ for all $i$ and $v_K(a_0) = 1$.

In Lean: a monic polynomial over a ring `A` that is Eisenstein at an ideal `𝓟`, in Mathlib's
form `Polynomial.IsEisensteinAt`: all coefficients except the leading one lie in `𝓟`, and the
constant coefficient does not lie in `𝓟 ^ 2`. For `A = 𝒪_K` and `𝓟 = 𝔪_K` this is the
definition of the book. -/
@[book "def:lunr-eisenstein"]
def IsEisensteinBook {A : Type*} [CommRing A] (g : A[X]) (𝓟 : Ideal A) : Prop :=
  g.Monic ∧ g.IsEisensteinAt 𝓟

/-- **Totally ramified extensions.** Let $K$ be complete with a discrete valuation, and
$n \geq 1$. (1) Let $g(x)$ be an Eisenstein polynomial of degree $n$ over $K$ with a root
$\Pi \in \bar K$, and $L = K(\Pi)$. Then $g(x)$ is irreducible, $L/K$ is totally ramified of
degree $n$, $\Pi$ is a uniformizer of $L$, and $\mathcal{O}_L = \mathcal{O}_K[\Pi]$. (2) Let
$L/K$ be totally ramified of degree $n$, and let $\Pi$ be any uniformizer of $L$. Then
$L = K(\Pi)$ and $\mathcal{O}_L = \mathcal{O}_K[\Pi]$, and the minimal polynomial of $\Pi$ is
an Eisenstein polynomial of degree $n$.

In Lean: an Eisenstein polynomial of positive degree is irreducible over the domain `A`, from
Mathlib's `Polynomial.IsEisensteinAt.irreducible`. Partial: the extension `K(Π)`, its ring of
integers and part 2 are left out. -/
@[book "thm:lunr-eisenstein"]
theorem lunr_eisenstein {A : Type*} [CommRing A] [IsDomain A] {𝓟 : Ideal A} (hP : 𝓟.IsPrime)
    {g : A[X]} (hg : IsEisensteinBook g 𝓟) (hd : 0 < g.natDegree) : Irreducible g :=
  hg.2.irreducible hP hg.1.isPrimitive hd

/-- **Tamely ramified extension.** Let $K$ be complete with a discrete valuation and the
residue characteristic $p \geq 0$. A finite extension $L/K$ is a **tamely ramified extension**
if $\ell/k$ is separable and $p$ does not divide $e(L/K)$. For $p = 0$ the second condition is
always true.

In Lean: for the local rings `A` and `B` in the place of $\mathcal{O}_K$ and $\mathcal{O}_L$,
with $e(L/K)$ the ramification index `Ideal.ramificationIdx` of the maximal ideal of `B` over
`A`. -/
@[book "def:lunr-tame"]
def IsTameBook (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A]
    [IsLocalRing B] [IsLocalHom (algebraMap A B)] : Prop :=
  Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
    ¬ ringChar (ResidueField A) ∣ (maximalIdeal B).ramificationIdx A

/-- **Roots of unity of $p$-power order.** Let $p$ be a prime, $n \geq 1$, and let
$\zeta \in \bar{\mathbb{Q}}_p$ be a root of unity of order $p^n$. Let $L = \mathbb{Q}_p(\zeta)$.
(1) $L/\mathbb{Q}_p$ is totally ramified of degree $\varphi(p^n) = p^{n - 1}(p - 1)$.
(2) $1 - \zeta$ is a uniformizer of $L$ with the norm $N_{L/\mathbb{Q}_p}(1 - \zeta) = p$, and
$\mathcal{O}_L = \mathbb{Z}_p[\zeta]$. (3) $L/\mathbb{Q}_p$ is Galois, and $\sigma \mapsto a$
with $\sigma(\zeta) = \zeta^a$ is an isomorphism
$\operatorname{Gal}(L/\mathbb{Q}_p) \to (\mathbb{Z}/p^n)^\times$.

In Lean: the step of the proof of part 1, that the polynomial $\Phi_{p^n}(x + 1)$ is
Eisenstein at `p` over `ℤ`, from Mathlib's `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt`.
Partial: the field `L` and the three parts are left out. -/
@[book "thm:lunr-cyclotomic"]
theorem lunr_cyclotomic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).IsEisensteinAt (Ideal.span {(p : ℤ)}) :=
  cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n

end Math3.T5
