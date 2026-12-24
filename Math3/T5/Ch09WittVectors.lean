/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.StructurePolynomial
import Math3.Core

/-!
# T5 Local Fields, Chapter 9: Witt vectors

This file states the chapter on Witt vectors. It covers:

* the Witt polynomials;
* the congruence for $p$-th powers;
* the existence of the polynomials $\Phi_n$;
* the Witt vectors and their ring;
* the truncated Witt vectors;
* the Verschiebung and the rules for $F$ and $V$;
* the Witt vectors of a finite prime field;
* the Witt vectors of a perfect field form a discrete valuation ring.

Not stated here: the first carry, the sequences that are values, the polynomials of
Frobenius, the Witt vectors of a perfect ring, the strict $p$-rings, the maps that lift to Witt
vectors, the mixed characteristic case, the weight of $S_n$, Hilbert 90 for Witt vectors, the
cyclic extensions of degree $p^n$, and the perfect ring from $\mathbb{C}_p$. The handbook gives
the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MvPolynomial

namespace Math3.T5

/-- **Witt polynomial.** For $n \geq 0$ the $n$-th **Witt polynomial** for the prime $p$ is
$w_n(X_0, \dots, X_n) = \sum_{i = 0}^{n} p^iX_i^{p^{n - i}}$.

In Lean: as a polynomial over a commutative ring `R` in the unknowns $X_0, X_1, \ldots$. It is
Mathlib's `wittPolynomial p R n`, see `wittPolynomialBook_eq`. -/
@[book "def:lwit-witt-polynomial"]
noncomputable def wittPolynomialBook (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial ℕ R :=
  ∑ i ∈ Finset.range (n + 1), C ((p : R) ^ i) * X i ^ p ^ (n - i)

/-- The Witt polynomial of the book is the one of Mathlib. -/
theorem wittPolynomialBook_eq (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    wittPolynomialBook p R n = wittPolynomial p R n :=
  (wittPolynomial_eq_sum_C_mul_X_pow p R n).symm

/-- **The $p$-th power improves a congruence.** Let $R$ be a ring and $J$ an ideal of $R$ with
$p \in J$. Let $m \geq 1$, and let $x, y \in R$ with $x \equiv y \pmod{J^m}$. Then
$x^{p^n} \equiv y^{p^n} \pmod{J^{m + n}}$ for all $n \geq 0$.

In Lean: by induction on $n$ from Mathlib's `SModEq.pow_add_one`. -/
@[book "lem:lwit-congruence"]
theorem lwit_congruence {R : Type*} [CommRing R] {J : Ideal R} {p : ℕ} (hp : (p : R) ∈ J)
    {x y : R} {m : ℕ} (hm : m ≠ 0) (h : x ≡ y [SMOD J ^ m]) (n : ℕ) :
    x ^ p ^ n ≡ y ^ p ^ n [SMOD J ^ (m + n)] := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, ← add_assoc]
    exact SModEq.pow_add_one hp (by omega) ih

/-- **Existence of the polynomials $\Phi_n$.** Let $\Phi \in \mathbb{Z}[X, Y]$. There is
exactly one sequence of polynomials
$\Phi_n \in \mathbb{Z}[X_0, \dots, X_n, Y_0, \dots, Y_n]$, $n = 0, 1, 2, \ldots$, with
$w_n(\Phi_0, \dots, \Phi_n) = \Phi\big(w_n(X_0, \dots, X_n), \, w_n(Y_0, \dots, Y_n)\big)$ for
all $n \geq 0$. The same holds for $\Phi$ in one unknown or in more than two unknowns.

In Lean: for $\Phi$ in the unknowns indexed by any type `idx`, which covers all the cases. The
unknowns $X_i, Y_i, \ldots$ are indexed by `idx × ℕ`. From Mathlib's
`wittStructureInt_existsUnique`. -/
@[book "thm:lwit-integral"]
theorem lwit_integral (p : ℕ) [Fact p.Prime] {idx : Type*} (Φ : MvPolynomial idx ℤ) :
    ∃! φ : ℕ → MvPolynomial (idx × ℕ) ℤ, ∀ n : ℕ,
      bind₁ φ (wittPolynomial p ℤ n) =
        bind₁ (fun i : idx => rename (Prod.mk i) (wittPolynomial p ℤ n)) Φ :=
  wittStructureInt_existsUnique p Φ

/-- **Witt vectors.** A **Witt vector** over $A$ is a sequence
$x = (x_0, x_1, x_2, \ldots)$ of elements of $A$, its *components*. The set of all Witt
vectors over $A$ is $W(A)$. For $x, y \in W(A)$ we define $x + y = (S_n(x, y))_{n \geq 0}$,
$xy = (P_n(x, y))_{n \geq 0}$, $-x = (I_n(x))_{n \geq 0}$, where $S_n(x, y)$ is the value of
$S_n$ for $X_i = x_i$ and $Y_i = y_i$, and in the same way for $P_n$ and $I_n$. We put
$0 = (0, 0, 0, \ldots)$ and $1 = (1, 0, 0, \ldots)$. The element
$w_n(x) = w_n(x_0, \dots, x_n) \in A$ is the $n$-th **ghost component** of $x$. The map
$w: W(A) \to A^{\mathbb{N}}$ with $w(x) = (w_0(x), w_1(x), \ldots)$ is the *ghost map*.

In Lean: Mathlib's `WittVector p A`, with the ring operations from the structure polynomials
and the ghost components `WittVector.ghostComponent`. -/
@[book "def:lwit-witt-vector"]
abbrev WittVectorBook (p : ℕ) (A : Type*) : Type _ :=
  WittVector p A

/-- **Witt vectors form a ring.** (1) For each ring $A$ the set $W(A)$ with the operations
above is a commutative ring with zero $0$ and unit $1$. The maps $w_n: W(A) \to A$ are ring
homomorphisms. (2) For each ring homomorphism $h: A \to B$ the map $W(h)$ is a ring
homomorphism. We have $W(\operatorname{id}) = \operatorname{id}$ and
$W(h \circ g) = W(h) \circ W(g)$. (3) If $p$ is not a zero divisor in $A$, then the ghost map
$w: W(A) \to A^{\mathbb{N}}$ is injective.

In Lean: the ring structure is Mathlib's instance on `WittVector p A`; the ghost components and
`WittVector.map` are ring homomorphisms by their type.

Partial: (3) is left out. -/
@[book "thm:lwit-ring"]
theorem lwit_ring (p : ℕ) [Fact p.Prime] (A B C : Type*) [CommRing A] [CommRing B]
    [CommRing C] (h : A →+* B) (g : B →+* C) :
    (∀ n : ℕ, ∃ f : WittVector p A →+* A,
      ∀ x, f x = WittVector.ghostComponent (p := p) n x) ∧
    WittVector.map (p := p) (RingHom.id A) = RingHom.id (WittVector p A) ∧
    WittVector.map (p := p) (g.comp h) =
      (WittVector.map (p := p) g).comp (WittVector.map (p := p) h) :=
  ⟨fun n => ⟨WittVector.ghostComponent n, fun _ => rfl⟩, WittVector.map_id (p := p) A, by
    ext x n
    rfl⟩

/-- **Truncated Witt vectors.** A **truncated Witt vector** of length $n \geq 1$ over $A$ is
an element $(x_0, \dots, x_{n - 1})$ of $A^n$. With the operations given by $S_i, P_i, I_i$
for $i < n$ they form the ring $W_n(A)$.

In Lean: Mathlib's `TruncatedWittVector p n A`, which carries this ring structure. -/
@[book "def:lwit-truncated"]
abbrev TruncatedWittVectorBook (p n : ℕ) (A : Type*) : Type _ :=
  TruncatedWittVector p n A

/-- **Verschiebung.** The **Verschiebung** is the map $V: W(A) \to W(A)$,
$V(x_0, x_1, x_2, \ldots) = (0, x_0, x_1, \ldots)$.

In Lean: Mathlib's `WittVector.verschiebung`, see `verschiebungBook_coeff`. -/
@[book "def:lwit-verschiebung"]
noncomputable def verschiebungBook (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    WittVector p A → WittVector p A :=
  WittVector.verschiebung

/-- The components of $V(x)$ are $0, x_0, x_1, \ldots$. -/
theorem verschiebungBook_coeff (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    (x : WittVector p A) :
    (verschiebungBook p A x).coeff 0 = 0 ∧
      ∀ n, (verschiebungBook p A x).coeff (n + 1) = x.coeff n :=
  ⟨WittVector.verschiebung_coeff_zero x, fun n => WittVector.verschiebung_coeff_succ x n⟩

/-- **Rules for F, V and [a].** Let $A$ be a ring, $x, y \in W(A)$ and $a, b \in A$.
(1) $F$ is a ring homomorphism, and $V$ is a homomorphism of additive groups. Both commute
with $W(h)$ for each homomorphism $h$ of rings. (2) $F(Vx) = px$, and $V(F(x)y) = x\,V(y)$,
and $V(x)V(y) = p\,V(xy)$. (3) $[ab] = [a][b]$ and $F([a]) = [a^p]$, and
$[a]\,(x_0, x_1, x_2, \ldots) = (ax_0, \, a^px_1, \, a^{p^2}x_2, \ldots)$. (4) For each
$n \geq 1$ we have $x = (x_0, \dots, x_{n - 1}, 0, 0, \ldots) + V^n(x_n, x_{n + 1}, \ldots)$,
and $x = [x_0] + V[x_1] + \dots + V^{n - 1}[x_{n - 1}] + V^n(x_n, x_{n + 1}, \ldots)$.
(5) Let $pA = 0$. Then $F(x) = (x_0^p, x_1^p, x_2^p, \ldots)$, and $FV = VF = p$. So
$px = (0, x_0^p, x_1^p, x_2^p, \ldots)$.

In Lean: from Mathlib's `WittVector.frobenius_verschiebung` and
`WittVector.verschiebung_mul_frobenius`.

Partial: Parts (1), (3), (4) and (5) and the rule $V(x)V(y) = p\,V(xy)$ are left out. -/
theorem lwit_frobenius (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    (x y : WittVector p A) :
    WittVector.frobenius (WittVector.verschiebung x) = x * (p : WittVector p A) ∧
      WittVector.verschiebung (x * WittVector.frobenius y) =
        WittVector.verschiebung x * y :=
  ⟨WittVector.frobenius_verschiebung x, WittVector.verschiebung_mul_frobenius x y⟩

/-- **Finite fields.** (1) $W(\mathbb{F}_p) \cong \mathbb{Z}_p$ and
$W_n(\mathbb{F}_p) \cong \mathbb{Z}/p^n$. (2) Let $q = p^f$, and let $K_f$ be the unramified
extension of $\mathbb{Q}_p$ of degree $f$. Then $W(\mathbb{F}_q) \cong \mathcal{O}_{K_f}$. The
isomorphism maps $[a]$ to the Teichmüller representative of $a$, and $F$ to the generator
$\varphi$ of $\operatorname{Gal}(K_f/\mathbb{Q}_p)$.

In Lean: from Mathlib's `WittVector.equiv` and `TruncatedWittVector.zmodEquivTrunc`.

Partial: Part (2), on the other finite fields, is left out. -/
theorem lwit_unramified (p : ℕ) [Fact p.Prime] :
    Nonempty (WittVector p (ZMod p) ≃+* ℤ_[p]) ∧
      ∀ n : ℕ, Nonempty (ZMod (p ^ n) ≃+* TruncatedWittVector p n (ZMod p)) :=
  ⟨⟨WittVector.equiv p⟩, fun n => ⟨TruncatedWittVector.zmodEquivTrunc p n⟩⟩

/-- **Perfect fields.** Let $k$ be a perfect field of characteristic $p$. Then $W(k)$ is a
complete discrete valuation ring of characteristic $0$ with the uniformizer $p$ and the
residue field $k$. Each other such ring $B$ is isomorphic to $W(k)$ by exactly one isomorphism
that induces the identity on $k$.

In Lean: from Mathlib's instance `WittVector.isDiscreteValuationRing` and
`WittVector.irreducible`.

Partial: The completeness, the characteristic, the residue field and the uniqueness of $W(k)$ are
left out. -/
theorem lwit_dvr (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    IsDiscreteValuationRing (WittVector p k) ∧ Irreducible (p : WittVector p k) :=
  ⟨inferInstance, WittVector.irreducible p⟩

end Math3.T5
