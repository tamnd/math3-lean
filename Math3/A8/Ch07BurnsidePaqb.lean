/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 7: Burnside's theorem

This file states the chapter on algebraic integers and Burnside's theorem. It covers:

* algebraic integers, the module test and the ring of algebraic integers;
* rational algebraic integers and the integrality of character values;
* groups of order `p ^ 2`;
* Frobenius groups.

Not stated here: the integrality of central characters, the divisibility of the order by the
degrees, groups of order `p ^ 3`, sums over primitive roots, the lemmas on Galois averages and on
averages of roots of unity, Burnside's class lemma, prime power classes, Burnside's `p^a q^b`
theorem and Frobenius's theorem on the kernel. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Polynomial

namespace Math3.A8

/-- **Algebraic integer.** A complex number $\alpha$ is an algebraic integer if $f(\alpha) = 0$ for
a monic polynomial $f = x^n + a_{n-1}x^{n-1} + \dots + a_0$ with $n \ge 1$ and
$a_0, \dots, a_{n-1} \in \mathbb{Z}$.

In Lean: a monic `f : ℤ[X]` of degree at least `1` with `aeval α f = 0`. By
`isAlgIntegerBook_iff` this is Mathlib's `IsIntegral ℤ α`. -/
@[book "def:bpq-algebraic-integer"]
def IsAlgIntegerBook (α : ℂ) : Prop :=
  ∃ f : ℤ[X], f.Monic ∧ 1 ≤ f.natDegree ∧ aeval α f = 0

/-- An algebraic integer in the sense of the book is an element integral over `ℤ`. -/
theorem isAlgIntegerBook_iff (α : ℂ) : IsAlgIntegerBook α ↔ IsIntegral ℤ α := by
  constructor
  · rintro ⟨f, hf, -, hα⟩
    exact ⟨f, hf, by rwa [← aeval_def]⟩
  · rintro ⟨f, hf, hα⟩
    refine ⟨f, hf, ?_, by rwa [aeval_def]⟩
    by_contra h
    have h0 : f.natDegree = 0 := by omega
    rw [hf.natDegree_eq_zero] at h0
    rw [h0, eval₂_one] at hα
    exact one_ne_zero hα

/-- **The module test.** For $\alpha \in \mathbb{C}$ the following are equivalent.
1. $\alpha$ is an algebraic integer.
2. $\mathbb{Z}[\alpha]$ is a finitely generated $\mathbb{Z}$-module.
3. There is a finitely generated $\mathbb{Z}$-submodule $M$ of $\mathbb{C}$ with $1 \in M$ and
$\alpha M \subseteq M$.

In Lean: `1 ↔ 2` and `1 ↔ 3`, with $\mathbb{Z}[\alpha]$ as `Algebra.adjoin ℤ {α}`. -/
@[book "prop:bpq-module-criterion"]
theorem bpq_module_criterion (α : ℂ) :
    (IsAlgIntegerBook α ↔ (Algebra.adjoin ℤ {α}).toSubmodule.FG) ∧
      (IsAlgIntegerBook α ↔
        ∃ M : Submodule ℤ ℂ, M.FG ∧ (1 : ℂ) ∈ M ∧ ∀ m ∈ M, α * m ∈ M) := by
  rw [isAlgIntegerBook_iff]
  have h12 : IsIntegral ℤ α ↔ (Algebra.adjoin ℤ {α}).toSubmodule.FG :=
    ⟨fun h => h.fg_adjoin_singleton,
      fun h => IsIntegral.of_mem_of_fg _ h α (Algebra.self_mem_adjoin_singleton ℤ α)⟩
  refine ⟨h12, ⟨fun h => ⟨(Algebra.adjoin ℤ {α}).toSubmodule, h12.mp h,
    (Algebra.adjoin ℤ {α}).one_mem, fun m hm =>
      (Algebra.adjoin ℤ {α}).mul_mem (Algebra.self_mem_adjoin_singleton ℤ α) hm⟩, ?_⟩⟩
  rintro ⟨M, hfg, h1, hM⟩
  have hbot : M ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot ℤ).mp (h ▸ h1))
  exact isIntegral_of_smul_mem_submodule M hbot hfg α fun m hm => hM m hm

/-- **Algebraic integers form a ring.** If $\alpha$ and $\beta$ are algebraic integers, then so are
$\alpha + \beta$, $\alpha\beta$ and $-\alpha$. So the algebraic integers form a subring of
$\mathbb{C}$.

In Lean: Mathlib's `IsIntegral.add`, `IsIntegral.mul` and `IsIntegral.neg`. The subring is
Mathlib's `integralClosure ℤ ℂ`. -/
@[book "thm:bpq-ring"]
theorem bpq_ring :
    (∀ α β : ℂ, IsAlgIntegerBook α → IsAlgIntegerBook β →
      IsAlgIntegerBook (α + β) ∧ IsAlgIntegerBook (α * β) ∧ IsAlgIntegerBook (-α)) ∧
      ∃ S : Subring ℂ, ∀ x, x ∈ S ↔ IsAlgIntegerBook x := by
  simp only [isAlgIntegerBook_iff]
  exact ⟨fun α β ha hb => ⟨ha.add hb, ha.mul hb, ha.neg⟩,
    ⟨(integralClosure ℤ ℂ).toSubring, fun x => by
      rw [Subalgebra.mem_toSubring, mem_integralClosure_iff]⟩⟩

/-- **Rational algebraic integers.** Let $\alpha$ be an algebraic integer.
1. The monic polynomial $m \in \mathbb{Q}[x]$ of least degree with $m(\alpha) = 0$ has integer
coefficients.
2. If $\alpha$ is rational, then $\alpha \in \mathbb{Z}$.

In Lean: `minpoly ℚ α` is the image of a polynomial in `ℤ[X]`, and a rational `α` is an integer. -/
@[book "prop:bpq-rational"]
theorem bpq_rational (α : ℂ) (hα : IsAlgIntegerBook α) :
    (∃ p : ℤ[X], minpoly ℚ α = p.map (Int.castRingHom ℚ)) ∧
      ∀ q : ℚ, α = q → ∃ n : ℤ, α = n := by
  rw [isAlgIntegerBook_iff] at hα
  refine ⟨⟨minpoly ℤ α, ?_⟩, fun q hq => ?_⟩
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, algebraMap_int_eq]
  · have h1 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
      rw [eq_ratCast (algebraMap ℚ ℂ) q, ← hq]
      exact hα
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h1)
    refine ⟨n, ?_⟩
    rw [hq, ← hn, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]

/-- **Character values are algebraic integers.** Let $\chi$ be a character of $G$. Each value
$\chi(g)$ is an algebraic integer. If $\chi(g)$ is rational, then it is an integer.

In Lean: Mathlib's `Representation.isIntegral_character`, with `bpq_rational` for the second
sentence. -/
@[book "prop:bpq-character-values"]
theorem bpq_character_values {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    IsAlgIntegerBook (ρ.character g) ∧
      ∀ q : ℚ, ρ.character g = q → ∃ n : ℤ, ρ.character g = n := by
  have h := (isAlgIntegerBook_iff _).mpr (ρ.isIntegral_character g)
  exact ⟨h, (bpq_rational _ h).2⟩

/-- **Groups of order p squared and p cubed.** Let $p$ be a prime.
1. A group of order $p^2$ is abelian.
2. A group of order $p^3$ that is not abelian has $p^2$ linear characters and $p - 1$ irreducible
characters of degree $p$.

In Lean: part 1, from Mathlib's `IsPGroup.isMulCommutative_of_card_eq_prime_sq`.

Partial: Part 2, on the characters of a group of order $p^3$ that is not abelian, is not proved
here. -/
@[book "cor:bpq-order-p2"]
theorem bpq_order_p2 {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a :=
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm

/-- **Frobenius group.** A Frobenius group is a finite group $G$ with a subgroup $H$, where
$1 \ne H \ne G$ and $H \cap gHg^{-1} = 1$ for each $g \in G$ with $g \notin H$. The subgroup $H$
is a Frobenius complement. The set $N = \bigl(G \setminus \bigcup_{g \in G} gHg^{-1}\bigr) \cup
\{1\}$ is the Frobenius kernel.

In Lean: the condition on `H`, with $gHg^{-1}$ as the image of `H` under `MulAut.conj g`.
`frobeniusKernelBook H` is the kernel. -/
@[book "def:bpq-frobenius-group"]
def IsFrobeniusGroupBook (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
    ∀ g : G, g ∉ H → H ⊓ H.map ((MulAut.conj g : G ≃* G) : G →* G) = ⊥

/-- The Frobenius kernel: `1` and the elements in no conjugate $gHg^{-1}$ of `H`. An element `x`
lies in $gHg^{-1}$ exactly when $g^{-1}xg \in H$. -/
def frobeniusKernelBook {G : Type*} [Group G] (H : Subgroup G) : Set G :=
  {x | ∀ g : G, g⁻¹ * x * g ∉ H} ∪ {1}

end Math3.A8
