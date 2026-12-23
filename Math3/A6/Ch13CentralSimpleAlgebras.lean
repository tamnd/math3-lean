/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Math3.Core

/-!
# A6 Chapter 13: Central simple algebras

This module states and proves results of Chapter 13 of the volume A6.

* Quaternion algebras `(a, b)_k`, their maps, conjugation and norm, and the product in
  coordinates.
* Central simple algebras, commuting images, centralizers and Brauer equivalence.
* Wedderburn's little theorem and splitting fields.

Not stated here: parts 2 and 3 of `prop:csa-quaternion-norm`, the inverse step of
`alg:csa-quaternion`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open scoped Quaternion TensorProduct

section Quaternion

variable {k : Type*} [Field k]

variable (k) in
/-- **Definition.** Let `a, b ∈ k` be nonzero, and let `q(x, y) = ax^2 + by^2` on `k^2`. The
quaternion algebra `(a, b)_k` is the Clifford algebra `Cl(k^2, q)`. We write `i` and `j` for
the images of the basis vectors `e_1` and `e_2` of `k^2`.

In Lean: the Clifford algebra of `CliffordAlgebraQuaternion.Q a b`, the form `ax^2 + by^2` on
`k × k`. `quaternionAlgebraBook_equiv` gives the isomorphism with the Mathlib quaternion
algebra `ℍ[k,a,0,b]`, which sends `i` and `j` to its first two imaginary units. -/
@[book "def:csa-quaternion-algebra"]
abbrev QuaternionAlgebraBook (a b : k) : Type _ :=
  CliffordAlgebra (CliffordAlgebraQuaternion.Q a b)

theorem quaternionAlgebraBook_equiv (a b : k) :
    Nonempty (QuaternionAlgebraBook k a b ≃ₐ[k] ℍ[k,a,0,b]) :=
  ⟨CliffordAlgebraQuaternion.equiv (c₁ := a) (c₂ := b)⟩

/-- **Lemma.** Let `B` be an algebra, and let `u, w ∈ B` with `u^2 = a`, `w^2 = b` and
`wu = -uw`. There is exactly one homomorphism of algebras `φ : (a, b)_k → B` with `φ(i) = u`
and `φ(j) = w`.

In Lean: on the isomorphic algebra `ℍ[k,a,0,b]`, by `QuaternionAlgebra.lift` with the basis
`u, w, uw`. Here `i` and `j` are the units of `QuaternionAlgebra.Basis.self`. -/
@[book "lem:csa-quaternion-maps"]
theorem csa_quaternion_maps_book {B : Type*} [Ring B] [Algebra k B] (a b : k) (u w : B)
    (hu : u * u = algebraMap k B a) (hw : w * w = algebraMap k B b)
    (huw : w * u = -(u * w)) :
    ∃! φ : ℍ[k,a,0,b] →ₐ[k] B,
      φ (QuaternionAlgebra.Basis.self k).i = u ∧ φ (QuaternionAlgebra.Basis.self k).j = w := by
  let q : QuaternionAlgebra.Basis B a 0 b :=
    { i := u
      j := w
      k := u * w
      i_mul_i := by rw [hu, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [hw, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [huw, zero_smul, zero_sub] }
  refine ⟨QuaternionAlgebra.lift q, ⟨?_, ?_⟩, fun φ hφ => ?_⟩
  · change (QuaternionAlgebra.lift.symm (QuaternionAlgebra.lift q)).i = u
    rw [Equiv.symm_apply_apply]
  · change (QuaternionAlgebra.lift.symm (QuaternionAlgebra.lift q)).j = w
    rw [Equiv.symm_apply_apply]
  · exact (Equiv.symm_apply_eq _).mp (QuaternionAlgebra.Basis.ext hφ.1 hφ.2)

/-- **Proposition.** Let `x, y ∈ (a, b)_k`. 1. `(xy)‾ = ȳ x̄` and `N(xy) = N(x)N(y)`. 2. The
element `x` is a unit exactly when `N(x) ≠ 0`, and then `x^{-1} = N(x)^{-1} x̄`. 3. The algebra
`(a, b)_k` is a division ring exactly when `N(x) = 0` only for `x = 0`.

In Lean: partial. Part 1 on `ℍ[k,a,0,b]`, with `x̄ = star x` and `N(x) = x̄ x`, which is a
scalar by `QuaternionAlgebra.star_mul_eq_coe`. Parts 2 and 3 are not stated. -/
@[book "prop:csa-quaternion-norm"]
theorem csa_quaternion_norm_book {a b : k} (x y : ℍ[k,a,0,b]) :
    star (x * y) = star y * star x ∧ star (x * y) * (x * y) = star x * x * (star y * y) := by
  refine ⟨star_mul x y, ?_⟩
  have hc : star x * x = ((star x * x).re : ℍ[k,a,0,b]) := x.star_mul_eq_coe
  calc star (x * y) * (x * y) = star y * (star x * x) * y := by simp only [star_mul, mul_assoc]
    _ = star y * ((star x * x).re : ℍ[k,a,0,b]) * y := by rw [← hc]
    _ = ((star x * x).re : ℍ[k,a,0,b]) * (star y * y) := by
        rw [← QuaternionAlgebra.coe_commutes, mul_assoc]
    _ = star x * x * (star y * y) := by rw [← hc]

/-- **Algorithm.** Input: nonzero `a, b ∈ k` with `1 + 1 ≠ 0`, and `x, y ∈ (a, b)_k` by their
coordinates in the basis `1, i, j, ij`. Output: `xy`, `N(x)`, and `x^{-1}` when `N(x) ≠ 0`.
1. put `xy = ∑_{s, t} x_s y_t e_s e_t`, where `e_0, ..., e_3` is the basis `1, i, j, ij` and
each `e_s e_t` is read from the table. 2. put `N(x) = x_0^2 - ax_1^2 - bx_2^2 + abx_3^2`, and
check `x x̄ = N(x)` with step 1. 3. if `N(x) = 0`, stop: `x` is not a unit; else put
`x^{-1} = N(x)^{-1} x̄`, check `xx^{-1} = x^{-1}x = 1`, and return.

In Lean: partial. The product in coordinates on `ℍ[k,a,0,b]`, and `x̄ x = N(x)`, the scalar
with coordinates `(N(x), 0, 0, 0)`. The inverse step is not stated. -/
@[book "alg:csa-quaternion"]
theorem csa_quaternion_book (a b x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : k) :
    (⟨x₀, x₁, x₂, x₃⟩ : ℍ[k,a,0,b]) * ⟨y₀, y₁, y₂, y₃⟩ =
      ⟨x₀ * y₀ + a * x₁ * y₁ + b * x₂ * y₂ - a * b * x₃ * y₃,
        x₀ * y₁ + x₁ * y₀ - b * x₂ * y₃ + b * x₃ * y₂,
        x₀ * y₂ + a * x₁ * y₃ + x₂ * y₀ - a * x₃ * y₁,
        x₀ * y₃ + x₁ * y₂ - x₂ * y₁ + x₃ * y₀⟩ ∧
    star (⟨x₀, x₁, x₂, x₃⟩ : ℍ[k,a,0,b]) * ⟨x₀, x₁, x₂, x₃⟩ =
      ⟨x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2, 0, 0, 0⟩ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp <;> ring

end Quaternion

section Central

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

/-- **Definition.** An algebra `A` over `k` is a central simple algebra over `k` when `A` has
finite dimension over `k`, `A` is a simple ring, and the center of `A` is `k = k · 1`. A
division algebra over `k` is an algebra of finite dimension over `k` that is a division ring.
It is central when its center is `k`.

In Lean: `Algebra.IsCentral k A`, `IsSimpleRing A` and `FiniteDimensional k A`. A division
algebra is `IsDivisionAlgebraBook`. -/
@[book "def:csa-central-simple"]
def IsCentralSimpleBook : Prop :=
  Algebra.IsCentral k A ∧ IsSimpleRing A ∧ FiniteDimensional k A

/-- A division algebra over `k`: finite dimension over `k`, nontrivial, and each nonzero
element is a unit. -/
def IsDivisionAlgebraBook : Prop :=
  FiniteDimensional k A ∧ Nontrivial A ∧ ∀ x : A, x ≠ 0 → IsUnit x

/-- **Lemma.** Let `A`, `B` and `C` be algebras, and let `f : A → C` and `g : B → C` be
homomorphisms of algebras with `f(a)g(b) = g(b)f(a)` for all `a ∈ A` and `b ∈ B`. There is
exactly one homomorphism of algebras `h : A ⊗ B → C` with `h(a ⊗ b) = f(a)g(b)`.

In Lean: `Algebra.TensorProduct.lift` and `Algebra.TensorProduct.lift_tmul`, and
`Algebra.TensorProduct.ext'` for the uniqueness. -/
@[book "lem:csa-commuting"]
theorem csa_commuting_book {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    (f : A →ₐ[k] C) (g : B →ₐ[k] C) (hfg : ∀ a b, f a * g b = g b * f a) :
    ∃! h : A ⊗[k] B →ₐ[k] C, ∀ a b, h (a ⊗ₜ b) = f a * g b :=
  have hc : ∀ a b, Commute (f a) (g b) := hfg
  ⟨Algebra.TensorProduct.lift f g hc, fun a b => Algebra.TensorProduct.lift_tmul f g hc a b,
    fun h hh => Algebra.TensorProduct.ext' fun a b => by
      rw [hh, Algebra.TensorProduct.lift_tmul]⟩

variable {k A} in
/-- **Definition.** Let `B` be a subalgebra of an algebra `A`. The centralizer of a subalgebra
`B` in `A` is `C_A(B) = {x ∈ A : xb = bx for all b ∈ B}`.

In Lean: the Mathlib def `Subalgebra.centralizer`; `centralizerBook_mem_iff` gives the set
form. -/
@[book "def:csa-centralizer"]
abbrev CentralizerBook (B : Subalgebra k A) : Subalgebra k A :=
  Subalgebra.centralizer k (B : Set A)

variable {k A} in
theorem centralizerBook_mem_iff (B : Subalgebra k A) (x : A) :
    x ∈ CentralizerBook B ↔ ∀ b ∈ B, x * b = b * x := by
  rw [Subalgebra.mem_centralizer_iff]
  exact forall₂_congr fun _ _ => eq_comm

variable {k} in
/-- **Definition.** Two central simple algebras `A` and `B` over `k` are Brauer equivalent
when `M_m(A) ≅ M_n(B)` for some `m, n ≥ 1`. We write `[A]` for the class of `A`.

In Lean: the Mathlib def `IsBrauerEquivalent` on the type `CSA k` of central simple
algebras. -/
@[book "def:csa-brauer-equivalence"]
abbrev IsBrauerEquivalentBook (A B : CSA k) : Prop :=
  IsBrauerEquivalent A B

/-- **Theorem (Wedderburn's little theorem).** Each finite division ring is commutative, so it
is a field.

In Lean: the Mathlib instance `littleWedderburn`. -/
@[book "thm:csa-little-wedderburn"]
theorem csa_little_wedderburn_book (D : Type*) [DivisionRing D] [Finite D] : IsField D := by
  let _ : Field D := littleWedderburn D
  exact Field.toIsField D

/-- **Definition.** Let `A` be central simple over `k` of degree `n`. A field `K ⊇ k` splits
`A` when `A ⊗ K ≅ M_n(K)` as algebras over `K`. Such a field is a splitting field of an
algebra `A`.

In Lean: `K ⊗ A ≅ M_n(K)` as `K`-algebras for some `n`, with `K` on the left so that
`K ⊗[k] A` is a `K`-algebra. The dimensions over `K` then force `n` to be the degree. -/
@[book "def:csa-splitting-field"]
def SplitsBook (K : Type*) [Field K] [Algebra k K] : Prop :=
  ∃ n : ℕ, Nonempty (K ⊗[k] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)

end Central

end Math3.A6
