/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Weights.Basic
import Math3.Core

/-!
# A9 Chapter 2: Representations of sl2

The statements of Chapter 2 of A9 Lie Algebras. A module over `sl₂` is a Lie module `M` over a
Lie algebra `L` with an `sl₂` triple `h`, `e`, `f` in `L`, Mathlib's `IsSl2Triple h e f`. The
action of `x` on `v` is the bracket `⁅x, v⁆`, and the operator of `x` on `M` is
`LieModule.toEnd K L M x`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieModule Module

universe u v w

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f : L}

/-- An `sl₂` triple in `L` is a triple with `⁅h, e⁆ = 2 e`, `⁅h, f⁆ = -2 f` and `⁅e, f⁆ = h`, not
all zero.

In Lean: Mathlib's `IsSl2Triple h e f`, which asks `h ≠ 0`. When the characteristic is not `2`,
this is the same as asking that not all three vanish. -/
@[book "def:sltw-triple"]
abbrev SltwTriple (h e f : L) : Prop := IsSl2Triple h e f

/-- The weight space `M_λ` of `M` for the element `h`: the vectors `v` with `h v = λ v`. The
scalar `λ` is a weight when this space is not zero.

In Lean: the eigenspace of the operator of `h`, Mathlib's `Module.End.eigenspace`. -/
@[book "def:sltw-weight"]
abbrev sltwWeightSpace (K : Type u) [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (h : L)
    (lam : K) : Submodule K M :=
  End.eigenspace (toEnd K L M h) lam

/-- A vector lies in the weight space of `λ` exactly when `h v = λ v`. -/
theorem sltw_mem_weightSpace (lam : K) (v : M) :
    v ∈ sltwWeightSpace K M h lam ↔ ⁅h, v⁆ = lam • v := by
  rw [sltwWeightSpace, End.mem_eigenspace_iff, toEnd_apply_apply]

/-- **Proposition (raising and lowering).** `e` maps `M_λ` into `M_(λ + 2)`, and `f` maps `M_λ`
into `M_(λ - 2)`. -/
@[book "prop:sltw-raise-lower"]
theorem sltw_raise_lower (t : IsSl2Triple h e f) (lam : K) {v : M}
    (hv : v ∈ sltwWeightSpace K M h lam) :
    ⁅e, v⁆ ∈ sltwWeightSpace K M h (lam + 2) ∧ ⁅f, v⁆ ∈ sltwWeightSpace K M h (lam - 2) := by
  rw [sltw_mem_weightSpace] at hv
  constructor
  · rw [sltw_mem_weightSpace, leibniz_lie, t.lie_h_e_smul K, smul_lie, hv, lie_smul]
    module
  · rw [sltw_mem_weightSpace, leibniz_lie, t.lie_lie_smul_f K, neg_lie, smul_lie, hv, lie_smul]
    module

/-- A primitive vector of weight `μ` is a nonzero `v` with `h v = μ v` and `e v = 0`.

In Lean: Mathlib's `IsSl2Triple.HasPrimitiveVectorWith t v μ`. -/
@[book "def:sltw-primitive"]
abbrev SltwPrimitive (t : IsSl2Triple h e f) (v : M) (μ : K) : Prop :=
  t.HasPrimitiveVectorWith v μ

/-- **Proposition (primitive vectors exist).** A nonzero module of finite dimension over an
algebraically closed field of characteristic `0` has a primitive vector.

In Lean: Mathlib's `IsSl2Triple.exists_hasPrimitiveVectorWith`. -/
@[book "prop:sltw-primitive-exists"]
theorem sltw_primitive_exists [CharZero K] [IsAlgClosed K] [Nontrivial M] [FiniteDimensional K M]
    (t : IsSl2Triple h e f) : ∃ (μ : K) (v : M), SltwPrimitive t v μ := by
  obtain ⟨μ, v, -, hv⟩ := t.exists_hasPrimitiveVectorWith (R := K) (M := M)
  exact ⟨μ, v, hv⟩

/-- **Lemma (commutation rules), applied to a primitive vector.** For a primitive vector `v` of
weight `μ` and `n ≥ 0`, `h (f ^ n v) = (μ - 2 n) f ^ n v` and
`e (f ^ (n + 1) v) = (n + 1) (μ - n) f ^ n v`.

In Lean: Mathlib's `lie_h_pow_toEnd_f` and `lie_e_pow_succ_toEnd_f`. The rules as identities of
operators on all of `M` are not stated. -/
@[book "lem:sltw-commutation"]
theorem sltw_commutation {t : IsSl2Triple h e f} {v : M} {μ : K}
    (P : t.HasPrimitiveVectorWith v μ) (n : ℕ) :
    ⁅h, (toEnd K L M f ^ n) v⁆ = (μ - 2 * n) • (toEnd K L M f ^ n) v ∧
      ⁅e, (toEnd K L M f ^ (n + 1)) v⁆ = ((n + 1) * (μ - n)) • (toEnd K L M f ^ n) v :=
  ⟨P.lie_h_pow_toEnd_f n, P.lie_e_pow_succ_toEnd_f n⟩

/-- **Theorem (the irreducible modules of `sl₂`), parts 1 and 2 without the division by `i!`.**
Let `v` be a primitive vector of weight `μ` in a module of finite dimension over a field of
characteristic `0`. Then `μ` is an integer `m ≥ 0`, the vectors `f ^ i v` with `i ≤ m` are not
zero, `f ^ (m + 1) v = 0`, and `h` and `e` act on the `f ^ i v` as in `sltw_commutation`.

In Lean: Mathlib's `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`,
`pow_toEnd_f_ne_zero_of_eq_nat` and `pow_toEnd_f_eq_zero_of_eq_nat`. The linear independence and
the irreducibility in part 2 and all of part 3 are not stated. -/
@[book "thm:sltw-classification"]
theorem sltw_classification [CharZero K] [FiniteDimensional K M] {t : IsSl2Triple h e f} {v : M}
    {μ : K} (P : t.HasPrimitiveVectorWith v μ) :
    ∃ m : ℕ, μ = m ∧ (∀ i ≤ m, (toEnd K L M f ^ i) v ≠ 0) ∧ (toEnd K L M f ^ (m + 1)) v = 0 := by
  obtain ⟨m, hm⟩ := P.exists_nat
  exact ⟨m, hm, fun i hi => P.pow_toEnd_f_ne_zero_of_eq_nat hm hi,
    P.pow_toEnd_f_eq_zero_of_eq_nat hm⟩

/-- The weight diagram of `M`: the number `n_λ = dim M_λ` of dots over each integer `λ`. -/
@[book "def:sltw-weight-diagram"]
noncomputable def sltwWeightDiagram (K : Type u) [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (h : L) (lam : ℤ) : ℕ :=
  finrank K (sltwWeightSpace K M h (lam : K))

end Math3.A9
