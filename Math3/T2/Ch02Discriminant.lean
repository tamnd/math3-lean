/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.PrimitiveElement
import Math3.Core

/-!
# Norm, trace and discriminant

This file states the second chapter on norms, traces and discriminants. The norm and the trace
of an extension of number fields are the product and the sum over the embeddings, and units are
the integers of norm `1` or `-1`. The discriminant of a basis is the determinant of the traces
of products; it is the square of the determinant of the embeddings, it changes by the square of
the determinant under a change of basis, and the discriminant of a number field is the one of
an integral basis. The discriminant of a power basis, the computation from the trace form,
orders, the index of an integer, the relation between discriminant and index, squarefree
discriminants, the Eisenstein criterion for the index, the sign of the discriminant, and the
discriminant of a compositum follow.

Not stated here: the discriminant of a trinomial, the test at a prime for the index and the
algorithm for an integral basis that rests on it, the integral bases of pure cubic fields, and
Stickelberger's theorem. Mathlib has no closed formula for trinomials, no form of the test
through the numbers `(c₁w₁ + ⋯ + cₙwₙ)/p`, and no Stickelberger congruence. Within the stated
results the following parts are left out: part 1 on units (`α` divides its norm), the remarks
on signs and spans after the change of basis, the equality with the polynomial discriminant
for powers, the sign for a general basis (only `d_K` is treated), the integral basis of
products in a compositum, and the sign of `d_{KL}`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open scoped Matrix
open Module NumberField Polynomial

namespace Math3.T2

variable (K : Type*) [Field K] [NumberField K]

/-- Let $K \subseteq L$ be number fields with $r = [L : K]$, and let
$\tau \colon K \to \mathbb{C}$ be an embedding. 1. Exactly $r$ embeddings
$\sigma_1, \dots, \sigma_r$ of $L$ into $\mathbb{C}$ extend $\tau$. For $\alpha \in L$,
$\tau(\operatorname{N}_{L/K}(\alpha)) = \sigma_1(\alpha) \cdots \sigma_r(\alpha)$ and
$\tau(\operatorname{Tr}_{L/K}(\alpha)) = \sigma_1(\alpha) + \dots + \sigma_r(\alpha)$. 2. If
$F \subseteq K$ is a third number field, then
$\operatorname{N}_{L/F}(\alpha) = \operatorname{N}_{K/F}(\operatorname{N}_{L/K}(\alpha))$ and
$\operatorname{Tr}_{L/F}(\alpha) = \operatorname{Tr}_{K/F}(\operatorname{Tr}_{L/K}(\alpha))$.
3. If $\alpha \in \mathcal{O}_L$, then $\operatorname{N}_{L/K}(\alpha)$ and
$\operatorname{Tr}_{L/K}(\alpha)$ are in $\mathcal{O}_K$.

In Lean: `τ` is the algebra map of `K` into an algebraically closed field `E`, such as `ℂ`,
and the embeddings that extend it are the `K` algebra maps `L →ₐ[K] E`. An element is in
$\mathcal{O}_L$ or $\mathcal{O}_K$ when it is integral over `ℤ`. -/
@[book "prop:nrmd-embeddings"]
theorem norm_trace_embeddings (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (E : Type*) [Field E] [Algebra K E] [IsAlgClosed E] (α : L) :
    Fintype.card (L →ₐ[K] E) = finrank K L ∧
      algebraMap K E (Algebra.norm K α) = ∏ σ : L →ₐ[K] E, σ α ∧
      algebraMap K E (Algebra.trace K L α) = ∑ σ : L →ₐ[K] E, σ α ∧
      (∀ (F : Type*) [Field F] [NumberField F] [Algebra F K] [Algebra F L]
        [IsScalarTower F K L],
        Algebra.norm F (Algebra.norm K α) = Algebra.norm F α ∧
          Algebra.trace F K (Algebra.trace K L α) = Algebra.trace F L α) ∧
      (IsIntegral ℤ α →
        IsIntegral ℤ (Algebra.norm K α) ∧ IsIntegral ℤ (Algebra.trace K L α)) :=
  ⟨AlgHom.card K L E, Algebra.norm_eq_prod_embeddings K E α,
    trace_eq_sum_embeddings E (x := α), fun _ _ _ _ _ _ =>
      ⟨Algebra.norm_norm, Algebra.trace_trace α⟩,
    fun h => ⟨Algebra.isIntegral_norm K h, Algebra.isIntegral_trace h⟩⟩

/-- Let $\alpha$ be a nonzero element of $\mathcal{O}_K$. 2. $\alpha$ is a unit of
$\mathcal{O}_K$ exactly when $\operatorname{N}(\alpha)$ is $1$ or $-1$.

In Lean: for every `x : 𝓞 K`, with the norm from `K` to `ℚ`.

Partial: Part 1, that `α` divides `N(α)` in `𝓞 K`, is left out. -/
@[book "prop:nrmd-units"]
theorem isUnit_iff_norm_eq (x : 𝓞 K) :
    IsUnit x ↔ Algebra.norm ℚ (x : K) = 1 ∨ Algebra.norm ℚ (x : K) = -1 := by
  rw [isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, abs_eq zero_le_one]

/-- Let $K$ be a number field of degree $n$, and let $w_1, \dots, w_n$ be a basis of $K$ over
$\mathbb{Q}$. The **discriminant of a basis** is the determinant of its traces of products,
$\operatorname{disc}(w_1, \dots, w_n) = \det(\operatorname{Tr}(w_i w_j))$.

In Lean: `Algebra.discr ℚ w`, the determinant of the trace matrix, for any family `w`. -/
@[book "def:nrmd-discriminant"]
noncomputable abbrev discrBook {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) : ℚ :=
  Algebra.discr ℚ w

/-- Let $\sigma_1, \dots, \sigma_n$ be the embeddings of $K$ into $\mathbb{C}$. Then
$\operatorname{disc}(w_1, \dots, w_n) = \det(\sigma_i(w_j))^2$.

In Lean: `e` numbers the embeddings by the index set of `w`, and the matrix has the entries
`σ_j (w_i)`, the transpose of the one of the book, with the same determinant. -/
@[book "prop:nrmd-square"]
theorem discr_eq_det_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K)
    (e : ι ≃ (K →ₐ[ℚ] ℂ)) :
    algebraMap ℚ ℂ (discrBook K w) = (Algebra.embeddingsMatrixReindex ℚ ℂ w e).det ^ 2 :=
  Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ w e

/-- Let $w_1, \dots, w_n$ and $v_1, \dots, v_n$ be bases of $K$ over $\mathbb{Q}$ with
$v_i = \sum_j p_{ij} w_j$, and let $P = (p_{ij})$. Then
$\operatorname{disc}(v_1, \dots, v_n) = \det(P)^2 \operatorname{disc}(w_1, \dots, w_n)$.

In Lean: `v = w ᵥ* Pᵀ`, which is `vᵢ = ∑ⱼ pᵢⱼ wⱼ`, for any families.

Partial: The remarks that all bases have discriminants of the same sign, and equal ones for the
same span, are left out. -/
@[book "prop:nrmd-change"]
theorem discr_change {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K)
    (P : Matrix ι ι ℚ) :
    discrBook K (w ᵥ* P.transpose.map (algebraMap ℚ K)) = P.det ^ 2 * discrBook K w := by
  unfold discrBook
  rw [Algebra.discr_of_matrix_vecMul, Matrix.det_transpose]

/-- The **discriminant of a number field** $K$ is the discriminant of an integral basis of
$K$. We write it $d_K$.

In Lean: `NumberField.discr K`. The theorem `fieldDiscrBook_eq` shows that every integral
basis has this discriminant. -/
@[book "def:nrmd-field-discriminant"]
noncomputable abbrev fieldDiscrBook : ℤ :=
  NumberField.discr K

theorem fieldDiscrBook_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) :
    Algebra.discr ℤ b = fieldDiscrBook K :=
  NumberField.discr_eq_discr K b

/-- Let $f(x)$ be the minimal polynomial of $a$, with integer coefficients and degree $n$. Then
$\operatorname{disc}(1, a, \dots, a^{n-1}) = \prod_{i < j} (a_i - a_j)^2 = \operatorname{disc} f
= (-1)^{n(n-1)/2} \operatorname{N}(f'(a))$.

In Lean: for a power basis `pb` of `K` over `ℚ`, with the conjugates `e i pb.gen`, the first and the
last equality.

Partial: The middle term `disc f`, the discriminant of the polynomial, is left out. -/
@[book "prop:nrmd-power-basis"]
theorem discr_powerBasis (pb : PowerBasis ℚ K) (e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ)) :
    algebraMap ℚ ℂ (discrBook K pb.basis) =
        ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2 ∧
      discrBook K pb.basis = (-1) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) *
        Algebra.norm ℚ (aeval pb.gen (minpoly ℚ pb.gen).derivative) :=
  ⟨Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e, Algebra.discr_powerBasis_eq_norm ℚ pb⟩

/-- The discriminant from the trace form: the determinant of the matrix of the traces
`Tr(wᵢ wⱼ)`. -/
noncomputable def discrAlgBook {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) : ℚ :=
  (Matrix.of fun i j => Algebra.trace ℚ K (w i * w j)).det

/-- Discriminant from the trace form. Input: a field `K` of degree $n$, and a basis `w` of $K$
that consists of integers of $K$. Output: the integer $\operatorname{disc}(w_1, \dots, w_n)$,
the determinant of the matrix of the traces $\operatorname{Tr}(w_i w_j)$.

In Lean: the algorithm is `discrAlgBook`. Its output is `Algebra.discr ℚ w`, and it is an
integer when every `wᵢ` is an integer of `K`. -/
@[book "alg:nrmd-discriminant"]
theorem discrAlgBook_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) :
    discrAlgBook K w = discrBook K w ∧
      ((∀ i, IsIntegral ℤ (w i)) → ∃ z : ℤ, (z : ℚ) = discrAlgBook K w) := by
  have h : discrAlgBook K w = discrBook K w := by
    rw [discrBook, Algebra.discr_def]
    rfl
  refine ⟨h, fun hw => ?_⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ hw)
  exact ⟨z, by rw [h, discrBook, ← hz, eq_intCast]⟩

/-- Let $K$ be a number field of degree $n$. An **order in a number field** $K$ is a subring
$R$ of $K$ that is finitely generated as an abelian group and contains a basis of $K$ over
$\mathbb{Q}$.

In Lean: the additive group of `R` is finitely generated, and `R` spans `K` over `ℚ`, which is
the same as containing a basis. -/
@[book "def:nrmd-order"]
def IsOrderBook (R : Subring K) : Prop :=
  R.toAddSubgroup.FG ∧ Submodule.span ℚ (R : Set K) = ⊤

/-- Let $a$ be an integer of $K$ with $K = \mathbb{Q}(a)$. The *index of $a$* is the index
$[\mathcal{O}_K : \mathbb{Z}[a]]$ of the group $\mathbb{Z}[a]$ in $\mathcal{O}_K$. In words,
this number is the **index of an integer of K**.

In Lean: the index of the additive group of `ℤ[a]` in `𝓞 K`, for every `a`. It is `0` when the
index is infinite, which happens only when `K ≠ ℚ(a)`. -/
@[book "def:nrmd-index"]
noncomputable def indexBook (a : 𝓞 K) : ℕ :=
  (Subalgebra.toSubmodule (Algebra.adjoin ℤ {a})).toAddSubgroup.index

/-- Let $K$ be a number field, and let $w_1, \dots, w_n$ be a basis of $K$ that consists of
integers of $K$. Let $\Lambda$ be the subgroup $\mathbb{Z}w_1 + \dots + \mathbb{Z}w_n$ of
$\mathcal{O}_K$. Then the index $[\mathcal{O}_K : \Lambda]$ is finite and
$\operatorname{disc}(w_1, \dots, w_n) = [\mathcal{O}_K : \Lambda]^2 \, d_K$. In particular, if
$K = \mathbb{Q}(a)$ with $a \in \mathcal{O}_K$, then
$\operatorname{disc}\mathbb{Z}[a] = [\mathcal{O}_K : \mathbb{Z}[a]]^2\, d_K$.

In Lean: the basis is `n` integers of `K` that are independent over `ℤ`, which is the same as a
basis of `K` over `ℚ`; the index is the order of `𝓞 K ⧸ Λ`, and the discriminant is taken over
`ℤ`. The case of `ℤ[a]` is the case of the powers of `a`. -/
@[book "thm:nrmd-index"]
theorem discr_eq_index_sq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → 𝓞 K)
    (hw : LinearIndependent ℤ w) (hι : Fintype.card ι = finrank ℚ K) :
    Finite (𝓞 K ⧸ Submodule.span ℤ (Set.range w)) ∧
      Algebra.discr ℤ w =
        (Nat.card (𝓞 K ⧸ Submodule.span ℤ (Set.range w)) : ℤ) ^ 2 * discr K := by
  have hcard : Fintype.card ι = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [hι, ← RingOfIntegers.rank K, Module.finrank_eq_card_chooseBasisIndex]
  let b : Basis ι ℤ (𝓞 K) :=
    (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq hcard).symm
  have hN := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range w))
    (Basis.span hw)
  have hcomp : ((↑) ∘ Basis.span hw : ι → 𝓞 K) = w :=
    funext fun i => by simp [Basis.span_apply]
  rw [hcomp, Basis.det_apply] at hN
  have hdet : (b.toMatrix w).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0
    funext j
    refine Fintype.linearIndependent_iff.mp hw v ?_ j
    refine b.ext_elem fun i => ?_
    have h1 := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Basis.toMatrix_apply, Pi.zero_apply] at h1
    rw [map_sum, map_zero, Finsupp.zero_apply, Finset.sum_apply']
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨Nat.finite_of_card_ne_zero (by rw [← hN]; exact Int.natAbs_ne_zero.mpr hdet), ?_⟩
  have h := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix w)
  rw [b.toMatrix_map_vecMul] at h
  rw [h, ← hN, Int.natCast_natAbs, sq_abs, NumberField.discr_eq_discr K b]

/-- Let $w_1, \dots, w_n$ be a basis of $K$ that consists of integers of $K$. If
$\operatorname{disc}(w_1, \dots, w_n)$ is squarefree, then $w_1, \dots, w_n$ is an integral
basis. More generally, the square of the index of its lattice divides
$\operatorname{disc}(w_1, \dots, w_n)$.

In Lean: with `w` as in `discr_eq_index_sq_mul`; an integral basis means that `w` spans
`𝓞 K` over `ℤ`. -/
@[book "cor:nrmd-squarefree"]
theorem squarefree_discr {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → 𝓞 K)
    (hw : LinearIndependent ℤ w) (hι : Fintype.card ι = finrank ℚ K) :
    ((Nat.card (𝓞 K ⧸ Submodule.span ℤ (Set.range w)) : ℤ) ^ 2 ∣ Algebra.discr ℤ w) ∧
      (Squarefree (Algebra.discr ℤ w) → Submodule.span ℤ (Set.range w) = ⊤) := by
  obtain ⟨-, h⟩ := discr_eq_index_sq_mul K w hw hι
  have hdvd : (Nat.card (𝓞 K ⧸ Submodule.span ℤ (Set.range w)) : ℤ) ^ 2 ∣
      Algebra.discr ℤ w := ⟨discr K, h⟩
  refine ⟨hdvd, fun hsq => ?_⟩
  have hu := hsq _ (by rw [← sq]; exact hdvd)
  rw [Int.isUnit_iff] at hu
  have h1 : Nat.card (𝓞 K ⧸ Submodule.span ℤ (Set.range w)) = 1 := by omega
  rw [Nat.card_eq_one_iff_unique] at h1
  exact Submodule.Quotient.subsingleton_iff.mp h1.1

/-- Let $a$ be a root of a monic polynomial $f(x)$ with integer coefficients that is an
Eisenstein polynomial at the prime $p$, and let $K = \mathbb{Q}(a)$. Then $p$ does not divide
$[\mathcal{O}_K : \mathbb{Z}[a]]$.

In Lean: `a` is the generator of a power basis of `K` over `ℚ`, with minimal polynomial over `ℤ`
Eisenstein at `p`.

Partial: The index itself is not in the statement. It says that an integer `z` with
`p ^ k z ∈ ℤ[a]` is in `ℤ[a]`, which means that `𝓞 K ⧸ ℤ[a]` has no element of order `p`. -/
@[book "lem:nrmd-eisenstein"]
theorem eisenstein_index {p : ℤ} (hp : Prime p) (pb : PowerBasis ℚ K)
    (ha : IsIntegral ℤ pb.gen)
    (hei : (minpoly ℤ pb.gen).IsEisensteinAt (Submodule.span ℤ {p})) {k : ℕ} {z : K}
    (hz : IsIntegral ℤ z) (hpz : p ^ k • z ∈ Algebra.adjoin ℤ ({pb.gen} : Set K)) :
    z ∈ Algebra.adjoin ℤ ({pb.gen} : Set K) :=
  mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt hp ha hz hpz hei

/-- For every basis $w_1, \dots, w_n$ of $K$ over $\mathbb{Q}$ the sign of
$\operatorname{disc}(w_1, \dots, w_n)$ is $(-1)^{r_2}$. In particular this is the sign of
$d_K$.

In Lean: the sign of `d_K` is `(-1) ^ r₂`, with `r₂` the number of complex places.

Partial: The sign for a general basis is left out. The statement is for `d_K`, and the
discriminant of a basis is `d_K` times a square by the proposition on the change of basis. -/
theorem sign_fieldDiscr :
    (fieldDiscrBook K).sign = (-1) ^ InfinitePlace.nrComplexPlaces K :=
  NumberField.sign_discr K

/-- Let $K$ and $L$ be number fields of degrees $k$ and $l$ with $[KL : \mathbb{Q}] = kl$ and
$\gcd(d_K, d_L) = 1$. Let $x_1, \dots, x_k$ be an integral basis of $K$ and $w_1, \dots, w_l$
one of $L$. Then the $kl$ products $x_iw_j$ are an integral basis of $KL$, and
$d_{KL} = d_K^{\,l}\, d_L^{\,k}$.

In Lean: `K₁` and `K₂` are subfields of a number field `M` that is their compositum, and the
degree condition is linear disjointness. Partial: the integral basis of products is left out,
and the formula holds for absolute values. -/
theorem discr_compositum (M : Type*) [Field M] [NumberField M]
    (K₁ K₂ : IntermediateField ℚ M) (h₁ : K₁.LinearDisjoint K₂) (h₂ : K₁ ⊔ K₂ = ⊤)
    (h₃ : IsCoprime (discr K₁) (discr K₂)) :
    (discr M).natAbs = (discr K₁).natAbs ^ finrank ℚ K₂ * (discr K₂).natAbs ^ finrank ℚ K₁ :=
  natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow M K₁ K₂ h₁ h₂
    (isCoprime_differentIdeal_of_isCoprime_discr M h₃)

end Math3.T2
