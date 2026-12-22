/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Constructions
import Math3.Core

/-!
# The Abel-Jacobi theorem

This file states the parts of the chapter on the Abel-Jacobi theorem that do not need periods
of differentials along cycles. The symmetric power `Sym^d X` is the quotient of `X^d` by the
permutations of the factors, with the quotient topology. The Riemann theta function of a
`g × g` matrix `Z` is the sum over `ℤ^g` of the book. For `g = 1` the series converges
absolutely and uniformly on compact sets and is holomorphic, by the Jacobi theta function of
Mathlib. For every `g` and every symmetric `Z` the theta function is even, has period `m` and
has the factor of automorphy of the book for the shift by `Z m`.

Not stated here: the intersection pairing on the first homology of a surface, canonical bases
of cycles and the crossing lemma, the Riemann bilinear relations and the normalized
differentials, the period matrix with its symmetry and the positivity of its imaginary part,
the numerical computation of periods, the period lattice, the Jacobian and the Abel-Jacobi map
with the torus and trace formulas, the weak solution lemma, Abel's theorem and the embedding
of a surface in its Jacobian, the complex manifold structure of the symmetric power, the
Jacobi inversion theorem, the divisor classes and the genus one case, the truncated theta sum
with its error bound, and the zeros of the theta function. Mathlib has no intersection pairing
on the homology of a surface and no differential forms on manifolds, and these results rest on
them. The theta function is stated for general `g`, but its convergence only for `g = 1`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open Matrix Complex Filter Topology
open scoped Real

section SymmetricPower

/-- Two tuples in `X^d` are related when one is the other after a permutation of the
indices. -/
def symPowSetoidBook (X : Type*) (d : ℕ) : Setoid (Fin d → X) where
  r f g := ∃ σ : Equiv.Perm (Fin d), g = f ∘ σ
  iseqv := by
    refine ⟨fun f => ⟨1, rfl⟩, ?_, ?_⟩
    · rintro f g ⟨σ, rfl⟩
      exact ⟨σ⁻¹, by funext i; simp⟩
    · rintro f g h ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨σ * τ, rfl⟩

/-- **Definition** (symmetric power). The symmetric power of a surface `X` of order `d` is the
space `Sym^d X = X^d / S_d` with the quotient topology. Its points are the effective divisors
of degree `d` on `X`.

In Lean: the quotient of `Fin d → X` by the relation `symPowSetoidBook`, so that its
topology is the quotient topology of the product topology. This is partial: the identification
of the points with the effective divisors of degree `d` is not made here, and `X` is any type,
with the quotient topology when `X` is a topological space. -/
@[book "def:ajac-symmetric-power"]
abbrev SymPowBook (X : Type*) (d : ℕ) : Type _ := Quotient (symPowSetoidBook X d)

/-- The quotient map `X^d → Sym^d X` is continuous. -/
theorem continuous_symPowBook_mk (X : Type*) [TopologicalSpace X] (d : ℕ) :
    Continuous (Quotient.mk (symPowSetoidBook X d)) :=
  continuous_quotient_mk'

end SymmetricPower

section Theta

/-- The vector of `ℂ^g` with the integer entries of `n`. -/
def intVecBook {g : ℕ} (n : Fin g → ℤ) : Fin g → ℂ := fun i => (n i : ℂ)

/-- The term `exp(πi nᵀZn + 2πi nᵀz)` of the theta series with index `n`. -/
noncomputable def thetaTermBook {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (n : Fin g → ℤ) : ℂ :=
  exp (π * I * (intVecBook n ⬝ᵥ Z *ᵥ intVecBook n) + 2 * π * I * (intVecBook n ⬝ᵥ z))

/-- **Definition** (Riemann theta function). Let `Z` be a complex symmetric `g × g` matrix
whose imaginary part is positive definite. The Riemann theta function of `Z` is
`θ(z, Z) = ∑_{n ∈ ℤ^g} exp(πi nᵀZn + 2πi nᵀz)` for `z ∈ ℂ^g`.

In Lean: the sum `∑'` over `n : Fin g → ℤ` of `thetaTermBook Z z n`. The conditions on `Z`
are not part of the definition; they are hypotheses of the results that need them. -/
@[book "def:ajac-theta"]
noncomputable def thetaBook {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, thetaTermBook Z z n

/-- The `1 × 1` matrix with entry `τ`. -/
def oneMatBook (τ : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := of fun _ _ => τ

/-- The Gaussian bound `exp(-π(T n² - 2S|n|))` of the term of the Jacobi theta function. -/
noncomputable def thetaBoundBook (S T : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))

/-- For `g = 1` the term of the theta series is the term of the Jacobi theta function. -/
theorem thetaTermBook_one (τ z : ℂ) (n : Fin 1 → ℤ) :
    thetaTermBook (oneMatBook τ) (fun _ => z) n =
      jacobiTheta₂_term (Equiv.funUnique (Fin 1) ℤ n) z τ := by
  rw [thetaTermBook, jacobiTheta₂_term]
  refine congrArg exp ?_
  simp [oneMatBook, intVecBook, dotProduct, mulVec]
  ring

/-- For `g = 1` the theta function is the Jacobi theta function. -/
theorem thetaBook_one (τ z : ℂ) :
    thetaBook (oneMatBook τ) (fun _ => z) = jacobiTheta₂ z τ := by
  rw [thetaBook, jacobiTheta₂]
  simp only [thetaTermBook_one]
  exact (Equiv.funUnique (Fin 1) ℤ).tsum_eq (fun m => jacobiTheta₂_term m z τ)

/-- The Gaussian bound of the term of the theta series for `g = 1`. -/
theorem norm_thetaTermBook_one_le {τ z : ℂ} {S T : ℝ} (hT : 0 < T) (hz : |z.im| ≤ S)
    (hτ : T ≤ τ.im) (n : Fin 1 → ℤ) :
    ‖thetaTermBook (oneMatBook τ) (fun _ => z) n‖ ≤
      thetaBoundBook S T (Equiv.funUnique (Fin 1) ℤ n) := by
  rw [thetaTermBook_one]
  exact norm_jacobiTheta₂_term_le hT hz hτ _

/-- The Gaussian bound of the theta series for `g = 1` is summable. -/
theorem summable_thetaBoundBook (S : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : Fin 1 → ℤ => thetaBoundBook S T (Equiv.funUnique (Fin 1) ℤ n) := by
  have h : Summable (thetaBoundBook S T) :=
    (summable_pow_mul_jacobiTheta₂_term_bound S hT 0).congr fun n => by simp [thetaBoundBook]
  exact (Equiv.funUnique (Fin 1) ℤ).summable_iff.mpr h

/-- **Proposition** (convergence of the theta series). The series converges absolutely and
uniformly on each compact subset of `ℂ^g`. So `θ(z, Z)` is a holomorphic function of
`z ∈ ℂ^g`.

In Lean: for `g = 1`, with `Z` the `1 × 1` matrix `τ` and `0 < Im τ`, which is the positive
definite case: the norms of the terms are summable at each `z`, the partial sums over finite
sets of indices converge uniformly on each compact set `K ⊆ ℂ`, and `z ↦ θ(z, τ)` is
differentiable on `ℂ`. This is partial: the case `g ≥ 2` is not proved. -/
@[book "prop:ajac-theta-converges"]
theorem theta_converges_book {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ z : ℂ, Summable fun n : Fin 1 → ℤ => ‖thetaTermBook (oneMatBook τ) (fun _ => z) n‖) ∧
    (∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
      (fun t : Finset (Fin 1 → ℤ) => fun z =>
        ∑ n ∈ t, thetaTermBook (oneMatBook τ) (fun _ => z) n)
      (fun z => thetaBook (oneMatBook τ) (fun _ => z)) atTop K) ∧
    Differentiable ℂ fun z => thetaBook (oneMatBook τ) (fun _ => z) := by
  refine ⟨fun z => ?_, fun K hK => ?_, ?_⟩
  · exact (summable_thetaBoundBook |z.im| hτ).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_thetaTermBook_one_le hτ le_rfl le_rfl)
  · obtain ⟨S, hS⟩ := hK.isBounded.exists_norm_le
    exact tendstoUniformlyOn_tsum (summable_thetaBoundBook S hτ)
      (fun n x hx => norm_thetaTermBook_one_le hτ ((abs_im_le_norm x).trans (hS x hx)) le_rfl n)
  · intro z
    simp only [thetaBook_one]
    exact differentiableAt_jacobiTheta₂_fst z hτ

/-- **Proposition** (quasi-periodicity of the theta function). For `m ∈ ℤ^g` and `z ∈ ℂ^g`,
`θ(-z, Z) = θ(z, Z)`, `θ(z + m, Z) = θ(z, Z)` and
`θ(z + Zm, Z) = exp(-πi mᵀZm - 2πi mᵀz) θ(z, Z)`. The function `θ(·, Z)` is not identically
`0`.

In Lean: the three identities, for every `g` and every symmetric `Z`. The positivity of
`Im Z` is dropped: the identities hold for the sum `∑'` whether or not the series converges.
This is partial: that `θ(·, Z)` is not identically `0` is not proved. -/
@[book "prop:ajac-theta-periodicity"]
theorem theta_periodicity_book {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z.IsSymm)
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaBook Z (-z) = thetaBook Z z ∧
    thetaBook Z (z + intVecBook m) = thetaBook Z z ∧
    thetaBook Z (z + Z *ᵥ intVecBook m) =
      exp (-π * I * (intVecBook m ⬝ᵥ Z *ᵥ intVecBook m) - 2 * π * I * (intVecBook m ⬝ᵥ z)) *
        thetaBook Z z := by
  have hneg : ∀ n : Fin g → ℤ, intVecBook (-n) = -intVecBook n := fun n => by
    funext i
    simp [intVecBook]
  have hadd : ∀ n : Fin g → ℤ, intVecBook (n + m) = intVecBook n + intVecBook m := fun n => by
    funext i
    simp [intVecBook]
  have hint : ∀ n : Fin g → ℤ, intVecBook n ⬝ᵥ intVecBook m = ((n ⬝ᵥ m : ℤ) : ℂ) := by
    intro n
    simp [intVecBook, dotProduct]
  have hsym : ∀ a b : Fin g → ℂ, b ⬝ᵥ Z *ᵥ a = a ⬝ᵥ Z *ᵥ b := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hZ.eq, dotProduct_comm]
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ n, thetaTermBook Z (-z) n = thetaTermBook Z z (-n) := fun n => by
      simp only [thetaTermBook, hneg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    unfold thetaBook
    simp only [h]
    exact (Equiv.neg (Fin g → ℤ)).tsum_eq (thetaTermBook Z z)
  · unfold thetaBook
    refine tsum_congr fun n => ?_
    rw [thetaTermBook, thetaTermBook, dotProduct_add, hint, mul_add, ← add_assoc, exp_add,
      (by ring : 2 * π * I * ((n ⬝ᵥ m : ℤ) : ℂ) = ((n ⬝ᵥ m : ℤ) : ℂ) * (2 * π * I)),
      exp_int_mul_two_pi_mul_I, mul_one]
  · have hterm : ∀ n, thetaTermBook Z (z + Z *ᵥ intVecBook m) n =
        exp (-π * I * (intVecBook m ⬝ᵥ Z *ᵥ intVecBook m) - 2 * π * I * (intVecBook m ⬝ᵥ z)) *
          thetaTermBook Z z (n + m) := by
      intro n
      rw [thetaTermBook, thetaTermBook, hadd, ← exp_add]
      refine congrArg exp ?_
      simp only [mulVec_add, dotProduct_add, add_dotProduct]
      rw [hsym (intVecBook n) (intVecBook m)]
      ring
    unfold thetaBook
    simp only [hterm]
    rw [tsum_mul_left]
    refine congrArg _ ?_
    exact (Equiv.addRight m).tsum_eq (thetaTermBook Z z)

end Theta

end Math3.G6
