/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 10: computing Galois groups

This file states the chapter on computing Galois groups. It covers:

* the discriminant of a polynomial and its formula by the derivative, with the cubic case;
* the discriminant and the alternating group;
* the resolvent cubic of a quartic and resolvent polynomials.

Not stated here: the group of a cubic, the transitive subgroups of $S_4$, the group of a quartic,
telling $C_4$ from $D_4$, Dedekind's theorem, the reduction of $x^4 + 1$, Chebotarev's density
theorem and the density of a pattern, the rational roots of resolvents, the solvable transitive
groups of degree 5, the sextic resolvent, abelian groups over $\mathbb{Q}$ and Hilbert's
irreducibility theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial

namespace Math3.A5

/-- The product $\delta = \prod_{i < j} (\alpha_i - \alpha_j)$ of the differences of the roots. -/
def deltaBook {L : Type v} [Field L] {n : ℕ} (α : Fin n → L) : L :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j)

/-- **Discriminant of a polynomial.** Let $K$ be a field and
$f = a\prod_{i=1}^n (x - \alpha_i) \in K[x]$ of degree $n \geq 1$, with its roots $\alpha_i$ in a
splitting field. Put
$$ \delta = \prod_{1 \leq i < j \leq n} (\alpha_i - \alpha_j) . $$
The **discriminant of a polynomial** $f$ is $\Delta(f) = a^{2n-2}\delta^2$. We write $\Delta$
when $f$ is clear.

In Lean: the discriminant is computed from the leading coefficient $a$ and the list of roots
$\alpha_1, \dots, \alpha_n$ in a field $L$, indexed by `Fin n`, and $\delta$ is `deltaBook α`. -/
@[book "def:cgal-discriminant"]
def discrRootsBook {L : Type v} [Field L] {n : ℕ} (a : L) (α : Fin n → L) : L :=
  a ^ (2 * n - 2) * deltaBook α ^ 2

/-- The number of pairs $i < j$ in `Fin n` is $n(n-1)/2$. -/
theorem sum_card_Ioi (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

/-- The product $\delta$ is a sign times the Vandermonde determinant. -/
theorem deltaBook_eq {L : Type v} [Field L] {n : ℕ} (α : Fin n → L) :
    deltaBook α = (-1) ^ (∑ i : Fin n, (Finset.Ioi i).card) * (Matrix.vandermonde α).det := by
  rw [Matrix.det_vandermonde, deltaBook, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_neg]
  simp only [neg_sub]

/-- The value of the derivative of $\prod_i (x - \alpha_i)$ at a root $\alpha_k$. -/
theorem eval_derivative_prod_X_sub_C {L : Type v} [Field L] {n : ℕ} (α : Fin n → L)
    (k : Fin n) :
    (derivative (∏ i, (X - C (α i)))).eval (α k) = ∏ j ∈ Finset.univ.erase k, (α k - α j) := by
  have h := Finset.mul_prod_erase Finset.univ (fun i => X - C (α i)) (Finset.mem_univ k)
  beta_reduce at h
  rw [← h, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- The discriminant of a cubic from its three roots. -/
theorem discrRootsBook_three {L : Type v} [Field L] (a r₁ r₂ r₃ : L) :
    discrRootsBook a ![r₁, r₂, r₃] = a ^ 4 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext x; fin_cases x <;> simp
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext x; fin_cases x <;> simp
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext x; fin_cases x <;> simp
  simp only [discrRootsBook, deltaBook, Fin.prod_univ_three, h0, h1, h2]
  simp

/-- **The discriminant from the derivative.** Let $f = a\prod_{i=1}^n (x - \alpha_i)$ with
$n \geq 2$. Then
$$ \Delta(f) = (-1)^{n(n-1)/2}\, a^{n-2} \prod_{i=1}^n f'(\alpha_i)
  = (-1)^{n(n-1)/2}\, \frac{\operatorname{Res}(f, f')}{a} . $$
For the cubic $x^3 + px + q$ this gives $\Delta = -4p^3 - 27q^2$. For $ax^3 + bx^2 + cx + d$ it
gives
$$ \Delta = b^2c^2 - 4ac^3 - 4b^3d - 27a^2d^2 + 18abcd . $$

In Lean: the polynomials have coefficients in the field $L$ that holds the roots, and the
discriminant is `discrRootsBook`.
Partial: The form with the resultant $\operatorname{Res}(f, f')$ is left out. -/
@[book "prop:cgal-cubic-formula"]
theorem cgal_cubic_formula {L : Type v} [Field L] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (a : L) (α : Fin n → L),
      discrRootsBook a α = (-1) ^ (n * (n - 1) / 2) * a ^ (n - 2) *
        ∏ i, (derivative (C a * ∏ j, (X - C (α j)))).eval (α i)) ∧
    (∀ p q r₁ r₂ r₃ : L,
      (X ^ 3 + C p * X + C q : L[X]) = (X - C r₁) * (X - C r₂) * (X - C r₃) →
      discrRootsBook 1 ![r₁, r₂, r₃] = -4 * p ^ 3 - 27 * q ^ 2) ∧
    (∀ a b c d r₁ r₂ r₃ : L, (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : L[X]) =
        C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) →
      discrRootsBook a ![r₁, r₂, r₃] =
        b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
          18 * a * b * c * d) := by
  have general : ∀ a b c d r₁ r₂ r₃ : L, (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : L[X]) =
      C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) →
      discrRootsBook a ![r₁, r₂, r₃] =
        b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
          18 * a * b * c * d := by
    intro a b c d r₁ r₂ r₃ h
    have e : C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
        C a * X ^ 3 + C (-(a * (r₁ + r₂ + r₃))) * X ^ 2 +
          C (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * X + C (-(a * (r₁ * r₂ * r₃))) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [e] at h
    have h2 := congrArg (fun P => P.coeff 2) h
    have h1 := congrArg (fun P => P.coeff 1) h
    have h0 := congrArg (fun P => P.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0
    clear h e
    have hb : b = -(a * (r₁ + r₂ + r₃)) := by grind
    have hc : c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by grind
    have hd : d = -(a * (r₁ * r₂ * r₃)) := by grind
    rw [discrRootsBook_three]
    subst hb hc hd
    ring
  refine ⟨fun {n} hn a α => ?_, fun p q r₁ r₂ r₃ h => ?_, general⟩
  · have hsplit : ∀ k : Fin n, ∏ j ∈ Finset.univ.erase k, (α k - α j) =
        (∏ j ∈ Finset.Ioi k, (α k - α j)) * ∏ j ∈ Finset.Iio k, (α k - α j) := fun k => by
      rw [← Finset.compl_singleton, ← Finset.Ioi_disjUnion_Iio, Finset.prod_disjUnion]
    have hswap : ∏ k : Fin n, ∏ j ∈ Finset.Iio k, (α k - α j) = (Matrix.vandermonde α).det := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_comm' (fun k j => by simp)
    have hprod : ∏ i, (derivative (C a * ∏ j, (X - C (α j)))).eval (α i) =
        a ^ n * (deltaBook α * (Matrix.vandermonde α).det) := by
      simp only [derivative_C_mul, eval_mul, eval_C, eval_derivative_prod_X_sub_C, hsplit,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hswap]
      rfl
    rw [hprod, discrRootsBook, deltaBook_eq, sum_card_Ioi, show 2 * n - 2 = (n - 2) + n by omega,
      pow_add]
    ring
  · have h' : (C 1 * X ^ 3 + C 0 * X ^ 2 + C p * X + C q : L[X]) =
        C 1 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
      simp only [C_1, C_0, one_mul, zero_mul, add_zero]
      exact h
    rw [general 1 0 p q r₁ r₂ r₃ h']
    ring

/-- The Vandermonde determinant of permuted roots changes by the sign of the permutation. -/
theorem det_vandermonde_comp_perm {L : Type v} [Field L] {n : ℕ} (α : Fin n → L)
    (π : Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (α ∘ π)).det = Equiv.Perm.sign π * (Matrix.vandermonde α).det := by
  rw [← Matrix.det_permute]
  rfl

/-- **The discriminant decides the alternating group.** Let $K$ have characteristic 0, and let
$f \in K[x]$ be separable of degree $n \geq 2$, with splitting field $L$ and group $G \leq S_n$.
Then:

1. $\sigma(\delta) = \operatorname{sgn}(\sigma)\,\delta$ for every $\sigma \in G$;
2. $G \subseteq A_n$ exactly when $\Delta(f)$ is a square in $K$;
3. the fixed field of $G \cap A_n$ is $K(\delta) = K(\sqrt{\Delta(f)})$.

In Lean: the roots of $f$ in $L$ are listed without repetition as $\alpha_1, \dots, \alpha_n$, which
makes $f$ separable. An automorphism $\sigma$ acts on the roots through a permutation $\pi$ of the
indices, $\sigma(\alpha_i) = \alpha_{\pi(i)}$, and $G \subseteq A_n$ says that every such $\pi$ is
even. The field $L$ may be any finite Galois extension of $K$ in which $f$ splits.
Partial: Part 3, on the fixed field of $G \cap A_n$, is left out. -/
@[book "thm:cgal-discriminant-square"]
theorem cgal_discriminant_square {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {n : ℕ} (hn : 2 ≤ n) {f : K[X]}
    (hdeg : f.natDegree = n) {α : Fin n → L} (hα : Function.Injective α)
    (hf : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (α i))) :
    (∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (deltaBook α) = Equiv.Perm.sign π * deltaBook α) ∧
    ((∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      Equiv.Perm.sign π = 1) ↔
      ∃ c : K, algebraMap K L c ^ 2 = discrRootsBook (algebraMap K L f.leadingCoeff) α) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hdeg
    omega
  have ha : algebraMap K L f.leadingCoeff ≠ 0 := by simpa using hf0
  have hδ : deltaBook α ≠ 0 := by
    rw [deltaBook_eq]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  have hV : ∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (Matrix.vandermonde α).det = Equiv.Perm.sign π * (Matrix.vandermonde α).det := by
    intro σ π hσ
    have h1 : σ (Matrix.vandermonde α).det =
        ((σ : L →+* L).mapMatrix (Matrix.vandermonde α)).det :=
      RingHom.map_det (σ : L →+* L) _
    have h2 : (σ : L →+* L).mapMatrix (Matrix.vandermonde α) = Matrix.vandermonde (α ∘ π) := by
      ext i j
      simp [Matrix.vandermonde_apply, hσ]
    rw [h1, h2, det_vandermonde_comp_perm]
  have part1 : ∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (deltaBook α) = Equiv.Perm.sign π * deltaBook α := by
    intro σ π hσ
    rw [deltaBook_eq, map_mul, hV σ π hσ, map_pow, map_neg, map_one]
    ring
  have hsqrt : discrRootsBook (algebraMap K L f.leadingCoeff) α =
      (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) ^ 2 := by
    rw [discrRootsBook, show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul]
    ring
  refine ⟨part1, ⟨fun H => ?_, ?_⟩⟩
  · have hroot : ∀ r : L, aeval r f = 0 → ∃ j, r = α j := by
      intro r hr
      have h : eval r (f.map (algebraMap K L)) = 0 := by rw [eval_map_algebraMap, hr]
      rw [hf, eval_mul, eval_C, eval_prod] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h ha
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
        exact ⟨j, by simpa [sub_eq_zero] using hj⟩
    have hαroot : ∀ i, aeval (α i) f = 0 := by
      intro i
      rw [← eval_map_algebraMap, hf, eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    have hperm : ∀ σ : L ≃ₐ[K] L, ∃ π : Equiv.Perm (Fin n), ∀ i, σ (α i) = α (π i) := by
      intro σ
      have hex : ∀ i, ∃ j, σ (α i) = α j := fun i => by
        apply hroot
        have h := aeval_algHom_apply (σ : L →ₐ[K] L) (α i) f
        rw [hαroot i, map_zero] at h
        exact h
      choose g hg using hex
      have hinj : Function.Injective g := fun i i' h => hα (σ.injective (by rw [hg, hg, h]))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hg⟩
    have hfix : deltaBook α ∈ Set.range (algebraMap K L) := by
      rw [← IntermediateField.mem_bot,
        ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
      rintro ⟨σ, -⟩
      change σ (deltaBook α) = deltaBook α
      obtain ⟨π, hπ⟩ := hperm σ
      rw [part1 σ π hπ, H σ π hπ, Units.val_one, Int.cast_one, one_mul]
    obtain ⟨d, hd⟩ := hfix
    refine ⟨f.leadingCoeff ^ (n - 1) * d, ?_⟩
    rw [hsqrt, map_mul, map_pow, hd]
  · rintro ⟨c, hc⟩ σ π hσ
    have key : (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) ^ 2 =
        algebraMap K L c ^ 2 := by
      rw [hc, hsqrt]
    have hfixed : σ (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) =
        algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h | h <;> rw [h] <;> simp
    rw [map_mul, map_pow, AlgEquiv.commutes, part1 σ π hσ] at hfixed
    have h1 : (Equiv.Perm.sign π : L) * deltaBook α = deltaBook α :=
      mul_left_cancel₀ (pow_ne_zero _ ha) hfixed
    have h2 : ((Equiv.Perm.sign π : ℤ) : L) = 1 :=
      mul_right_cancel₀ hδ (h1.trans (one_mul _).symm)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · exact h
    · rw [h] at h2
      norm_num at h2

/-- **Resolvent cubic.** Let $f = x^4 + ax^3 + bx^2 + cx + d \in K[x]$ have the roots
$\alpha_1, \dots, \alpha_4$. Put
$$ \theta_1 = \alpha_1\alpha_2 + \alpha_3\alpha_4, \qquad
  \theta_2 = \alpha_1\alpha_3 + \alpha_2\alpha_4, \qquad
  \theta_3 = \alpha_1\alpha_4 + \alpha_2\alpha_3 . $$
The **resolvent cubic** of $f$ is $R = (x - \theta_1)(x - \theta_2)(x - \theta_3)$.

In Lean: the roots lie in a field $L$ and are indexed by `Fin 4`, from 0 to 3. -/
@[book "def:cgal-resolvent-cubic"]
noncomputable def resolventCubicBook {L : Type v} [Field L] (α : Fin 4 → L) : L[X] :=
  (X - C (α 0 * α 1 + α 2 * α 3)) * (X - C (α 0 * α 2 + α 1 * α 3)) *
    (X - C (α 0 * α 3 + α 1 * α 2))

/-- **Resolvent polynomial.** Let $f \in K[x]$ be separable of degree $n$, with roots
$\alpha_1, \dots, \alpha_n$. Let $F \in K[x_1, \dots, x_n]$ have stabilizer $H$ in $S_n$, and let
$\tau_1H, \dots, \tau_mH$ be the cosets of $H$. The **resolvent polynomial** of $f$ for $F$ is
$$ R_F(y) = \prod_{k=1}^m \big(y - (\tau_kF)(\alpha_1, \dots, \alpha_n)\big) , $$
of degree $m = [S_n : H]$.

In Lean: the roots lie in a field $L$ and are indexed by `Fin n`, and $\tau F$ is
`MvPolynomial.rename τ F`. The product runs over the distinct polynomials $\tau F$ for
$\tau \in S_n$; there is one for each coset $\tau H$. -/
@[book "def:cgal-resolvent"]
noncomputable def resolventBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (α : Fin n → L) (F : MvPolynomial (Fin n) K) : L[X] :=
  open Classical in
  ∏ G ∈ Finset.univ.image (fun τ : Equiv.Perm (Fin n) => MvPolynomial.rename τ F),
    (X - C (MvPolynomial.aeval α G))

end Math3.A5
