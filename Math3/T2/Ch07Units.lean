/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Math3.T2.Ch06ClassGroup
import Math3.Core

/-!
# Dirichlet's unit theorem

This file states the chapter on the units of a number field. The logarithmic embedding sends
the units to a discrete subgroup of the hyperplane `H`, whose kernel is the group `μ_K` of the
roots of unity. A unit that is large at one place and small at all others, together with a
lemma on matrices with positive row sums, shows that the image spans `H`. So the unit group is
`μ_K` times a free group of rank `r = r₁ + r₂ - 1`, and fundamental units exist. The regulator
is the absolute value of a determinant of logarithms of fundamental units. The last part treats
the units of a CM field and the `S`-units.

Mathlib drops the coordinate of one infinite place `w₀` from the logarithmic embedding, so its
image lies in the space `logSpace K` of the coordinates at the places `w ≠ w₀`, which the
projection identifies with `H`.

Not stated here: the fundamental unit of a real cubic field and Artin's bound
`|d_K| < 4u³ + 24` with the algorithm that certifies the unit by it (a long real analysis
estimate with explicit numerics), the `S`-unit theorem (not in Mathlib; the proof extends the
unit theorem by the `S` part), the list of the solutions in `S`-units for `S = {2, 3}` (a full
case analysis), the finiteness of the solutions of the `S`-unit equation (it needs the theory
of Baker or Schmidt, which Mathlib does not have), and the finitely many classes of solutions
of the norm equation `N α = m` (the unit theorem joined with the finiteness of the ideals of
given norm, a long argument). Within the stated results the following parts are left out: the
units in part 1 of the proposition on discreteness, where the bound is stated for the vectors
of the image, the second sentence of the corollary on fundamental units, part 3 of the
proposition on the regulator, the convention `R_K = 1` for `r = 0`, the floating point
evaluation of the regulator, and the form of the criterion for the index `2` in a CM field.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem

namespace Math3.T2

/-- **A matrix with positive row sums.** Let $A = (a_{ij})$ be a real $m \times m$ matrix with
$a_{ij} \leq 0$ for $i \neq j$ and $\sum_j a_{ij} > 0$ for every $i$. Then
$\det A \neq 0$.

In Lean: the rows and columns are indexed by any finite type `n`. The proof reduces to the
lemma of Gershgorin for a matrix with a strictly dominant diagonal. -/
@[book "lem:unth-dominant"]
theorem det_ne_zero_of_row_sum_pos {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsum : ∀ i, 0 < ∑ j, A i j) :
    A.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ = -∑ j ∈ Finset.univ.erase k, A k j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (hoff k j (Finset.ne_of_mem_erase hj).symm)]
  have h2 := hsum k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h2
  have h3 : 0 ≤ -∑ j ∈ Finset.univ.erase k, A k j := by
    rw [← h1]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [h1, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

variable (K : Type*) [Field K] [NumberField K]

/-- **Logarithmic embedding.** The logarithmic embedding of $K$ is the map
$\operatorname{Log}_K \colon K^{\times} \to \mathbb{R}^{r_1+r_2}$ with
$\operatorname{Log}_K(\alpha) = ( e_1\log\lvert\sigma_1(\alpha)\rvert, \dots,
e_{r_1+r_2}\log\lvert\sigma_{r_1+r_2}(\alpha)\rvert )$, where $e_i = 1$ for a real embedding
$\sigma_i$ and $e_i = 2$ for a complex one.

In Lean: `NumberField.Units.logEmbedding K`, with the coordinate `mult w * log (w u)` at an
infinite place `w`, as `logEmbeddingBook_apply` shows. Partial: the map is defined on the units
of `𝓞 K` and not on all of `K^×`, and the coordinate of the place `w₀` is dropped. -/
@[book "def:unth-log"]
noncomputable abbrev logEmbeddingBook : Additive (𝓞 K)ˣ →+ logSpace K :=
  logEmbedding K

theorem logEmbeddingBook_apply (u : (𝓞 K)ˣ) (w : {w : InfinitePlace K // w ≠ w₀}) :
    logEmbeddingBook K (Additive.ofMul u) w = (mult w.val : ℝ) * Real.log (w.val (u : K)) :=
  rfl

open scoped Classical in
/-- **The image of the units is discrete.** Let
$\Lambda_K = \operatorname{Log}_K(\mathcal{O}_K^{\times})$.
1. For $B \geq 0$ only finitely many units $u$ have a vector $\operatorname{Log}_K(u)$ whose
coordinates all have absolute value at most $B$.
2. The units $u$ with $\operatorname{Log}_K(u) = 0$ are the roots of unity of $K$, the elements
of $\mu_K$.
3. $\Lambda_K$ is a discrete subgroup of $H$. So
$\Lambda_K = \mathbb{Z}v_1 + \dots + \mathbb{Z}v_s$ with linearly independent vectors
$v_1, \dots, v_s$ of $H$, and $s \leq r$.

In Lean: `Λ_K` is `unitLattice K` in `logSpace K`, whose norm is the largest absolute value of
a coordinate, and `μ_K` is `torsion K`. Part 3 is stated as discreteness together with the bound
on the rank. Partial: part 1 says that the closed ball of radius `B` holds finitely many vectors
of `Λ_K`, and not that it holds the images of finitely many units. -/
@[book "prop:unth-discrete"]
theorem unitLattice_discrete :
    (∀ B : ℝ, ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 B).Finite) ∧
      (∀ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = 0 ↔ u ∈ torsion K) ∧
      DiscreteTopology (unitLattice K) ∧ Module.finrank ℤ (unitLattice K) ≤ Units.rank K :=
  ⟨unitLattice_inter_ball_finite K, fun _ => logEmbedding_eq_zero_iff, inferInstance,
    (unitLattice_rank K).le⟩

/-- **A unit that is large at one embedding.** Let $r \geq 1$ and $1 \leq k \leq r_1 + r_2$.
There is a unit $\varepsilon$ of $K$ with $\lvert\sigma_i(\varepsilon)\rvert < 1$ for all
$i \neq k$, and $\lvert\sigma_k(\varepsilon)\rvert > 1$.

In Lean: the `r₁ + r₂` embeddings `σ_i` up to conjugation are the infinite places `w` of `K`,
with `w ε = |σ_i(ε)|`, and the place `w₁` plays the role of `σ_k`. -/
@[book "lem:unth-one-large"]
theorem exists_unit_large (h : 0 < Units.rank K) (w₁ : InfinitePlace K) :
    ∃ u : (𝓞 K)ˣ, (∀ w : InfinitePlace K, w ≠ w₁ → w (u : K) < 1) ∧ 1 < w₁ (u : K) := by
  classical
  obtain ⟨u, hu⟩ := dirichletUnitTheorem.exists_unit K w₁
  have hcard : 1 < Fintype.card (InfinitePlace K) := by
    rw [Units.rank] at h
    omega
  obtain ⟨w₂, hw₂⟩ := Fintype.exists_ne_of_one_lt_card hcard w₁
  have hpos : ∀ w : InfinitePlace K, 0 < w (u : K) := fun w => Units.pos_at_place u w
  refine ⟨u, fun w hw => (Real.log_neg_iff (hpos w)).mp (hu w hw), ?_⟩
  have hsum := Units.sum_mult_mul_log u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₁)] at hsum
  have hneg : ∑ w ∈ Finset.univ.erase w₁, (w.mult : ℝ) * Real.log (w (u : K)) < 0 := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ.erase w₁)
      (f := fun w : InfinitePlace K => (w.mult : ℝ) * Real.log (w (u : K))) (g := fun _ => 0)
      ⟨w₂, Finset.mem_erase.mpr ⟨hw₂, Finset.mem_univ _⟩⟩
      (fun w hw => mul_neg_of_pos_of_neg (by exact_mod_cast mult_pos)
        (hu w (Finset.ne_of_mem_erase hw)))
    rwa [Finset.sum_const_zero] at this
  have hm : (0 : ℝ) < w₁.mult := by exact_mod_cast mult_pos
  have hlog : 0 < Real.log (w₁ (u : K)) :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < w₁.mult * Real.log (w₁ (u : K))) hm.le
  exact (Real.log_pos_iff (hpos w₁).le).mp hlog

/-- The map `(ζ, k) ↦ ζ ε₁^{k₁} ⋯ ε_r^{k_r}` for the fundamental system `fundSystem K` of
Mathlib, as a group homomorphism. -/
noncomputable def unitsHomBook :
    torsion K × Multiplicative (Fin (Units.rank K) → ℤ) →* (𝓞 K)ˣ where
  toFun p := (p.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (Multiplicative.toAdd p.2 i)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, Subgroup.coe_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- The isomorphism `μ_K × ℤ^r ≃ 𝓞_K^×` given by `unitsHomBook`. -/
noncomputable def unitsEquivBook :
    torsion K × Multiplicative (Fin (Units.rank K) → ℤ) ≃* (𝓞 K)ˣ :=
  MulEquiv.ofBijective (unitsHomBook K)
    ⟨fun a b hab => by
      have h1 := (exist_unique_eq_mul_prod K (unitsHomBook K a)).unique
        (y₁ := (a.1, Multiplicative.toAdd a.2)) (y₂ := (b.1, Multiplicative.toAdd b.2)) rfl hab
      exact Prod.ext (congrArg Prod.fst h1)
        (Multiplicative.toAdd.injective (congrArg Prod.snd h1)),
    fun x => by
      obtain ⟨⟨ζ, e⟩, h, -⟩ := exist_unique_eq_mul_prod K x
      exact ⟨(ζ, Multiplicative.ofAdd e), h.symm⟩⟩

open scoped Classical in
/-- **Dirichlet's unit theorem.** Let $K$ be a number field of signature $(r_1, r_2)$ and
$r = r_1 + r_2 - 1$. Then $\Lambda_K = \operatorname{Log}_K(\mathcal{O}_K^{\times})$ is
generated by a basis of the real vector space $H$. So it is free of rank $r$, and
$\mathcal{O}_K^{\times} \cong \mu_K \times \mathbb{Z}^r$.

In Lean: `IsZLattice ℝ (unitLattice K)` says that `Λ_K` is discrete and spans the space, so a
basis of `Λ_K` over `ℤ` is a basis of the space over `ℝ`. The group `ℤ^r` is written
multiplicatively, and `Units.rank K` is `r`. -/
@[book "thm:unth-dirichlet"]
theorem dirichlet_unit_theorem :
    IsZLattice ℝ (unitLattice K) ∧
      Module.finrank ℤ (unitLattice K) = nrRealPlaces K + nrComplexPlaces K - 1 ∧
      Units.rank K = nrRealPlaces K + nrComplexPlaces K - 1 ∧
      Nonempty ((𝓞 K)ˣ ≃* torsion K × Multiplicative (Fin (Units.rank K) → ℤ)) := by
  have hr : Units.rank K = nrRealPlaces K + nrComplexPlaces K - 1 := by
    rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact ⟨inferInstance, (unitLattice_rank K).trans hr, hr, ⟨(unitsEquivBook K).symm⟩⟩

/-- **Fundamental units exist.** There are units $\varepsilon_1, \dots, \varepsilon_r$ of $K$
such that every unit $u$ of $K$ has exactly one form
$u = \zeta\,\varepsilon_1^{k_1}\cdots\varepsilon_r^{k_r}$ with $\zeta \in \mu_K$ and
$k_1, \dots, k_r \in \mathbb{Z}$. Units $\varepsilon_1, \dots, \varepsilon_r$ have this
property exactly when $\operatorname{Log}_K(\varepsilon_1), \dots,
\operatorname{Log}_K(\varepsilon_r)$ generate $\Lambda_K$.

In Lean: the units are Mathlib's `fundSystem K`. Partial: the second sentence, which
characterizes the systems of fundamental units, is left out. -/
@[book "cor:unth-fundamental"]
theorem exists_fundamental_units :
    ∃ ε : Fin (Units.rank K) → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ,
      ∃! ζk : torsion K × (Fin (Units.rank K) → ℤ), u = ζk.1 * ∏ i, ε i ^ ζk.2 i :=
  ⟨fundSystem K, exist_unique_eq_mul_prod K⟩

open scoped Classical in
/-- **One number for all systems.** Let $r \geq 1$, let $\varepsilon_1, \dots, \varepsilon_r$
be units of $K$, and let $M$ be the $r \times (r + 1)$ matrix with the rows
$\operatorname{Log}_K(\varepsilon_1), \dots, \operatorname{Log}_K(\varepsilon_r)$.
1. If we delete one column of $M$, the absolute value of the determinant of the remaining
$r \times r$ matrix does not depend on the column.
2. For a system of fundamental units this number is positive, and it is the same for all
systems.
3. It is $1/\sqrt{r+1}$ times the volume of the cell of $\operatorname{Log}_K(\varepsilon_1),
\dots, \operatorname{Log}_K(\varepsilon_r)$ in the Euclidean space $H$.

In Lean: deleting the column of the place `w'` leaves a square matrix indexed by the places
`w ≠ w'`, with the rows indexed through a bijection `e`. Part 2 says that `regulator K` is
positive and equals `regOfFamily u` for every family `u` that generates the units together with
`μ_K`, and `regOfFamily u` is the number of part 1 by `regOfFamily_eq_det`. Partial: part 3 is
left out. -/
@[book "prop:unth-regulator"]
theorem regulator_independent (u : Fin (Units.rank K) → (𝓞 K)ˣ) :
    (∀ (w₁ w₂ : InfinitePlace K) (e₁ : {w // w ≠ w₁} ≃ Fin (Units.rank K))
        (e₂ : {w // w ≠ w₂} ≃ Fin (Units.rank K)),
        |(Matrix.of fun i w : {w // w ≠ w₁} ↦
            (mult w.val : ℝ) * Real.log (w.val (u (e₁ i) : K))).det| =
          |(Matrix.of fun i w : {w // w ≠ w₂} ↦
            (mult w.val : ℝ) * Real.log (w.val (u (e₂ i) : K))).det|) ∧
      0 < regulator K ∧
      (Subgroup.closure (Set.range u) ⊔ torsion K = ⊤ → regOfFamily u = regulator K) := by
  refine ⟨fun w₁ w₂ e₁ e₂ => ?_, regulator_pos K, fun h => ?_⟩
  · rw [← regOfFamily_eq_det u w₁ e₁, ← regOfFamily_eq_det u w₂ e₂]
  · have := regOfFamily_div_regulator u
    rw [h, Subgroup.index_top, Nat.cast_one] at this
    exact (div_eq_one_iff_eq (regulator_ne_zero K)).mp this

/-- **Regulator.** The regulator of a number field $K$, written $R_K$, is the number of part 2
of the proposition on the regulator for a system of fundamental units. For $r = 0$ we put
$R_K = 1$.

In Lean: `NumberField.Units.regulator K`, the covolume of `unitLattice K`. The theorem
`regulatorBook_eq` shows that it is the number for the fundamental system `fundSystem K`.
Partial: the convention `R_K = 1` for `r = 0` is not checked here. -/
@[book "def:unth-regulator"]
noncomputable abbrev regulatorBook : ℝ :=
  regulator K

theorem regulatorBook_eq : regulatorBook K = regOfFamily (fundSystem K) :=
  regulator_eq_regOfFamily_fundSystem K

open scoped Classical in
/-- **The determinant of a system of units.** Input: a monic irreducible polynomial $f$ of
$\mathbb{Z}[x]$ with a root $a$, and $r$ units of $\mathbb{Q}(a)$ as polynomials in $a$. Output:
the absolute value of the determinant of the proposition on the regulator as a floating point
number. It is $R_K$ when the units are fundamental, and $0$ up to rounding when they are
dependent.

In Lean: the units are given as units of `𝓞 K`, the deleted column is the one of the place
`w'`, and the value is an exact real number. The theorem `regulatorOfUnitsBook_spec` shows that
it is `regOfFamily u`, that it is `R_K` for a system that generates the units together with
`μ_K`, and that it is `0` when the vectors `Log_K(ε_i)` are dependent. Partial: the floating
point evaluation is left out. -/
@[book "alg:unth-regulator"]
noncomputable def regulatorOfUnitsBook (u : Fin (Units.rank K) → (𝓞 K)ˣ) (w' : InfinitePlace K)
    (e : {w // w ≠ w'} ≃ Fin (Units.rank K)) : ℝ :=
  |(Matrix.of fun i w : {w // w ≠ w'} ↦ (mult w.val : ℝ) * Real.log (w.val (u (e i) : K))).det|

theorem regulatorOfUnitsBook_spec (u : Fin (Units.rank K) → (𝓞 K)ˣ) (w' : InfinitePlace K)
    (e : {w // w ≠ w'} ≃ Fin (Units.rank K)) :
    regulatorOfUnitsBook K u w' e = regOfFamily u ∧
      (Subgroup.closure (Set.range u) ⊔ torsion K = ⊤ →
        regulatorOfUnitsBook K u w' e = regulator K) ∧
      (¬ IsMaxRank u → regulatorOfUnitsBook K u w' e = 0) := by
  have h : regulatorOfUnitsBook K u w' e = regOfFamily u := (regOfFamily_eq_det u w' e).symm
  refine ⟨h, fun hu => h.trans ((regulator_independent K u).2.2 hu), fun hu => ?_⟩
  rw [h, regOfFamily_eq_zero hu]

/-- **S-unit.** An S-unit of $K$ is a unit of the ring $\mathcal{O}_{K,S}$. That is an element
$u \in K^{\times}$ with $v_{\mathfrak{p}}(u) = 0$ for every prime $\mathfrak{p} \notin S$. The
group of the S-units is written $\mathcal{O}_{K,S}^{\times}$.

In Lean: `S.unit K`, for a set `S` of nonzero primes of `𝓞 K`. Mathlib's valuations are
multiplicative, so `v_𝔭(u) = 0` reads `𝔭.valuation K u = 1`. The theorem `sUnitsBook_spec`
shows this description and the isomorphism with the units of `sIntegersBook K S`. -/
@[book "def:unth-s-unit"]
noncomputable abbrev sUnitsBook (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  S.unit K

theorem sUnitsBook_spec (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (∀ u : Kˣ, u ∈ sUnitsBook K S ↔ ∀ v ∉ S, v.valuation K (u : K) = 1) ∧
      Nonempty (sUnitsBook K S ≃* (sIntegersBook K S)ˣ) :=
  ⟨fun _ => Iff.rfl, ⟨S.unitEquivUnitsInteger K⟩⟩

/-- **CM field.** A CM field is a number field $K$ that has no real embedding and is an
extension of degree $2$ of a totally real field $K^+$.

In Lean: `NumberField.IsCMField K`, which asks that `K` be totally complex and of degree `2`
over its largest totally real subfield `K⁺`. -/
@[book "def:unth-cm"]
abbrev IsCMFieldBook : Prop :=
  IsCMField K

/-- **Units of a CM field.** Let $K$ be a CM field, and let $E = \mathcal{O}_K^{\times}$ and
$E^+ = \mathcal{O}_{K^+}^{\times}$.
1. For every $u \in E$ the quotient $u/\bar u$ is a root of unity.
2. The index $[E : \mu_KE^+]$ is $1$ or $2$. It is $2$ exactly when $u/\bar u$ is not a square
in $\mu_K$ for some $u \in E$.

In Lean: `ū` is `IsCMField.unitsComplexConj K u`, and the index `[E : μ_K E⁺]` is
`IsCMField.indexRealUnits K`, the index of `realUnits K ⊔ torsion K`. Partial: the criterion
for the index `2` is Mathlib's form, that `u/ū` generates `μ_K` for some `u`, and not the form
with squares. -/
@[book "prop:unth-cm"]
theorem units_of_isCMField [IsCMField K] :
    (∀ u : (𝓞 K)ˣ, u * (IsCMField.unitsComplexConj K u)⁻¹ ∈ torsion K) ∧
      (IsCMField.indexRealUnits K = 1 ∨ IsCMField.indexRealUnits K = 2) ∧
      (IsCMField.indexRealUnits K = 2 ↔
        ∃ u : (𝓞 K)ˣ, Subgroup.zpowers (IsCMField.unitsMulComplexConjInv K u) = ⊤) :=
  ⟨fun u => (IsCMField.unitsMulComplexConjInv K u).2, IsCMField.indexRealUnits_eq_one_or_two K,
    IsCMField.indexRealUnits_eq_two_iff K⟩

end Math3.T2
