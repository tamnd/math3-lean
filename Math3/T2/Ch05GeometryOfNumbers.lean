/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Math3.T2.Ch04Ramification
import Math3.Core

/-!
# Minkowski's geometry of numbers

This file states the chapter on the geometry of numbers. A lattice in `ℝⁿ` is the `ℤ` span of
a basis, and its covolume is the absolute value of the determinant of the basis. The lattices
are the discrete subgroups that span the space. Blichfeldt's lemma and Minkowski's convex body
theorem give lattice points in large sets, with sums of two and four squares as first uses.
The canonical embedding sends the ideals of a number field to lattices of known covolume, a
box and the body `B_{r₁,r₂}(t)` give small elements in each ideal, and the Minkowski bound
`M_K` follows. A reduced basis of a plane lattice starts with a shortest vector. The last part
gives the lower bound for the discriminant and Hermite's theorem.

The lattice results are stated for a lattice in any finite dimensional real normed space `E`
with any Haar measure `μ`, which contains `ℝⁿ` with its volume as a special case. Volumes in
Lean take values in `[0, ∞]`, so the covolume enters through `ENNReal.ofReal`.

Not stated here: the change of basis of a lattice by a unimodular matrix and the index formula
for sublattices (Mathlib has neither, and each needs an integer inverse matrix argument), the
theorem on linear forms and its corollary on simultaneous approximation (Mathlib does not
package the volume of a box under a linear map with the compact limit argument), and the
algorithm for short vectors, which starts from the Hermite normal form of an ideal. Within the
stated results the following parts are left out: the subgroups of rank `r < n` and the converse
in the theorem on discrete subgroups, the compact case of Blichfeldt's lemma, the real and
imaginary parts in the canonical embedding (the complex places keep a coordinate in `ℂ`), the
non strict bound in the box proposition, part 2 on the product of the coordinates in the lemma
on `B_{r₁,r₂}(t)`, and the second lower bound `π^n / 4` for the discriminant.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Module NumberField MeasureTheory
open scoped Real nonZeroDivisors

namespace Math3.T2

section Lattices

/-- Let $v_1, \dots, v_n$ be a basis of the vector space $\mathbb{R}^n$, $n \geq 1$. The set
$\Lambda = \mathbb{Z}v_1 + \dots + \mathbb{Z}v_n$ is a **Euclidean lattice**, or for short a
lattice in $\mathbb{R}^n$. The vectors $v_1, \dots, v_n$ are a basis of the lattice $\Lambda$.

In Lean: the `ℤ` span of the range of a basis `v` of `Fin n → ℝ`. The theorem
`latticeBook_isZLattice` shows that it is discrete and spans the space, that is, a lattice in
the sense of `IsZLattice`. -/
@[book "def:geon-lattice"]
noncomputable abbrev latticeBook {n : ℕ} (v : Basis (Fin n) ℝ (Fin n → ℝ)) :
    Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (Set.range v)

theorem latticeBook_isZLattice {n : ℕ} (v : Basis (Fin n) ℝ (Fin n → ℝ)) :
    DiscreteTopology (latticeBook v) ∧ IsZLattice ℝ (latticeBook v) :=
  ⟨inferInstance, inferInstance⟩

/-- The **covolume of a lattice** $\Lambda = B\mathbb{Z}^n$ is
$\operatorname{covol}(\Lambda) = \lvert\det B\rvert$.

In Lean: `ZLattice.covolume L`, the volume of a fundamental domain of `L`. The theorem
`covolumeBook_eq_det` shows that it is the absolute value of the determinant of a basis. -/
@[book "def:geon-covolume"]
noncomputable abbrev covolumeBook {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℝ)) : ℝ :=
  ZLattice.covolume L

theorem covolumeBook_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    covolumeBook L = |(Matrix.of ((↑) ∘ b)).det| :=
  ZLattice.covolume_eq_det L b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subgroup $\Gamma$ of $\mathbb{R}^n$ is discrete if and only if
$\Gamma = \mathbb{Z}v_1 + \dots + \mathbb{Z}v_r$ for linearly independent vectors
$v_1, \dots, v_r$ with $0 \leq r \leq n$. So the lattices in $\mathbb{R}^n$ are the discrete
subgroups that span $\mathbb{R}^n$.

In Lean: a discrete subgroup `L` that spans `E` (the class `IsZLattice`) is the `ℤ` span of a
basis of `E`. Partial: the subgroups of rank `r < n` and the converse are left out. -/
theorem exists_basis_of_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, L = Submodule.span ℤ (Set.range b) := by
  let bz : Basis (Fin (finrank ℝ E)) ℤ L := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  exact ⟨Basis.ofZLatticeBasis ℝ L bz, (Basis.ofZLatticeBasis_span ℝ L bz).symm⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- A lattice has a fundamental domain whose measure is the covolume. -/
theorem exists_fundamentalDomain_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ F : Set E, IsAddFundamentalDomain L F μ ∧
      μ F = ENNReal.ofReal (ZLattice.covolume L μ) := by
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b μ
  refine ⟨_, hF, ?_⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF, measureReal_def,
    ENNReal.ofReal_toReal]
  exact ((ZSpan.fundamentalDomain_isBounded _).measure_lt_top).ne

/-- **Blichfeldt's lemma.** Let $\Lambda$ be a lattice in $\mathbb{R}^n$, and let
$S \subseteq \mathbb{R}^n$ be a set that has a volume. Suppose that

1. $v(S) > \operatorname{covol}(\Lambda)$, or
2. $S$ is compact and $v(S) \geq \operatorname{covol}(\Lambda)$.

Then $S$ contains two different points $x$ and $y$ with $x - y \in \Lambda$.

In Lean: case 1, for a null measurable set `S` of measure larger than the covolume.

Partial: The compact case 2 is left out. -/
@[book "lem:geon-blichfeldt"]
theorem blichfeldt (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S : Set E} (hS : NullMeasurableSet S μ)
    (h : ENNReal.ofReal (ZLattice.covolume L μ) < μ S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x - y ∈ L := by
  obtain ⟨F, hF, hμ⟩ := exists_fundamentalDomain_covolume L μ
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  obtain ⟨a, b, hab, hd⟩ :=
    exists_pair_mem_lattice_not_disjoint_vadd hF hS (by rw [hμ]; exact h)
  obtain ⟨z, hza, hzb⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hza
  obtain ⟨y, hy, hxy⟩ := Set.mem_vadd_set.mp hzb
  have hxy' : (b : E) + y = a + x := hxy
  have h' : y - x = (a : E) - b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm y]
    exact hxy'
  refine ⟨y, hy, x, hx, fun hyx => hab (Subtype.ext ?_), by rw [h']; exact sub_mem a.2 b.2⟩
  rw [← sub_eq_zero, ← h', hyx, sub_self]

/-- **Minkowski's convex body theorem.** Let $\Lambda$ be a lattice in $\mathbb{R}^n$, and let
$C \subseteq \mathbb{R}^n$ be bounded, convex and symmetric with
$v(C) > 2^n\operatorname{covol}(\Lambda)$. Then $C$ contains a point of $\Lambda$ other than
$0$.

In Lean: the hypothesis that `C` is bounded is dropped. -/
@[book "thm:geon-minkowski"]
theorem minkowski (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [μ.IsAddHaarMeasure] {C : Set E} (h_symm : ∀ x ∈ C, -x ∈ C) (h_conv : Convex ℝ C)
    (h : ENNReal.ofReal (ZLattice.covolume L μ) * 2 ^ finrank ℝ E < μ C) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ C := by
  obtain ⟨F, hF, hμ⟩ := exists_fundamentalDomain_covolume L μ
  have : Countable L.toAddSubgroup := by
    change Countable L
    infer_instance
  obtain ⟨⟨x, hx⟩, h0, hxC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := L.toAddSubgroup) hF h_symm h_conv (by rw [hμ]; exact h)
  exact ⟨x, hx, fun h' => h0 (Subtype.ext h'), hxC⟩

/-- If $C$ is compact, convex and symmetric, then $v(C) \geq 2^n\operatorname{covol}(\Lambda)$
is sufficient in Minkowski's convex body theorem.

In Lean: the space `E` is assumed nontrivial, which is the book's `n ≥ 1`. -/
@[book "cor:geon-compact"]
theorem minkowski_of_isCompact [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] {C : Set E}
    (h_symm : ∀ x ∈ C, -x ∈ C) (h_conv : Convex ℝ C) (h_cpt : IsCompact C)
    (h : ENNReal.ofReal (ZLattice.covolume L μ) * 2 ^ finrank ℝ E ≤ μ C) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ C := by
  obtain ⟨F, hF, hμ⟩ := exists_fundamentalDomain_covolume L μ
  have : Countable L.toAddSubgroup := by
    change Countable L
    infer_instance
  have : DiscreteTopology L.toAddSubgroup := by
    change DiscreteTopology L
    infer_instance
  obtain ⟨⟨x, hx⟩, h0, hxC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) hF h_symm h_conv h_cpt (by rw [hμ]; exact h)
  exact ⟨x, hx, fun h' => h0 (Subtype.ext h'), hxC⟩

end Lattices

/-- 1. Every prime $p \equiv 1 \pmod 4$ is a sum of two squares.
2. Every nonnegative integer is a sum of four squares. -/
@[book "prop:geon-squares"]
theorem two_squares_four_squares :
    (∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧
      ∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  refine ⟨fun p hp h1 => ?_, Nat.sum_four_squares⟩
  have := Fact.mk hp
  exact Nat.Prime.sq_add_sq (by omega)

section NumberFields

variable (K : Type*) [Field K]

open NumberField.mixedEmbedding NumberField.InfinitePlace

/-- The **canonical embedding of a number field** $K$ is the map
$j_K \colon K \to \mathbb{R}^n$ with
$j_K(\alpha) = ( \sigma_1(\alpha), \dots, \sigma_{r_1}(\alpha), \operatorname{Re}
\sigma_{r_1+1}(\alpha), \operatorname{Im}\sigma_{r_1+1}(\alpha), \dots,
\operatorname{Re}\sigma_{r_1+r_2}(\alpha), \operatorname{Im}\sigma_{r_1+r_2}(\alpha))$.

In Lean: `mixedEmbedding K`, with values in the mixed space `ℝ^{r₁} × ℂ^{r₂}`, indexed by the real
and the complex places.

Partial: The split of a complex coordinate into its real and imaginary parts is left out. Each
complex place keeps one coordinate in `ℂ` in place of two in `ℝ²`. -/
@[book "def:geon-embedding"]
noncomputable abbrev canonicalEmbeddingBook : K →+* mixedSpace K :=
  mixedEmbedding K

variable [NumberField K]

open scoped Classical in
/-- **Ideals are lattices.** Let $\mathfrak{a}$ be a nonzero ideal of $\mathcal{O}_K$. Then
$j_K(\mathfrak{a})$ is a lattice in $\mathbb{R}^n$, and
$\operatorname{covol}(j_K(\mathfrak{a})) = 2^{-r_2}\sqrt{\lvert d_K \rvert} \cdot
\operatorname{N}\mathfrak{a}$. In particular
$\operatorname{covol}(j_K(\mathcal{O}_K)) = 2^{-r_2}\sqrt{\lvert d_K \rvert}$.

In Lean: `𝔞` is any invertible fractional ideal, which covers the nonzero integral ideals. The
covolume is taken in the mixed space with Mathlib's volume, where `ℂ` carries the Lebesgue
measure of `ℝ²`. -/
@[book "thm:geon-covolume"]
theorem idealLattice_covolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (idealLattice K I) ∧ IsZLattice ℝ (idealLattice K I) ∧
      ZLattice.covolume (idealLattice K I) =
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * (2⁻¹) ^ nrComplexPlaces K *
          Real.sqrt |discr K| ∧
      ZLattice.covolume (mixedEmbedding.integerLattice K) =
        (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |discr K| :=
  ⟨inferInstance, inferInstance, covolume_idealLattice K I, covolume_integerLattice K⟩

open scoped Classical in
/-- **An element with given bounds.** Let $\mathfrak{a}$ be a nonzero ideal of
$\mathcal{O}_K$, and let $c_1, \dots, c_{r_1+r_2}$ be positive numbers with
$\prod_{i=1}^{r_1} c_i \cdot \prod_{i=r_1+1}^{r_1+r_2} c_i^2 \geq (2/\pi)^{r_2}
\sqrt{\lvert d_K \rvert} \cdot \operatorname{N}\mathfrak{a}$. Then there is
$\alpha \in \mathfrak{a}$, $\alpha \neq 0$, with $\lvert\sigma_i(\alpha)\rvert \leq c_i$ for
$i = 1, \dots, r_1 + r_2$.

In Lean: the bounds are a function `f` on the infinite places, and the hypothesis says that the
volume of the box `convexBodyLT K f` exceeds `minkowskiBound K I`, which is `2^n` times the covolume
of the ideal.

Partial: The case of equality in the hypothesis is left out. The hypothesis has the volume of the
box in place of the product of the `cᵢ`, and with a strict hypothesis the bounds in the
conclusion are strict. -/
@[book "prop:geon-box"]
theorem exists_mem_ideal_lt (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {f : InfinitePlace K → NNReal}
    (h : minkowskiBound K I < volume (convexBodyLT K f)) :
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧ ∀ w : InfinitePlace K, w a < f w :=
  exists_ne_zero_mem_ideal_lt K I h

open scoped Classical in
/-- **The body $B_{r_1,r_2}(t)$.** Let $r_1, r_2 \geq 0$ and $n = r_1 + 2r_2 \geq 1$.

1. The body $B_{r_1,r_2}(t)$ is compact, convex and symmetric, and its volume is
$v(B_{r_1,r_2}(t)) = 2^{r_1}(\pi/2)^{r_2} t^n / n!$.
2. Every point of the body satisfies
$\lvert x_1 \cdots x_{r_1} \rvert \, \lvert z_1 \rvert^2 \cdots \lvert z_{r_2} \rvert^2 \leq
(t/n)^n$.

In Lean: `convexBodySum K t`, the points of the mixed space with `∑ |x_w| + 2 ∑ |z_w| ≤ t`, so `r₁`
and `r₂` are those of the number field `K`.

Partial: Part 2 is left out. -/
@[book "lem:geon-volume"]
theorem convexBodySum_spec (t : ℝ) :
    IsCompact (convexBodySum K t) ∧ Convex ℝ (convexBodySum K t) ∧
      (∀ x ∈ convexBodySum K t, -x ∈ convexBodySum K t) ∧
      volume (convexBodySum K t) =
        (((2 : NNReal) ^ nrRealPlaces K * (NNReal.pi / 2) ^ nrComplexPlaces K /
          (finrank ℚ K).factorial : NNReal) : ENNReal) * ENNReal.ofReal t ^ finrank ℚ K :=
  ⟨convexBodySum_compact K t, convexBodySum_convex K t,
    fun _ hx => convexBodySum_neg_mem K t hx, convexBodySum_volume K t⟩

/-- **A small element in each ideal.** Every nonzero ideal $\mathfrak{a}$ of $\mathcal{O}_K$
contains an element $\alpha \neq 0$ with
$\lvert\operatorname{N}(\alpha)\rvert \leq M_K \operatorname{N}\mathfrak{a}$, where
$M_K = (4/\pi)^{r_2} \, n!/n^n \, \sqrt{\lvert d_K \rvert}$.

In Lean: `𝔞` is any invertible fractional ideal, which covers the nonzero integral ideals, and
`M_K` is written out. -/
@[book "thm:geon-small-element"]
theorem exists_small_element (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧
      |Algebra.norm ℚ (a : K)| ≤ FractionalIdeal.absNorm I.1 * (4 / π) ^ nrComplexPlaces K *
        (finrank ℚ K).factorial / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |discr K| :=
  exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K I

/-- **The Minkowski bound.** Input: the degree $n$, the number $r_2$ and the discriminant
$d_K$. Output: $M_K$, computed as $\sqrt{\lvert d_K \rvert}$ times $i/n$ for
$i = 1, \dots, n$ (together $n!/n^n$) times $4/\pi$ for each of the $r_2$ complex pairs.

In Lean: the output as an exact real number. The theorem `minkowskiBoundBook_spec` gives the bound
of `exists_small_element` with this constant.

Partial: The floating point evaluation is left out. -/
@[book "alg:geon-bound"]
noncomputable def minkowskiBoundBook (n r₂ : ℕ) (d : ℤ) : ℝ :=
  Real.sqrt |(d : ℝ)| * (n.factorial / n ^ n) * (4 / π) ^ r₂

theorem minkowskiBoundBook_spec (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧
      |Algebra.norm ℚ (a : K)| ≤
        minkowskiBoundBook (finrank ℚ K) (nrComplexPlaces K) (discr K) *
          FractionalIdeal.absNorm I.1 := by
  obtain ⟨a, ha, h0, h⟩ := exists_small_element K I
  refine ⟨a, ha, h0, h.trans_eq ?_⟩
  rw [minkowskiBoundBook]
  ring

/-- **The discriminant is not $\pm1$.** Let $K$ be a number field of degree $n$. Then
$\lvert d_K \rvert \geq (\pi/4)^{2r_2} (n^n/n!)^2 \geq \pi^n/4$. If $K \neq \mathbb{Q}$, then
$\lvert d_K \rvert > 1$, and at least one prime is ramified in $K$.

In Lean: the first bound in the form `n^{2n} / ((4/π)^{2r₂} (n!)²) ≤ |d_K|`; `K ≠ ℚ` is
`1 < [K : ℚ]`, and a ramified prime `p` has a maximal ideal `P` above it with `e(P | p) > 1`.

Partial: The second bound `π^n / 4` is left out. -/
@[book "thm:geon-ramified-prime"]
theorem abs_discr_bounds :
    (finrank ℚ K) ^ (2 * finrank ℚ K) / ((4 / π) ^ (2 * nrComplexPlaces K) *
      (finrank ℚ K).factorial ^ 2) ≤ |discr K| ∧
    (1 < finrank ℚ K → 1 < |discr K| ∧ ∃ p : ℕ, p.Prime ∧ ∃ P : Ideal (𝓞 K), P.IsMaximal ∧
      P.LiesOver (Ideal.span {(p : ℤ)}) ∧ 1 < P.ramificationIdx ℤ) := by
  refine ⟨abs_discr_ge' K, fun h => ?_⟩
  have h2 := abs_discr_gt_two h
  refine ⟨by linarith, ?_⟩
  rw [Int.abs_eq_natAbs] at h2
  have hne : (discr K).natAbs ≠ 1 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨p, hp, (dvd_discr_iff_ramified K p hp).mp (Int.ofNat_dvd_left.mpr hdvd)⟩

end NumberFields

/-- **A reduced basis of a plane lattice.** Let $v, w$ be a basis of a lattice $\Lambda$ in
$\mathbb{C} = \mathbb{R}^2$ with $\lvert v \rvert \leq \lvert w \rvert$ and
$2\lvert\operatorname{Re}(v\bar w)\rvert \leq \lvert v \rvert^2$. Then no nonzero vector of
$\Lambda$ is shorter than $v$.

In Lean: lengths are compared through their squares `Complex.normSq`, and a nonzero vector of
the lattice is `a v + b w` with integers `a`, `b` not both zero. The hypothesis that `v` and `w`
are a basis is dropped; the inequality holds for any `v` and `w`. -/
@[book "lem:geon-reduced"]
theorem normSq_le_of_reduced {v w : ℂ} (hvw : Complex.normSq v ≤ Complex.normSq w)
    (hred : 2 * |(v * (starRingEnd ℂ) w).re| ≤ Complex.normSq v) {a b : ℤ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    Complex.normSq v ≤ Complex.normSq ((a : ℂ) * v + (b : ℂ) * w) := by
  have hexp : Complex.normSq ((a : ℂ) * v + (b : ℂ) * w) =
      (a : ℝ) ^ 2 * Complex.normSq v + 2 * a * b * (v * (starRingEnd ℂ) w).re +
        (b : ℝ) ^ 2 * Complex.normSq w := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : 1 ≤ a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · nlinarith [Int.one_le_abs ha, abs_nonneg a, sq_abs a, sq_nonneg b]
    · nlinarith [Int.one_le_abs hb, abs_nonneg b, sq_abs b, sq_nonneg a]
  have hint : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases abs_cases (a * b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hint' : (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
    exact_mod_cast hint
  have hnv : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
  have hR : |2 * (a : ℝ) * b * (v * (starRingEnd ℂ) w).re| ≤
      |(a : ℝ) * b| * Complex.normSq v := by
    rw [show 2 * (a : ℝ) * b * (v * (starRingEnd ℂ) w).re =
      ((a : ℝ) * b) * (2 * (v * (starRingEnd ℂ) w).re) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_two]
    exact hred
  have hb : (b : ℝ) ^ 2 * Complex.normSq v ≤ (b : ℝ) ^ 2 * Complex.normSq w :=
    mul_le_mul_of_nonneg_left hvw (sq_nonneg _)
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_right hint' hnv,
    neg_abs_le (2 * (a : ℝ) * b * (v * (starRingEnd ℂ) w).re)]

/-- **Hermite's theorem.** Let $X > 0$. There are only finitely many number fields
$K \subset \mathbb{C}$ with $\lvert d_K \rvert \leq X$.

In Lean: the number fields in `ℂ` are the intermediate fields of `ℂ / ℚ` of finite dimension,
and the bound is a natural number `N`, which is no loss since `|d_K|` is an integer. -/
@[book "thm:geon-hermite"]
theorem hermite (N : ℕ) :
    {F : { F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F } |
      haveI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
      |discr F| ≤ N}.Finite :=
  NumberField.finite_of_discr_bdd ℂ N

end Math3.T2
