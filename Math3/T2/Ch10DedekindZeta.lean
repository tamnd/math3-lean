/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Math3.T2.Ch08Quadratic
import Math3.Core

/-!
# The Dedekind zeta function

This file states the chapter on the Dedekind zeta function. A Dirichlet series whose partial
sums of coefficients grow like `c m` has a pole at `s = 1` with residue `c`. Counting lattice
points in a large body and the cone of the units gives the number of ideals of norm at most
`X`, which grows like `κ_K X`. So `ζ_K` has a simple pole at `s = 1`, and its residue is given
by the analytic class number formula. The characters of a finite abelian group give the
Dirichlet L-functions, which do not vanish at `s = 1`, and this gives Dirichlet's theorem on
primes in arithmetic progressions. The Dirichlet density measures a set of primes.

Not stated here: the convergence of a Dirichlet series on a half plane from bounds on its
partial sums (it needs Abel summation; Mathlib bounds sums of norms only), the algorithm that
counts ideals (its spec is the count with the error term), the Euler product of `ζ_K` (not in
Mathlib; the proof over prime ideals is long), the factorization of the zeta function of
`ℚ(ζ_m)` into L-functions (it needs the Euler product and the splitting law), the factorization
for quadratic fields (it depends on the Euler product), the value `G_d(k) = χ_d(k) √d` of the
Gauss sum for a fundamental discriminant (the sign of the quadratic Gauss sum is not in
Mathlib), the finite class number formula and its algorithm (they depend on the last two
results), the passage from natural density to Dirichlet density (Mathlib has no natural density
of primes), the sum over the primes of degree one, the density of the primes that split
completely and Bauer's corollary (they need the Euler product), the functional equation of
`ζ_K` (Hecke's theta function argument is not in Mathlib), and the theorem of Brauer and
Siegel (not in Mathlib). Within the stated results the following parts are left out: the
error terms of the lattice point count and of the ideal count, the holomorphic and meromorphic
continuations to the left of `s = 1` (only the limit of `(s - 1) f(s)` as `s → 1` from the
right is stated), the product formula of part 4 of the lemma on characters, and the asymptotic
of `∑ p⁻ˢ` over the primes `p ≡ a (mod m)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Filter NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding
open MeasureTheory
open scoped Topology Real Pointwise NNReal ENNReal nonZeroDivisors

namespace Math3.T2

/-- **Dirichlet series.** A Dirichlet series is a series of the form
$$ f(s) = \sum_{m=1}^{\infty} \frac{a_m}{m^s}, \qquad m^s = e^{s\log m} , $$
with complex coefficients $a_m$ and a complex variable $s$.

In Lean: Mathlib's `LSeries a s` for `a : ℕ → ℂ` and `s : ℂ`. The value `a 0` is not used,
and the sum is `0` where the series does not converge. -/
@[book "def:dzet-dirichlet-series"]
noncomputable abbrev dirichletSeriesBook (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  LSeries a s

theorem dirichletSeriesBook_eq (a : ℕ → ℂ) (s : ℂ) :
    dirichletSeriesBook a s = ∑' m, LSeries.term a s m :=
  rfl

/-- **The mean of the coefficients is the residue.** Let $\sum a_mm^{-s}$ be a Dirichlet series
and $A(m) = a_1 + \dots + a_m$. Suppose that there are a complex number $c$ and real numbers
$C$ and $b$ with $0 \leq b < 1$ and
$$ \lvert A(m) - cm \rvert \leq Cm^b \qquad \text{for all } m \geq 1 . $$
Then the series converges for $\operatorname{Re} s > 1$ to a holomorphic function $f$, and
$$ f(s) - \frac{c}{s - 1} $$
extends to a holomorphic function on the half plane $\operatorname{Re} s > b$. So for
$c \neq 0$ the function $f$ has a simple pole at $s = 1$ with residue $c$, and for $c = 0$ it
is holomorphic at $s = 1$.

In Lean: if `A(m)/m → c` and the series converges for real `s > 1`, then `(s - 1) f(s) → c`
as `s → 1` from the right along the real axis. Partial: the bound on `A(m) - cm` is replaced
by the weaker `A(m)/m → c`, the convergence for `Re s > 1` is assumed for real `s` and not
proved, and the holomorphic continuation to `Re s > b` is left out. -/
@[book "thm:dzet-tauberian-easy"]
theorem tauberian_easy {a : ℕ → ℂ} {c : ℂ}
    (hlim : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, a k) / m) atTop (𝓝 c))
    (hS : ∀ s : ℝ, 1 < s → LSeriesSummable a s) :
    Tendsto (fun s : ℝ ↦ (s - 1) * dirichletSeriesBook a s) (𝓝[>] 1) (𝓝 c) :=
  LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div hlim hS

/-- **Lipschitz boundary.** A bounded set $D \subset \mathbb{R}^n$ has a Lipschitz boundary if
finitely many maps $\varphi_1, \dots, \varphi_J \colon [0,1]^{n-1} \to \mathbb{R}^n$ have
images that together contain the boundary $\partial D$. The maps must be Lipschitz maps: there
is a constant $L$ with $\lVert \varphi_j(x) - \varphi_j(y) \rVert \leq L\lVert x - y \rVert$
for all $j$ and all $x, y$.

In Lean: `ℝⁿ` is `Fin n → ℝ` with the sup norm, which gives the same Lipschitz maps as the
Euclidean norm, and the cube is `Set.Icc 0 1`. The boundary is the `frontier`. -/
@[book "def:dzet-lipschitz-boundary"]
def LipschitzBoundaryBook {n : ℕ} (D : Set (Fin n → ℝ)) : Prop :=
  Bornology.IsBounded D ∧ ∃ (J : ℕ) (φ : Fin J → (Fin (n - 1) → ℝ) → Fin n → ℝ) (L : ℝ≥0),
    (∀ j, LipschitzWith L (φ j)) ∧ frontier D ⊆ ⋃ j, φ j '' Set.Icc 0 1

/-- The boundary of a set with a Lipschitz boundary has volume `0`: it lies in finitely many
Lipschitz images of a cube of dimension `n - 1`, so its Hausdorff dimension is below `n`. -/
theorem LipschitzBoundaryBook.volume_frontier {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : LipschitzBoundaryBook D) : volume (frontier D) = 0 := by
  obtain ⟨-, J, φ, L, hφ, hsub⟩ := hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases D.eq_empty_or_nonempty with h | h
    · simp [h]
    · simp [h.eq_univ]
  · have hdim : dimH (frontier D) < ((n : ℝ≥0) : ℝ≥0∞) := by
      calc dimH (frontier D) ≤ dimH (⋃ j, φ j '' Set.Icc 0 1) := dimH_mono hsub
        _ = ⨆ j, dimH (φ j '' Set.Icc 0 1) := dimH_iUnion _
        _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) := iSup_le fun j => ((hφ j).dimH_image_le _).trans
              ((dimH_mono (Set.subset_univ _)).trans (Real.dimH_univ_pi_fin (n - 1)).le)
        _ < ((n : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast Nat.sub_lt hn one_pos
    have h := hausdorffMeasure_of_dimH_lt hdim
    rw [← MeasureTheory.hausdorffMeasure_pi_real]
    simpa using h

/-- **Lattice points in a large body.** Let $D \subset \mathbb{R}^n$ be a bounded set with a
Lipschitz boundary, and let $\Lambda$ be a lattice in $\mathbb{R}^n$. Then there is a constant
$C$ such that for all real $t \geq 1$
$$ \left\lvert \#(\Lambda \cap tD) - \frac{v(D)}{\operatorname{covol}(\Lambda)}\,t^n
\right\rvert \leq C\,t^{n-1} . $$

In Lean: for a measurable `D` with a Lipschitz boundary and a lattice `L`, the number of points
of `D ∩ k⁻¹ L`, which for `k > 0` are in bijection with the points of `L ∩ k D`, divided by
`kⁿ` tends to `v(D) / covol(L)`. Partial: `t` runs through the natural numbers, only the limit
is stated and the error term `C tⁿ⁻¹` is left out, and `D` is assumed measurable. -/
@[book "thm:dzet-lattice-count"]
theorem lattice_count {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L]
    [IsZLattice ℝ L] {D : Set (Fin n → ℝ)} (hD : LipschitzBoundaryBook D)
    (hm : MeasurableSet D) :
    Tendsto (fun k : ℕ ↦ (Nat.card (D ∩ (k : ℝ)⁻¹ • L : Set (Fin n → ℝ)) : ℝ) / (k : ℝ) ^ n)
      atTop (𝓝 (volume.real D / ZLattice.covolume L)) := by
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, Module.finrank_fin_fun]
  have h := ZLattice.covolume.tendsto_card_div_pow L
    ((Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hc)) hD.1 hm
    hD.volume_frontier
  rwa [Fintype.card_fin] at h

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- **A cone for the units.**
1. If $\mathcal{N}(x) \neq 0$, then $ux \in F$ for exactly $w_K$ units
$u \in \mathcal{O}_K^{\times}$.
2. For $t > 0$ we have $tF = F$.
3. The set $F_1 = \{ x \in F : \mathcal{N}(x) \leq 1 \}$ is bounded and has a Lipschitz
boundary, and its volume is
$$ v(F_1) = 2^{r_1}\pi^{r_2}R_K . $$

In Lean: `F` is Mathlib's `fundamentalCone K` in the mixed space, `𝒩` is
`mixedEmbedding.norm`, `w_K` is `torsionOrder K`, and `F₁` is `normLeOne K`. Partial: in part
3 the Lipschitz boundary is replaced by the fact that the boundary of `F₁` has volume `0`,
which is what the lattice point count uses. -/
@[book "lem:dzet-cone"]
theorem cone_units :
    (∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      Nat.card {u : (𝓞 K)ˣ // u • x ∈ fundamentalCone K} = torsionOrder K) ∧
    (∀ t : ℝ, 0 < t → t • fundamentalCone K = fundamentalCone K) ∧
    (Bornology.IsBounded (fundamentalCone.normLeOne K) ∧
      volume (frontier (fundamentalCone.normLeOne K)) = 0 ∧
      volume (fundamentalCone.normLeOne K) =
        2 ^ nrRealPlaces K * NNReal.pi ^ nrComplexPlaces K * .ofReal (regulator K)) := by
  refine ⟨fun x hx => ?_, fun t ht => ?_, fundamentalCone.isBounded_normLeOne K,
    fundamentalCone.volume_frontier_normLeOne K, fundamentalCone.volume_normLeOne K⟩
  · obtain ⟨u₀, hu₀⟩ := fundamentalCone.exists_unit_smul_mem hx
    have key : ∀ u : (𝓞 K)ˣ, u • x ∈ fundamentalCone K ↔ u * u₀⁻¹ ∈ torsion K := by
      intro u
      rw [← fundamentalCone.unit_smul_mem_iff_mem_torsion hu₀, smul_smul, inv_mul_cancel_right]
    exact Nat.card_congr ((Equiv.mulRight u₀⁻¹).subtypeEquiv key)
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',
      fundamentalCone.smul_mem_iff_mem (inv_ne_zero ht.ne')]

/-- **Ideal counting function.** For a number field $K$ and a real number $X > 0$ let $I_K(X)$
be the number of nonzero ideals $\mathfrak{a}$ of $\mathcal{O}_K$ with
$\operatorname{N}\mathfrak{a} \leq X$. The function $I_K$ is the **ideal counting function**
of $K$. For an ideal class $C$ let $I_C(X)$ be the number of those that lie in $C$.

In Lean: `idealCountBook K X` is `I_K(X)`, counted over `(Ideal (𝓞 K))⁰` with
`Ideal.absNorm`, and `idealClassCountBook K C X` is `I_C(X)`. -/
@[book "def:dzet-counting-function"]
noncomputable def idealCountBook (X : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X}

/-- The number `I_C(X)` of nonzero ideals of norm at most `X` in the ideal class `C`. -/
noncomputable def idealClassCountBook (C : ClassGroup (𝓞 K)) (X : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C}

/-- The constant `κ_K = 2^{r₁} (2π)^{r₂} R_K / (w_K √|d_K|)`. -/
noncomputable abbrev kappaBook : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |discr K|)

/-- **The number of ideals.** Let $K$ be a number field of degree $n$. There is a constant $A$
such that for each ideal class $C$ of $K$ and all $X \geq 1$
$$ \lvert I_C(X) - \kappa_KX \rvert \leq A\,X^{1 - 1/n} . $$
So $\lvert I_K(X) - h_K\kappa_KX \rvert \leq h_KA\,X^{1-1/n}$.

In Lean: `I_C(X)/X → κ_K` for each class `C`, and `I_K(X)/X → h_K κ_K`, as `X → ∞`. Partial:
only the limits are stated, and the error term `A X^{1 - 1/n}` is left out. -/
@[book "thm:dzet-ideal-count"]
theorem ideal_count :
    (∀ C : ClassGroup (𝓞 K),
      Tendsto (fun X : ℝ ↦ (idealClassCountBook K C X : ℝ) / X) atTop (𝓝 (kappaBook K))) ∧
    Tendsto (fun X : ℝ ↦ (idealCountBook K X : ℝ) / X) atTop
      (𝓝 (classNumber K * kappaBook K)) := by
  refine ⟨fun C => NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop (K := K) (C := C), ?_⟩
  have hk : (classNumber K : ℝ) * kappaBook K =
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
        (torsionOrder K * Real.sqrt |discr K|) := by
    unfold kappaBook
    ring
  rw [hk]
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

/-- **Dedekind zeta function.** The Dedekind zeta function of a number field $K$ is the
Dirichlet series
$$ \zeta_K(s) = \sum_{\mathfrak{a}} \frac{1}{(\operatorname{N}\mathfrak{a})^s} =
\sum_{m=1}^{\infty} \frac{a_m}{m^s} , $$
where $\mathfrak{a}$ runs through the nonzero ideals of $\mathcal{O}_K$ and $a_m$ is the
number of ideals of norm $m$.

In Lean: Mathlib's `NumberField.dedekindZeta K s`, the L-series whose coefficient `a_m` is the
number of ideals of norm `m`. The theorem `dedekindZetaBook_eq` gives this form. -/
@[book "def:dzet-zeta"]
noncomputable abbrev dedekindZetaBook (s : ℂ) : ℂ :=
  dedekindZeta K s

theorem dedekindZetaBook_eq (s : ℂ) :
    dedekindZetaBook K s =
      LSeries (fun m ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m}) s :=
  rfl

/-- **Analytic class number formula.** Let $K$ be a number field of degree $n$ and signature
$(r_1, r_2)$. The function $\zeta_K$ extends to a meromorphic function on the half plane
$\operatorname{Re} s > 1 - \frac1n$. Its only pole there is a simple pole at $s = 1$, and
$$ \lim_{s \to 1}\,(s - 1)\zeta_K(s) =
\frac{2^{r_1}(2\pi)^{r_2}h_KR_K}{w_K\sqrt{\lvert d_K\rvert}} . $$
This is the **analytic class number formula**.

In Lean: `(s - 1) ζ_K(s)` tends to the value on the right as `s → 1` from the right along the
real axis. Partial: the meromorphic continuation to `Re s > 1 - 1/n` and the absence of other
poles there are left out. -/
@[book "thm:dzet-class-number-formula"]
theorem class_number_formula :
    Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZetaBook K s) (𝓝[>] 1)
      (𝓝 (((2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
        (torsionOrder K * Real.sqrt |discr K|) : ℝ) : ℂ)) :=
  NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K

open scoped Classical in
/-- **Characters of a finite abelian group.** Let $G$ be a finite abelian group of order $N$.
1. The group $\hat G$ has the order $N$.
2. For each $g \neq 1$ in $G$ there is a $\chi \in \hat G$ with $\chi(g) \neq 1$.
3. For $\chi \in \hat G$ the sum $\sum_{g \in G}\chi(g)$ is $N$ if $\chi = 1$, and $0$
otherwise. For $g \in G$ the sum $\sum_{\chi \in \hat G}\chi(g)$ is $N$ if $g = 1$, and $0$
otherwise.
4. If $g \in G$ has the order $f$, then
$\displaystyle\prod_{\chi \in \hat G}(1 - \chi(g)T) = (1 - T^f)^{N/f}$.

In Lean: `G` is written additively, so `g = 1` becomes `g = 0`, and `Ĝ` is `AddChar G ℂ`, whose
trivial character is `0`. Parts 1, 2 and 3 are stated. Partial: part 4 is left out. -/
@[book "lem:dzet-characters"]
theorem characters_finite_abelian (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂ) = Fintype.card G ∧
    (∀ g : G, g ≠ 0 → ∃ χ : AddChar G ℂ, χ g ≠ 1) ∧
    (∀ χ : AddChar G ℂ, ∑ g, χ g = if χ = 0 then (Fintype.card G : ℂ) else 0) ∧
    (∀ g : G, ∑ χ : AddChar G ℂ, χ g = if g = 0 then (Fintype.card G : ℂ) else 0) :=
  ⟨AddChar.card_eq, fun _ hg => AddChar.exists_apply_ne_zero.mpr hg,
    fun χ => AddChar.sum_eq_ite χ, fun g => AddChar.sum_apply_eq_ite g⟩

/-- **Dirichlet L-function.** The Dirichlet L-function of a character $\chi$ modulo $m$ is
$$ L(s, \chi) = \sum_{a=1}^{\infty} \frac{\chi(a)}{a^s} . $$

In Lean: Mathlib's `DirichletCharacter.LFunction χ s`, which is the analytic continuation of
the series; `lFunctionBook_eq_LSeries` shows that it is the series for `Re s > 1`. -/
@[book "def:dzet-l-function"]
noncomputable abbrev lFunctionBook {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ) :
    ℂ :=
  χ.LFunction s

theorem lFunctionBook_eq_LSeries {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hs : 1 < s.re) : lFunctionBook χ s = LSeries (fun a ↦ χ a) s :=
  DirichletCharacter.LFunction_eq_LSeries χ hs

/-- **L-functions do not vanish at 1.** Let $\chi \neq 1$ be a character modulo $m$. Then
$L(1, \chi) \neq 0$.

In Lean: for `m ≥ 1`, written `[NeZero m]`. -/
@[book "cor:dzet-nonvanishing"]
theorem lFunction_one_ne_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    lFunctionBook χ 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero hχ

/-- **Dirichlet's theorem on primes in progressions.** Let $m \geq 1$ and $\gcd(a, m) = 1$.
Then there is a constant $C$ with
$$ \left\lvert \sum_{p \equiv a \, (m)} \frac{1}{p^s} - \frac{1}{\varphi(m)}\log\frac{1}{s - 1}
\right\rvert \leq C \qquad \text{for } 1 < s < 2 . $$
So there are infinitely many primes $p \equiv a \pmod m$.

In Lean: the set of primes `p` with `p ≡ a [ZMOD m]` is infinite. Partial: the bound on the sum
of `p⁻ˢ` is left out. -/
@[book "thm:dzet-dirichlet"]
theorem dirichlet_primes {m : ℕ} (hm : 1 ≤ m) {a : ℤ} (ha : Int.gcd a m = 1) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ≡ a [ZMOD m]}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨p, hpn, hp, h⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (q := m) (a := a)
    (by omega) (Int.isCoprime_iff_gcd_eq_one.mpr ha)
  exact ⟨p, ⟨hp, h⟩, hpn⟩

/-- **Dirichlet density.** A set $A$ of primes has the Dirichlet density $\delta$ if
$$ \lim_{s \to 1,\ s > 1}\ \frac{\sum_{p \in A}p^{-s}}{\log\frac{1}{s-1}} = \delta . $$

In Lean: `A` is a set of `Nat.Primes`, the sum is a `tsum`, and the limit is taken as `s → 1`
from the right along the real axis. -/
@[book "def:dzet-density"]
def HasDirichletDensityBook (A : Set Nat.Primes) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ ↦ (∑' p : A, (((p : Nat.Primes) : ℕ) : ℝ) ^ (-s)) / Real.log (1 / (s - 1)))
    (𝓝[>] 1) (𝓝 δ)

end Math3.T2
