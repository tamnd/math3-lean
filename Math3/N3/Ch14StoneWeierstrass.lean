/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.Core

/-!
# N3 Chapter 14: The Stone-Weierstrass Theorem

The statements of Chapter 14 of N3 Real Analysis. Here `K` is a compact metric space and `C(K, ℝ)`
is the space of the continuous functions on `K` with the supremum norm. Mathlib writes
`Subalgebra ℝ C(K, ℝ)` for a subalgebra that contains the constants, and `A.topologicalClosure`
for its closure. A subalgebra of the book need not contain the constants, so the statements on
subalgebras are stated for the subalgebras of Mathlib, which vanish at no point.

These statements are not stated here: the Landau kernels `lem:sw-landau-kernel` and the first part
of `thm:sw-weierstrass`, `cor:sw-trigonometric`, `cor:sw-several-variables`, `prop:sw-moments`,
`prop:sw-best-exists`, `prop:sw-vallee-poussin`, `thm:sw-equioscillation` and
`prop:sw-chebyshev-minimal`.
-/

namespace Math3.N3

open Set Polynomial
open scoped Polynomial

variable {K : Type*} [MetricSpace K] [CompactSpace K]

/-! ### The theorem of Weierstrass -/

/-- Each continuous function on `[a, b]` is a uniform limit of polynomials: for each `ε > 0` some
polynomial `p` has `|p(x) - f(x)| < ε` for all `x ∈ [a, b]`.

Partial: This is the last sentence of the theorem. The convergence of the integrals `P_n` with
Landau's kernels is left out. -/
@[book "thm:sw-weierstrass"]
theorem weierstrass (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc a b, |p.eval x - f x| < ε :=
  exists_polynomial_near_of_continuousOn a b f hf ε hε

/-! ### Algebras and lattices of functions -/

/-- A set `A ⊆ C(K)` is an algebra of functions on `K` when it is a linear subspace of `C(K)` and
`f g ∈ A` for all `f, g ∈ A`. -/
@[book "def:sw-subalgebra"]
def IsFunctionAlgebraBook (A : Set C(K, ℝ)) : Prop :=
  0 ∈ A ∧ (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) ∧ (∀ (c : ℝ), ∀ f ∈ A, c • f ∈ A) ∧
    ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A

omit [CompactSpace K] in
/-- A subalgebra of Mathlib is an algebra of functions in the sense of the book. -/
theorem subalgebra_isFunctionAlgebraBook (A : Subalgebra ℝ C(K, ℝ)) :
    IsFunctionAlgebraBook (A : Set C(K, ℝ)) :=
  ⟨A.zero_mem, fun _ hf _ hg => A.add_mem hf hg, fun c _ hf => A.smul_mem hf c,
    fun _ hf _ hg => A.mul_mem hf hg⟩

/-- If `A` is a subalgebra of `C(K)`, then its closure is a subalgebra of `C(K)`. -/
@[book "prop:sw-closure-algebra"]
theorem closure_algebra {A : Set C(K, ℝ)} (hA : IsFunctionAlgebraBook A) :
    IsFunctionAlgebraBook (closure A) := by
  obtain ⟨h0, hadd, hsmul, hmul⟩ := hA
  exact ⟨subset_closure h0, fun f hf g hg => map_mem_closure₂ continuous_add hf hg hadd,
    fun c f hf => map_mem_closure (continuous_const_smul c) hf fun g hg => hsmul c g hg,
    fun f hf g hg => map_mem_closure₂ continuous_mul hf hg hmul⟩

/-- A set `A` of functions on `K` separates points when for all `x ≠ y` in `K` some `f ∈ A` has
`f(x) ≠ f(y)`. -/
@[book "def:sw-separates-points"]
def SeparatesPointsBook (A : Set C(K, ℝ)) : Prop :=
  ∀ x y : K, x ≠ y → ∃ f ∈ A, f x ≠ f y

/-- A set `A` of functions on `K` vanishes at no point of `K` when for each `x ∈ K` some `f ∈ A`
has `f(x) ≠ 0`. -/
@[book "def:sw-separates-points"]
def VanishesAtNoPointBook (A : Set C(K, ℝ)) : Prop :=
  ∀ x : K, ∃ f ∈ A, f x ≠ 0

omit [CompactSpace K] in
/-- For a subalgebra, separating points in the sense of the book is `SeparatesPoints` of Mathlib. -/
theorem separatesPointsBook_iff (A : Subalgebra ℝ C(K, ℝ)) :
    SeparatesPointsBook (A : Set C(K, ℝ)) ↔ A.SeparatesPoints := by
  constructor
  · intro H x y h
    obtain ⟨f, hf, hne⟩ := H x y h
    exact ⟨f, ⟨f, hf, rfl⟩, hne⟩
  · intro H x y h
    obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := H h
    exact ⟨f, hf, hne⟩

omit [CompactSpace K] in
/-- A subalgebra of Mathlib contains the constant `1`, so it vanishes at no point. -/
theorem subalgebra_vanishesAtNoPointBook (A : Subalgebra ℝ C(K, ℝ)) :
    VanishesAtNoPointBook (A : Set C(K, ℝ)) :=
  fun _ => ⟨1, A.one_mem, one_ne_zero⟩

omit [CompactSpace K] in
/-- Let `A` be a subalgebra of `C(K)` that separates points and vanishes at no point. Let `x₁ ≠ x₂`
be points of `K`, and let `c₁, c₂ ∈ ℝ`. Then some `f ∈ A` has `f(x₁) = c₁` and `f(x₂) = c₂`.

Partial: Only subalgebras that contain the constant function `1` are covered. A subalgebra that
does not contain `1` and vanishes at no point is left out. -/
@[book "lem:sw-two-points"]
theorem two_points (A : Subalgebra ℝ C(K, ℝ)) (hA : SeparatesPointsBook (A : Set C(K, ℝ)))
    {x₁ x₂ : K} (hx : x₁ ≠ x₂) (c₁ c₂ : ℝ) : ∃ f ∈ A, f x₁ = c₁ ∧ f x₂ = c₂ := by
  classical
  obtain ⟨f, hf, h1, h2⟩ :=
    ((separatesPointsBook_iff A).1 hA).strongly (fun z => if z = x₁ then c₁ else c₂) x₁ x₂
  simp only [ite_true] at h1
  simp only [hx.symm, ite_false] at h2
  exact ⟨f, hf, h1, h2⟩

/-- Let `A` be a subalgebra of `C(K)`. If `f ∈ closure A`, then `|f| ∈ closure A`.

Partial: Only subalgebras that contain the constant function `1` are covered. A subalgebra that
does not contain `1` is left out. -/
@[book "prop:sw-square-root"]
theorem abs_mem_closure (A : Subalgebra ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : f ∈ A.topologicalClosure) :
    |f| ∈ A.topologicalClosure :=
  Subalgebra.topologicalClosure_minimal le_rfl A.isClosed_topologicalClosure
    (ContinuousMap.abs_mem_subalgebra_closure A.topologicalClosure ⟨f, hf⟩)

/-- A set `L ⊆ C(K)` is a lattice of functions when `max(f, g) ∈ L` and `min(f, g) ∈ L` for all
`f, g ∈ L`. -/
@[book "def:sw-lattice"]
def IsFunctionLatticeBook (L : Set C(K, ℝ)) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L ∧ f ⊓ g ∈ L

/-- Let `K` have at least two points, and let `L ⊆ C(K)` be a lattice of functions. Suppose that
for all `x ≠ y` in `K` and all `a, b ∈ ℝ` some `h ∈ L` has `h(x) = a` and `h(y) = b`. Then `L` is
dense in `C(K)`. -/
@[book "thm:sw-lattice"]
theorem lattice_dense [Nontrivial K] {L : Set C(K, ℝ)} (hL : IsFunctionLatticeBook L)
    (H : ∀ x y : K, x ≠ y → ∀ a b : ℝ, ∃ h ∈ L, h x = a ∧ h y = b) : Dense L := by
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne K
  have sep : L.SeparatesPointsStrongly := fun v x y => by
    by_cases h : x = y
    · subst h
      obtain ⟨y', hy'⟩ := exists_ne x
      obtain ⟨f, hf, h1, -⟩ := H x y' hy'.symm (v x) 0
      exact ⟨f, hf, h1, h1⟩
    · exact H x y h (v x) (v y)
  obtain ⟨f, hf, -⟩ := H x₀ y₀ hxy 0 0
  exact dense_iff_closure_eq.2 (ContinuousMap.sublattice_closure_eq_top L ⟨f, hf⟩
    (fun f hf g hg => (hL f hf g hg).2) (fun f hf g hg => (hL f hf g hg).1) sep)

/-! ### The Stone-Weierstrass theorem -/

/-- Let `A` be a subalgebra of `C(K)` that separates points and vanishes at no point of `K`. Then
`A` is dense in `C(K)`: for each `f ∈ C(K)` and `ε > 0` some `g ∈ A` has `‖f - g‖ < ε`.

Partial: Only subalgebras that contain the constant function `1` are covered. A subalgebra that
does not contain `1` and vanishes at no point is left out. -/
@[book "thm:sw-stone-weierstrass"]
theorem stone_weierstrass (A : Subalgebra ℝ C(K, ℝ)) (hA : SeparatesPointsBook (A : Set C(K, ℝ))) :
    A.topologicalClosure = ⊤ ∧ ∀ (f : C(K, ℝ)) (ε : ℝ), 0 < ε → ∃ g ∈ A, ‖f - g‖ < ε := by
  have w := (separatesPointsBook_iff A).1 hA
  refine ⟨ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A w,
    fun f ε hε => ?_⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A w
    f ε hε
  exact ⟨g, g.2, by rwa [norm_sub_rev]⟩

/-- Let `A` be a complex subalgebra of `C(K, ℂ)` that separates points and vanishes at no point.
If `conj f ∈ A` for each `f ∈ A`, then `A` is dense in `C(K, ℂ)`.

In Lean: a subalgebra that is closed under `conj` is a `StarSubalgebra`.

Partial: Only subalgebras that contain the constant function `1` are covered. A subalgebra that
does not contain `1` and vanishes at no point is left out. -/
@[book "thm:sw-complex"]
theorem stone_weierstrass_complex (A : StarSubalgebra ℂ C(K, ℂ)) (hA : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA

/-- A trigonometric polynomial of degree at most `n` is a function
`P(θ) = ∑_{k = -n}^{n} c_k e^{i k θ}` with complex coefficients `c_k`. -/
@[book "def:sw-trigonometric-polynomial"]
def IsTrigPolynomialBook (P : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ θ : ℝ, P θ = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (k * θ * Complex.I)

/-- For each compact metric space `K`, the space `C(K)` is separable. -/
@[book "cor:sw-separable"]
theorem separable : TopologicalSpace.SeparableSpace C(K, ℝ) :=
  inferInstance

/-! ### Best approximation and the Chebyshev polynomials -/

/-- Let `f ∈ C[a, b]` and `n ≥ 0`. The number `E_n(f) = inf_{p ∈ P_n} ‖f - p‖` is the error of the
best approximation of degree `n`. -/
@[book "def:sw-best-approximation"]
noncomputable def bestErrorBook {a b : ℝ} (f : C(Icc a b, ℝ)) (n : ℕ) : ℝ :=
  ⨅ (p : ℝ[X]) (_ : p.natDegree ≤ n), ‖f - p.toContinuousMapOn (Icc a b)‖

/-- A polynomial `p ∈ P_n` with `‖f - p‖ = E_n(f)` is a best uniform approximation of degree `n`
to `f`. -/
@[book "def:sw-best-approximation"]
def IsBestApproxBook {a b : ℝ} (f : C(Icc a b, ℝ)) (n : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ n ∧ ‖f - p.toContinuousMapOn (Icc a b)‖ = bestErrorBook f n

/-- For `n ≥ 0` the Chebyshev polynomial `T_n` is the function on `[-1, 1]` with
`T_n(cos θ) = cos(n θ)` for `0 ≤ θ ≤ π`. Here `T_n(x) = cos(n arccos x)`. -/
@[book "def:sw-chebyshev-polynomial"]
noncomputable def chebyshevTBook (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos (n * Real.arccos x)

/-- The defining property `T_n(cos θ) = cos(n θ)` for `0 ≤ θ ≤ π`. -/
theorem chebyshevTBook_cos (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    chebyshevTBook n (Real.cos θ) = Real.cos (n * θ) := by
  rw [chebyshevTBook, Real.arccos_cos hθ.1 hθ.2]

/-- On `[-1, 1]` the Chebyshev polynomial of the book is the polynomial `Chebyshev.T ℝ n` of
Mathlib. -/
theorem chebyshevTBook_eq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    chebyshevTBook n x = (Chebyshev.T ℝ n).eval x := by
  have h := Chebyshev.T_real_cos (Real.arccos x) n
  rw [Real.cos_arccos hx.1 hx.2, Int.cast_natCast] at h
  rw [chebyshevTBook, h]

end Math3.N3
