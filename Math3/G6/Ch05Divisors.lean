/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Data.Finsupp.Order
import Math3.G6.Ch03DifferentialForms

/-!
# G6 Chapter 5: Divisors and line bundles

This module states and proves results of Chapter 5 of the volume G6.

* Divisors, effective divisors and the degree of a divisor.
* The order of a function at a point, read in the chart at the point, the meromorphic functions
  on a surface, principal divisors, linear equivalence and the divisor class group.
* Canonical divisors, from the order of a meromorphic differential.
* The Riemann-Roch space `L(D)` and its dimension `l(D)`.
* The basis of `L(n ∞)` on `y^2 = h(x)`, as an arithmetic algorithm.
* The divisor of a rational function at the points of `ℂ`.
* Holomorphic line bundles.
* The total integral of the Fubini-Study form on `ℂ`.
* Complete linear systems and base points.
* The points `(℘ : ℘' : 1)` lie on the cubic `Y^2 Z = 4 X^3 - g₂ X Z^2 - g₃ Z^3`.

Not stated here: the degree of a principal divisor, the divisors and the spaces `L(D)` on the
sphere and on a torus, the bound `l(D) ≤ deg D + 1`, the basis of `L(n ∞)` on `y^2 = h(x)` as a
space of functions, the line bundle of a divisor, meromorphic sections, the canonical bundle,
the degree of a line bundle and its curvature, and the map to projective space given by a linear
system.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set MeasureTheory

/-- **Definition (divisor).** A divisor on a Riemann surface `X` that is compact is a function
`D : X → ℤ` that is `0` outside a finite set. We write it as a formal sum
`D = ∑_{p ∈ X} n_p p` with `n_p = D(p)`. Divisors are added point by point, and they form an
abelian group `Div(X)`. The divisor `D` is an effective divisor, written `D ≥ 0`, if all
`n_p ≥ 0`. We write `D ≥ E` if `D - E ≥ 0`.

In Lean: `Div(X)` is the group `X →₀ ℤ` of finitely supported functions. Its order is the
pointwise order, so `D ≥ 0` is `0 ≤ D` and `D ≥ E` is `E ≤ D` (`le_iff_sub_nonneg_book`). The
definition does not need `X` to be a compact Riemann surface. -/
@[book "def:divl-divisor"]
abbrev DivBook (X : Type*) := X →₀ ℤ

/-- `D ≥ E` exactly when `D - E ≥ 0`. -/
theorem le_iff_sub_nonneg_book {X : Type*} (D E : DivBook X) : E ≤ D ↔ 0 ≤ D - E :=
  sub_nonneg.symm

/-- **Definition (degree of a divisor).** The degree of a divisor `D = ∑_p n_p p` is
`deg D = ∑_p n_p`. -/
@[book "def:divl-degree"]
def degBook {X : Type*} (D : X →₀ ℤ) : ℤ :=
  D.sum fun _ n => n

section Functions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The order `ord_p f` of a function `f : X → ℂ` at `p`, read in the chart at `p`. It is `⊤`
where `f` vanishes near `p` (away from `p`). -/
noncomputable def ordBook (f : X → ℂ) (p : X) : WithTop ℤ :=
  meromorphicOrderAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

theorem ordBook_zero (p : X) : ordBook (0 : X → ℂ) p = ⊤ :=
  meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)

variable (X) in
/-- The functions `f : X → ℂ` that are meromorphic in the chart at each point. -/
def MeroBook : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)}
  add_mem' hf hg p := (hf p).add (hg p)
  zero_mem' _ := analyticAt_const.meromorphicAt
  smul_mem' c _ hf p := (hf p).const_smul c

theorem mem_meroBook {f : X → ℂ} :
    f ∈ MeroBook X ↔
      ∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) :=
  Iff.rfl

variable (X) in
/-- The functions that vanish away from a discrete set: near each point `p`, away from `p`. Two
functions whose difference lies here are the same meromorphic function. -/
def NullBook : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ p, ∀ᶠ z in 𝓝[≠] extChartAt 𝓘(ℂ) p p, (f ∘ (extChartAt 𝓘(ℂ) p).symm) z = 0}
  add_mem' hf hg p := by
    filter_upwards [hf p, hg p] with z h1 h2
    simp_all
  zero_mem' _ := Eventually.of_forall fun _ => rfl
  smul_mem' c _ hf p := by
    filter_upwards [hf p] with z h1
    simp_all

/-- **Definition (principal divisor).** For a nonzero meromorphic function `f` on `X` the
divisor of `f` is `div f = ∑_{p ∈ X} (ord_p f) p`. A divisor of this form is a principal
divisor.

In Lean: partial. A meromorphic function is a function in `MeroBook X`, and `ord_p f` is
`ordBook f p`, read in the chart at `p`. The divisor `D` is principal when `ord_p f = D(p)` at
each point `p` for such an `f`; then `f` is not `0` near any point, as `D(p)` is finite. The fact
that `p ↦ ord_p f` is `0` outside a finite set for each nonzero `f` on a compact surface is not
proved here, so `div f` is not given as a divisor for each `f`. -/
@[book "def:divl-principal"]
def IsPrincipalBook (D : X →₀ ℤ) : Prop :=
  ∃ f ∈ MeroBook X, ∀ p, ordBook f p = D p

variable (X) in
/-- The principal divisors form a subgroup of `Div(X)`: `div 1 = 0`, `div (f g) = div f + div g`
and `div (1/f) = - div f`. -/
def principalBook : AddSubgroup (X →₀ ℤ) where
  carrier := {D | IsPrincipalBook D}
  zero_mem' := by
    refine ⟨fun _ => 1, fun _ => analyticAt_const.meromorphicAt, fun p => ?_⟩
    change meromorphicOrderAt (fun _ => (1 : ℂ)) _ = _
    simp [meromorphicOrderAt_const]
  add_mem' := by
    rintro D E ⟨f, hf, hfD⟩ ⟨g, hg, hgE⟩
    refine ⟨f * g, fun p => (hf p).mul (hg p), fun p => ?_⟩
    have h : ordBook (f * g) p = ordBook f p + ordBook g p :=
      meromorphicOrderAt_mul (hf p) (hg p)
    rw [h, hfD p, hgE p, Finsupp.add_apply, WithTop.coe_add]
  neg_mem' := by
    rintro D ⟨f, hf, hfD⟩
    refine ⟨f⁻¹, fun p => (hf p).inv, fun p => ?_⟩
    have h : ordBook f⁻¹ p = -ordBook f p := meromorphicOrderAt_inv
    rw [h, hfD p, Finsupp.neg_apply, WithTop.LinearOrderedAddCommGroup.coe_neg]

/-- **Definition (linear equivalence).** The divisors `D` and `E` on `X` are linearly equivalent,
written `D ∼ E`, if `D - E` is principal. The quotient group `Cl(X) = Div(X) / {div f}` of the
classes is the divisor class group of `X`.

In Lean: the group `{div f}` is `principalBook X`, and `Cl(X)` is `ClassGroupBook X`. -/
@[book "def:divl-linear-equivalence"]
def LinEquivBook (D E : X →₀ ℤ) : Prop :=
  D - E ∈ principalBook X

/-- **Definition (canonical divisor).** The divisor of a nonzero meromorphic differential `ω`
on `X` is `div ω = ∑_p (ord_p ω) p`. A divisor of this form is a canonical divisor. We write `K`
for a canonical divisor.

In Lean: partial. A meromorphic differential is a family `η` with `IsMeromorphicDiffBook η`, and
`ord_p η` is `ordDiffBook η p`, read in the chart at `p` (Chapter 3). The divisor `K` is
canonical when `ord_p η = K(p)` at each point `p` for such an `η`; then `η` is not `0` near any
point, as `K(p)` is finite. The fact that `p ↦ ord_p η` is `0` outside a finite set for each
nonzero `η` on a compact surface is not proved here, so `div η` is not given as a divisor for
each `η`. -/
@[book "def:divl-canonical"]
def IsCanonicalBook (K : X →₀ ℤ) : Prop :=
  ∃ η : (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ,
    IsMeromorphicDiffBook η ∧ ∀ p, ordDiffBook η p = K p

variable (X) in
/-- The divisor class group `Cl(X) = Div(X) / {div f}`. -/
abbrev ClassGroupBook := (X →₀ ℤ) ⧸ principalBook X

/-- **Definition (the space `L(D)`).** Let `D` be a divisor on the compact Riemann surface `X`.
The Riemann-Roch space of `D` is
`L(D) = {f : f is a nonzero meromorphic function on X with div f + D ≥ 0} ∪ {0}`. Its dimension
as a complex vector space is written `l(D)`.

In Lean: `L(D)` is the space of the `f ∈ MeroBook X` with `ord_p f ≥ -D(p)` at each `p`. The
function `0` has the order `⊤` at each point, so it lies in `L(D)`. Two functions that differ
only on a discrete set are the same meromorphic function, so `l(D)` is the dimension of the
quotient of `L(D)` by the functions in `NullBook X` (`lBook D`). Mathlib's `finrank` is `0` for
a space of infinite dimension; that `l(D)` is finite is not proved here. -/
@[book "def:divl-space"]
def LBook (D : X →₀ ℤ) : Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ MeroBook X ∧ ∀ p, ((-D p : ℤ) : WithTop ℤ) ≤ ordBook f p}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun p =>
    (le_min (hf.2 p) (hg.2 p)).trans (meromorphicOrderAt_add (hf.1 p) (hg.1 p))⟩
  zero_mem' := ⟨zero_mem _, fun p => by rw [ordBook_zero]; exact le_top⟩
  smul_mem' c f hf := by
    refine ⟨(MeroBook X).smul_mem c hf.1, fun p => ?_⟩
    by_cases hc : c = 0
    · rw [hc, zero_smul, ordBook_zero]
      exact le_top
    · have h : ordBook (c • f) p = ordBook f p :=
        meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc
      rw [h]
      exact hf.2 p

/-- The dimension `l(D)` of `L(D)`, with functions that agree away from a discrete set taken as
equal. -/
noncomputable def lBook (D : X →₀ ℤ) : ℕ :=
  Module.finrank ℂ (LBook D ⧸ (NullBook X).comap (LBook D).subtype)

/-- **Definition (complete linear system).** Let `D` be a divisor on the compact Riemann surface
`X`. The complete linear system of `D` is the set `|D| = {E ∈ Div(X) : E ≥ 0, E ∼ D}`. A point
`p ∈ X` is a base point of the linear system `|D|` if `E ≥ p` for every `E ∈ |D|`. The system is
base point free if it is not empty and has no base point.

In Lean: base points are `IsBasePointBook`, and base point free systems are
`BasePointFreeBook`. -/
@[book "def:divl-linear-system"]
def linSysBook (D : X →₀ ℤ) : Set (X →₀ ℤ) :=
  {E | 0 ≤ E ∧ LinEquivBook E D}

/-- The point `p` is a base point of `|D|`. -/
def IsBasePointBook (D : X →₀ ℤ) (p : X) : Prop :=
  ∀ E ∈ linSysBook D, Finsupp.single p 1 ≤ E

/-- The system `|D|` is not empty and has no base point. -/
def BasePointFreeBook (D : X →₀ ℤ) : Prop :=
  (linSysBook D).Nonempty ∧ ∀ p, ¬ IsBasePointBook D p

/-- **Definition (holomorphic line bundle).** A holomorphic line bundle on a Riemann surface `X`
is a set `L` with a map `π : L → X` such that each fibre `L_p` is a complex vector space of
dimension `1`, with an open cover `(U_i)` of `X` and bijections `Φ_i : π⁻¹(U_i) → U_i × ℂ`. Each
`Φ_i` maps `L_p` linearly onto `{p} × ℂ`, and `Φ_i ∘ Φ_j⁻¹ (p, v) = (p, g_ij(p) v)` on
`U_i ∩ U_j`, with holomorphic transition functions `g_ij : U_i ∩ U_j → ℂ \ {0}`.

In Lean: the data are a `VectorBundleCore` with fibre `ℂ`: the open sets `U_i`, the transition
maps `v ↦ g_ij(p) v` and the cocycle condition. Its total space is `L` with the bijections
`Φ_i`. The field `holo` asks that the transition maps are analytic. The cocycle condition gives
`g_ij g_ji = 1`, so the `g_ij` do not vanish. -/
@[book "def:divl-line-bundle"]
structure HolLineBundleBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    (ι : Type*) where
  /-- The open cover, the transition maps and the cocycle condition. -/
  core : VectorBundleCore ℂ X ℂ ι
  holo : core.IsContMDiff 𝓘(ℂ) ω

end Functions

/-- One step of the algorithm `basisPairsBook`: the pair output for `m`, if any. -/
def basisStepBook (g m : ℕ) : Option (ℕ × ℕ) :=
  if m % 2 = 0 then some (m / 2, 0)
  else if 2 * g + 1 ≤ m then some ((m - 2 * g - 1) / 2, 1) else none

/-- **Algorithm (a basis of `L(n ∞)` on `y^2 = h(x)`).** Input: the genus `g ≥ 1` of the
surface `y^2 = h(x)` with `deg h = 2g + 1`, and an integer `n`. Output: the pairs `(i, j)` for
which the functions `x^i y^j` form a basis of `L(n ∞)`, in order of increasing pole order
`2i + (2g + 1) j` at `∞`.
1. For `m = 0, 1, ..., n`: if `m` is even, output `(m/2, 0)`.
2. If `m` is odd and `m ≥ 2g + 1`, output `((m - 2g - 1)/2, 1)`.

In Lean: partial. The spec is arithmetic: `basisPairsBook_spec` and `mem_semigroup_two_book`
give that the pole orders of the output are the `m ≤ n` in the semigroup generated by `2` and
`2g + 1`, each once and in increasing order. That the functions `x^i y^j` form a basis of
`L(n ∞)` is not proved here. -/
@[book "alg:divl-basis"]
def basisPairsBook (g n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).filterMap (basisStepBook g)

/-- The numbers `2a + (2g + 1) b` are the even numbers and the numbers `m ≥ 2g + 1`. -/
theorem mem_semigroup_two_book (g m : ℕ) :
    (∃ a b : ℕ, m = 2 * a + (2 * g + 1) * b) ↔ m % 2 = 0 ∨ 2 * g + 1 ≤ m := by
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      left
      omega
    · right
      have := Nat.le_mul_of_pos_right (2 * g + 1) hb
      omega
  · rintro (h | h)
    · exact ⟨m / 2, 0, by omega⟩
    · by_cases h2 : m % 2 = 0
      · exact ⟨m / 2, 0, by omega⟩
      · exact ⟨(m - 2 * g - 1) / 2, 1, by omega⟩

/-- The pole orders `2i + (2g + 1) j` of the output of `basisPairsBook g n` are the numbers
`m ≤ n` that are even or at least `2g + 1`, in increasing order. By `mem_semigroup_two_book`
these are the numbers `m ≤ n` of the semigroup generated by `2` and `2g + 1`. -/
theorem basisPairsBook_spec (g n : ℕ) :
    (basisPairsBook g n).map (fun ij => 2 * ij.1 + (2 * g + 1) * ij.2) =
      (List.range (n + 1)).filter fun m => m % 2 = 0 ∨ 2 * g + 1 ≤ m := by
  unfold basisPairsBook
  induction (List.range (n + 1)) with
  | nil => rfl
  | cons m l ih =>
    by_cases h0 : m % 2 = 0
    · rw [List.filterMap_cons_some (b := (m / 2, 0))
        (by rw [basisStepBook, ite_eq_left_of_eq_true _ _ (eq_true h0)]),
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), List.map_cons, ih]
      congr 1
      change 2 * (m / 2) + (2 * g + 1) * 0 = m
      omega
    · by_cases h1 : 2 * g + 1 ≤ m
      · rw [List.filterMap_cons_some (b := ((m - 2 * g - 1) / 2, 1))
          (by rw [basisStepBook, ite_eq_right_of_eq_false _ _ (eq_false h0),
            ite_eq_left_of_eq_true _ _ (eq_true h1)]),
          List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), List.map_cons, ih]
        congr 1
        change 2 * ((m - 2 * g - 1) / 2) + (2 * g + 1) * 1 = m
        omega
      · rw [List.filterMap_cons_none
          (by rw [basisStepBook, ite_eq_right_of_eq_false _ _ (eq_false h0),
            ite_eq_right_of_eq_false _ _ (eq_false h1)]),
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega), ih]

/-- **Algorithm (the divisor of a function).** Input: a rational function `p/q` on `ℙ¹` with
nonzero polynomials `p` and `q`, or a function `a(x) + b(x) y ≠ 0` on `y^2 = h(x)`. All
coefficients are rational. Output: the divisor, as a list of points with orders.
1. For `p/q`: divide `p` and `q` by their greatest common divisor. Output the roots of `p` with
   their multiplicities, the roots of `q` with the negative multiplicities, and `∞` with the
   order `deg q - deg p`.
2. to 5. For `a + b y`: the orders at the points over the roots of the greatest common divisor
   of `a` and `b` and of the norm `a^2 - b^2 h`, and at `∞`.

In Lean: partial. Only step 1 is given. The output is a function on `Option ℂ`, with `none` for
`∞`; the listed points are those with a nonzero order. The roots are taken in `ℂ`. Division by
the greatest common divisor does not change the orders, so it is left out.
`divRatBook_spec` gives that the order of `p/q` at each `a ∈ ℂ` is the output at `a`. The order
at `∞` is not checked against a chart at `∞`, and the case `a + b y` is not stated here. -/
@[book "alg:divl-divisor"]
noncomputable def divRatBook (p q : Polynomial ℚ) : Option ℂ → ℤ
  | some a => ((p.map (algebraMap ℚ ℂ)).rootMultiplicity a : ℤ) -
      ((q.map (algebraMap ℚ ℂ)).rootMultiplicity a : ℤ)
  | none => (q.natDegree : ℤ) - p.natDegree

/-- The order at `a` of a nonzero polynomial function is the multiplicity of `a` as a root. -/
theorem meromorphicOrderAt_eval_book {P : Polynomial ℂ} (hP : P ≠ 0) (a : ℂ) :
    meromorphicOrderAt (fun z => P.eval z) a = ((P.rootMultiplicity a : ℤ) : WithTop ℤ) := by
  have hA : AnalyticAt ℂ (fun z => P.eval z) a := P.differentiable.analyticAt a
  set Q := P /ₘ (Polynomial.X - Polynomial.C a) ^ P.rootMultiplicity a
  have hQ : AnalyticAt ℂ (fun z => Q.eval z) a := Q.differentiable.analyticAt a
  have hPQ : (fun z => P.eval z) = (· - a) ^ P.rootMultiplicity a * fun z => Q.eval z := by
    funext z
    conv_lhs => rw [← Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P a]
    simp [Q]
  have hord : analyticOrderAt (fun z => P.eval z) a = P.rootMultiplicity a := by
    rw [hPQ, analyticOrderAt_mul (by fun_prop) hQ, analyticOrderAt_centeredMonomial,
      hQ.analyticOrderAt_eq_zero.2
        (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a hP), add_zero]
  rw [hA.meromorphicOrderAt_eq, hord]
  rfl

/-- The order of `p/q` at `a ∈ ℂ` is the output of `divRatBook` at `a`. -/
theorem divRatBook_spec {p q : Polynomial ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (a : ℂ) :
    meromorphicOrderAt
        (fun z => (p.map (algebraMap ℚ ℂ)).eval z / (q.map (algebraMap ℚ ℂ)).eval z) a =
      divRatBook p q (some a) := by
  have hp' : p.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  have hq' : q.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hq
  have hP : MeromorphicAt (fun z => (p.map (algebraMap ℚ ℂ)).eval z) a :=
    ((p.map (algebraMap ℚ ℂ)).differentiable.analyticAt a).meromorphicAt
  have hQ : MeromorphicAt (fun z => (q.map (algebraMap ℚ ℂ)).eval z) a :=
    ((q.map (algebraMap ℚ ℂ)).differentiable.analyticAt a).meromorphicAt
  have h : (fun z => (p.map (algebraMap ℚ ℂ)).eval z / (q.map (algebraMap ℚ ℂ)).eval z) =
      (fun z => (p.map (algebraMap ℚ ℂ)).eval z) *
        (fun z => (q.map (algebraMap ℚ ℂ)).eval z)⁻¹ := by
    funext z
    simp [div_eq_mul_inv]
  rw [h, meromorphicOrderAt_mul hP hQ.inv, meromorphicOrderAt_inv,
    meromorphicOrderAt_eval_book hp', meromorphicOrderAt_eval_book hq', divRatBook,
    sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]

/-- **Proposition (the Fubini-Study metric on `O(1)`).** On the bundle `O(1)` on `ℙ¹` the
function `h₀ = 1/(1 + |z|^2)` defines a hermitian metric. Its curvature satisfies
`(i / 2π) Θ = (1/π) dx ∧ dy / (1 + |z|^2)^2` and
`(1/π) ∫_ℂ dx dy / (1 + x^2 + y^2)^2 = 1`.

In Lean: partial. Only the value of the integral is stated, with `|z|^2 = x^2 + y^2`. The metric
`h₀` on `O(1)` and its curvature form are not stated here. -/
@[book "prop:divl-fubini-study"]
theorem divl_fubini_study_book :
    (1 / Real.pi) * ∫ z : ℂ, 1 / (1 + ‖z‖ ^ 2) ^ 2 = 1 := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) (x / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have h1 : (1 + x ^ 2) ≠ 0 := by positivity
    have h := (((hasDerivAt_pow 2 x).const_add 1).inv h1).neg.div_const 2
    convert h using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  have ht : Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    simpa using (h.inv_tendsto_atTop.neg).div_const 2
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x / (1 + x ^ 2) ^ 2 := fun x hx =>
    div_nonneg (le_of_lt hx) (by positivity)
  have key : ∫ r in Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 2 = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (integrableOn_Ioi_deriv_of_nonneg' hd hpos ht) ht]
    norm_num
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hcongr : EqOn (fun p : ℝ × ℝ =>
      p.1 • (1 / (1 + ‖Complex.polarCoord.symm p‖ ^ 2) ^ 2))
      (fun p : ℝ × ℝ => p.1 / (1 + p.1 ^ 2) ^ 2 * (1 : ℝ)) polarCoord.target := by
    intro p hp
    rw [htarget] at hp
    simp only [Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1), smul_eq_mul]
    ring
  rw [← Complex.integral_comp_polarCoord_symm, setIntegral_congr_fun
    (htarget ▸ measurableSet_Ioi.prod measurableSet_Ioo) hcongr, htarget,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun r : ℝ => r / (1 + r ^ 2) ^ 2) (fun _ => (1 : ℝ)),
    key]
  simp
  field_simp
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ Real.pi * (1 + 1))]
  ring

/-- The cubic form `Y^2 Z - (4 X^3 - g₂ X Z^2 - g₃ Z^3)` of the lattice of `L`. -/
noncomputable def cubicBook (L : PeriodPair) (v : Fin 3 → ℂ) : ℂ :=
  v 1 ^ 2 * v 2 - (4 * v 0 ^ 3 - L.g₂ * v 0 * v 2 ^ 2 - L.g₃ * v 2 ^ 3)

/-- **Proposition (the torus is a smooth plane cubic).** Let `X = ℂ/Λ`, and let `g₂, g₃` be the
invariants of `Λ`. The basis `℘, ℘', 1` of `L(3[0])` gives the map
`φ(z) = (℘(z) : ℘'(z) : 1)`, `φ(0) = (0 : 1 : 0)`. It is an embedding of `X` into `ℙ²`. Its
image is the smooth projective plane curve `E : Y^2 Z = 4 X^3 - g₂ X Z^2 - g₃ Z^3`, and
`φ : X → E` is biholomorphic.

In Lean: partial. The statement gives that `φ(z)` lies on `E` for `z ∉ Λ`, and that
`(0 : 1 : 0)` lies on `E`. The embedding, the smoothness of `E`, the fact that the image is all
of `E`, and the biholomorphic map are not stated here. -/
@[book "prop:divl-torus-cubic"]
theorem divl_torus_cubic_book (L : PeriodPair) :
    (∀ z ∉ L.lattice, cubicBook L ![L.weierstrassP z, L.derivWeierstrassP z, 1] = 0) ∧
      cubicBook L ![0, 1, 0] = 0 := by
  refine ⟨fun z hz => ?_, by simp [cubicBook]⟩
  have h := L.derivWeierstrassP_sq z hz
  simp only [cubicBook, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [h]
  ring

end Math3.G6
