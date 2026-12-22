/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Projectivization
import Math3.G6.Ch01RiemannSurfaces

/-!
# Algebraic curves

This file states the parts of the chapter on algebraic curves that do not need the
Riemann-Roch theorem or the degree of a holomorphic map. The function field of a Riemann
surface is the ring of meromorphic functions, taken up to equality off a discrete set. A
smooth projective algebraic curve in `ℙ^n` is a connected zero set of homogeneous polynomials
with more than one point that is cut out near each point by `n - 1` polynomials with
independent gradients. The projective closure `y²z³ = x⁵ - z⁵` of `y² = x⁵ - 1` has
`(0 : 1 : 0)` as its only singular point. The genus algorithm for a plane curve subtracts the
numbers `δ_q` from `(d - 1)(d - 2)/2`.

Not stated here: the symmetric functions of the values of a meromorphic function over the
points of a fibre, the existence of meromorphic functions with given values, the function field
as a finite extension of `ℂ(f)` with a primitive element and the computation of the relation,
very ample divisors and the embedding into projective space, the separation of points, the
genus two case, the curve as a surface and its projections, the algebraicity of compact
Riemann surfaces and the rational functions on them, the plane image and the normalization,
the maps of function fields and the equivalence of categories, the hyperelliptic equation, the
canonical map with the hyperelliptic and genus three cases, the genus of a plane curve and the
curves that are not plane, the number `δ_q` and the nodes, plane cubics and their group law,
and the surface of a function field of transcendence degree one. These rest on the degree of a
holomorphic map, the Riemann-Roch theorem, the Abel-Jacobi theorem or a complex manifold
structure on projective space, which are not available here. The point of the surface over the
singular point of the hyperelliptic closure and its number `δ_q = 4` are not stated, since
they need the normalization.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

section FunctionField

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurfaceBook X]

/-- A function `f : X → ℂ` is meromorphic when it is meromorphic at each point in the chart
at that point. -/
def IsMeroFunBook (f : X → ℂ) : Prop :=
  ∀ p : X, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

/-- **Definition** (function field). Let `X` be a compact Riemann surface. The function field
of a Riemann surface `X` is the set `ℳ(X)` of the meromorphic functions on `X` with the sum
and the product of functions.

In Lean: the subring of the germs of functions `X → ℂ` along the filter
`Filter.codiscrete X` whose members are the germs of meromorphic functions. A germ along this
filter is a function up to equality off a closed discrete set, which is how the values of a
meromorphic function at its poles are ignored. This is partial: that the ring is a field is
not proved here, and the definition does not need `X` to be compact. -/
@[book "def:acrv-function-field"]
def FunFieldBook : Subring (Germ (codiscrete X) ℂ) where
  carrier := {φ | ∃ f : X → ℂ, IsMeroFunBook X f ∧ (f : Germ (codiscrete X) ℂ) = φ}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, fun p => (hf p).mul (hg p), rfl⟩
  one_mem' := ⟨1, fun p => MeromorphicAt.const 1 _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun p => (hf p).add (hg p), rfl⟩
  zero_mem' := ⟨0, fun p => MeromorphicAt.const 0 _, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun p => (hf p).neg, rfl⟩

end FunctionField

section Curves

open MvPolynomial

/-- **Definition** (smooth projective algebraic curve). Let `n ≥ 1`. A smooth projective
algebraic curve in `ℙ^n` is a connected subset `C ⊆ ℙ^n` with more than one point such that
1. `C` is the set of the common zeros of a set of homogeneous polynomials, which may be empty;
2. for each `q ∈ C` there are `n - 1` homogeneous polynomials that vanish on `C` and have
linearly independent gradients at `q`.

In Lean: `ℙ^n` is `Projectivization ℂ (Fin (n + 1) → ℂ)` with its quotient topology, and a
polynomial is evaluated at a point `q` through the representative `q.rep`. The gradient of `G`
at `q` is the vector of the values of its partial derivatives at `q.rep`. -/
@[book "def:acrv-projective-curve"]
def IsSmoothProjCurveBook {n : ℕ} (C : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) : Prop :=
  1 ≤ n ∧ IsConnected C ∧ C.Nontrivial ∧
    (∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ), (∀ F ∈ S, ∃ d, F.IsHomogeneous d) ∧
      C = {q | ∀ F ∈ S, eval q.rep F = 0}) ∧
    ∀ q ∈ C, ∃ G : Fin (n - 1) → MvPolynomial (Fin (n + 1)) ℂ,
      (∀ i, ∃ d, (G i).IsHomogeneous d) ∧ (∀ i, ∀ p ∈ C, eval p.rep (G i) = 0) ∧
      LinearIndependent ℂ fun i => fun j => eval q.rep (pderiv j (G i))

/-- The polynomial `y²z³ - x⁵ + z⁵` of the projective closure of `y² = x⁵ - 1`, in the
variables `x, y, z`. -/
noncomputable def hypClosureBook : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 * X 2 ^ 3 - X 0 ^ 5 + X 2 ^ 5

/-- **Proposition** (projective closure of a hyperelliptic curve). The projective closure
`C: y²z³ = x⁵ - z⁵` of the curve `y² = x⁵ - 1` has one singular point, `q = (0 : 1 : 0)`.
There is one point of `X` over it, and `δ_q = 4`.

In Lean: a point `q` of `ℙ^2` is a zero of `F = y²z³ - x⁵ + z⁵` and of its three partial
derivatives if and only if `q = (0 : 1 : 0)`. This is partial: the point of the surface over
`q` and the number `δ_q = 4` are not stated, since they need the normalization. -/
@[book "prop:acrv-hyperelliptic-closure"]
theorem hyperelliptic_closure_book (q : Projectivization ℂ (Fin 3 → ℂ)) :
    (eval q.rep hypClosureBook = 0 ∧ ∀ i, eval q.rep (pderiv i hypClosureBook) = 0) ↔
      q = Projectivization.mk ℂ ![(0 : ℂ), 1, 0] (fun h => by simpa using congrFun h 1) := by
  have e : ∀ v : Fin 3 → ℂ, eval v hypClosureBook = v 1 ^ 2 * v 2 ^ 3 - v 0 ^ 5 + v 2 ^ 5 := by
    intro v
    simp [hypClosureBook]
  have e0 : ∀ v : Fin 3 → ℂ, eval v (pderiv 0 hypClosureBook) = -(5 * v 0 ^ 4) := by
    intro v
    simp [hypClosureBook, pderiv_X]
  have e1 : ∀ v : Fin 3 → ℂ, eval v (pderiv 1 hypClosureBook) = 2 * v 1 * v 2 ^ 3 := by
    intro v
    simp [hypClosureBook, pderiv_X]
    ring
  have e2 : ∀ v : Fin 3 → ℂ,
      eval v (pderiv 2 hypClosureBook) = 3 * v 1 ^ 2 * v 2 ^ 2 + 5 * v 2 ^ 4 := by
    intro v
    simp [hypClosureBook, pderiv_X]
    ring
  constructor
  · rintro ⟨hF, hd⟩
    have h0 := hd 0
    have h2 := hd 2
    rw [e0, neg_eq_zero] at h0
    rw [e2] at h2
    rw [e] at hF
    have hx : q.rep 0 = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h0).resolve_left (by norm_num))
    have hz5 : q.rep 2 ^ 5 = 0 := by
      linear_combination (q.rep 2 * h2 - 3 * hF - 3 * q.rep 0 ^ 4 * hx) / 2
    have hz : q.rep 2 = 0 := eq_zero_of_pow_eq_zero hz5
    have hy : q.rep 1 ≠ 0 := by
      intro hy
      apply q.rep_ne_zero
      funext i
      fin_cases i <;> simp [hx, hy, hz]
    conv_lhs => rw [← q.mk_rep]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (q.rep 1) hy, ?_⟩
    funext i
    fin_cases i <;> simp [hx, hz]
  · intro hq
    subst hq
    have h := Projectivization.mk_rep
      (Projectivization.mk ℂ ![(0 : ℂ), 1, 0] (fun h => by simpa using congrFun h 1))
    rw [Projectivization.mk_eq_mk_iff] at h
    obtain ⟨a, ha⟩ := h
    rw [← ha]
    refine ⟨by simp [e], fun i => ?_⟩
    fin_cases i <;> simp [e0, e1, e2]

end Curves

section Genus

/-- **Algorithm** (genus of a plane curve). Input: the degree `d ≥ 1` of an irreducible plane
curve `C`, and the numbers `δ_q` of its singular points. Output: the genus of the
normalization of `C`, or an error. 1. Let `g = (d - 1)(d - 2)/2`. 2. Subtract `δ_q` from `g`
for each singular point `q`. 3. If `g < 0`, report an error: no irreducible curve has these
data. Otherwise output `g`.

In Lean: the input is `d` and the list `δs` of the numbers `δ_q`. A degree `d = 0` is
reported as an error. -/
@[book "alg:acrv-genus"]
def plainGenusBook (d : ℕ) (δs : List ℕ) : Except String ℤ :=
  if d = 0 then .error "the degree must be at least 1"
  else if (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) - (δs.sum : ℤ) < 0 then
    .error "no irreducible curve has these data"
  else .ok ((((d - 1) * (d - 2) / 2 : ℕ) : ℤ) - (δs.sum : ℤ))

/-- **Algorithm** (genus of a plane curve), its output.

In Lean: `plainGenusBook d δs` returns `g` exactly when `d ≥ 1`,
`g = (d - 1)(d - 2)/2 - ∑ δ_q` and `g ≥ 0`. This is partial: it states the arithmetic of the
algorithm only; that `g` is the genus of the normalization is not stated here. -/
@[book "alg:acrv-genus"]
theorem plainGenusBook_spec (d : ℕ) (δs : List ℕ) (g : ℤ) :
    plainGenusBook d δs = .ok g ↔
      1 ≤ d ∧ g = (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) - (δs.sum : ℤ) ∧ 0 ≤ g := by
  unfold plainGenusBook
  by_cases hd : d = 0
  · simp [hd]
  · have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
    by_cases hg : (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) - (δs.sum : ℤ) < 0
    · simp only [hd, hg, ↓reduceIte]
      constructor
      · intro h
        cases h
      · rintro ⟨-, rfl, h⟩
        exact absurd h (not_le.2 hg)
    · simp only [hd, hg, ↓reduceIte]
      constructor
      · intro h
        cases h
        exact ⟨hd', rfl, not_lt.1 hg⟩
      · rintro ⟨-, rfl, -⟩
        rfl

end Genus

end Math3.G6
