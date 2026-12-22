/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Order.SuccPred.ENat
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Math3.G6.Ch01RiemannSurfaces

/-!
# G6 Chapter 2: Branched coverings

This module states and proves results of Chapter 2 of the volume G6.

* The multiplicity (ramification index) of a holomorphic map at a point, read in the charts.
* Ramification points and branch points.
* The degree of a holomorphic map, as the common value of the sums of the multiplicities over
  the fibres.
* Branched coverings of compact Riemann surfaces, and the monodromy representation of a covering
  off the branch locus.
* The genus of a covering from its monodromy (the Riemann-Hurwitz count).
* Two automorphisms of the Klein quartic, of orders `7` and `3`.

Not stated here: the degree of the Weierstrass function, the theorem that the sum of the
multiplicities over a fibre does not depend on the point, the simple poles and the degree of
rational functions, the fact that a branched covering is a covering off its branch locus, the
product of the local monodromies, the monodromy algorithm, the Riemann-Hurwitz formula,
hyperelliptic surfaces and their genus, algebraic functions, the genus of a plane curve, the
existence theorem, the stabilizers and quotients by groups of automorphisms, and the Hurwitz
bound.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open scoped Manifold Topology ContDiff
open Filter Set

section Maps

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **Definition (multiplicity).** Let `p ∈ X`, and let `z` and `w` be charts at `p` and `f(p)`
that vanish there. The order `k ≥ 1` of the zero of `w ∘ f` at `p`, written in the chart `z`, is
the multiplicity of `f` at `p`. It is written `e_p`, or `e_p(f)`, and it is also called the
ramification index of `f` at `p`.

In Lean: the charts are `z = φ - φ(p)` and `w = ψ - ψ(f p)` for the charts `φ` at `p` and `ψ`
at `f p`; the multiplicity is the order at `φ(p)` of `ψ ∘ f ∘ φ⁻¹ - ψ(f p)`, as a value in
`ℕ∞`. It is at least `1` for a holomorphic map (`one_le_ramIndexBook`), and it is finite when
the map is not constant (`ramIndexBook_ne_top`). -/
@[book "def:brc-multiplicity"]
noncomputable def ramIndexBook (F : X → Y) (p : X) : ℕ∞ :=
  analyticOrderAt (fun z => chartExprBook F p z - chartExprBook F p (extChartAt 𝓘(ℂ) p p))
    (extChartAt 𝓘(ℂ) p p)

theorem one_le_ramIndexBook [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {F : X → Y}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (p : X) : 1 ≤ ramIndexBook F p :=
  Order.one_le_iff_ne_zero.2 (analyticOrderAt_ne_zero.2
    ⟨(analyticAt_chartExprBook hF p).sub analyticAt_const, sub_self _⟩)

theorem ramIndexBook_ne_top [RiemannSurfaceBook X] [RiemannSurfaceBook Y] {F : X → Y}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hnc : ∃ a b, F a ≠ F b) (p : X) :
    ramIndexBook F p ≠ ⊤ := by
  intro h
  rw [ramIndexBook, analyticOrderAt_eq_top] at h
  obtain ⟨a, b, hab⟩ := hnc
  refine hab (apply_eq_of_eventually_book hF
    (eventually_eq_of_chartExprBook (x := p) hF.continuous ?_) a b)
  filter_upwards [h] with z hz
  exact sub_eq_zero.1 hz

/-- **Definition (ramification points and branch points).** A point `p ∈ X` with `e_p ≥ 2` is a
ramification point of `f`, and its image `f(p)` is a branch point of `f`.

In Lean: the branch points are `branchPointsBook f`. -/
@[book "def:brc-branch-point"]
def IsRamificationBook (F : X → Y) (p : X) : Prop :=
  2 ≤ ramIndexBook F p

/-- The branch points of `F`: the images of the ramification points. -/
def branchPointsBook (F : X → Y) : Set Y :=
  F '' {p | IsRamificationBook F p}

/-- The sum `d_q` of the multiplicities of `F` over the points of the fibre over `q`. -/
noncomputable def degAtBook (F : X → Y) (q : Y) : ℕ∞ :=
  ∑ᶠ p ∈ F ⁻¹' {q}, ramIndexBook F p

/-- **Definition (degree).** The number `d_q` of the theorem on the degree is the degree of a
holomorphic map `f`, written `deg f`.

In Lean: partial. The theorem that `d_q` does not depend on `q` is not proved here, so the
definition says when `d` is the degree: `d_q = d` for each point `q`. The sum `d_q` is
`degAtBook`; it is a finite sum when the fibre is finite. -/
@[book "def:brc-degree"]
def IsDegreeBook (F : X → Y) (d : ℕ) : Prop :=
  ∀ q : Y, degAtBook F q = d

/-- **Definition (branched covering).** Let `X` and `Y` be compact Riemann surfaces. A branched
covering of `Y` is a nonconstant holomorphic map `f : X → Y`. Its number of sheets is `deg f`,
and its branch locus is the finite set `B ⊂ Y` of its branch points.

In Lean: the number of sheets is given by `IsDegreeBook`, and the branch locus is
`branchPointsBook`. The finiteness of the branch locus is not proved here. -/
@[book "def:brc-branched-covering"]
structure BranchedCoveringBook (X Y : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurfaceBook X] [RiemannSurfaceBook Y]
    [CompactSpace X] [CompactSpace Y] where
  /-- The map. -/
  toFun : X → Y
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  nonconst : ∃ a b, toFun a ≠ toFun b

/-- **Definition (monodromy).** The monodromy representation of `f` is the homomorphism
`ρ : π₁(Y \ B, y₀) → S_n`, `x^{ρ[γ]} = x · [γ]`. Its image is the monodromy group of `f`.

In Lean: partial. The fact that `f` is a covering map off the branch locus `B` is a hypothesis.
The permutation `ρ[γ]` of the fibre over `y₀` sends `x` to the end of the lift of `γ` that starts
at `x`, as in the book; products follow Mathlib's conventions for the fundamental group, which
may differ from the book's by an inverse. The monodromy group is `monodromyGroupBook`. -/
@[book "def:brc-monodromy"]
noncomputable def monodromyBook {F : X → Y} {B : Set Y}
    (hcov : IsCoveringMap (Bᶜ.restrictPreimage F)) (y₀ : ↥Bᶜ) :
    FundamentalGroup (↥Bᶜ) y₀ →* Equiv.Perm ((Bᶜ.restrictPreimage F) ⁻¹' {y₀}) :=
  hcov.monodromyPerm y₀

/-- The monodromy group: the image of the monodromy representation. -/
noncomputable def monodromyGroupBook {F : X → Y} {B : Set Y}
    (hcov : IsCoveringMap (Bᶜ.restrictPreimage F)) (y₀ : ↥Bᶜ) :
    Subgroup (Equiv.Perm ((Bᶜ.restrictPreimage F) ⁻¹' {y₀})) :=
  (monodromyBook hcov y₀).range

end Maps

/-- The number of cycles of a permutation of `Fin n`, fixed points included. -/
def cyclesBook {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card + (n - σ.support.card)

/-- **Algorithm (genus from monodromy).** Input: the degree `n`, the genus `h` of `Y`, and the
local monodromies `σ_b ∈ S_n` for `b ∈ B` of a branched covering, so that `X` is connected.
1. For each `b`, count the cycles `c(σ_b)` of `σ_b`, fixed points included.
2. Set `R = ∑_b (n - c(σ_b))`.
3. If `R` is odd, stop: the data are not those of a branched covering. Otherwise output
   `g = 1 + n (h - 1) + R/2`.

In Lean: partial. The local monodromies are a list of permutations of `Fin n`; the output is
`none` when `R` is odd. The connectedness of `X` and the other conditions on the input are not
checked. -/
@[book "alg:brc-genus"]
def genusFromMonodromyBook (n : ℕ) (h : ℤ) (σs : List (Equiv.Perm (Fin n))) : Option ℤ :=
  let R := (σs.map fun σ => n - cyclesBook σ).sum
  if R % 2 = 1 then none else some (1 + n * (h - 1) + (R / 2 : ℕ))

section Klein

open MvPolynomial

/-- The map `α (x, y, z) = (ζ x, ζ⁴ y, ζ² z)` on `ℂ³`. -/
def kleinAlphaBook (ζ : ℂ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![ζ * v 0, ζ ^ 4 * v 1, ζ ^ 2 * v 2]

/-- The map `β (x, y, z) = (y, z, x)` on `ℂ³`. -/
def kleinBetaBook (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 1, v 2, v 0]

theorem eval_kleinBook (w : Fin 3 → ℂ) :
    eval w kleinBook = w 0 ^ 3 * w 1 + w 1 ^ 3 * w 2 + w 2 ^ 3 * w 0 := by
  simp [kleinBook]

theorem eval_kleinAlphaBook {ζ : ℂ} (h7 : ζ ^ 7 = 1) (v : Fin 3 → ℂ) :
    eval (kleinAlphaBook ζ v) kleinBook = eval v kleinBook := by
  rw [eval_kleinBook, eval_kleinBook]
  change (ζ * v 0) ^ 3 * (ζ ^ 4 * v 1) + (ζ ^ 4 * v 1) ^ 3 * (ζ ^ 2 * v 2) +
      (ζ ^ 2 * v 2) ^ 3 * (ζ * v 0) = v 0 ^ 3 * v 1 + v 1 ^ 3 * v 2 + v 2 ^ 3 * v 0
  linear_combination (v 0 ^ 3 * v 1 + v 2 ^ 3 * v 0 + (ζ ^ 7 + 1) * v 1 ^ 3 * v 2) * h7

theorem eval_kleinBetaBook (v : Fin 3 → ℂ) :
    eval (kleinBetaBook v) kleinBook = eval v kleinBook := by
  rw [eval_kleinBook, eval_kleinBook]
  change v 1 ^ 3 * v 2 + v 2 ^ 3 * v 0 + v 0 ^ 3 * v 1 =
    v 0 ^ 3 * v 1 + v 1 ^ 3 * v 2 + v 2 ^ 3 * v 0
  ring

theorem kleinAlphaBook_iterate (ζ : ℂ) (k : ℕ) (v : Fin 3 → ℂ) :
    (kleinAlphaBook ζ)^[k] v = ![ζ ^ k * v 0, ζ ^ (4 * k) * v 1, ζ ^ (2 * k) * v 2] := by
  induction k with
  | zero =>
    funext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    fin_cases i <;> simp [kleinAlphaBook] <;> ring

/-- **Proposition (automorphisms of the Klein quartic).** The curve `K` is smooth of genus `3`.
The maps `α (x : y : z) = (ζ x : ζ⁴ y : ζ² z)` and `β (x : y : z) = (y : z : x)` are
automorphisms of `K` of orders `7` and `3`, with `β α β⁻¹ = α⁴`, and they generate a group of
order `21`. The map `α` fixes three points of `K` and `K / ⟨α⟩` has genus `0`. The map `β` fixes
two points and `K / ⟨β⟩` has genus `1`.

In Lean: partial. Here `ζ` is a primitive seventh root of unity. The statement gives that `K` is
smooth, that the linear maps `α` and `β` of `ℂ³` leave the Klein polynomial unchanged (so they
map `K` onto itself), that `α^7 = id` with `α ≠ id` (so `α` has order `7`, as `7` is prime),
that `β^3 = id` with `β ≠ id`, and that `β ∘ α ∘ β⁻¹ = α^4` with `β⁻¹ = β^2`. The maps are given
on `ℂ³`, not on `ℙ²`. The genus `3`, the order `21` of the group, the fixed points and the genera
of the quotients are not stated here. -/
@[book "prop:brc-klein-automorphisms"]
theorem brc_klein_automorphisms_book {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    IsSmoothProjectiveBook kleinBook 4 ∧
    (∀ v, eval (kleinAlphaBook ζ v) kleinBook = eval v kleinBook) ∧
    (∀ v, eval (kleinBetaBook v) kleinBook = eval v kleinBook) ∧
    (kleinAlphaBook ζ)^[7] = id ∧ kleinAlphaBook ζ ≠ id ∧
    kleinBetaBook^[3] = id ∧ kleinBetaBook ≠ id ∧
    kleinBetaBook ∘ kleinAlphaBook ζ ∘ kleinBetaBook^[2] = (kleinAlphaBook ζ)^[4] := by
  have h7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hne : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have h28 : ζ ^ 28 = 1 := by rw [show 28 = 7 * 4 by norm_num, pow_mul, h7, one_pow]
  have h14 : ζ ^ 14 = 1 := by rw [show 14 = 7 * 2 by norm_num, pow_mul, h7, one_pow]
  have h16 : ζ ^ 16 = ζ ^ 2 := by
    rw [show 16 = 7 * 2 + 2 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul]
  have h8 : ζ ^ 8 = ζ := by rw [show 8 = 7 + 1 by norm_num, pow_add, h7, one_mul, pow_one]
  refine ⟨klein_smooth_book, eval_kleinAlphaBook h7, eval_kleinBetaBook, ?_, ?_, ?_, ?_, ?_⟩
  · funext v
    rw [kleinAlphaBook_iterate]
    funext i
    fin_cases i <;> simp [h7, h28, h14]
  · intro h
    have h1 := congrFun (congrFun h ![1, 1, 1]) 0
    exact hne (by simpa [kleinAlphaBook] using h1)
  · funext v i
    change kleinBetaBook (kleinBetaBook (kleinBetaBook v)) i = v i
    fin_cases i <;> rfl
  · intro h
    have h1 := congrFun (congrFun h ![1, 0, 0]) 0
    simp [kleinBetaBook] at h1
  · funext v
    rw [kleinAlphaBook_iterate]
    change kleinBetaBook (kleinAlphaBook ζ (kleinBetaBook (kleinBetaBook v))) = _
    funext i
    fin_cases i <;> simp [kleinAlphaBook, kleinBetaBook, h16, h8]

end Klein

end Math3.G6
