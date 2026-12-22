/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Algebra.Order.Round
import Math3.Core

/-!
# Fuchsian groups

This file states the parts of the chapter on Fuchsian groups that need only the action of
`SL(2, ℝ)` on the upper half plane `ℍ` and its hyperbolic metric. A Fuchsian group is taken as
a discrete subgroup of `SL(2, ℝ)` that contains `-1`, which is the same as a discrete subgroup
of `PSL(2, ℝ)`. The trace of an element other than `±1` decides whether it is elliptic,
parabolic or hyperbolic. A discrete group acts properly discontinuously on `ℍ`. The Dirichlet
domain and the cusps are defined. The matrices `S` and `T` generate `SL(2, ℤ)` and every point
of `ℍ` has a translate in the standard domain `F`. The reduction algorithm into `F` and the
algorithm for the data `μ, ν₂, ν₃, ν∞` and the genus of `X₀(N)` are given as functions.

Not stated here: the fixed points and the normal forms in the trace classification, the
converse of the discreteness theorem with the cyclic stabilizers and the invariant discs,
hyperbolic area with the area of triangles and polygons, the bisector lemma and the theorem on
Dirichlet domains, side pairings and the generation by them, Poincaré's polygon theorem and
triangle groups, the signature, the area formula with the least area and the Hurwitz bound,
the complex structure on the quotient `Γ \ ℍ`, the modular curves and the `j` invariant, the
genus formula with the count for `X₀(11)` in general form, and the moduli of tori. Mathlib has
no area measure and no geodesics on `ℍ`, and its quotient manifolds cover free actions only.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open UpperHalfPlane
open scoped MatrixGroups

section TraceTypes

/-- A matrix of `SL(2, ℝ)` that is a scalar matrix is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_scalarBook (g : SL(2, ℝ)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, ha⟩
  have hdet : a = 1 ∨ a = -1 := by
    have := g.det_coe
    rw [← ha] at this
    simpa [Matrix.det_fin_two] using this
  rcases hdet with rfl | rfl
  · apply h1
    ext i j
    rw [← ha]
    simp
  · apply h2
    ext i j
    rw [← ha, map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]

/-- **Proposition (types by the trace), in part.** Let `T ≠ 1` in `PSL(2, ℝ)` have the trace
`±τ`. 1. If `|τ| < 2`, then `T` is elliptic. It has exactly one fixed point `p` in `H`, and it
is conjugate to a rotation about `p`. 2. If `|τ| = 2`, then `T` is parabolic. It has exactly
one fixed point at infinity and none in `H`, and it is conjugate in `PSL(2, ℝ)` to
`z ↦ z ± 1`. 3. If `|τ| > 2`, then `T` is hyperbolic. It has exactly two fixed points at
infinity and none in `H`, and it is conjugate to `z ↦ λz` with `λ > 1` and
`√λ + 1/√λ = |τ|`.

In Lean: `T` is a matrix `g` of `SL(2, ℝ)` with `g ≠ 1` and `g ≠ -1`, and the three types are
those of Mathlib, by the sign of the discriminant `tr² - 4 det`, where parabolic also asks that
the matrix is not scalar. The statement is that `|tr g| < 2`, `|tr g| = 2` and `|tr g| > 2`
hold exactly for the elliptic, parabolic and hyperbolic `g`. The fixed points, the rotation
and the normal forms `z ↦ z ± 1` and `z ↦ λz` are not stated. -/
@[book "prop:fuch-trace-types"]
theorem trace_types_book (g : SL(2, ℝ)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic) ∧
    (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic) ∧
    (2 < |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic) := by
  have hns := eq_one_or_neg_one_of_scalarBook g h1 h2
  have hd : (g : Matrix (Fin 2) (Fin 2) ℝ).discr =
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 := by
    rw [Matrix.discr_fin_two, Matrix.SpecialLinearGroup.det_coe]
    ring
  unfold Matrix.IsElliptic Matrix.IsHyperbolic Matrix.IsParabolic
  rw [hd]
  generalize (g : Matrix (Fin 2) (Fin 2) ℝ).trace = t
  have ha := abs_nonneg t
  have hs : |t| ^ 2 = t ^ 2 := sq_abs t
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ⟨hns, ?_⟩, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith [mul_self_lt_mul_self ha h]
  · by_contra hc
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) (not_lt.1 hc)]
  · rw [← hs, h]
    norm_num
  · have hf : (|t| - 2) * (|t| + 2) = 0 := by linear_combination h.2 + hs
    rcases mul_eq_zero.1 hf with h' | h' <;> linarith
  · nlinarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2) h]
  · by_contra hc
    nlinarith [mul_self_le_mul_self ha (not_lt.1 hc)]

end TraceTypes

section Discrete

/-- **Definition (Fuchsian group).** A Fuchsian group is a subgroup `Γ` of `PSL(2, ℝ)` that is
discrete: there is a neighbourhood `W` of `{I, -I}` in `SL(2, ℝ) ⊂ ℝ⁴` such that no `±M ≠ 1`
in `Γ` has a matrix in `W`. The fixed point in `H` of an elliptic element of `Γ` is an
elliptic point of the Fuchsian group `Γ`. The number of elements of its stabilizer `Γ_p` is its
order.

In Lean: a subgroup of `PSL(2, ℝ)` is given by its preimage `Γ` in `SL(2, ℝ)`, which is a
subgroup that contains `-1`, and `Γ` is discrete in `PSL(2, ℝ)` exactly when it is discrete in
`SL(2, ℝ)` with the topology of `ℝ⁴`. Elliptic points and their orders are the definitions
`IsEllipticPointBook` and `ellipticOrderBook` below; the order halves the number of matrices
in the stabilizer, since `±M` give the same element of `PSL(2, ℝ)`. -/
@[book "def:fuch-fuchsian"]
def IsFuchsianBook (Γ : Subgroup SL(2, ℝ)) : Prop :=
  -1 ∈ Γ ∧ DiscreteTopology Γ

/-- The point `p` of `ℍ` is an elliptic point of `Γ` when an elliptic element of `Γ` fixes
it. -/
def IsEllipticPointBook (Γ : Subgroup SL(2, ℝ)) (p : ℍ) : Prop :=
  ∃ g ∈ Γ, (g : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic ∧ g • p = p

/-- The order of a point `p` of `ℍ` for `Γ`: the number of elements of the stabilizer of `p` in
the image of `Γ` in `PSL(2, ℝ)`, which is half the number of matrices in `Γ` that fix `p`. -/
noncomputable def ellipticOrderBook (Γ : Subgroup SL(2, ℝ)) (p : ℍ) : ℕ :=
  Nat.card (MulAction.stabilizer Γ p) / 2

/-- **Theorem (discrete groups), in part.** Let `Γ` be a subgroup of `PSL(2, ℝ)`. Then `Γ` is
discrete if and only if for each compact `K ⊂ H` there are only finitely many `g ∈ Γ` with
`gK ∩ K ≠ ∅`. In this case: 1. each stabilizer `Γ_p` with `p ∈ H` is a finite cyclic group;
2. each `p ∈ H` has arbitrarily small open discs `U` with `gU = U` for `g ∈ Γ_p` and
`gU ∩ U = ∅` for the other `g ∈ Γ`.

In Lean: the direction from discrete to the finiteness, for a discrete subgroup `Γ` of
`SL(2, ℝ)`. Mathlib's `ProperlyDiscontinuousSMul` asks that for compact `K` and `L` only
finitely many `g ∈ Γ` have `gK ∩ L ≠ ∅`, which contains the case `L = K`. The converse and
the parts 1 and 2 are not stated. -/
@[book "thm:fuch-discrete"]
theorem discrete_book (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ ℍ :=
  inferInstance

/-- **Definition (Dirichlet domain).** Let `p ∈ H` be a point with `Γ_p = {1}`. The Dirichlet
domain of `Γ` with centre `p` is `D_p = {z ∈ H : d(z, p) ≤ d(z, gp) for all g ∈ Γ}`.

In Lean: `d` is the hyperbolic distance of Mathlib on `ℍ`. The set is defined for every `p`;
the condition `Γ_p = {1}` is where the book uses it and is not part of the definition. -/
@[book "def:fuch-dirichlet-domain"]
def dirichletBook (Γ : Subgroup SL(2, ℝ)) (p : ℍ) : Set ℍ :=
  {z | ∀ g ∈ Γ, dist z p ≤ dist z (g • p)}

/-- **Definition (cusp).** A cusp of a Fuchsian group `Γ` is a point of `ℝ ∪ {∞}` that is the
fixed point of a parabolic element of `Γ`.

In Lean: `ℝ ∪ {∞}` is `OnePoint ℝ`, and the cusp is Mathlib's `IsCusp` for the image of `Γ`
in `GL(2, ℝ)`, acting by Möbius maps. -/
@[book "def:fuch-cusp"]
def IsCuspOfBook (Γ : Subgroup SL(2, ℝ)) (c : OnePoint ℝ) : Prop :=
  IsCusp c (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ))

end Discrete

section Modular

/-- **Proposition (the modular group), in part.** `F` is the Dirichlet domain of
`PSL(2, ℤ)` with centre `2i`, and `S` and `T` generate `PSL(2, ℤ)`. In `F` the elliptic points
are `i`, of order 2, and `ρ` and `ρ + 1`, of order 3.

In Lean: `S` and `T` generate `SL(2, ℤ)`, so their images generate `PSL(2, ℤ)`, and every
point of `ℍ` has a translate by `SL(2, ℤ)` in `F = {|Re z| ≤ 1/2, |z| ≥ 1}`, Mathlib's
`ModularGroup.fd`. That `F` is the Dirichlet domain with centre `2i` and the elliptic points
are not stated. -/
@[book "prop:fuch-modular-domain"]
theorem modular_domain_book :
    Subgroup.closure {ModularGroup.S, ModularGroup.T} = ⊤ ∧
      ∀ z : ℍ, ∃ g : SL(2, ℤ), g • z ∈ ModularGroup.fd :=
  ⟨SpecialLinearGroup.SL2Z_generators, ModularGroup.exists_smul_mem_fd⟩

/-- The point `w - n` for the integer `n` nearest to `Re w`. -/
noncomputable def shiftBook (w : ℍ) : ℍ :=
  ((-round w.re : ℤ) : ℝ) +ᵥ w

/-- The point `-1/w` of `ℍ`. -/
noncomputable def negInvBook (w : ℍ) : ℍ :=
  UpperHalfPlane.mk (-(w : ℂ))⁻¹ w.im_inv_neg_coe_pos

/-- The loop of the reduction algorithm, run for at most `k` rounds from `w` and `M`. -/
noncomputable def reduceLoopBook : ℕ → ℍ → SL(2, ℤ) → ℍ × SL(2, ℤ)
  | 0, w, M => (w, M)
  | k + 1, w, M =>
    if 1 ≤ ‖(shiftBook w : ℂ)‖ then (shiftBook w, ModularGroup.T ^ (-round w.re) * M)
    else reduceLoopBook k (negInvBook (shiftBook w))
      (ModularGroup.S * (ModularGroup.T ^ (-round w.re) * M))

/-- **Algorithm (reduction to the standard domain).** Input: a point `z ∈ H`. Output: a point
`w ∈ F` and a matrix `M ∈ SL₂(ℤ)` with `w = Mz`. 1. Let `w = z` and `M = I`. 2. Let `n` be an
integer nearest to `Re w`. Replace `w` by `w - n` and `M` by `T^{-n} M`. 3. If `|w| ≥ 1`,
return `w` and `M`. Otherwise replace `w` by `-1/w` and `M` by `SM`, and go to step 2.

In Lean: the steps run at most `k` rounds; `n` is `round (Re w)`. The theorem
`reduceBook_spec` shows that the output always has `w = Mz`. That the loop stops and that `w`
then lies in `F` is not proved, so the bound `k` stays an input. -/
@[book "alg:fuch-reduce"]
noncomputable def reduceBook (z : ℍ) (k : ℕ) : ℍ × SL(2, ℤ) :=
  reduceLoopBook k z 1

theorem reduceLoopBook_spec (z : ℍ) :
    ∀ (k : ℕ) (w : ℍ) (M : SL(2, ℤ)), w = M • z →
      (reduceLoopBook k w M).1 = (reduceLoopBook k w M).2 • z
  | 0, w, M, h => h
  | k + 1, w, M, h => by
    have h1 : shiftBook w = (ModularGroup.T ^ (-round w.re) * M) • z := by
      rw [mul_smul, modular_T_zpow_smul, ← h]
      rfl
    have h2 : negInvBook (shiftBook w) =
        (ModularGroup.S * (ModularGroup.T ^ (-round w.re) * M)) • z := by
      rw [mul_smul, ← h1, modular_S_smul]
      rfl
    rw [reduceLoopBook]
    split_ifs
    · exact h1
    · exact reduceLoopBook_spec z k _ _ h2

/-- The output `(w, M)` of the reduction algorithm satisfies `w = Mz`. -/
@[book "alg:fuch-reduce"]
theorem reduceBook_spec (z : ℍ) (k : ℕ) : (reduceBook z k).1 = (reduceBook z k).2 • z :=
  reduceLoopBook_spec z k z 1 (one_smul _ z).symm

end Modular

section Genus

/-- The units of `ℤ/N`, as the numbers below `N` prime to `N`. -/
def unitsModBook (N : ℕ) : List ℕ :=
  (List.range N).filter fun u => Nat.gcd u N == 1

/-- The lexicographic order on pairs, as a test. -/
def lexLtBook (q b : ℕ × ℕ) : Bool :=
  decide (q.1 < b.1) || (q.1 == b.1 && decide (q.2 < b.2))

/-- The least multiple `(uc, ud)` of `(c, d)` by a unit `u` of `ℤ/N`, in the lexicographic
order: the same pair for all pairs of one point `(c : d)` of `P¹(ℤ/N)`. -/
def canonBook (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (unitsModBook N).foldl
    (fun b u => if lexLtBook (u * p.1 % N, u * p.2 % N) b then (u * p.1 % N, u * p.2 % N) else b)
    (p.1 % N, p.2 % N)

/-- The points of `P¹(ℤ/N)`, each as its least pair. -/
def projLineBook (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).flatMap fun c => (List.range N).map fun d => (c, d)).filter fun p =>
    Nat.gcd (Nat.gcd p.1 p.2) N == 1 && canonBook N p == p

/-- The number of cycles of `(c : d) ↦ (c : c + d)` on `P¹(ℤ/N)`: each cycle is counted at its
least point, and the cycle of `(c : d)` is the set of `(c : d + kc)` with `k < N`. -/
def cuspCountBook (N : ℕ) : ℕ :=
  ((projLineBook N).filter fun p =>
    (List.range N).all fun k => !lexLtBook (canonBook N (p.1, (p.2 + k * p.1) % N)) p).length

/-- **Algorithm (the genus of `X₀(N)`).** Input: an integer `N ≥ 1`. Output: `μ`, `ν₂`, `ν₃`,
`ν∞` and the genus `g` of `X₀(N)`. 1. List the points `(c : d)` of `P¹(ℤ/N)`. Let `μ` be their
number. 2. Let `ν₂` and `ν₃` be the numbers of points with `(d : -c) = (c : d)` and with
`(d : d - c) = (c : d)`. 3. Let `ν∞` be the number of cycles of `(c : d) ↦ (c : c + d)`.
4. Return these numbers and `g` from `g = 1 + μ/12 - ν₂/4 - ν₃/3 - ν∞/2`.

In Lean: the output is `(μ, ν₂, ν₃, ν∞, g)`, with `g = (12 + μ - 3ν₂ - 4ν₃ - 6ν∞) / 12`. The
theorem `x0DataBook_spec` checks the values for `N = 1`, `2` and `11` by evaluation; that the
numbers are those of `X₀(N)` and that `g` is its genus is not proved here. -/
@[book "alg:fuch-genus"]
def x0DataBook (N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℤ :=
  let P := projLineBook N
  let mu := P.length
  let n2 := (P.filter fun p => canonBook N (p.2, (N - p.1) % N) == p).length
  let n3 := (P.filter fun p => canonBook N (p.2, (p.2 + N - p.1) % N) == p).length
  let nc := cuspCountBook N
  (mu, n2, n3, nc, (12 + mu - 3 * n2 - 4 * n3 - 6 * nc : ℤ) / 12)

/-- The data of `X₀(1)`, `X₀(2)` and `X₀(11)`: genus 0, 0 and 1, and `μ = 12`, `ν∞ = 2` for
`N = 11`. -/
@[book "alg:fuch-genus"]
theorem x0DataBook_spec :
    x0DataBook 1 = (1, 1, 1, 1, 0) ∧ x0DataBook 2 = (3, 1, 0, 2, 0) ∧
      x0DataBook 11 = (12, 0, 0, 2, 1) := by
  decide

end Genus

end Math3.G6
