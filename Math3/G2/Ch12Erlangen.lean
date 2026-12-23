/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Module
import Math3.G2.Ch10Hyperboloid

/-!
# G2 Chapter 12: Klein's Erlangen program and the three reflections theorem

The statements of Chapter 12 of G2 Classical Geometry. A group `G` acts on a set `X` by
`MulAction G X`, a figure is a set `F : Set X`, and `g • F` is the pointwise image. The real
projective plane is Mathlib's `ℙ ℝ (Fin 3 → ℝ)`, and the Lorentz form is `lorentz` of
Chapter 10. A bilinear form on a real vector space `V` is a `LinearMap.BilinForm ℝ V`.

Not stated: the chain of groups (`thm:erl-hierarchy`), the invariants of pairs and of four
points (`prop:erl-invariants-pairs`), the Cayley-Klein distance (`def:erl-cayley-klein-distance`),
the Klein distance is the hyperbolic distance (`thm:erl-klein-distance`), the Klein model is the
hyperbolic plane (`thm:erl-klein-isometric`), the elliptic distance as a cross ratio
(`prop:erl-elliptic-cayley-klein`), the Euclidean plane as a limit
(`prop:erl-euclidean-limit`), and the theorems of three reflections and of Cartan and
Dieudonné (`thm:erl-three-reflections`, `thm:erl-cartan-dieudonne`). They need the groups
`E(2)`, `Sim(2)` and `AGL₂(ℝ)` inside `PGL₃(ℝ)`, the cross ratio of the points where a line meets
a conic, and the induction on the dimension for the reflections, and they are left for a later
pass.
-/

namespace Math3.G2

open scoped Pointwise LinearAlgebra.Projectivization

/-! ### Klein geometries -/

/-- A Klein geometry `(X, G)`: a group `G` that acts transitively on a set `X`. -/
@[book "def:erl-klein-geometry"]
def IsKleinGeometry (G X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X

/-- A homogeneous space of `G`: a set `X` with a transitive action of `G`. The group acts on the
set `G ⧸ H` of the left cosets of a subgroup `H` by Mathlib's `MulAction G (G ⧸ H)`. -/
@[book "def:erl-homogeneous-space"]
def IsHomogeneousSpace (G X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X

section Klein

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- Two figures `F` and `F'` are congruent when `F' = g • F` for some `g` in `G`. -/
def Congruent (F F' : Set X) : Prop := ∃ g : G, F' = g • F

/-- An invariant on a set `𝓕` of figures that `G` maps to itself: a map `f` with
`f (g • F) = f F` for all `g` and all `F` in `𝓕`. -/
@[book "def:erl-invariant"]
def IsInvariant {β : Type*} (𝓕 : Set (Set X)) (f : Set X → β) : Prop :=
  (∀ g : G, ∀ F ∈ 𝓕, g • F ∈ 𝓕) ∧ ∀ g : G, ∀ F ∈ 𝓕, f (g • F) = f F

/-- A complete invariant: an invariant `f` such that `f F = f F'` implies that `F` and `F'` are
congruent. -/
def IsCompleteInvariant {β : Type*} (𝓕 : Set (Set X)) (f : Set X → β) : Prop :=
  IsInvariant G 𝓕 f ∧ ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, f F = f F' → Congruent G F F'

end Klein

/-- Let `G` act on a set `Φ` of figures, and let `P` be an invariant property. If `P` holds for
one figure of each orbit, then `P` holds for all figures. If `G` acts transitively, it is enough
that `P` holds for one figure. -/
@[book "prop:erl-transfer"]
theorem transfer {G Φ : Type*} [Group G] [MulAction G Φ] (P : Φ → Prop)
    (hP : ∀ (g : G) (F : Φ), P (g • F) ↔ P F) :
    ((∀ F, ∃ g : G, P (g • F)) → ∀ F, P F) ∧
    (∀ F₀ : Φ, (∀ F F' : Φ, ∃ g : G, g • F = F') → P F₀ → ∀ F, P F) := by
  refine ⟨fun h F => ?_, fun F₀ htr h F => ?_⟩
  · obtain ⟨g, hg⟩ := h F
    exact (hP g F).1 hg
  · obtain ⟨g, hg⟩ := htr F₀ F
    rw [← hg]
    exact (hP g F₀).2 h

/-- Let `G` act transitively on `X`, let `x` lie in `X`, and let `H = G_x`. The map
`G ⧸ H → X`, `g H ↦ g • x`, is a bijection that commutes with the action, the stabilizer of
`g • x` is `g H g⁻¹`, and for each subgroup `K` the action of `G` on `G ⧸ K` is transitive and
the stabilizer of the coset `K` is `K`. -/
@[book "thm:erl-homogeneous"]
theorem homogeneous {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (x : X) :
    Function.Bijective (MulAction.ofQuotientStabilizer G x) ∧
    (∀ (g : G) (c : G ⧸ MulAction.stabilizer G x),
      MulAction.ofQuotientStabilizer G x (g • c) = g • MulAction.ofQuotientStabilizer G x c) ∧
    (∀ g : G, MulAction.stabilizer G (g • x) =
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom) ∧
    (∀ K : Subgroup G, MulAction.IsPretransitive G (G ⧸ K) ∧
      MulAction.stabilizer G ((1 : G) : G ⧸ K) = K) := by
  refine ⟨⟨MulAction.injective_ofQuotientStabilizer G x, fun y => ?_⟩,
    MulAction.ofQuotientStabilizer_smul G x,
    fun g => MulAction.stabilizer_smul_eq_stabilizer_map_conj g x,
    fun K => ⟨inferInstance, MulAction.stabilizer_quotient K⟩⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  exact ⟨QuotientGroup.mk g, hg⟩

/-! ### The Klein model -/

/-- The Klein model: the points `[x]` of `ℝP²` with `⟨x, x⟩ < 0`, the open unit disc of the
chart `z ≠ 0`. Its lines are the chords, and its motions are the projective transformations that
map the circle `⟨x, x⟩ = 0` onto itself. -/
@[book "def:erl-klein-model"]
def kleinDisc : Set (ℙ ℝ (Fin 3 → ℝ)) := {p | lorentz p.rep p.rep < 0}

/-! ### Reflections of a form -/

section Reflection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The reflection `r_v(x) = x - 2 (B(x, v) / B(v, v)) v` of the form `B` in an anisotropic
vector `v`. -/
@[book "def:erl-form-reflection"]
noncomputable def formRefl (B : LinearMap.BilinForm ℝ V) (v x : V) : V :=
  x - (2 * B x v / B v v) • v

/-- Let `B` be symmetric, and let `x`, `y` be vectors with `B(x, x) = B(y, y)` and
`B(x - y, x - y) ≠ 0`. Then `r_{x - y}` swaps `x` and `y`. -/
@[book "lem:erl-reflection-moves-vector"]
theorem formRefl_swap (B : LinearMap.BilinForm ℝ V) (hB : ∀ u w, B u w = B w u) {x y : V}
    (hxy : B x x = B y y) (h : B (x - y) (x - y) ≠ 0) :
    formRefl B (x - y) x = y ∧ formRefl B (x - y) y = x := by
  have e1 : B (x - y) (x - y) = 2 * (B x x - B x y) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hB y x, ← hxy]
    ring
  have e2 : B x (x - y) = B x x - B x y := map_sub _ _ _
  have e3 : B y (x - y) = -(B x x - B x y) := by
    rw [map_sub, hB y x, ← hxy]
    ring
  have hne : B x x - B x y ≠ 0 := fun h0 => h (by rw [e1, h0, mul_zero])
  have c1 : 2 * (B x x - B x y) / (2 * (B x x - B x y)) = 1 :=
    div_self (mul_ne_zero two_ne_zero hne)
  have c2 : 2 * -(B x x - B x y) / (2 * (B x x - B x y)) = -1 := by
    rw [mul_neg, neg_div, c1]
  constructor
  · rw [formRefl, e2, e1, c1, one_smul, sub_sub_cancel]
  · rw [formRefl, e3, e1, c2]
    module

end Reflection

end Math3.G2
