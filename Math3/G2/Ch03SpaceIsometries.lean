/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Math3.G2.Ch02PlaneIsometries

/-!
# G2 Chapter 3: Isometries of space

The statements of Chapter 3 of G2 Classical Geometry. Space is `EuclideanSpace ℝ (Fin 3)`,
written `𝔼³` here. The cross product is Mathlib's `crossProduct` on `Fin 3 → ℝ`, moved to `𝔼³`
as `cross3`. The rotation `R_{u, θ}` by the angle `θ` about the unit vector `u` is `rotAbout u θ`,
the map of Rodrigues's formula: it fixes `u` and turns each vector at right angles to `u` by `θ`,
by `rotAbout_perp`. Its matrix is `rodMatrix u θ = I + sin θ K + (1 - cos θ) K²`, with the
matrix `K = skewMatrix u` of `x ↦ u × x`.

Not stated: the four reflections theorem (`thm:isp-four-reflections`), Euler's rotation theorem
(`thm:isp-euler`), the two reflections in planes (`prop:isp-two-reflections`), the
classification of isometries of space (`thm:isp-classification`), the regular polyhedra
(`def:isp-regular-polyhedron`, `def:isp-schlafli`, `thm:isp-five-solids`, `def:isp-dual`), the
conjugate rotations (`lem:isp-conjugate`), the rotation groups of the solids
(`prop:isp-order`, `prop:isp-dual-group`, `thm:isp-tetrahedral`, `thm:isp-octahedral`,
`thm:isp-icosahedral`), the pole equation (`prop:isp-pole-counting`), and the finite subgroups
of `SO(3)` and `O(3)` (`thm:isp-finite-so3`, `thm:isp-finite-o3`). They need convex polyhedra
and the action of a group on its poles, and they are left for a later pass.
-/

namespace Math3.G2

noncomputable section

open Module Real
open scoped InnerProductSpace

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)

/-- The orthogonal group `O(3)`: the orthogonal `3 × 3` matrices. Its subgroup `SO(3)` of the
matrices with determinant `1` is Mathlib's `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, and the
group `E(3)` of the isometries of space is `𝔼³ ≃ᵢ 𝔼³`. -/
@[book "def:isp-orthogonal"]
abbrev ispO3 : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.orthogonalGroup (Fin 3) ℝ

/-- **Proposition (isometries of space are affine).** A map `f` of space is an isometry exactly
when `f(x) = Ax + b` for a matrix `A` in `O(3)` and a vector `b`. The pair `(A, b)` is unique. -/
@[book "prop:isp-affine"]
theorem isp_affine (f : 𝔼³ → 𝔼³) :
    (Isometry f ↔
        ∃ A ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ b, ∀ x, f x = A.toEuclideanLin x + b) ∧
      ∀ (A A' : Matrix (Fin 3) (Fin 3) ℝ) (b b' : 𝔼³), (∀ x, f x = A.toEuclideanLin x + b) →
        (∀ x, f x = A'.toEuclideanLin x + b') → A = A' ∧ b = b' := by
  refine ⟨isometry_iff_exists_orthogonal f, fun A A' b b' h h' => ?_⟩
  have hb : b = b' := by
    have := (h 0).symm.trans (h' 0)
    rwa [map_zero, map_zero, zero_add, zero_add] at this
  refine ⟨Matrix.toEuclideanLin.injective (LinearMap.ext fun x => ?_), hb⟩
  have := (h x).symm.trans (h' x)
  rw [hb] at this
  exact add_right_cancel this

/-! ### Rotations about a line -/

/-- The cross product `u × x` of two vectors of space. -/
def cross3 (u x : 𝔼³) : 𝔼³ := WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp x))

/-- The matrix `K` of the map `x ↦ u × x`. -/
def skewMatrix (u : 𝔼³) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]

/-- The matrix `I + sin θ K + (1 - cos θ) K²` of the rotation by `θ` about `u`. -/
def rodMatrix (u : 𝔼³) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + sin θ • skewMatrix u + (1 - cos θ) • skewMatrix u ^ 2

/-- The rotation `R_{u, θ}` by the angle `θ` about the unit vector `u`, by Rodrigues's formula:
`x ↦ cos θ x + sin θ (u × x) + (1 - cos θ)(u · x) u`. -/
def rotAbout (u : 𝔼³) (θ : ℝ) (x : 𝔼³) : 𝔼³ :=
  cos θ • x + sin θ • cross3 u x + ((1 - cos θ) * ⟪u, x⟫_ℝ) • u

/-- The rotation by `θ` about the line through `C` with the unit direction `u`. -/
def rotLine (C u : 𝔼³) (θ : ℝ) (x : 𝔼³) : 𝔼³ := C + rotAbout u θ (x - C)

/-- The reflection in the plane through `C` with the unit normal `n`. -/
def spaceReflection (C n x : 𝔼³) : 𝔼³ := x - (2 * ⟪x - C, n⟫_ℝ) • n

theorem inner3 (u x : 𝔼³) : ⟪u, x⟫_ℝ = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem norm3 {u : 𝔼³} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner3, hu] at h
  linear_combination h

theorem cross3_self (u : 𝔼³) : cross3 u u = 0 := by
  simp [cross3, cross_self]

theorem rotAbout_self {u : 𝔼³} (hu : ‖u‖ = 1) (θ : ℝ) : rotAbout u θ u = u := by
  rw [rotAbout, cross3_self, real_inner_self_eq_norm_sq, hu]
  module

/-- The rotation turns each vector `v` at right angles to `u` by `θ`, in the plane of `v` and
`u × v`. -/
theorem rotAbout_perp (u : 𝔼³) (θ : ℝ) {v : 𝔼³} (hv : ⟪u, v⟫_ℝ = 0) :
    rotAbout u θ v = cos θ • v + sin θ • cross3 u v := by
  rw [rotAbout, hv, mul_zero, zero_smul, add_zero]

/-- **Theorem (Rodrigues's formula).** Let `u` be a unit vector. The rotation by `θ` about `u` is
`R_{u, θ} x = cos θ x + sin θ (u × x) + (1 - cos θ)(u · x) u`, and its matrix is
`I + sin θ K + (1 - cos θ) K²`. The rotation fixes `u`.

In Lean: `rotAbout u θ` is the map of the formula. The theorem gives its matrix, shows that it
fixes `u`, and shows that it turns each vector `v` at right angles to `u` by `θ`, in the plane
of `v` and `u × v`. So it is the rotation by `θ` about `u`. -/
@[book "thm:isp-rodrigues"]
theorem isp_rodrigues {u : 𝔼³} (hu : ‖u‖ = 1) (θ : ℝ) :
    (∀ x, (rodMatrix u θ).toEuclideanLin x = rotAbout u θ x) ∧ rotAbout u θ u = u ∧
      ∀ v, ⟪u, v⟫_ℝ = 0 → rotAbout u θ v = cos θ • v + sin θ • cross3 u v := by
  refine ⟨fun x => ?_, rotAbout_self hu θ, fun v hv => rotAbout_perp u θ hv⟩
  have hU := norm3 hu
  ext i
  fin_cases i
  · have h' : (cos θ - 1) * x 0 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = (cos θ - 1) * x 0 := by
      rw [hU, mul_one]
    simp [rodMatrix, skewMatrix, rotAbout, cross3, cross_apply, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three, inner3, sq]
    linarith [h']
  · have h' : (cos θ - 1) * x 1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = (cos θ - 1) * x 1 := by
      rw [hU, mul_one]
    simp [rodMatrix, skewMatrix, rotAbout, cross3, cross_apply, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three, inner3, sq]
    linarith [h']
  · have h' : (cos θ - 1) * x 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = (cos θ - 1) * x 2 := by
      rw [hU, mul_one]
    simp [rodMatrix, skewMatrix, rotAbout, cross3, cross_apply, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three, inner3, sq]
    linarith [h']

/-- The axis of rotation of a matrix `A`: the subspace of the vectors that `A` fixes. For
`A ≠ I` in `SO(3)` it is the line `ℝu` of Euler's theorem, and `θ` is the angle of `A` when
`IsRotationAngle A θ`. -/
@[book "def:isp-axis"]
def rotationAxis (A : Matrix (Fin 3) (Fin 3) ℝ) : Submodule ℝ 𝔼³ :=
  LinearMap.ker (A.toEuclideanLin - LinearMap.id)

/-- The angle `θ` of a rotation matrix `A`: `A = R_{u, θ}` for a unit vector `u`, with
`0 ≤ θ ≤ π`. -/
def IsRotationAngle (A : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ π ∧ ∃ u : 𝔼³, ‖u‖ = 1 ∧ A = rodMatrix u θ

theorem rodMatrix_trace {u : 𝔼³} (hu : ‖u‖ = 1) (θ : ℝ) :
    (rodMatrix u θ).trace = 1 + 2 * cos θ := by
  have hU := norm3 hu
  have h' : 2 * (cos θ - 1) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = 2 * (cos θ - 1) := by
    rw [hU, mul_one]
  simp [Matrix.trace, Fin.sum_univ_three, rodMatrix, skewMatrix, sq]
  linarith [h']

theorem rodMatrix_skew (u : 𝔼³) (θ : ℝ) :
    WithLp.toLp 2 ![rodMatrix u θ 2 1 - rodMatrix u θ 1 2, rodMatrix u θ 0 2 - rodMatrix u θ 2 0,
      rodMatrix u θ 1 0 - rodMatrix u θ 0 1] = (2 * sin θ) • u := by
  ext i
  fin_cases i <;> simp [rodMatrix, skewMatrix, sq] <;> ring

theorem cos_ne_one_of_rodMatrix_ne_one {u : 𝔼³} {θ : ℝ} (hA : rodMatrix u θ ≠ 1) : cos θ ≠ 1 := by
  intro hc
  have hs : sin θ = 0 := by
    have h := sin_sq_add_cos_sq θ
    rw [hc] at h
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  exact hA (by simp [rodMatrix, hc, hs])

theorem eq_smul_of_rotAbout_eq {u : 𝔼³} (hu : ‖u‖ = 1) {θ : ℝ} (hc : cos θ ≠ 1) {x : 𝔼³}
    (h : rotAbout u θ x = x) : ∃ c : ℝ, x = c • u := by
  have hU := norm3 hu
  obtain ⟨a, ha⟩ : ∃ a, a = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := ⟨_, rfl⟩
  have e0 : cos θ * x 0 + sin θ * (u 1 * x 2 - u 2 * x 1) +
      (1 - cos θ) * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) * u 0 = x 0 := by
    simpa [rotAbout, cross3, cross_apply, inner3] using congrArg (fun y : 𝔼³ => y 0) h
  have e1 : cos θ * x 1 + sin θ * (u 2 * x 0 - u 0 * x 2) +
      (1 - cos θ) * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) * u 1 = x 1 := by
    simpa [rotAbout, cross3, cross_apply, inner3] using congrArg (fun y : 𝔼³ => y 1) h
  have e2 : cos θ * x 2 + sin θ * (u 0 * x 1 - u 1 * x 0) +
      (1 - cos θ) * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) * u 2 = x 2 := by
    simpa [rotAbout, cross3, cross_apply, inner3] using congrArg (fun y : 𝔼³ => y 2) h
  have h1 : (1 - cos θ) * (a ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 0 := by
    linear_combination x 0 * e0 + x 1 * e1 + x 2 * e2 +
      (1 - cos θ) * (a + (u 0 * x 0 + u 1 * x 1 + u 2 * x 2)) * ha
  have h2 : a ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc.symm))
  have h3 : (x 0 - a * u 0) ^ 2 + (x 1 - a * u 1) ^ 2 + (x 2 - a * u 2) ^ 2 = 0 := by
    linear_combination (-1) * h2 + a ^ 2 * hU + 2 * a * ha
  obtain ⟨h01, h2'⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)).1 h3
  obtain ⟨h0', h1'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h01
  have q0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0'
  have q1 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1'
  have q2 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2'
  refine ⟨a, ?_⟩
  ext i
  fin_cases i
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-- **Proposition (the angle from the trace).** Let `A = R_{u, θ}`. Then `tr A = 1 + 2 cos θ`,
`(a₃₂ - a₂₃, a₁₃ - a₃₁, a₂₁ - a₁₂) = 2 sin θ u`, and, when `A ≠ I`, the axis of `A` is the line
`ℝu`. -/
@[book "prop:isp-trace-angle"]
theorem isp_trace_angle {u : 𝔼³} (hu : ‖u‖ = 1) (θ : ℝ) :
    (rodMatrix u θ).trace = 1 + 2 * cos θ ∧
      WithLp.toLp 2 ![rodMatrix u θ 2 1 - rodMatrix u θ 1 2, rodMatrix u θ 0 2 - rodMatrix u θ 2 0,
        rodMatrix u θ 1 0 - rodMatrix u θ 0 1] = (2 * sin θ) • u ∧
      (rodMatrix u θ ≠ 1 → ∀ x, x ∈ rotationAxis (rodMatrix u θ) ↔ ∃ c : ℝ, x = c • u) := by
  refine ⟨rodMatrix_trace hu θ, rodMatrix_skew u θ, fun hA x => ?_⟩
  have hrod := (isp_rodrigues hu θ).1
  simp only [rotationAxis, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, hrod]
  refine ⟨eq_smul_of_rotAbout_eq hu (cos_ne_one_of_rodMatrix_ne_one hA), ?_⟩
  rintro ⟨c, rfl⟩
  rw [← hrod, map_smul, hrod, rotAbout_self hu]

/-! ### Screw motions and rotary reflections -/

/-- A screw motion is a rotation about a line `ℓ` by an angle `θ ≠ 0`, followed by a translation
by a vector `t ≠ 0` parallel to `ℓ`. Here `ℓ` passes through `C` with the unit direction `u`,
the angle `θ` is not a multiple of `2π`, and `t = s u` with `s ≠ 0`. -/
@[book "def:isp-screw"]
def IsScrewMotion (f : 𝔼³ → 𝔼³) : Prop :=
  ∃ (C u : 𝔼³) (θ s : ℝ), ‖u‖ = 1 ∧ cos θ ≠ 1 ∧ s ≠ 0 ∧ ∀ x, f x = rotLine C u θ x + s • u

/-- A rotary reflection is a rotation about a line `ℓ` by an angle `θ ≠ 0`, followed by the
reflection in a plane perpendicular to `ℓ`. Here `ℓ` passes through `C` with the unit direction
`u`, and the plane passes through `C` with the normal `u`. -/
@[book "def:isp-rotary-reflection"]
def IsRotaryReflection (f : 𝔼³ → 𝔼³) : Prop :=
  ∃ (C u : 𝔼³) (θ : ℝ), ‖u‖ = 1 ∧ cos θ ≠ 1 ∧ ∀ x, f x = spaceReflection C u (rotLine C u θ x)

/-- The rotary reflection with `θ = π` is the point reflection `x ↦ 2C - x`. -/
theorem rotaryReflection_pi (C : 𝔼³) {u : 𝔼³} (hu : ‖u‖ = 1) (x : 𝔼³) :
    spaceReflection C u (rotLine C u π x) = (2 : ℝ) • C - x := by
  have hz : rotLine C u π x = C + (-(x - C) + (2 * ⟪u, x - C⟫_ℝ) • u) := by
    rw [rotLine, rotAbout, cos_pi, sin_pi]
    module
  have hi : ⟪rotLine C u π x - C, u⟫_ℝ = ⟪u, x - C⟫_ℝ := by
    rw [hz, add_sub_cancel_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u (x - C)]
    ring
  rw [spaceReflection, hi, hz]
  module

/-! ### Poles and the direct part -/

/-- A pole of a finite group `G` of rotations is a unit vector `p` with `gp = p` for some
`g ≠ I` in `G`. Here `G` is a set of matrices. -/
@[book "def:isp-pole"]
def IsPole (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (p : 𝔼³) : Prop :=
  ‖p‖ = 1 ∧ ∃ g ∈ G, g ≠ 1 ∧ g.toEuclideanLin p = p

/-- The determinant on `O(3)`, as a homomorphism to `ℝ`. -/
def o3Det : Matrix.orthogonalGroup (Fin 3) ℝ →* ℝ where
  toFun A := (A : Matrix (Fin 3) (Fin 3) ℝ).det
  map_one' := Matrix.det_one
  map_mul' A B := Matrix.det_mul (A : Matrix (Fin 3) (Fin 3) ℝ) B

/-- `SO(3)` as a subgroup of `O(3)`: the kernel of the determinant. -/
def so3Sub : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) := o3Det.ker

theorem o3Det_eq (A : Matrix.orthogonalGroup (Fin 3) ℝ) : o3Det A = 1 ∨ o3Det A = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h' : (o3Det A - 1) * (o3Det A + 1) = 0 := by
    change ((A : Matrix (Fin 3) (Fin 3) ℝ).det - 1) * ((A : Matrix (Fin 3) (Fin 3) ℝ).det + 1) = 0
    linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- **Lemma (the direct part).** Let `G` be a subgroup of `O(3)` and `H = G ∩ SO(3)`. Then
`H = G`, or `H` has index `2` in `G`. -/
@[book "lem:isp-index-two"]
theorem isp_index_two (G : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ)) :
    G ≤ so3Sub ∨ (so3Sub.subgroupOf G).index = 2 := by
  by_cases hG : G ≤ so3Sub
  · exact Or.inl hG
  right
  obtain ⟨a, haG, haK⟩ := IsConcreteLE.not_le_iff_exists.1 hG
  have ha : o3Det a = -1 := (o3Det_eq a).resolve_left haK
  rw [Subgroup.index_eq_two_iff']
  refine ⟨⟨a, haG⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, so3Sub, MonoidHom.mem_ker, map_mul, ha]
  rcases o3Det_eq b with hb | hb <;> norm_num [hb]

/-! ### The Schläfli inequality -/

/-- **Proposition (the Schläfli inequality).** A regular polyhedron `{p, q}` with `V` vertices,
`E` edges and `F` faces has `1/p + 1/q = 1/2 + 1/E`, `V = 2E/q` and `F = 2E/p`. In particular
`(p - 2)(q - 2) < 4`.

In Lean: the polyhedron enters through the counts that the proof uses: Euler's formula
`V - E + F = 2`, `qV = 2E` (each vertex is on `q` edges) and `pF = 2E` (each face has `p`
edges), with `p, q ≥ 3`. -/
theorem isp_schlafli_inequality {p q V E F : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hEuler : V + F = E + 2) (hV : q * V = 2 * E) (hF : p * F = 2 * E) :
    (1 / p + 1 / q : ℝ) = 1 / 2 + 1 / E ∧ (V : ℝ) = 2 * E / q ∧ (F : ℝ) = 2 * E / p ∧
      (p - 2) * (q - 2) < 4 := by
  have hE' : (V : ℝ) + F = E + 2 := by exact_mod_cast hEuler
  have hV' : (q : ℝ) * V = 2 * E := by exact_mod_cast hV
  have hF' : (p : ℝ) * F = 2 * E := by exact_mod_cast hF
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have key : (p : ℝ) * q * E + 2 * p * q = 2 * E * (p + q) := by
    linear_combination (-(p * q : ℝ)) * hE' + (p : ℝ) * hV' + (q : ℝ) * hF'
  have hEpos : (0 : ℝ) < E := by
    by_contra h0
    have h0' : (E : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg E)
    rw [h0'] at key
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ hp0.ne' hq0.ne', div_add_div _ _ two_ne_zero hEpos.ne',
      div_eq_div_iff (mul_pos hp0 hq0).ne' (mul_pos two_pos hEpos).ne']
    linear_combination (-1 : ℝ) * key
  · rw [eq_div_iff hq0.ne']
    linear_combination hV'
  · rw [eq_div_iff hp0.ne']
    linear_combination hF'
  · have hlt : (p : ℝ) * q < 2 * (p + q) := by nlinarith
    have hlt' : p * q < 2 * (p + q) := by exact_mod_cast hlt
    zify [(by omega : 2 ≤ p), (by omega : 2 ≤ q)] at hlt' ⊢
    nlinarith

end

end Math3.G2
