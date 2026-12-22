/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Isometry
import Math3.G2.Ch02PlaneIsometries

/-!
# G2 Chapter 4: Frieze and wallpaper groups

The statements of Chapter 4 of G2 Classical Geometry. The group `E(2)` is `𝔼² ≃ᵢ 𝔼²`, in which
`g * h` is the map `g ∘ h`. A subgroup `G` of `E(2)` is a `Subgroup (𝔼² ≃ᵢ 𝔼²)`. Each element
`g` is the map `x ↦ Ax + b` with `A` in `O(2)`, by `isometry_iff_exists_orthogonal`, and its
linear part `A` is `linPart g`.

Not stated: the discrete groups of vectors (`lem:wpg-discrete-translations`), the seven frieze
groups (`thm:wpg-seven-friezes`), the reduced bases (`prop:wpg-reduced-basis`), the five lattice
types (`thm:wpg-five-lattices`, `def:wpg-lattice-type`), the crystallographic restriction
(`thm:wpg-crystallographic`), the ten point groups (`thm:wpg-ten-point-groups`), the lattices with
a mirror (`lem:wpg-reflection-lattice`), the seventeen wallpaper groups (`thm:wpg-seventeen`),
fundamental domains and their area (`def:wpg-fundamental-domain`, `prop:wpg-domain-area`), and
the orbifold signature and its cost (`def:wpg-orbifold-signature`, `thm:wpg-cost`). They need the
symmetry group of a lattice, areas of regions with a boundary of arcs and the classes of
rotation centres, and they are left for a later pass.
-/

namespace Math3.G2

open scoped InnerProductSpace

local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-! ### The linear part -/

/-- The linear part `A` of an isometry `g : x ↦ Ax + b`. -/
noncomputable def linPart (g : 𝔼² ≃ᵢ 𝔼²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm g.isometry.affineIsometryOfStrictConvexSpace.linearIsometry.toLinearMap

theorem linPart_apply (g : 𝔼² ≃ᵢ 𝔼²) (x : 𝔼²) : (linPart g).toEuclideanLin x = g x - g 0 := by
  rw [linPart, LinearEquiv.apply_symm_apply]
  have h := g.isometry.affineIsometryOfStrictConvexSpace.map_vsub x 0
  simpa [Isometry.coe_affineIsometryOfStrictConvexSpace] using h

theorem linPart_sub (g : 𝔼² ≃ᵢ 𝔼²) (a b : 𝔼²) : g a - g b = (linPart g).toEuclideanLin (a - b) := by
  rw [map_sub, linPart_apply, linPart_apply]
  abel

theorem linPart_mem (g : 𝔼² ≃ᵢ 𝔼²) : linPart g ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (norm_toEuclideanLin_iff _).1 fun x => by
    rw [linPart_apply, ← dist_eq_norm, g.dist_eq, dist_zero_right]

theorem linPart_one : linPart (1 : 𝔼² ≃ᵢ 𝔼²) = 1 := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x => ?_)
  rw [linPart_apply]
  simp

theorem linPart_mul (g h : 𝔼² ≃ᵢ 𝔼²) : linPart (g * h) = linPart g * linPart h := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, linPart_apply (g * h), linPart_apply h,
    IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, linPart_sub]

theorem linPart_eq_one_iff (g : 𝔼² ≃ᵢ 𝔼²) : linPart g = 1 ↔ ∃ v, ∀ x, g x = x + v := by
  constructor
  · intro h
    refine ⟨g 0, fun x => ?_⟩
    have hx := linPart_apply g x
    rw [h, Matrix.toLpLin_one, LinearMap.id_apply] at hx
    exact (eq_sub_iff_add_eq.1 hx).symm
  · rintro ⟨v, hv⟩
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x => ?_)
    rw [linPart_apply, hv, hv, zero_add, add_sub_cancel_right]
    simp

/-- The map `p : E(2) → O(2)` that sends each isometry to its linear part. -/
noncomputable def pointHom : (𝔼² ≃ᵢ 𝔼²) →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun g := ⟨linPart g, linPart_mem g⟩
  map_one' := Subtype.ext linPart_one
  map_mul' g h := Subtype.ext (linPart_mul g h)

/-! ### Discrete groups, translations and the point group -/

/-- A subgroup `G` of `E(2)` is a discrete group of isometries when, for each point `P` and each
disc `D`, only finitely many of the points `g(P)` with `g ∈ G` lie in `D`. Here `D` is the
closed disc with the centre `C` and the radius `r`. -/
@[book "def:wpg-discrete"]
def IsDiscreteGroup (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Prop :=
  ∀ (P C : 𝔼²) (r : ℝ), {Q | (∃ g ∈ G, g P = Q) ∧ dist Q C ≤ r}.Finite

/-- The translation subgroup `T` of `G`: the translations in `G`. -/
@[book "def:wpg-translation-subgroup"]
def translations (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Set (𝔼² ≃ᵢ 𝔼²) :=
  {g | g ∈ G ∧ ∃ v, ∀ x, g x = x + v}

/-- The vectors `Λ = {v : τ_v ∈ G}` of the translations in `G`. -/
def transVectors (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Set 𝔼² :=
  {v | ∃ g ∈ G, ∀ x, g x = x + v}

/-- The point group `G₀` of `G`: the linear parts of the elements of `G`. -/
@[book "def:wpg-point-group"]
noncomputable def pointGroup (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  linPart '' (G : Set (𝔼² ≃ᵢ 𝔼²))

/-- **Proposition (the point group is a quotient).** The map `p : E(2) → O(2)` that sends each
isometry to its linear part is a homomorphism (`pointHom`). On `G`, its kernel is the set `T` of
the translations in `G` and its image is `G₀`. So `T` is a normal subgroup of `G`, and
`G / T ≅ G₀`. -/
@[book "prop:wpg-exact-sequence"]
theorem wpg_exact_sequence (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) :
    (∀ g ∈ G, pointHom g = 1 ↔ g ∈ translations G) ∧
      Subtype.val '' (G.map pointHom : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) = pointGroup G ∧
      (pointHom.ker.subgroupOf G).Normal ∧
      Nonempty (G ⧸ (pointHom.domRestrict G).ker ≃* G.map pointHom) := by
  refine ⟨fun g hg => ⟨fun h => ⟨hg, (linPart_eq_one_iff g).1 (congrArg Subtype.val h)⟩,
    fun h => Subtype.ext ((linPart_eq_one_iff g).2 h.2)⟩, ?_, ?_, ?_⟩
  · ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hB
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨pointHom g, Subgroup.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩
  · change (pointHom.domRestrict G).ker.Normal
    infer_instance
  · exact ⟨(QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr (by simp))⟩

/-- **Proposition (the point group keeps the translations).** If `A ∈ G₀` and `v ∈ Λ`, then
`Av ∈ Λ`. So each matrix of `G₀` maps `Λ` onto `Λ`. -/
@[book "prop:wpg-point-group-acts"]
theorem wpg_point_group_acts (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) :
    (∀ A ∈ pointGroup G, ∀ v ∈ transVectors G, A.toEuclideanLin v ∈ transVectors G) ∧
      ∀ A ∈ pointGroup G, A.toEuclideanLin '' transVectors G = transVectors G := by
  have acts : ∀ g ∈ G, ∀ v ∈ transVectors G, (linPart g).toEuclideanLin v ∈ transVectors G := by
    rintro g hg v ⟨h, hh, hv⟩
    refine ⟨g * h * g⁻¹, G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg), fun x => ?_⟩
    have e := linPart_sub g (g⁻¹ x + v) (g⁻¹ x)
    rw [add_sub_cancel_left, IsometryEquiv.apply_inv_self] at e
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hv, ← e, add_sub_cancel]
  refine ⟨fun A ⟨g, hg, hA⟩ v hv => hA ▸ acts g hg v hv, ?_⟩
  rintro A ⟨g, hg, rfl⟩
  refine subset_antisymm (Set.image_subset_iff.2 fun v hv => acts g hg v hv) fun w hw => ?_
  refine ⟨(linPart g⁻¹).toEuclideanLin w, acts _ (G.inv_mem hg) w hw, ?_⟩
  have h1 : linPart g * linPart g⁻¹ = 1 := by
    rw [← linPart_mul, mul_inv_cancel, linPart_one]
  calc (linPart g).toEuclideanLin ((linPart g⁻¹).toEuclideanLin w)
      = (linPart g * linPart g⁻¹).toEuclideanLin w := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = w := by
        rw [h1]
        simp

/-- A frieze group is a discrete group of isometries whose set of translation vectors is
`Λ = ℤu` for a vector `u ≠ 0`. -/
@[book "def:wpg-frieze-group"]
def IsFriezeGroup (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Prop :=
  IsDiscreteGroup G ∧ ∃ u : 𝔼², u ≠ 0 ∧ transVectors G = Set.range fun n : ℤ => n • u

/-! ### Lattices -/

/-- The set `ℤu + ℤv` of the vectors `mu + nv` with integers `m` and `n`. -/
def latticeOf (u v : 𝔼²) : Set 𝔼² := {w | ∃ m n : ℤ, w = m • u + n • v}

/-- The cell of the basis `u`, `v`: the parallelogram with the corners `0`, `u`, `u + v`
and `v`. -/
def latticeCell (u v : 𝔼²) : Set 𝔼² :=
  {w | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ w = s • u + t • v}

/-- A plane lattice is a set `Λ = ℤu + ℤv` of vectors, where `u` and `v` are linearly
independent. The pair `u`, `v` is a basis of `Λ`, and `latticeCell u v` is a cell of `Λ`. -/
@[book "def:wpg-lattice"]
def IsPlaneLattice (Λ : Set 𝔼²) : Prop :=
  ∃ u v : 𝔼², LinearIndependent ℝ ![u, v] ∧ Λ = latticeOf u v

/-- A reduced basis of a plane lattice `Λ` is a basis `u`, `v` with `‖u‖ ≤ ‖v‖` and
`2|u · v| ≤ ‖u‖²`. -/
@[book "def:wpg-reduced-basis"]
def IsReducedBasis (Λ : Set 𝔼²) (u v : 𝔼²) : Prop :=
  LinearIndependent ℝ ![u, v] ∧ Λ = latticeOf u v ∧ ‖u‖ ≤ ‖v‖ ∧ 2 * |⟪u, v⟫_ℝ| ≤ ‖u‖ ^ 2

/-! ### Wallpaper groups -/

/-- A wallpaper group is a discrete subgroup `G` of `E(2)` whose translation subgroup contains
two translations with linearly independent vectors. -/
@[book "def:wpg-wallpaper-group"]
def IsWallpaperGroup (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Prop :=
  IsDiscreteGroup G ∧ ∃ u ∈ transVectors G, ∃ v ∈ transVectors G, LinearIndependent ℝ ![u, v]

/-- A wallpaper group `G` is symmorphic when there is a point `P` such that, for each `A` in
`G₀`, some element of `G` with the linear part `A` fixes `P`. -/
@[book "def:wpg-symmorphic"]
def IsSymmorphic (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) : Prop :=
  IsWallpaperGroup G ∧ ∃ P : 𝔼², ∀ A ∈ pointGroup G, ∃ g ∈ G, linPart g = A ∧ g P = P

theorem eq_of_linPart_eq {g h : 𝔼² ≃ᵢ 𝔼²} {P : 𝔼²} (hg : g P = P) (hh : h P = P)
    (hA : linPart g = linPart h) : g = h := by
  refine IsometryEquiv.ext fun x => ?_
  have e1 := linPart_sub g x P
  have e2 := linPart_sub h x P
  rw [hg] at e1
  rw [hh, ← hA, ← e1] at e2
  exact (sub_left_inj.1 e2).symm

/-- **Proposition (symmorphic groups split).** Let `P` be the point of the definition, and let
`G_P` be the stabilizer of `P` in `G`. Then `p` maps `G_P` one to one onto `G₀`, and `G` is the
semidirect product `T ⋊ G_P`: each `g ∈ G` is `ts` for exactly one translation `t ∈ T` and one
`s ∈ G_P`. The subgroup `T` is normal in `G` by `wpg_exact_sequence`. -/
@[book "prop:wpg-symmorphic-split"]
theorem wpg_symmorphic_split (G : Subgroup (𝔼² ≃ᵢ 𝔼²)) {P : 𝔼²}
    (hP : ∀ A ∈ pointGroup G, ∃ g ∈ G, linPart g = A ∧ g P = P) :
    Set.BijOn linPart {g | g ∈ G ∧ g P = P} (pointGroup G) ∧
      ∀ g ∈ G, ∃! ts : (𝔼² ≃ᵢ 𝔼²) × (𝔼² ≃ᵢ 𝔼²),
        ts.1 ∈ translations G ∧ ts.2 ∈ G ∧ ts.2 P = P ∧ g = ts.1 * ts.2 := by
  refine ⟨⟨fun g hg => ⟨g, hg.1, rfl⟩, fun g hg h hh hA => eq_of_linPart_eq hg.2 hh.2 hA,
    fun A hA => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨g, hg, hgA, hgP⟩ := hP A hA
    exact ⟨g, ⟨hg, hgP⟩, hgA⟩
  · obtain ⟨s, hs, hsA, hsP⟩ := hP (linPart g) ⟨g, hg, rfl⟩
    have hinv : linPart s * linPart s⁻¹ = 1 := by
      rw [← linPart_mul, mul_inv_cancel, linPart_one]
    refine ⟨(g * s⁻¹, s), ⟨⟨G.mul_mem hg (G.inv_mem hs), (linPart_eq_one_iff _).1 ?_⟩, hs, hsP,
      (inv_mul_cancel_right g s).symm⟩, ?_⟩
    · rw [linPart_mul, ← hsA, hinv]
    · rintro ts ⟨⟨-, ht'⟩, -, hs'P, hg'⟩
      have hs' : ts.2 = s := by
        refine eq_of_linPart_eq hs'P hsP ?_
        rw [hsA, hg', linPart_mul, (linPart_eq_one_iff ts.1).2 ht', one_mul]
      refine Prod.ext ?_ hs'
      rw [← hs']
      exact eq_mul_inv_of_mul_eq hg'.symm

end Math3.G2
