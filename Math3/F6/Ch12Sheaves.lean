/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Stalks
import Math3.F6.Ch11KanExtensions

/-!
# F6 Chapter 12: Sheaves

The statements of Chapter 12 of F6 Category Theory. The category of open sets of a space `X` is
`Opens X`, a presheaf of sets on `X` is a `TopCat.Presheaf (Type u) X`, and a sheaf is a
`TopCat.Sheaf (Type u) X`. The stalk of `F` at `x` is `F.stalk x`, the germ of a section is
`F.germ U x hx s`, and the étalé space is `F.EtaleSpace`.

These statements are not stated here: the sheaves on discrete, Sierpiński and finite spaces
(`prop:shv-discrete`, `prop:shv-sierpinski`, `prop:shv-finite`), since each is an equivalence of
categories with two long directions; the constant presheaf on a space with connected open sets
`prop:shv-constant-connected`, since the gluing over a connected open set by a clopen argument and
the converse take over 150 lines; the equivalence of sheaves with local homeomorphisms
`thm:shv-etale-equivalence`, since Mathlib has the étalé space as a type but no topology on it and
no proof that its projection is a local homeomorphism; sheafification on a finite space
`alg:shv-sheafify`, whose spec is the description of `prop:shv-finite`; the sheaf of the constant
presheaf `prop:shv-constant`, since it needs the universal property of sheafification for this pair;
and the exponential sequence `prop:shv-exponential`, since the proof that the identity of `ℂ ∖ 0`
has no continuous logarithm needs a winding argument. The parts of the statements that are not
stated are named in the docstring of each declaration.
-/

universe w v u

namespace Math3.F6

open CategoryTheory Limits TopologicalSpace Opposite TopCat

/-! ### Presheaves and sheaves -/

/-- The category of open sets of `X`: the open sets, with one morphism `U ⟶ V` when `U ⊆ V`.

In Lean: Mathlib's `Opens X`, with the category of its order. -/
@[book "def:shv-open-sets"]
abbrev OpenSetsBook (X : TopCat.{u}) : Type u :=
  Opens X

/-- A presheaf of sets on `X`: a functor `(Opens X)ᵒᵖ ⥤ Type u`.

In Lean: Mathlib's `TopCat.Presheaf (Type u) X`. -/
@[book "def:shv-presheaf"]
abbrev SpacePresheafBook (X : TopCat.{u}) : Type (u + 1) :=
  X.Presheaf (Type u)

/-- A presheaf is a sheaf when, for each cover of an open set, compatible sections glue to exactly
one section.

In Lean: Mathlib's `F.IsSheaf`, and the sheaves are the category `TopCat.Sheaf (Type u) X`. -/
@[book "def:shv-sheaf"]
abbrev IsSheafBook {X : TopCat.{u}} (F : X.Presheaf (Type u)) : Prop :=
  F.IsSheaf

/-- A presheaf is a sheaf exactly when, for each cover of each open set, the map `e` is an
equalizer of `p` and `q`. -/
@[book "thm:shv-equalizer"]
theorem isSheaf_iff_equalizer {C : Type u} [Category.{v} C] [HasProducts.{v} C]
    {X : TopCat.{v}} (F : X.Presheaf C) : F.IsSheaf ↔ F.IsSheafEqualizerProducts :=
  Presheaf.isSheaf_iff_isSheafEqualizerProducts F

/-- The presheaf `C(-, T)` of continuous maps into a space `T` is a sheaf.

Partial: The sheaves of sections and of differentiable functions are left out. -/
@[book "prop:shv-continuous"]
theorem continuousMaps_isSheaf {X : TopCat.{u}} (T : TopCat.{u}) :
    (presheafToTop X T).IsSheaf :=
  (sheafToTop T).2

/-! ### Stalks -/

/-- The stalk `F_x` of a presheaf at `x`: the filtered colimit of the `F(U)` over the open sets
`U` that contain `x`.

In Lean: Mathlib's `F.stalk x`. -/
@[book "def:shv-stalk"]
abbrev StalkBook {X : TopCat.{u}} (F : X.Presheaf (Type u)) (x : X) : Type u :=
  F.stalk x

/-- The germ `[s]_x` of a section `s ∈ F(U)` at a point `x ∈ U`: its image in the stalk.

In Lean: Mathlib's `F.germ U x hx`. -/
@[book "def:shv-stalk"]
noncomputable abbrev GermBook {X : TopCat.{u}} (F : X.Presheaf (Type u)) (U : Opens X) (x : X)
    (hx : x ∈ U) (s : F.obj (op U)) : F.stalk x :=
  F.germ U x hx s

/-- Two sections of a sheaf with the same germ at each point are equal. -/
@[book "prop:shv-germs-equal"]
theorem germs_determine {X : TopCat.{u}} (F : X.Sheaf (Type u)) (U : Opens X)
    (s t : F.1.obj (op U))
    (h : ∀ x (hx : x ∈ U), F.presheaf.germ U x hx s = F.presheaf.germ U x hx t) : s = t :=
  Presheaf.section_ext F U s t h

/-- A morphism `φ` of sheaves has injective components exactly when its stalk maps are
injective, and it is an isomorphism exactly when its stalk maps are bijections. -/
@[book "thm:shv-stalks-iso"]
theorem stalks_detect {X : TopCat.{u}} {F G : X.Sheaf (Type u)} (φ : F ⟶ G) :
    ((∀ x : X, Function.Injective ((Presheaf.stalkFunctor (Type u) x).map φ.1)) ↔
        ∀ U : Opens X, Function.Injective (φ.1.app (op U))) ∧
      (IsIso φ ↔ ∀ x : X, Function.Bijective ((Presheaf.stalkFunctor (Type u) x).map φ.1)) := by
  refine ⟨Presheaf.app_injective_iff_stalkFunctor_map_injective φ.1, ?_⟩
  rw [Presheaf.isIso_iff_stalkFunctor_map_iso]
  exact forall_congr' fun x => isIso_iff_bijective _

/-- The étalé space of a presheaf `F`: the pairs of a point `x` and an element of the stalk
`F_x`, with the topology generated by the sets of the germs of one section.

In Lean: Mathlib's `F.EtaleSpace`. -/
@[book "def:shv-etale"]
abbrev EtaleSpaceBook {X : TopCat.{u}} (F : X.Presheaf (Type u)) : Type u :=
  F.EtaleSpace

/-! ### Sheafification -/

/-- A sheafification of a presheaf `F`: a sheaf `G` with a morphism `η : F ⟶ G` through which
each morphism from `F` to a sheaf factors in exactly one way. -/
@[book "def:shv-sheafification"]
def IsSheafificationBook {X : TopCat.{u}} {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)}
    (η : F ⟶ G.1) : Prop :=
  ∀ (H : X.Sheaf (Type u)) (φ : F ⟶ H.1), ∃! ψ : G ⟶ H, η ≫ ψ.1 = φ

/-- The sheafification `F.sheafify` by the continuous sections of the étalé space has the same
stalks as `F`, and the sheaves form a reflective subcategory of the presheaves.

The reflection is Mathlib's sheafification on the site of open sets.

Partial: The universal property of the sheaf of continuous sections of the étalé space is left
out. -/
@[book "thm:shv-sheafification"]
theorem sheafification {X : TopCat.{u}} :
    (∀ (F : X.Presheaf (Type u)) (x : X), Nonempty (F.sheafify.presheaf.stalk x ≅ F.stalk x)) ∧
      Nonempty (Reflective (sheafToPresheaf (Opens.grothendieckTopology X) (Type u))) :=
  ⟨fun F x => ⟨F.sheafifyStalkIso x⟩, ⟨inferInstance⟩⟩

/-- The skyscraper sheaf at `p₀` with value `A`: `A` over the open sets that contain `p₀`, and a
terminal object over the others.

In Lean: Mathlib's `skyscraperSheaf p₀ A`. -/
@[book "def:shv-skyscraper"]
noncomputable abbrev SkyscraperBook {X : TopCat.{u}} (p₀ : X) [∀ U : Opens X, Decidable (p₀ ∈ U)]
    {C : Type v} [Category.{u} C] [HasTerminal C] (A : C) : X.Sheaf C :=
  skyscraperSheaf p₀ A

/-- The sheaves of abelian groups on `X` form an abelian category.

Partial: The formulas for kernels and cokernels and the exactness on stalks are left out. -/
@[book "thm:shv-abelian"]
theorem sheaf_abelian (X : TopCat.{u}) : Nonempty (Abelian (X.Sheaf AddCommGrpCat.{u})) :=
  ⟨inferInstance⟩

/-! ### Direct and inverse images -/

/-- The direct image `f_* F`, with `f_* F(V) = F(f⁻¹(V))`.

In Lean: Mathlib's `TopCat.Sheaf.pushforward`. -/
@[book "def:shv-images"]
abbrev directImageBook {X Y : TopCat.{u}} (f : X ⟶ Y) : X.Sheaf (Type u) ⥤ Y.Sheaf (Type u) :=
  Sheaf.pushforward (Type u) f

/-- The inverse image `f⁻¹ G`, the sheafification of the presheaf of the colimits of `G(V)` over
the open sets `V ⊇ f(U)`.

In Lean: Mathlib's `TopCat.Sheaf.pullback`. -/
@[book "def:shv-images"]
noncomputable abbrev inverseImageBook {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Y.Sheaf (Type u) ⥤ X.Sheaf (Type u) :=
  Sheaf.pullback (Type u) f

/-- The inverse image is left adjoint to the direct image. -/
@[book "thm:shv-image-adjunction"]
theorem inverseImage_adjunction {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Nonempty (Sheaf.pullback (Type u) f ⊣ Sheaf.pushforward (Type u) f) :=
  ⟨Sheaf.pullbackPushforwardAdjunction (Type u) f⟩

/-! ### Finite spaces -/

section FiniteTables

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- **Algorithm (Store a presheaf on a finite space).** List the open sets, the `U` with
`U_x ⊆ U` for each `x ∈ U`, store `F(U) = {0, ..., n_U - 1}` and each restriction map as the list
of its values, and check the identities and the composites.

In Lean: the step that lists the open sets, for the least open sets `U_x` given as `ker x`. -/
@[book "alg:shv-presheaf"]
def openSetsBook (ker : X → Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun U => ∀ x ∈ U, ker x ⊆ U

/-- When `ker x` is the least open set `nhdsKer {x}` that contains `x`, the sets listed by
`alg:shv-presheaf` are the open sets of the finite space. -/
@[book "alg:shv-presheaf"]
theorem openSetsBook_spec [TopologicalSpace X] (ker : X → Finset X)
    (hker : ∀ x, (ker x : Set X) = nhdsKer {x}) (U : Finset X) :
    U ∈ openSetsBook ker ↔ IsOpen (U : Set X) := by
  simp only [openSetsBook, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [← nhdsKer_singleton_subset_iff_mem_nhds, ← hker x]
    exact Finset.coe_subset.2 (h x (Finset.mem_coe.1 hx))
  · intro hU x hx
    rw [← Finset.coe_subset, hker x, nhdsKer_singleton_subset_iff_mem_nhds]
    exact hU.mem_nhds (Finset.mem_coe.2 hx)

/-- The check of `alg:shv-presheaf` on the stored maps `res U V : F(U) → F(V)`, with
`F(U) = Fin (n U)`: each map from `U` to `U` is the identity, and restricting from `U` to `V`
and then to `W` is restricting from `U` to `W`. -/
@[book "alg:shv-presheaf"]
def opensPresheafCheckBook (O : Finset (Finset X)) (n : Finset X → ℕ)
    (res : ∀ U V : Finset X, Fin (n U) → Fin (n V)) : Bool :=
  decide (∀ U ∈ O, ∀ i : Fin (n U), res U U i = i) &&
    decide (∀ U ∈ O, ∀ V ∈ O, ∀ W ∈ O, W ⊆ V → V ⊆ U →
      ∀ i : Fin (n U), res V W (res U V i) = res U W i)

/-- The check of `alg:shv-presheaf` is true exactly when the stored maps satisfy the identity
and composite laws of a presheaf on the listed open sets.

Partial: The link to `TopCat.Presheaf` is left out. -/
@[book "alg:shv-presheaf"]
theorem opensPresheafCheckBook_spec (O : Finset (Finset X)) (n : Finset X → ℕ)
    (res : ∀ U V : Finset X, Fin (n U) → Fin (n V)) :
    opensPresheafCheckBook O n res = true ↔
      (∀ U ∈ O, ∀ i, res U U i = i) ∧
        ∀ U ∈ O, ∀ V ∈ O, ∀ W ∈ O, W ⊆ V → V ⊆ U → ∀ i, res V W (res U V i) = res U W i := by
  simp only [opensPresheafCheckBook, Bool.and_eq_true, decide_eq_true_iff]

/-- The sheaf condition on a finite table: for each open set `U` and each cover `S` of `U` by
listed open sets, two sections with the same restrictions are equal (locality), and each
compatible family is the family of restrictions of a section (gluing). -/
abbrev SheafCondBook (O : Finset (Finset X)) (n : Finset X → ℕ)
    (res : ∀ U V : Finset X, Fin (n U) → Fin (n V)) : Prop :=
  ∀ U ∈ O, ∀ S ∈ O.powerset, S.sup id = U →
    (∀ s t : Fin (n U), (∀ V : S, res U V.1 s = res U V.1 t) → s = t) ∧
      ∀ f : (∀ V : S, Fin (n V.1)),
        (∀ V W : S, res V.1 (V.1 ∩ W.1) (f V) = res W.1 (V.1 ∩ W.1) (f W)) →
          ∃ s : Fin (n U), ∀ V : S, res U V.1 s = f V

/-- **Algorithm (Check the sheaf condition on a finite space).** For each open set `U` and each
cover of `U`, compute the family of restrictions of each section, report a failure of locality
when two sections give the same family, list the compatible families, and report a failure of
gluing when there are more compatible families than sections.

In Lean: the Bool test of locality and of gluing over all covers of the listed open sets. -/
@[book "alg:shv-check"]
def sheafCheckBook (O : Finset (Finset X)) (n : Finset X → ℕ)
    (res : ∀ U V : Finset X, Fin (n U) → Fin (n V)) : Bool :=
  decide (SheafCondBook O n res)

/-- The test of `alg:shv-check` is true exactly when, for each cover of each listed open set,
the restriction map to the families is injective and each compatible family is in its image.

Partial: The test of gluing by the count of the compatible families, and the link to
`TopCat.Presheaf.IsSheaf`, are left out. -/
@[book "alg:shv-check"]
theorem sheafCheckBook_spec (O : Finset (Finset X)) (n : Finset X → ℕ)
    (res : ∀ U V : Finset X, Fin (n U) → Fin (n V)) :
    sheafCheckBook O n res = true ↔ SheafCondBook O n res := by
  unfold sheafCheckBook
  exact decide_eq_true_iff

end FiniteTables

section LeastOpen

variable {X : TopCat.{u}} [AlexandrovDiscrete X]

/-- **Algorithm (Stalks and germs on a finite space).** For a point `x`, let `U_x` be the
smallest open set that contains `x`, return the stalk `F_x = F(U_x)`, and return the germ
`[s]_x = s|U_x` of `s ∈ F(U)`.

In Lean: for an Alexandrov discrete space, such as a finite space, `U_x` is `nhdsKer {x}`. -/
@[book "alg:shv-stalks"]
def leastOpenBook (x : X) : Opens X :=
  ⟨nhdsKer {x}, isOpen_nhdsKer⟩

theorem mem_leastOpenBook (x : X) : x ∈ leastOpenBook x :=
  subset_nhdsKer (Set.mem_singleton x)

theorem leastOpenBook_le {U : Opens X} {x : X} (hx : x ∈ U) : leastOpenBook x ≤ U :=
  show nhdsKer {x} ⊆ (U : Set X) from
    nhdsKer_singleton_subset_iff_mem_nhds.2 (U.isOpen.mem_nhds hx)

/-- The stalk `F(U_x)` of `alg:shv-stalks`. -/
@[book "alg:shv-stalks"]
abbrev stalkValueBook (F : X.Presheaf (Type u)) (x : X) : Type u :=
  F.obj (op (leastOpenBook x))

/-- The germ `s|U_x` of `alg:shv-stalks`, the restriction from `U` to `U_x`. -/
@[book "alg:shv-stalks"]
abbrev stalkGermBook (F : X.Presheaf (Type u)) (U : Opens X) (x : X) (hx : x ∈ U) :
    F.obj (op U) ⟶ stalkValueBook F x :=
  F.map (homOfLE (leastOpenBook_le hx)).op

/-- `U_x` is the least open neighbourhood of `x`, so it is terminal in `(OpenNhds x)ᵒᵖ`. -/
def leastOpenTerminalBook (x : X) :
    IsTerminal (op (⟨leastOpenBook x, mem_leastOpenBook x⟩ : OpenNhds x)) :=
  IsTerminal.ofUniqueHom
    (fun Y => (homOfLE (show (⟨leastOpenBook x, mem_leastOpenBook x⟩ : OpenNhds x) ≤ Y.unop from
      leastOpenBook_le Y.unop.2)).op)
    (fun _ m => Quiver.Hom.unop_inj (homOfLE_leOfHom m.unop).symm)

/-- The output of `alg:shv-stalks` is the stalk: `F_x ≅ F(U_x)`, and this isomorphism sends the
germ of `s ∈ F(U)` at `x` to the restriction `s|U_x`. -/
@[book "alg:shv-stalks"]
theorem stalkValueBook_spec (F : X.Presheaf (Type u)) (x : X) :
    ∃ e : F.stalk x ≅ stalkValueBook F x, ∀ (U : Opens X) (hx : x ∈ U),
      F.germ U x hx ≫ e.hom = stalkGermBook F U x hx := by
  refine ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F))
    (colimitOfDiagramTerminal (leastOpenTerminalBook x) ((OpenNhds.inclusion x).op ⋙ F)),
    fun U hx => ?_⟩
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F))
    (colimitOfDiagramTerminal (leastOpenTerminalBook x) ((OpenNhds.inclusion x).op ⋙ F))
    (op (⟨U, hx⟩ : OpenNhds x))
  exact h

end LeastOpen

/-! ### Constant sheaves -/

/-- The constant sheaf `A` on `X`: its sections over `U` are the locally constant maps
`U → A`, the continuous maps for the discrete topology on `A`.

In Lean: Mathlib's `sheafToTop` of `A` with the discrete topology. -/
@[book "def:shv-constant"]
abbrev ConstantSheafBook (X : TopCat.{u}) (A : Type u) : X.Sheaf (Type u) :=
  sheafToTop (X := X) (TopCat.discrete.obj A)

/-- A locally constant sheaf: each point has an open neighbourhood `U` such that the restriction
of `F` to the open subsets of `U` is isomorphic to a constant sheaf on `U`.

In Lean: the restriction is the composite with the functor `Opens U ⥤ Opens X` of the open
embedding of `U`. -/
@[book "def:shv-constant"]
def IsLocallyConstantSheafBook {X : TopCat.{u}} (F : X.Sheaf (Type u)) : Prop :=
  ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (A : Type u),
    Nonempty ((Opens.isOpenEmbedding U).isOpenMap.functor.op ⋙ F.1 ≅
      (ConstantSheafBook ((Opens.toTopCat X).obj U) A).1)

end Math3.F6
