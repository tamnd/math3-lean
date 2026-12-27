/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Basic
import Math3.Core

/-!
# G1 Chapter 1: Topological Spaces and Bases

The statements of Chapter 1 of G1 Topology. A topological space of the book is a type with
`TopologicalSpace X` in Mathlib. The book form of each notion is a definition here, with a proof
that it agrees with Mathlib: `IsOpen`, `IsClosed`, `closure`, `interior`, `frontier`, `nhds`,
`Filter.Tendsto`, `TopologicalSpace.IsTopologicalBasis`, `TopologicalSpace.generateFrom` and
`Preorder.topology`.

These statements are not stated here: the fourteen sets of Kuratowski `thm:tsp-fourteen`, the
sequences of the cocountable topology `prop:tsp-cocountable-sequences`, and the comparison of
topologies by their bases `prop:tsp-finer-bases`.
-/

universe u

namespace Math3.G1

open Set Filter Topology TopologicalSpace

section Space

variable {X : Type*}

/-- Let `X` be a set. A topology on `X` is a family `𝒯` of subsets of `X` with three properties:

1. `∅ ∈ 𝒯` and `X ∈ 𝒯`;
2. the union of any family of members of `𝒯` is in `𝒯`;
3. the intersection of two members of `𝒯` is in `𝒯`.

In Lean: a family of subsets is a `Set (Set X)`. The open sets of a space of Mathlib form a
topology by `isTopologyBook_isOpen`. -/
@[book "def:tsp-topology"]
def IsTopologyBook (T : Set (Set X)) : Prop :=
  ∅ ∈ T ∧ univ ∈ T ∧ (∀ S ⊆ T, ⋃₀ S ∈ T) ∧ ∀ U ∈ T, ∀ V ∈ T, U ∩ V ∈ T

/-- The open sets of a topological space of Mathlib form a topology in the sense of the book. -/
theorem isTopologyBook_isOpen [TopologicalSpace X] : IsTopologyBook {U : Set X | IsOpen U} :=
  ⟨isOpen_empty, isOpen_univ, fun _ hS => isOpen_sUnion hS, fun _ hU _ hV => hU.inter hV⟩

variable [TopologicalSpace X]

/-- A set `F ⊆ X` is a closed set of `X` when `X ∖ F` is open. -/
@[book "def:tsp-closed"]
def IsClosedBook (F : Set X) : Prop :=
  IsOpen Fᶜ

/-- The closed sets of the book are the closed sets `IsClosed` of Mathlib. -/
theorem isClosedBook_iff (F : Set X) : IsClosedBook F ↔ IsClosed F :=
  isOpen_compl_iff

/-- The closure of a set `A ⊆ X` is the intersection of all closed sets that contain `A`. -/
@[book "def:tsp-closure"]
def closureBook (A : Set X) : Set X :=
  ⋂₀ {F | IsClosed F ∧ A ⊆ F}

/-- The closure of the book is `closure` of Mathlib. -/
theorem closureBook_eq (A : Set X) : closureBook A = closure A :=
  rfl

/-- The interior of `A` is the union of all open sets inside `A`. -/
@[book "def:tsp-interior"]
def interiorBook (A : Set X) : Set X :=
  ⋃₀ {U | IsOpen U ∧ U ⊆ A}

/-- The interior of the book is `interior` of Mathlib. -/
theorem interiorBook_eq (A : Set X) : interiorBook A = interior A :=
  rfl

/-- The boundary of `A` is `∂A = cl A ∖ int A`. -/
@[book "def:tsp-boundary"]
def boundaryBook (A : Set X) : Set X :=
  closure A \ interior A

/-- The boundary of the book is `frontier` of Mathlib. -/
theorem boundaryBook_eq (A : Set X) : boundaryBook A = frontier A :=
  rfl

/-- A point `x ∈ X` is a limit point of `A` when each open set that contains `x` contains a point
of `A` other than `x`. -/
@[book "def:tsp-limit-point"]
def IsLimitPointBook (A : Set X) (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ A ∧ y ≠ x

/-- A point `x` lies in `cl A` exactly when each open set that contains `x` meets `A`. So `cl A`
is the union of `A` and the set of its limit points. -/
@[book "prop:tsp-closure-limit-points"]
theorem closure_limit_points (A : Set X) :
    (∀ x, x ∈ closure A ↔ ∀ U, IsOpen U → x ∈ U → (U ∩ A).Nonempty) ∧
      closure A = A ∪ {x | IsLimitPointBook A x} := by
  refine ⟨fun _ => mem_closure_iff, ?_⟩
  ext x
  rw [mem_closure_iff]
  constructor
  · intro h
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · refine Or.inr fun U hU hxU => ?_
      obtain ⟨y, hyU, hyA⟩ := h U hU hxU
      exact ⟨y, hyU, hyA, fun hyx => hx (hyx ▸ hyA)⟩
  · rintro (hx | hx) U hU hxU
    · exact ⟨x, hxU, hx⟩
    · obtain ⟨y, hyU, hyA, -⟩ := hx U hU hxU
      exact ⟨y, hyU, hyA⟩

end Space

/-- A Kuratowski closure operator on a set `X` is a map `c` that sends each set `A ⊆ X` to a set
`c(A) ⊆ X`, with four properties for all `A, B ⊆ X`:

1. `c(∅) = ∅`;
2. `A ⊆ c(A)`;
3. `c(c(A)) = c(A)`;
4. `c(A ∪ B) = c(A) ∪ c(B)`. -/
@[book "def:tsp-kuratowski"]
def IsKuratowskiBook {X : Type*} (c : Set X → Set X) : Prop :=
  c ∅ = ∅ ∧ (∀ A, A ⊆ c A) ∧ (∀ A, c (c A) = c A) ∧ ∀ A B, c (A ∪ B) = c A ∪ c B

/-- In each topological space, the map `A ↦ cl A` is a Kuratowski closure operator. -/
theorem closure_isKuratowski (X : Type*) [TopologicalSpace X] :
    IsKuratowskiBook (closure : Set X → Set X) :=
  ⟨closure_empty, fun _ => subset_closure, fun _ => closure_closure, fun _ _ => closure_union⟩

/-- The topology of a Kuratowski closure operator `c`: its closed sets are the sets `F` with
`c(F) = F`. -/
@[instance_reducible]
def kuratowskiTopology {X : Type*} (c : Set X → Set X) (hc : IsKuratowskiBook c) :
    TopologicalSpace X :=
  TopologicalSpace.ofClosed {F | c F = F} hc.1
    (fun S hS => by
      have hmono : ∀ A B : Set X, A ⊆ B → c A ⊆ c B := fun A B hAB => by
        rw [← union_eq_right.mpr hAB, hc.2.2.2]
        exact subset_union_left
      refine (Set.Subset.antisymm ?_ (hc.2.1 _))
      refine subset_sInter fun F hF => ?_
      calc c (⋂₀ S) ⊆ c F := hmono _ _ (sInter_subset_of_mem hF)
        _ = F := hS hF)
    (fun A hA B hB => by
      change c (A ∪ B) = A ∪ B
      rw [hc.2.2.2, hA, hB])

/-- 1. In each topological space, the map `A ↦ cl A` is a Kuratowski closure operator.
2. Let `c` be a Kuratowski closure operator on `X`. Then the sets `F` with `c(F) = F` are the closed
   sets of exactly one topology on `X`, and the closure in this topology is `c`.

In Lean: part 2 also says that a topology with the closure `c` is this topology. -/
@[book "thm:tsp-closure-axioms"]
theorem closure_axioms :
    (∀ (X : Type u) [TopologicalSpace X], IsKuratowskiBook (closure : Set X → Set X)) ∧
    ∀ {X : Type u} (c : Set X → Set X), IsKuratowskiBook c →
      ∃ t : TopologicalSpace X, (∀ F, IsClosed[t] F ↔ c F = F) ∧
        (∀ A, closure[t] A = c A) ∧
        (∀ t' : TopologicalSpace X, (∀ F, IsClosed[t'] F ↔ c F = F) → t' = t) ∧
        ∀ t' : TopologicalSpace X, (∀ A, closure[t'] A = c A) → t' = t := by
  refine ⟨fun X _ => closure_isKuratowski X, fun {X} c hc => ?_⟩
  have hmono : ∀ A B : Set X, A ⊆ B → c A ⊆ c B := fun A B hAB => by
    rw [← union_eq_right.mpr hAB, hc.2.2.2]
    exact subset_union_left
  let t := kuratowskiTopology c hc
  have hcl : ∀ F, IsClosed[t] F ↔ c F = F := fun F => by
    rw [← @isOpen_compl_iff X F t]
    change c Fᶜᶜ = Fᶜᶜ ↔ c F = F
    rw [compl_compl]
  have hcl' : ∀ A, closure[t] A = c A := fun A => by
    apply Set.Subset.antisymm
    · exact @closure_minimal X t A (c A) (hc.2.1 A) ((hcl (c A)).mpr (hc.2.2.1 A))
    · calc c A ⊆ c (closure[t] A) := hmono _ _ (@subset_closure X t A)
        _ = closure[t] A := (hcl _).mp (@isClosed_closure X t A)
  have huniq : ∀ t' : TopologicalSpace X, (∀ F, IsClosed[t'] F ↔ c F = F) → t' = t :=
    fun t' h => TopologicalSpace.ext_iff_isClosed.mpr fun F => (h F).trans (hcl F).symm
  refine ⟨t, hcl, hcl', huniq, fun t' h => huniq t' fun F => ?_⟩
  rw [← h F]
  exact ⟨fun hF => hF.closure_eq, fun hF => hF ▸ @isClosed_closure X t' F⟩

section Nhds

variable {X : Type*} [TopologicalSpace X]

/-- A set `N ⊆ X` is a neighbourhood of a point `x` when there is an open set `U` with
`x ∈ U ⊆ N`. -/
@[book "def:tsp-neighbourhood"]
def IsNbhdBook (N : Set X) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N

/-- The neighbourhoods of the book are the members of the filter `𝓝 x` of Mathlib. -/
theorem isNbhdBook_iff (N : Set X) (x : X) : IsNbhdBook N x ↔ N ∈ 𝓝 x := by
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨U, hU, hx, hUN⟩
    exact ⟨U, hUN, hU, hx⟩
  · rintro ⟨U, hUN, hU, hx⟩
    exact ⟨U, hU, hx, hUN⟩

/-- A sequence `(x_n)` in `X` converges to a point `a` when for each neighbourhood `N` of `a`
there is an `n₀` with `x_n ∈ N` for all `n ≥ n₀`. -/
@[book "def:tsp-convergence"]
def ConvergesBook (x : ℕ → X) (a : X) : Prop :=
  ∀ N ∈ 𝓝 a, ∃ n₀, ∀ n ≥ n₀, x n ∈ N

/-- Convergence of the book is `Filter.Tendsto x atTop (𝓝 a)` of Mathlib. -/
theorem convergesBook_iff (x : ℕ → X) (a : X) : ConvergesBook x a ↔ Tendsto x atTop (𝓝 a) :=
  tendsto_atTop'.symm

end Nhds

section Bases

variable {X : Type*}

/-- Let `X` be a set. A basis for a topology on `X` is a family `ℬ` of subsets of `X` with two
properties:

1. each `x ∈ X` lies in some `B ∈ ℬ`;
2. if `x ∈ B₁ ∩ B₂` with `B₁, B₂ ∈ ℬ`, there is a `B₃ ∈ ℬ` with `x ∈ B₃ ⊆ B₁ ∩ B₂`. -/
@[book "def:tsp-basis"]
def IsBasisBook (B : Set (Set X)) : Prop :=
  (∀ x, ∃ b ∈ B, x ∈ b) ∧
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ x ∈ b₁ ∩ b₂, ∃ b₃ ∈ B, x ∈ b₃ ∧ b₃ ⊆ b₁ ∩ b₂

/-- Let `(X, 𝒯)` be a space and let `ℬ ⊆ 𝒯`. If for each open set `U` and each `x ∈ U` there is
a `B ∈ ℬ` with `x ∈ B ⊆ U`, then `ℬ` is a basis that generates `𝒯`, and each open set is a union
of members of `ℬ`. A basis that generates `𝒯` is `IsTopologicalBasis B`. -/
theorem basis_criterion [TopologicalSpace X] (B : Set (Set X)) (hB : ∀ b ∈ B, IsOpen b)
    (h : ∀ U, IsOpen U → ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U) :
    IsTopologicalBasis B ∧ ∀ U, IsOpen U → ∃ S ⊆ B, U = ⋃₀ S := by
  have hb : IsTopologicalBasis B :=
    isTopologicalBasis_of_isOpen_of_nhds hB fun x U hx hU => h U hU x hx
  exact ⟨hb, fun _ hU => hb.open_eq_sUnion hU⟩

/-- 1. Let `ℬ` be a basis. The topology generated by `ℬ` is a topology, and its open sets are the
   unions of members of `ℬ`.
2. Let `(X, 𝒯)` be a space and `ℬ ⊆ 𝒯`. Then `ℬ` is a basis that generates `𝒯` exactly when for
   each `U ∈ 𝒯` and each `x ∈ U` there is a `B ∈ ℬ` with `x ∈ B ⊆ U`.

In Lean: the topology generated by `ℬ` has as open sets the sets `U` such that each `x ∈ U` has a
`B ∈ ℬ` with `x ∈ B ⊆ U`. Part 1 gives a topology `t` with these open sets. In part 2, `ℬ`
generates `𝒯` when the open sets of `𝒯` are these sets, and this is also `IsTopologicalBasis B`
of Mathlib. -/
@[book "thm:tsp-basis-criterion"]
theorem basis_criterion_iff :
    (∀ B : Set (Set X), IsBasisBook B → ∃ t : TopologicalSpace X, ∀ U,
      (IsOpen[t] U ↔ ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U) ∧ (IsOpen[t] U ↔ ∃ S ⊆ B, U = ⋃₀ S)) ∧
    ∀ [TopologicalSpace X] (B : Set (Set X)), (∀ b ∈ B, IsOpen b) →
      ((IsBasisBook B ∧ ∀ U, IsOpen U ↔ ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U) ↔
        ∀ U, IsOpen U → ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U) ∧
      (IsTopologicalBasis B ↔ ∀ U, IsOpen U → ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U) := by
  refine ⟨fun B hB => ?_, fun B hBo => ?_⟩
  · let t := generateFrom B
    have hb : @IsTopologicalBasis X t B :=
      ⟨hB.2, sUnion_eq_univ_iff.mpr hB.1, rfl⟩
    exact ⟨t, fun U => ⟨hb.isOpen_iff, hb.open_iff_eq_sUnion⟩⟩
  · have hiff : IsTopologicalBasis B ↔ ∀ U, IsOpen U → ∀ x ∈ U, ∃ b ∈ B, x ∈ b ∧ b ⊆ U :=
      ⟨fun hb U hU x hx => hb.exists_subset_of_mem_open hx hU,
        fun h => (basis_criterion B hBo h).1⟩
    refine ⟨⟨fun h U hU x hx => ((h.2 U).mp hU) x hx, fun h => ⟨⟨fun x => ?_, ?_⟩, fun U => ?_⟩⟩,
      hiff⟩
    · obtain ⟨b, hb, hxb, -⟩ := h univ isOpen_univ x (mem_univ x)
      exact ⟨b, hb, hxb⟩
    · intro b₁ hb₁ b₂ hb₂ x hx
      exact h _ ((hBo b₁ hb₁).inter (hBo b₂ hb₂)) x hx
    · refine ⟨h U, fun hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_⟩
      obtain ⟨b, hb, hxb, hbU⟩ := hU x hx
      exact ⟨b, hbU, hBo b hb, hxb⟩

/-- Let `𝒯` and `𝒯'` be topologies on `X`. Then `𝒯'` is finer than `𝒯`, and `𝒯` is coarser than
`𝒯'`, when `𝒯 ⊆ 𝒯'`.

In Lean: Mathlib orders topologies the other way, so `𝒯'` is finer than `𝒯` exactly when
`𝒯' ≤ 𝒯`, by `isFinerBook_iff`. -/
@[book "def:tsp-finer"]
def IsFinerBook (T T' : TopologicalSpace X) : Prop :=
  ∀ U, IsOpen[T] U → IsOpen[T'] U

/-- The finer topology of the book is the smaller topology in the order of Mathlib. -/
theorem isFinerBook_iff (T T' : TopologicalSpace X) : IsFinerBook T T' ↔ T' ≤ T :=
  TopologicalSpace.le_def.symm

/-- A subbasis on a set `X` is a family `𝒮` of subsets of `X`. The topology generated by `𝒮` is
the topology generated by the family of the finite intersections `S₁ ∩ ⋯ ∩ S_k` of members of
`𝒮`, with `k ≥ 0`; the empty intersection is `X`.

In Lean: the family of the finite intersections is `finiteInterBook S`, and the topology is
`TopologicalSpace.generateFrom S`, which has the same open sets by `subbasis_generates`. -/
@[book "def:tsp-subbasis"]
def finiteInterBook (S : Set (Set X)) : Set (Set X) :=
  (fun F => ⋂₀ F) '' {F : Set (Set X) | F.Finite ∧ F ⊆ S}

/-- The family of finite intersections of members of `𝒮` is a basis. The topology that it
generates is the coarsest topology on `X` that contains `𝒮`.

In Lean: the topology is `generateFrom S`. Coarsest means that each topology `T` that contains
`𝒮` is finer than it. -/
@[book "prop:tsp-subbasis-generates"]
theorem subbasis_generates (S : Set (Set X)) :
    @IsTopologicalBasis X (generateFrom S) (finiteInterBook S) ∧
      ∀ T : TopologicalSpace X, (∀ s ∈ S, IsOpen[T] s) → IsFinerBook (generateFrom S) T :=
  ⟨by let := generateFrom S; exact isTopologicalBasis_of_subbasis rfl, fun T hT =>
    (isFinerBook_iff _ _).mpr (le_generateFrom_iff_subset_isOpen.mpr hT)⟩

/-- Let `X` be a set with a total order `<`. The order topology on `X` is the topology generated by
the subbasis of the open rays `(a, →) = {x : x > a}` and `(←, b) = {x : x < b}`.

In Lean: the definition is the subbasis of the open rays, and the order topology is
`generateFrom (orderSubbasisBook X)`. The book asks for at least two points; the definition does
not need it. -/
@[book "def:tsp-order-topology"]
def orderSubbasisBook (X : Type*) [LinearOrder X] : Set (Set X) :=
  {s | ∃ a, s = Ioi a ∨ s = Iio a}

/-- The order topology of the book is `Preorder.topology` of Mathlib. -/
theorem orderTopology_eq (X : Type*) [LinearOrder X] :
    generateFrom (orderSubbasisBook X) = Preorder.topology X :=
  rfl

end Bases

end Math3.G1
