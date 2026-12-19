/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Math3.F3.Ch08CofinalityKonig

/-!
# F3 Chapter 9: filters, ultrafilters and clubs

This module states and proves the results of Chapter 9 of the volume F3.

* Filters, principal filters, the Fréchet filter and ideals on a set.
* Ultrafilters: three forms, principal ultrafilters and the ultrafilter lemma.
* Ramsey's theorem for pairs.
* Clubs in an ordinal, the club filter, clubs from normal functions and diagonal intersections.
* Stationary sets, regressive functions and Fodor's lemma.

A family of subsets of a set `S` is a set `F : Set (Set S)`, where `S` is a type. The filters of
the book are proper filters, and the ultrafilter lemma uses the ultrafilters of Mathlib. A subset of
an ordinal `κ` is a set of elements of the type `Set.Iio κ` of the ordinals below `κ`. The clubs of
the book are the club sets `IsClub` of Mathlib, by `isClubIn_iff`. Each declaration that carries a
statement of the book quotes it in its docstring and has the attribute `@[book "<label>"]` with the
label of the book.
-/

namespace Math3.F3

universe u

open Cardinal Ordinal Set

/-! ### Filters and ideals -/

/-- **Definition (Filter).** A filter on `S` is a family `F ⊆ 𝒫(S)` with these four properties.

1. `S ∈ F`.
2. `∅ ∉ F`.
3. If `A ∈ F` and `A ⊆ B ⊆ S`, then `B ∈ F`.
4. If `A ∈ F` and `B ∈ F`, then `A ∩ B ∈ F`. -/
@[book "def:club-filter"]
structure IsFilterOn {S : Type u} (F : Set (Set S)) : Prop where
  univ_mem : Set.univ ∈ F
  empty_notMem : ∅ ∉ F
  mono : ∀ A B, A ∈ F → A ⊆ B → B ∈ F
  inter_mem : ∀ A B, A ∈ F → B ∈ F → A ∩ B ∈ F

/-- **Definition (Principal filter).** Let `A` be a nonempty subset of `S`. The principal filter of
`A` is the family `⟨A⟩ = {B ⊆ S : A ⊆ B}`. -/
@[book "def:club-principal"]
def principalFilter {S : Type u} (A : Set S) : Set (Set S) :=
  {B | A ⊆ B}

/-- **Definition (Principal filter).** A filter is principal if it is `⟨A⟩` for some nonempty `A`,
and nonprincipal if it is not. -/
@[book "def:club-principal"]
def IsPrincipalFilter {S : Type u} (F : Set (Set S)) : Prop :=
  ∃ A : Set S, A.Nonempty ∧ F = principalFilter A

/-- **Definition (Fréchet filter).** Let `S` be an infinite set. The Fréchet filter on `S` is the
family of the cofinite subsets of `S`: the sets `A ⊆ S` such that `S \ A` is finite. -/
@[book "def:club-frechet"]
def frechetFilter (S : Type u) : Set (Set S) :=
  {A | Aᶜ.Finite}

/-- The Fréchet filter on an infinite set is a filter. -/
theorem isFilterOn_frechetFilter (S : Type u) [Infinite S] : IsFilterOn (frechetFilter S) where
  univ_mem := by simp [frechetFilter]
  empty_notMem h := by
    simp only [frechetFilter, mem_ofPred_eq, compl_empty] at h
    exact infinite_univ h
  mono A B hA hAB := hA.subset (compl_subset_compl.2 hAB)
  inter_mem A B hA hB := by
    simp only [frechetFilter, mem_ofPred_eq, compl_inter]
    exact hA.union hB

/-- **Definition (Ideal).** An ideal on `S` is a family `I ⊆ 𝒫(S)` such that `∅ ∈ I` and `S ∉ I`,
each subset of a member of `I` is in `I`, and the union of two members of `I` is in `I`. -/
@[book "def:club-ideal"]
structure IsIdealOn {S : Type u} (I : Set (Set S)) : Prop where
  empty_mem : ∅ ∈ I
  univ_notMem : Set.univ ∉ I
  mono : ∀ A B, B ∈ I → A ⊆ B → A ∈ I
  union_mem : ∀ A B, A ∈ I → B ∈ I → A ∪ B ∈ I

/-! ### Ultrafilters -/

/-- **Definition (Ultrafilter).** An ultrafilter on `S` is a filter `U` on `S` such that `A ∈ U` or
`S \ A ∈ U` for each `A ⊆ S`. -/
@[book "def:club-ultrafilter"]
def IsUltrafilterOn {S : Type u} (U : Set (Set S)) : Prop :=
  IsFilterOn U ∧ ∀ A : Set S, A ∈ U ∨ Aᶜ ∈ U

/-- **Proposition (Three forms of an ultrafilter).** Let `U` be a filter on `S`. These statements
are equivalent.

1. `U` is an ultrafilter.
2. `U` is a maximal filter: no filter on `S` contains `U` as a proper subset.
3. For all `A, B ⊆ S`, if `A ∪ B ∈ U`, then `A ∈ U` or `B ∈ U`. -/
@[book "prop:club-ultrafilter-char"]
theorem ultrafilter_char {S : Type u} {U : Set (Set S)} (hU : IsFilterOn U) :
    (IsUltrafilterOn U ↔ ∀ G : Set (Set S), IsFilterOn G → U ⊆ G → G = U) ∧
      (IsUltrafilterOn U ↔ ∀ A B : Set S, A ∪ B ∈ U → A ∈ U ∨ B ∈ U) := by
  refine ⟨⟨fun h G hG hUG => ?_, fun h => ⟨hU, fun A => ?_⟩⟩,
    ⟨fun h A B hAB => ?_, fun h => ⟨hU, fun A => h A Aᶜ (by rw [union_compl_self]; exact hU.1)⟩⟩⟩
  · refine (Set.Subset.antisymm ?_ hUG)
    intro A hA
    rcases h.2 A with hA' | hA'
    · exact hA'
    · have h0 := hG.inter_mem A Aᶜ hA (hUG hA')
      rw [inter_compl_self] at h0
      exact absurd h0 hG.empty_notMem
  · by_contra hno
    push Not at hno
    let G : Set (Set S) := {B | ∃ X ∈ U, X ∩ A ⊆ B}
    have hG : IsFilterOn G := by
      refine ⟨⟨Set.univ, hU.1, subset_univ _⟩, ?_, ?_, ?_⟩
      · rintro ⟨X, hX, hXA⟩
        refine hno.2 (hU.mono X Aᶜ hX fun x hx hxA => ?_)
        exact hXA ⟨hx, hxA⟩
      · rintro B B' ⟨X, hX, hXB⟩ hBB'
        exact ⟨X, hX, hXB.trans hBB'⟩
      · rintro B B' ⟨X, hX, hXB⟩ ⟨Y, hY, hYB⟩
        refine ⟨X ∩ Y, hU.inter_mem X Y hX hY, fun x hx => ⟨hXB ⟨hx.1.1, hx.2⟩, hYB ⟨hx.1.2, hx.2⟩⟩⟩
    have hUG : U ⊆ G := fun X hX => ⟨X, hX, inter_subset_left⟩
    have hAG : A ∈ G := ⟨Set.univ, hU.1, inter_subset_right⟩
    exact hno.1 (h G hG hUG ▸ hAG)
  · rcases h.2 A with hA | hA
    · exact Or.inl hA
    · rcases h.2 B with hB | hB
      · exact Or.inr hB
      · have h3 := hU.inter_mem _ _ (hU.inter_mem _ _ hA hB) hAB
        have h4 : Aᶜ ∩ Bᶜ ∩ (A ∪ B) = ∅ :=
          eq_empty_iff_forall_notMem.2 fun x ⟨⟨h1, h2⟩, h3⟩ => h3.elim h1 h2
        rw [h4] at h3
        exact absurd h3 hU.empty_notMem

/-- **Proposition (Principal ultrafilters).** An ultrafilter `U` on `S` is principal if and only if
it contains a finite set. Then `U = ⟨{a}⟩` for a point `a ∈ S`. In particular, each ultrafilter on
a finite set is principal. -/
@[book "prop:club-finite-principal"]
theorem principal_iff_finite {S : Type u} {U : Set (Set S)} (hU : IsUltrafilterOn U) :
    (IsPrincipalFilter U ↔ ∃ A ∈ U, A.Finite) ∧
      (IsPrincipalFilter U → ∃ a : S, U = principalFilter {a}) ∧
      (Finite S → IsPrincipalFilter U) := by
  have prime := (ultrafilter_char hU.1).2.1 hU
  -- A finite member of `U` gives a singleton in `U`.
  have hsing : ∀ A : Set S, A.Finite → A ∈ U → ∃ a, {a} ∈ U := by
    intro A hA
    induction A, hA using Set.Finite.induction_on with
    | empty => exact fun h => absurd h hU.1.empty_notMem
    | @insert a s _ _ ih =>
      intro h
      rw [Set.insert_eq] at h
      rcases prime _ _ h with h1 | h1
      · exact ⟨a, h1⟩
      · exact ih h1
  -- A singleton in `U` determines `U`.
  have hprin : ∀ a : S, {a} ∈ U → U = principalFilter {a} := by
    intro a ha
    ext B
    simp only [principalFilter, mem_ofPred_eq, singleton_subset_iff]
    constructor
    · intro hB
      by_contra haB
      have h := hU.1.inter_mem _ _ ha hB
      rw [singleton_inter_eq_empty.2 haB] at h
      exact hU.1.empty_notMem h
    · intro haB
      exact hU.1.mono _ _ ha (singleton_subset_iff.2 haB)
  have hfwd : IsPrincipalFilter U → ∃ a : S, U = principalFilter {a} := by
    rintro ⟨A, ⟨a, haA⟩, rfl⟩
    refine ⟨a, hprin a ?_⟩
    rcases hU.2 {a} with h | h
    · exact h
    · exact absurd ((show A ⊆ {a}ᶜ from h) haA) (by simp)
  refine ⟨⟨fun h => ?_, fun ⟨A, hA, hfin⟩ => ?_⟩, hfwd, fun _ => ?_⟩
  · obtain ⟨a, ha⟩ := hfwd h
    exact ⟨{a}, by rw [ha]; exact Set.Subset.refl _, finite_singleton a⟩
  · obtain ⟨a, ha⟩ := hsing A hfin hA
    exact ⟨{a}, singleton_nonempty a, hprin a ha⟩
  · obtain ⟨a, ha⟩ := hsing Set.univ (Set.toFinite Set.univ) hU.1.1
    exact ⟨{a}, singleton_nonempty a, hprin a ha⟩

/-- **Theorem (Ultrafilter lemma).** Assume the axiom of choice. Each filter `F` on `S` is contained
in an ultrafilter on `S`. -/
@[book "thm:club-ultrafilter-exists"]
theorem exists_ultrafilter {S : Type u} {F : Set (Set S)} (hF : IsFilterOn F) :
    ∃ U : Set (Set S), IsUltrafilterOn U ∧ F ⊆ U := by
  let f : Filter S :=
    { sets := F
      univ_sets := hF.univ_mem
      sets_of_superset := fun hA hAB => hF.mono _ _ hA hAB
      inter_sets := fun hA hB => hF.inter_mem _ _ hA hB }
  have hf : f.NeBot := ⟨fun h => hF.empty_notMem (Filter.empty_mem_iff_bot.2 h)⟩
  let V : Ultrafilter S := Ultrafilter.of f
  refine ⟨(V : Filter S).sets, ⟨⟨Filter.univ_mem, Filter.empty_notMem (V : Filter S),
    fun A B hA hAB => Filter.mem_of_superset hA hAB, fun A B hA hB => Filter.inter_mem hA hB⟩,
    fun A => V.mem_or_compl_mem A⟩, fun A hA => Ultrafilter.of_le f hA⟩

/-! ### Ramsey's theorem -/

/-- One step of the proof of Ramsey's theorem: from an infinite set `X`, choose a point `a ∈ X`, a
colour `b`, and an infinite set of points `j > a` of `X` with `c(a, j) = b`. -/
theorem ramsey_step (c : ℕ → ℕ → Bool) (X : Set ℕ) (hX : X.Infinite) :
    ∃ a ∈ X, ∃ b : Bool, ∃ Y ⊆ X, Y.Infinite ∧ ∀ j ∈ Y, a < j ∧ c a j = b := by
  obtain ⟨a, ha⟩ := hX.nonempty
  have hX' : (X \ Iic a).Infinite := hX.sdiff (finite_Iic a)
  have hsplit : X \ Iic a = {j ∈ X \ Iic a | c a j = true} ∪ {j ∈ X \ Iic a | c a j = false} := by
    ext j
    cases hc : c a j <;> simp [hc]
  rw [hsplit, infinite_union] at hX'
  rcases hX' with h | h
  · exact ⟨a, ha, true, {j ∈ X \ Iic a | c a j = true}, fun j hj => hj.1.1, h,
      fun j hj => ⟨not_le.1 hj.1.2, hj.2⟩⟩
  · exact ⟨a, ha, false, {j ∈ X \ Iic a | c a j = false}, fun j hj => hj.1.1, h,
      fun j hj => ⟨not_le.1 hj.1.2, hj.2⟩⟩

/-- **Theorem (Ramsey's theorem for pairs).** For each colouring `c : [ω]² → {0, 1}` there is an
infinite set `H ⊆ ω` that is homogeneous for `c`.

In Lean: a colouring of the pairs is a function `c : ℕ → ℕ → Bool`, and only its values `c i j`
with `i < j` matter. -/
@[book "thm:club-ramsey"]
theorem ramsey_pairs (c : ℕ → ℕ → Bool) :
    ∃ H : Set ℕ, H.Infinite ∧ ∃ b : Bool, ∀ i ∈ H, ∀ j ∈ H, i < j → c i j = b := by
  choose a ha b Y hYX hY hYc using fun X : {X : Set ℕ // X.Infinite} => ramsey_step c X.1 X.2
  let next : {X : Set ℕ // X.Infinite} → {X : Set ℕ // X.Infinite} := fun X => ⟨Y X, hY X⟩
  let seq : ℕ → {X : Set ℕ // X.Infinite} := fun n => Nat.rec ⟨Set.univ, infinite_univ⟩
    (fun _ X => next X) n
  have hsub : ∀ n m, n ≤ m → (seq m).1 ⊆ (seq n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact (hYX (seq m)).trans ih
  have hkey : ∀ n m, n < m → a (seq n) < a (seq m) ∧ c (a (seq n)) (a (seq m)) = b (seq n) := by
    intro n m hnm
    have hm : a (seq m) ∈ Y (seq n) := hsub (n + 1) m hnm (ha (seq m))
    exact hYc (seq n) _ hm
  have hmono : StrictMono fun n => a (seq n) := fun n m hnm => (hkey n m hnm).1
  have hinf : {n | b (seq n) = true}.Infinite ∨ {n | b (seq n) = false}.Infinite := by
    rw [← infinite_union]
    convert infinite_univ (α := ℕ)
    ext n
    cases b (seq n) <;> simp
  have hfin : ∀ β : Bool, {n | b (seq n) = β}.Infinite → ∃ H : Set ℕ, H.Infinite ∧
      ∃ b : Bool, ∀ i ∈ H, ∀ j ∈ H, i < j → c i j = b := by
    intro β hβ
    refine ⟨(fun n => a (seq n)) '' {n | b (seq n) = β},
      Set.Infinite.image hmono.injective.injOn hβ, β, ?_⟩
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, -, rfl⟩ hnm
    rw [(hkey n m (hmono.lt_iff_lt.1 hnm)).2]
    exact hn
  rcases hinf with h | h
  · exact hfin true h
  · exact hfin false h

/-! ### Clubs -/

section Clubs

variable {κ : Cardinal.{u}}

/-- **Definition (Club).** Let `C ⊆ κ`. The set `C` is closed in `κ` if `α ∈ C` for each limit
ordinal `α < κ` with `sup (C ∩ α) = α`.

In Lean: the ordinals below `κ` are the elements of the type `κ.ord.ToType`. -/
@[book "def:club-club"]
def IsClosedIn (κ : Cardinal.{u}) (C : Set κ.ord.ToType) : Prop :=
  ∀ a, Order.IsSuccLimit a → IsLUB (C ∩ Iio a) a → a ∈ C

/-- **Definition (Club).** The set `C ⊆ κ` is unbounded in `κ` if for each `β < κ` there is
`γ ∈ C` with `γ ≥ β`. -/
@[book "def:club-club"]
def IsUnboundedIn (κ : Cardinal.{u}) (C : Set κ.ord.ToType) : Prop :=
  ∀ b, ∃ c ∈ C, b ≤ c

/-- **Definition (Club).** A club in `κ` is a closed unbounded subset of `κ`. -/
@[book "def:club-club"]
def IsClubIn (κ : Cardinal.{u}) (C : Set κ.ord.ToType) : Prop :=
  IsClosedIn κ C ∧ IsUnboundedIn κ C

/-- A set is closed in `κ` if and only if it is closed under the suprema of its nonempty subsets. -/
theorem isClosedIn_iff_dirSupClosed {C : Set κ.ord.ToType} :
    IsClosedIn κ C ↔ DirSupClosed C := by
  constructor
  · intro h d hdC hd _ a ha
    by_cases had : a ∈ d
    · exact hdC had
    · apply h a (ha.isSuccLimit_of_notMem hd had)
      refine ⟨fun x hx => le_of_lt hx.2, fun b hb => ha.2 fun x hx => hb ⟨hdC hx, ?_⟩⟩
      exact lt_of_le_of_ne (ha.1 hx) fun hxa => had (hxa ▸ hx)
  · intro h a hlim hlub
    have hne : (C ∩ Iio a).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, isLUB_empty_iff] at hlub
      exact hlim.1 hlub.isMin
    refine h inter_subset_left hne (fun x hx y hy => ?_) hlub
    rcases le_total x y with hxy | hxy
    · exact ⟨y, hy, hxy, le_rfl⟩
    · exact ⟨x, hx, le_rfl, hxy⟩

/-- The clubs of the book are the club sets `IsClub` of Mathlib. -/
theorem isClubIn_iff {C : Set κ.ord.ToType} : IsClubIn κ C ↔ IsClub C := by
  rw [IsClubIn, isClosedIn_iff_dirSupClosed, isClub_iff]
  rfl

/-- If `κ` is regular, then the cofinality of the order `κ` is `κ`. -/
theorem cof_toType_of_isRegular (hκ : κ.IsRegular) : Order.cof κ.ord.ToType = κ := by
  rw [cof_toType, hκ.cof_ord]

/-- If `κ` is regular, then the order `κ` is a regular cardinal order in the sense of Mathlib. -/
theorem isRegularCardinalOrder_of_isRegular (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, cof_toType_of_isRegular hκ]⟩

/-- If `κ` is regular and uncountable, then the cofinality of the order `κ` is not `ℵ₀`. -/
theorem cof_toType_ne_aleph0 (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ) :
    Order.cof κ.ord.ToType ≠ ℵ₀ := by
  rw [cof_toType_of_isRegular hκ]
  exact hκ'.ne'

/-- A regular cardinal `κ` is not empty. -/
theorem nonempty_toType_of_isRegular (hκ : κ.IsRegular) : Nonempty κ.ord.ToType := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hle := Order.cof_le (s := (∅ : Set κ.ord.ToType)) fun x => isEmptyElim x
  have h0 : #(∅ : Set κ.ord.ToType) = 0 := by simp
  rw [cof_toType_of_isRegular hκ, h0] at hle
  exact absurd (hκ.aleph0_le.trans hle) (by simp)

/-- A regular cardinal `κ` has no largest element. -/
theorem exists_gt_of_isRegular (hκ : κ.IsRegular) (a : κ.ord.ToType) : ∃ b, a < b := by
  by_contra! h
  have hle := Order.cof_le (s := {a}) fun x => ⟨a, mem_singleton a, h x⟩
  rw [cof_toType_of_isRegular hκ, mk_singleton] at hle
  exact absurd (hκ.aleph0_le.trans hle) (not_le.2 one_lt_aleph0)

/-- **Definition (The club filter).** The club filter on `κ` is the family of the sets `A ⊆ κ` that
contain a club. -/
def clubFilter (κ : Cardinal.{u}) : Set (Set κ.ord.ToType) :=
  {A | ∃ C, IsClubIn κ C ∧ C ⊆ A}

/-- **Theorem (The club filter).** Let `κ` be a regular uncountable cardinal.

1. The intersection of fewer than `κ` clubs in `κ` is a club.
2. The sets `A ⊆ κ` that contain a club form a filter on `κ`, the club filter. It contains the
   intersection of each family of fewer than `κ` of its members, and it contains no bounded set. -/
@[book "thm:club-club-filter"]
theorem club_filter (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ) :
    (∀ {ι : Type u} (C : ι → Set κ.ord.ToType), #ι < κ → (∀ i, IsClubIn κ (C i)) →
      IsClubIn κ (⋂ i, C i)) ∧
    IsFilterOn (clubFilter κ) ∧
    (∀ {ι : Type u} (A : ι → Set κ.ord.ToType), #ι < κ → (∀ i, A i ∈ clubFilter κ) →
      ⋂ i, A i ∈ clubFilter κ) ∧
    ∀ A ∈ clubFilter κ, ¬BddAbove A := by
  have hne := cof_toType_ne_aleph0 hκ hκ'
  have hinter : ∀ {ι : Type u} (C : ι → Set κ.ord.ToType), #ι < κ →
      (∀ i, IsClubIn κ (C i)) → IsClubIn κ (⋂ i, C i) := by
    intro ι C hι hC
    rw [isClubIn_iff]
    refine IsClub.iInter hne ?_ fun i => isClubIn_iff.1 (hC i)
    rw [Cardinal.lift_lt, cof_toType_of_isRegular hκ]
    exact hι
  refine ⟨hinter, ⟨⟨Set.univ, isClubIn_iff.2 IsClub.univ, subset_rfl⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨C, hC, hC0⟩
    have := nonempty_toType_of_isRegular hκ
    obtain ⟨x, hx⟩ := (isClubIn_iff.1 hC).nonempty
    exact hC0 hx
  · rintro A B ⟨C, hC, hCA⟩ hAB
    exact ⟨C, hC, hCA.trans hAB⟩
  · rintro A B ⟨C, hC, hCA⟩ ⟨D, hD, hDB⟩
    exact ⟨C ∩ D, isClubIn_iff.2 (IsClub.inter hne (isClubIn_iff.1 hC) (isClubIn_iff.1 hD)),
      inter_subset_inter hCA hDB⟩
  · intro ι A hι hA
    choose C hC hCA using hA
    exact ⟨⋂ i, C i, hinter C hι hC, iInter_mono hCA⟩
  · rintro A ⟨C, hC, hCA⟩ ⟨b, hb⟩
    obtain ⟨c, hc⟩ := exists_gt_of_isRegular hκ b
    obtain ⟨d, hd, hcd⟩ := hC.2 c
    exact absurd (hb (hCA hd)) (not_le.2 (hc.trans_le hcd))

/-- **Proposition (Clubs from normal functions).** Let `κ` be a regular uncountable cardinal, and
let `f : κ → κ` be normal. Then the range of `f` and the set `{α < κ : f(α) = α}` of the fixed
points of `f` are clubs in `κ`. -/
@[book "prop:club-fixed-points"]
theorem isClubIn_range_and_fixedPoints (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : Order.IsNormal f) :
    IsClubIn κ (range f) ∧ IsClubIn κ {a | f a = a} :=
  ⟨isClubIn_iff.2 hf.isClub_range,
    isClubIn_iff.2 (hf.isClub_fixedPoints (cof_toType_ne_aleph0 hκ hκ'))⟩

/-- **Definition (Diagonal intersection).** Let `X_α ⊆ κ` for each `α < κ`. The diagonal
intersection of the sequence is `Δ_{α < κ} X_α = {ξ < κ : ξ ∈ X_α for each α < ξ}`. -/
@[book "def:club-diagonal-intersection"]
def diagInter (X : κ.ord.ToType → Set κ.ord.ToType) : Set κ.ord.ToType :=
  {ξ | ∀ a < ξ, ξ ∈ X a}

/-- **Proposition (Diagonal intersections of clubs).** Let `κ` be a regular uncountable cardinal.
If `C_α` is a club in `κ` for each `α < κ`, then `Δ_{α < κ} C_α` is a club in `κ`. -/
@[book "prop:club-diagonal"]
theorem isClubIn_diagInter (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    {C : κ.ord.ToType → Set κ.ord.ToType} (hC : ∀ a, IsClubIn κ (C a)) :
    IsClubIn κ (diagInter C) := by
  have := isRegularCardinalOrder_of_isRegular hκ
  exact isClubIn_iff.2 (IsClub.diag (cof_toType_ne_aleph0 hκ hκ') fun a => isClubIn_iff.1 (hC a))

/-! ### Stationary sets and Fodor's lemma -/

/-- **Definition (Stationary set).** A set `S ⊆ κ` is stationary in `κ` if `S ∩ C ≠ ∅` for each
club `C` in `κ`. -/
@[book "def:club-stationary"]
def IsStationaryIn (κ : Cardinal.{u}) (S : Set κ.ord.ToType) : Prop :=
  ∀ C, IsClubIn κ C → (S ∩ C).Nonempty

/-- The stationary sets of the book are the stationary sets `IsStationary` of Mathlib. -/
theorem isStationaryIn_iff {S : Set κ.ord.ToType} : IsStationaryIn κ S ↔ IsStationary S :=
  ⟨fun h _ hC => h _ (isClubIn_iff.2 hC), fun h _ hC => h (isClubIn_iff.1 hC)⟩

/-- **Definition (Regressive function).** Let `S ⊆ κ`. A function `f : S → κ` is regressive if
`f(α) < α` for each `α ∈ S` with `α > 0`.

In Lean: `f` is a function on `κ`, and only its values on `S` matter. -/
@[book "def:club-regressive"]
def IsRegressive (S : Set κ.ord.ToType) (f : κ.ord.ToType → κ.ord.ToType) : Prop :=
  ∀ a ∈ S, ¬IsMin a → f a < a

/-- **Theorem (Fodor's lemma).** Let `κ` be a regular uncountable cardinal, let `S ⊆ κ` be
stationary, and let `f : S → κ` be regressive. Then there is `γ < κ` such that the set
`{α ∈ S : f(α) = γ}` is stationary. -/
@[book "thm:club-fodor"]
theorem fodor (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ) {S : Set κ.ord.ToType}
    (hS : IsStationaryIn κ S) {f : κ.ord.ToType → κ.ord.ToType} (hf : IsRegressive S f) :
    ∃ γ, IsStationaryIn κ {a | a ∈ S ∧ f a = γ} := by
  have := isRegularCardinalOrder_of_isRegular hκ
  obtain ⟨x⟩ := nonempty_toType_of_isRegular hκ
  obtain ⟨y, hxy⟩ := exists_gt_of_isRegular hκ x
  -- Remove the points below `y`; the rest of `S` is still stationary.
  have hS' : IsStationary (S ∩ Ici y) := by
    intro C hC
    obtain ⟨z, hzS, hzC, hzy⟩ := isStationaryIn_iff.1 hS (hC.inter_Ici y)
    exact ⟨z, ⟨hzS, hzy⟩, hzC⟩
  have hf' : ∀ a ∈ S ∩ Ici y, f a < a := by
    intro a ha
    have hxa : x < a := hxy.trans_le ha.2
    exact hf a ha.1 fun hmin => absurd (hmin hxa.le) (not_le.2 hxa)
  obtain ⟨γ, hγ⟩ := exists_isStationary_preimage_singleton (cof_toType_ne_aleph0 hκ hκ') hS' hf'
  exact ⟨γ, isStationaryIn_iff.2 (hγ.mono fun a ha => ⟨ha.1.1, ha.2⟩)⟩

end Clubs

end Math3.F3
