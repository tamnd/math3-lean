/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic
import Math3.Core

/-!
# F8 Chapter 2: the theorem of Ramsey

This module proves the theorem of Ramsey for infinite sets and for finite sets, from Chapter 2 of
the volume F8. The set `[X]^k` of the `k`-element subsets of `X` is `{s : Finset X // s.card = k}`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open Filter

universe u v

/-- A set `H` is homogeneous for a coloring `c` of the `k`-element subsets of `X` if `c` is
constant on the `k`-element subsets of `H`. -/
def CpctIsHomogeneous {X : Type u} {C : Type v} {k : ℕ} (c : {s : Finset X // s.card = k} → C)
    (H : Set X) : Prop :=
  ∀ s t : {s : Finset X // s.card = k}, (s.1 : Set X) ⊆ H → (t.1 : Set X) ⊆ H → c s = c t

section Infinite

variable {X : Type u} {C : Type v} [Finite C]

/-- The theorem of Ramsey for a coloring of all finite sets, inside an infinite set `Y`. -/
theorem cpct_ramsey_aux (k : ℕ) : ∀ (c : Finset X → C) (Y : Set X), Y.Infinite →
    ∃ Z : Set X, Z ⊆ Y ∧ Z.Infinite ∧
      ∃ i, ∀ s : Finset X, s.card = k → (s : Set X) ⊆ Z → c s = i := by
  classical
  induction k with
  | zero =>
    intro c Y hY
    exact ⟨Y, subset_rfl, hY, c ∅, fun s hs _ => congrArg c (Finset.card_eq_zero.1 hs)⟩
  | succ k ih =>
    intro c Y hY
    have step : ∀ W : {W : Set X // W.Infinite},
        ∃ (x : X) (i : C) (W' : {W : Set X // W.Infinite}), x ∈ W.1 ∧ W'.1 ⊆ W.1 ∧ x ∉ W'.1 ∧
          ∀ s : Finset X, s.card = k → (s : Set X) ⊆ W'.1 → c (insert x s) = i := by
      intro W
      obtain ⟨x, hx⟩ := W.2.nonempty
      obtain ⟨Z, hZ, hZi, i, hi⟩ := ih (fun s => c (insert x s)) (W.1 \ {x})
        (W.2.sdiff (Set.finite_singleton x))
      exact ⟨x, i, ⟨Z, hZi⟩, hx, fun z hz => (hZ hz).1, fun hxZ => (hZ hxZ).2 rfl, hi⟩
    choose x i W' hx hsub hnot hc using step
    let V : ℕ → {W : Set X // W.Infinite} := fun n =>
      Nat.rec (motive := fun _ => {W : Set X // W.Infinite}) ⟨Y, hY⟩ (fun _ W => W' W) n
    have hV : Antitone fun n => (V n).1 := antitone_nat_of_succ_le fun n => hsub (V n)
    let p : ℕ → X := fun n => x (V n)
    have hp : ∀ m n, m < n → p n ∈ (V (m + 1)).1 := fun m n h => hV h (hx (V n))
    have hne : ∀ m n, m < n → p m ≠ p n := fun m n h e =>
      hnot (V m) ((congrArg (· ∈ (V (m + 1)).1) e).mpr (hp m n h))
    have hinj : Function.Injective p := by
      intro m n e
      rcases lt_trichotomy m n with h | h | h
      · exact (hne m n h e).elim
      · exact h
      · exact (hne n m h e.symm).elim
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber fun n => i (V n)
    refine ⟨p '' ((fun n => i (V n)) ⁻¹' {y}), ?_,
      (Set.infinite_coe_iff.1 hy).image hinj.injOn, y, fun s hs hsZ => ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact hV (Nat.zero_le n) (hx (V n))
    have hex : ∃ n, p n ∈ s := by
      obtain ⟨z, hz⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨n, _, rfl⟩ := hsZ hz
      exact ⟨n, hz⟩
    have hn : p (Nat.find hex) ∈ s := Nat.find_spec hex
    have hcol : i (V (Nat.find hex)) = y := by
      obtain ⟨m, hm, e⟩ := hsZ hn
      rw [← hinj e]
      exact hm
    have hcard : (s.erase (p (Nat.find hex))).card = k := by
      rw [Finset.card_erase_of_mem hn, hs]
      rfl
    have hsubV : ((s.erase (p (Nat.find hex)) : Finset X) : Set X) ⊆
        (W' (V (Nat.find hex))).1 := by
      intro z hz
      obtain ⟨hzn, hzs⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hz)
      obtain ⟨m, _, rfl⟩ := hsZ hzs
      have h1 : Nat.find hex ≤ m := Nat.find_min' hex hzs
      exact hp _ m (lt_of_le_of_ne h1 fun e => hzn (congrArg p e.symm))
    have h2 := hc (V (Nat.find hex)) _ hcard hsubV
    have h3 : insert (x (V (Nat.find hex))) (s.erase (p (Nat.find hex))) = s :=
      Finset.insert_erase hn
    rw [h3] at h2
    exact h2.trans hcol

/-- **Theorem (Ramsey's theorem for infinite sets).** Let `X` be an infinite set, let `k, r ≥ 1`,
and let `c : [X]^k → {1, …, r}`. Then `X` has an infinite homogeneous subset.

In Lean: the `r` colors are the elements of `Fin r`. The theorem is also true for `k = 0`, and for
`r = 0` there is no coloring, so the two conditions are not needed. -/
@[book "thm:cpct-infinite-ramsey"]
theorem cpct_infinite_ramsey {X : Type u} [Infinite X] {k r : ℕ}
    (c : {s : Finset X // s.card = k} → Fin r) :
    ∃ H : Set X, H.Infinite ∧ CpctIsHomogeneous c H := by
  classical
  let d : Finset X → Option (Fin r) := fun s =>
    if h : s.card = k then some (c ⟨s, h⟩) else none
  have hd : ∀ s : {s : Finset X // s.card = k}, d s.1 = some (c s) := fun s =>
    dite_eq_left s.2
  obtain ⟨H, -, hH, i, hi⟩ := cpct_ramsey_aux k d Set.univ Set.infinite_univ
  exact ⟨H, hH, fun s t hs ht => Option.some_injective _
    ((hd s).symm.trans ((hi s.1 s.2 hs).trans ((hi t.1 t.2 ht).symm.trans (hd t))))⟩

end Infinite

section Finite

/-- The finite theorem for colorings of the finite sets of natural numbers. -/
theorem cpct_finite_ramsey_nat (C : Type v) [Finite C] (k m : ℕ) :
    ∃ n : ℕ, ∀ d : Finset ℕ → C, ∃ H : Finset ℕ, H ⊆ Finset.range n ∧ H.card = m ∧
      ∃ i, ∀ s : Finset ℕ, s.card = k → s ⊆ H → d s = i := by
  by_contra hno
  have hbad : ∀ n : ℕ, ∃ d : Finset ℕ → C, ¬ ∃ H : Finset ℕ, H ⊆ Finset.range n ∧ H.card = m ∧
      ∃ i, ∀ s : Finset ℕ, s.card = k → s ⊆ H → d s = i := fun n =>
    not_forall.1 fun h => hno ⟨n, h⟩
  choose d hd using hbad
  have hlim : ∀ s : Finset ℕ, ∃ i : C, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), d n s = i := by
    intro s
    obtain ⟨i, hi⟩ := ((hyperfilter ℕ).map fun n => d n s).eq_pure_of_finite
    have h1 : {i} ∈ (hyperfilter ℕ).map fun n => d n s := by
      rw [hi]
      exact Ultrafilter.mem_pure.2 rfl
    exact ⟨i, Ultrafilter.mem_map.1 h1⟩
  choose D hD using hlim
  obtain ⟨Z, -, hZ, i, hi⟩ := cpct_ramsey_aux k D Set.univ Set.infinite_univ
  obtain ⟨H, hHZ, hHm⟩ := hZ.exists_subset_card_eq m
  have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ s ∈ H.powersetCard k, d n s = D s :=
    (Filter.eventually_all_finset _).2 fun s _ => hD s
  have h2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), H.sup id < n :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop (H.sup id))
  obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
  refine hd n ⟨H, fun x hx => Finset.mem_range.2 ?_, hHm, i, fun s hs hsH => ?_⟩
  · exact lt_of_le_of_lt (Finset.le_sup (f := id) hx) h4
  · exact (h3 s (Finset.mem_powersetCard.2 ⟨hsH, hs⟩)).trans
      (hi s hs fun x hx => hHZ (hsH hx))

/-- **Corollary (Ramsey's theorem for finite sets).** For all `k, r, m ≥ 1` there is a number `n`
such that for each set `X` with at least `n` elements, each `c : [X]^k → {1, …, r}` has a
homogeneous set with `m` elements.

In Lean: that `X` has at least `n` elements is given by a finite subset `S` of `X` with
`n ≤ |S|`, and the homogeneous set `H` is even a subset of `S`. The conditions `k, r, m ≥ 1` are
not needed. -/
@[book "cor:cpct-finite-ramsey"]
theorem cpct_finite_ramsey (k r m : ℕ) :
    ∃ n : ℕ, ∀ (X : Type u) (S : Finset X), n ≤ S.card →
      ∀ c : {s : Finset X // s.card = k} → Fin r,
        ∃ H : Finset X, H ⊆ S ∧ H.card = m ∧ CpctIsHomogeneous c H := by
  classical
  obtain ⟨n, hn⟩ := cpct_finite_ramsey_nat (Option (Fin r)) k m
  refine ⟨n + 1, fun X S hS c => ?_⟩
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  let g : ℕ → X := fun l =>
    if h : l < S.card then (S.equivFin.symm ⟨l, h⟩ : X) else x₀
  have hg : ∀ (l : ℕ) (h : l < S.card), g l = (S.equivFin.symm ⟨l, h⟩ : X) := fun l h =>
    dite_eq_left h
  have hgS : ∀ l, l < S.card → g l ∈ S := fun l h => by
    rw [hg l h]
    exact (S.equivFin.symm ⟨l, h⟩).2
  have hinj : ∀ l < S.card, ∀ l' < S.card, g l = g l' → l = l' := by
    intro l h l' h' e
    rw [hg l h, hg l' h'] at e
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext e))
  let d : Finset ℕ → Option (Fin r) := fun s =>
    if h : (s.image g).card = k then some (c ⟨s.image g, h⟩) else none
  obtain ⟨H, hHn, hHm, i, hi⟩ := hn d
  have hlt : ∀ l ∈ H, l < S.card := fun l hl => by
    have h1 := Finset.mem_range.1 (hHn hl)
    omega
  have hHinj : ∀ s ⊆ H, (s.image g).card = s.card := fun s hs =>
    Finset.card_image_of_injOn fun l hl l' hl' e =>
      hinj l (hlt l (hs (Finset.mem_coe.1 hl))) l' (hlt l' (hs (Finset.mem_coe.1 hl'))) e
  have key : ∀ s : {s : Finset X // s.card = k}, (s.1 : Set X) ⊆ (H.image g : Finset X) →
      some (c s) = i := by
    rintro ⟨s, hs⟩ hsub
    obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 (Finset.coe_subset.1 hsub)
    have h1 : s'.card = k := (hHinj s' hs').symm.trans hs
    have h2 : d s' = some (c ⟨s'.image g, hs⟩) := dite_eq_left hs
    exact h2.symm.trans (hi s' h1 hs')
  refine ⟨H.image g, ?_, (hHinj H subset_rfl).trans hHm, fun s t hs ht =>
    Option.some_injective _ ((key s hs).trans (key t ht).symm)⟩
  intro y hy
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
  exact hgS l (hlt l hl)

end Finite

/-! ### Homogeneous sets for increasing sequences -/

section Sequences

/-- For finitely many properties of increasing tuples of natural numbers there is one infinite set
`Z` such that each property has one truth value on the increasing tuples in `Z`. -/
theorem cpct_homogeneous_tuples (Φ : Set (Σ n : ℕ, (Fin n → ℕ) → Prop)) (hΦ : Φ.Finite) :
    ∃ Z : Set ℕ, Z.Infinite ∧ ∀ P ∈ Φ, ∀ m m' : Fin P.1 → ℕ, StrictMono m → StrictMono m' →
      (∀ x, m x ∈ Z) → (∀ x, m' x ∈ Z) → (P.2 m ↔ P.2 m') := by
  classical
  induction Φ, hΦ using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ, Set.infinite_univ, fun P hP => (Set.notMem_empty P hP).elim⟩
  | @insert P Φ _ _ ih =>
    obtain ⟨Y, hY, hYΦ⟩ := ih
    let c : Finset ℕ → Prop := fun s => ∃ h : s.card = P.1, P.2 (s.orderEmbOfFin h)
    obtain ⟨Z, hZY, hZ, i, hi⟩ := cpct_ramsey_aux P.1 c Y hY
    have key : ∀ m : Fin P.1 → ℕ, StrictMono m → (∀ x, m x ∈ Z) → (P.2 m ↔ i) := by
      intro m hm hmZ
      have hcard : (Finset.univ.image m).card = P.1 :=
        (Finset.card_image_of_injective _ hm.injective).trans (Finset.card_fin _)
      have hsub : ((Finset.univ.image m : Finset ℕ) : Set ℕ) ⊆ Z := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact hmZ y
      have e : m = (Finset.univ.image m).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun x => Finset.mem_image_of_mem m (Finset.mem_univ x)) hm
      have h1 : c (Finset.univ.image m) ↔ P.2 m :=
        ⟨fun ⟨_, h⟩ => (congrArg P.2 e).mpr h, fun h => ⟨hcard, (congrArg P.2 e).mp h⟩⟩
      exact h1.symm.trans (iff_of_eq (hi _ hcard hsub))
    refine ⟨Z, hZ, fun Q hQ m m' hm hm' h h' => ?_⟩
    rcases hQ with rfl | hQ
    · exact (key m hm h).trans (key m' hm' h').symm
    · exact hYΦ Q hQ m m' hm hm' (fun x => hZY (h x)) fun x => hZY (h' x)

/-- A finite subset `J` of a linear order has an increasing map into each infinite set of natural
numbers. -/
theorem cpct_order_map {I : Type u} [LinearOrder I] {J : Set I} (hJ : J.Finite) {Z : Set ℕ}
    (hZ : Z.Infinite) :
    ∃ q : I → ℕ, (∀ i ∈ J, ∀ j ∈ J, i < j → q i < q j) ∧ ∀ i, q i ∈ Z := by
  classical
  have hZi : Infinite Z := Set.infinite_coe_iff.2 hZ
  let z : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet Z
  have hz : Set.range z = Z := Nat.orderEmbeddingOfSet_range Z
  refine ⟨fun i => z (J ∩ Set.Iio i).ncard, fun i hi j _ hij => ?_, fun i => ?_⟩
  · refine z.strictMono (Set.ncard_lt_ncard ?_ (hJ.subset Set.inter_subset_left))
    have hle : J ∩ Set.Iio i ⊆ J ∩ Set.Iio j := fun x hx => ⟨hx.1, lt_trans hx.2 hij⟩
    exact (Set.ssubset_iff_of_subset hle).2 ⟨i, ⟨hi, hij⟩, fun h => lt_irrefl i h.2⟩
  · exact (Set.ext_iff.1 hz _).1 ⟨_, rfl⟩

end Sequences

end Math3.F8
