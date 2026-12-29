/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Cardinal.Arithmetic
import Math3.F8.Ch03Ultraproducts

/-!
# F8 Chapter 3: the size of an ultraproduct

This module ties Section 3.3 of the volume F8.

* An ultraproduct of countable structures over a countable index set has `2 ^ ℵ₀` elements when
  the factors are not bounded.
* Regular ultrafilters and their existence.
* The size of an ultrapower over a regular ultrafilter.

The size of a structure is the cardinal number of its universe, so the statements speak about
families of nonempty types. No language occurs in them.
-/

namespace Math3.F8

open Cardinal Math3.F2

universe w w'

/-- **Theorem (The size of an ultraproduct of countable structures).** Let `U` be a nonprincipal
ultrafilter on a countably infinite set `I`. Suppose that `|Mᵢ| ≤ ℵ₀` for almost all `i`, and that
for each `n ∈ ℕ`, `|Mᵢ| ≥ n` for almost all `i`. Then `∏ Mᵢ / U` has exactly `2 ^ ℵ₀` elements.

In Lean: the proof follows the book. The number `k i` is the largest `k ≤ i` such that the
sequences of `0` and `1` of length `k` have an injective map into `Mᵢ`. -/
@[book "thm:ulpr-size-countable"]
theorem ulpr_size_countable {I : Type w} [Countable I] [Infinite I] {U : Ultrafilter I}
    (hU : UlprIsNonprincipal U) {M : I → Type w'} [∀ i, Nonempty (M i)]
    (h₁ : ∀ᶠ i in (U : Filter I), #(M i) ≤ ℵ₀)
    (h₂ : ∀ n : ℕ, ∀ᶠ i in (U : Filter I), (n : Cardinal) ≤ #(M i)) :
    #(LskUltraproduct U M) = 2 ^ ℵ₀ := by
  classical
  obtain ⟨_⟩ := nonempty_denumerable I
  let g : I ≃ ℕ := Denumerable.eqv I
  refine le_antisymm ?_ ?_
  · have hc : ∀ i, ∃ c : M i → ℕ, #(M i) ≤ ℵ₀ → Function.Injective c := fun i => by
      by_cases h : #(M i) ≤ ℵ₀
      · have := Cardinal.mk_le_aleph0_iff.1 h
        obtain ⟨c, hc⟩ := exists_injective_nat (M i)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    choose c hc using hc
    choose r hr using fun x : LskUltraproduct U M => ulpr_exists_rep x
    let F : LskUltraproduct U M → ℕ → ℕ := fun x n => c (g.symm n) (r x (g.symm n))
    have hF : Function.Injective F := fun x y hxy => by
      rw [← hr x, ← hr y]
      refine ulpr_mk_eq.2 (h₁.mono fun i hi => hc i hi ?_)
      obtain ⟨n, rfl⟩ := g.symm.surjective i
      exact congrFun hxy n
    have h := Cardinal.lift_mk_le'.2 ⟨⟨F, hF⟩⟩
    have h3 : #(ℕ → ℕ) = 2 ^ ℵ₀ := by
      rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.power_self_eq le_rfl]
    rw [h3] at h
    simpa using h
  · let P : I → ℕ → Prop := fun i k => Nonempty ((Fin k → Bool) ↪ M i)
    let k : I → ℕ := fun i => Nat.findGreatest (P i) (g i)
    have hk : ∀ i, P i (k i) := fun i => by
      obtain ⟨m⟩ := ‹∀ i, Nonempty (M i)› i
      exact Nat.findGreatest_spec (P := P i) (Nat.zero_le (g i))
        ⟨⟨fun _ => m, fun x y _ => Subsingleton.elim x y⟩⟩
    have e : ∀ i, (Fin (k i) → Bool) ↪ M i := fun i => (hk i).some
    have hlarge : ∀ m : ℕ, ∀ᶠ i in (U : Filter I), m ≤ k i := fun m => by
      have h3 : ∀ᶠ i in (U : Filter I), m ≤ g i := by
        refine (ulpr_nonprincipal_iff.1 hU) ?_
        refine Filter.mem_cofinite.2 (((Set.finite_lt_nat m).preimage g.injective.injOn).subset ?_)
        exact fun i hi => by simpa using hi
      refine (h3.and (h₂ (2 ^ m))).mono fun i hi => Nat.le_findGreatest hi.1 ?_
      refine Cardinal.lift_mk_le'.1 ?_
      have h4 : #(Fin m → Bool) = ((2 ^ m : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp
      rw [h4, Cardinal.lift_natCast, Cardinal.lift_uzero]
      exact hi.2
    let a : (ℕ → Bool) → LskUltraproduct U M := fun β => ulprMk U fun i => e i fun j => β j
    have ha : Function.Injective a := fun β γ h => by
      by_contra hne
      obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
      obtain ⟨i, hi, hki⟩ := ((ulpr_mk_eq.1 h).and (hlarge (m + 1))).exists
      exact hm (congrFun ((e i).injective hi) ⟨m, hki⟩)
    have h := Cardinal.lift_mk_le'.2 ⟨⟨a, ha⟩⟩
    have h3 : #(ℕ → Bool) = 2 ^ ℵ₀ := by
      rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mk_bool]
    rw [h3] at h
    simpa using h

/-! ### Regular ultrafilters -/

/-- **Definition (Regular ultrafilter).** A regular ultrafilter on an infinite set `I` is an
ultrafilter `U` on `I` for which there is a set `E ⊆ U` with `|E| = |I|` such that each `i ∈ I`
lies in only finitely many members of `E`. -/
@[book "def:ulpr-regular"]
def UlprIsRegular {I : Type w} (U : Ultrafilter I) : Prop :=
  Infinite I ∧ ∃ E : Set (Set I), (∀ X ∈ E, X ∈ U) ∧ #E = #I ∧ ∀ i, {X | X ∈ E ∧ i ∈ X}.Finite

/-- Each nonprincipal ultrafilter on `ℕ` is regular. The members of `E` are the sets
`{n, n + 1, …}`. -/
theorem ulpr_regular_nat {U : Ultrafilter ℕ} (hU : UlprIsNonprincipal U) : UlprIsRegular U := by
  refine ⟨inferInstance, Set.range (Set.Ici : ℕ → Set ℕ), ?_, ?_, fun i => ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine (ulpr_nonprincipal_iff.1 hU) (Filter.mem_cofinite.2 ((Set.finite_lt_nat n).subset ?_))
    exact fun i hi => by simpa using hi
  · exact Cardinal.mk_range_eq _ Set.Ici_injective
  · refine ((Set.finite_le_nat i).image (Set.Ici : ℕ → Set ℕ)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hi⟩
    exact ⟨n, hi, rfl⟩

/-- **Proposition (Regular ultrafilters exist).** On each infinite set `I` there is a regular
ultrafilter.

In Lean: the proof follows the book. The bijection `e` of the finite subsets of `I` with `I`
carries the sets `X i = {Δ : i ∈ Δ}` to `I`. -/
@[book "prop:ulpr-regular-exists"]
theorem ulpr_regular_exists (I : Type w) [Infinite I] : ∃ U : Ultrafilter I, UlprIsRegular U := by
  classical
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_finset_of_infinite I)
  let X : I → Set I := fun i => {k | i ∈ e.symm k}
  have hX : Function.Injective X := fun i j hij => by
    have h1 : e {i} ∈ X i := by
      change i ∈ e.symm (e {i})
      rw [e.symm_apply_apply]
      exact Finset.mem_singleton_self i
    rw [hij] at h1
    have h2 : j ∈ e.symm (e {i}) := h1
    rw [e.symm_apply_apply] at h2
    exact (Finset.mem_singleton.1 h2).symm
  obtain ⟨U, hU⟩ := lsk_fip (Set.range X) fun t ht hfin => by
    have h1 : ∀ Y ∈ t, ∃ i, X i = Y := fun Y hY => ht hY
    choose! f hf using h1
    refine ⟨e (hfin.toFinset.image f), fun Y hY => ?_⟩
    rw [← hf Y hY]
    change f Y ∈ e.symm (e (hfin.toFinset.image f))
    rw [e.symm_apply_apply]
    exact Finset.mem_image_of_mem f (hfin.mem_toFinset.2 hY)
  refine ⟨U, inferInstance, Set.range X, hU, Cardinal.mk_range_eq X hX, fun k => ?_⟩
  refine ((e.symm k).finite_toSet.image X).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨i, hi, rfl⟩

/-- **Theorem (Ultrapowers over a regular ultrafilter).** Let `U` be a regular ultrafilter on `I`,
and let `M` be an infinite structure. Then `|M^I / U| = |M| ^ |I|`.

In Lean: the two universes are lifted to a common one. The proof follows the book. The finite
sequence of the members of `E` that contain `i` is a list `l i`, in any order. -/
@[book "thm:ulpr-size-regular"]
theorem ulpr_size_regular {I : Type w} {U : Ultrafilter I} (hU : UlprIsRegular U) (M : Type w')
    [Infinite M] : #(UlprUltrapower U M) = lift.{w} #M ^ lift.{w'} #I := by
  classical
  obtain ⟨-, E, hE, hcard, hfin⟩ := hU
  rw [← Cardinal.mk_arrow I M]
  refine le_antisymm (Cardinal.mk_le_of_surjective (f := fun a : I → M => ulprMk U a)
    fun x => ulpr_exists_rep x) ?_
  obtain ⟨c⟩ := Cardinal.eq.1 (Cardinal.mk_list_eq_mk M)
  obtain ⟨d⟩ := Cardinal.eq.1 hcard
  have hfin' : ∀ i, {X : E | i ∈ (X : Set I)}.Finite := fun i =>
    ((hfin i).preimage Subtype.val_injective.injOn).subset fun X hX => ⟨X.2, hX⟩
  let l : I → List E := fun i => (hfin' i).toFinset.toList
  have hl : ∀ (i : I) (X : E), i ∈ (X : Set I) → X ∈ l i := fun i X hX =>
    Finset.mem_toList.2 ((hfin' i).mem_toFinset.2 hX)
  let a : (E → M) → UlprUltrapower U M := fun g => ulprMk U fun i => c ((l i).map g)
  have ha : Function.Injective a := fun g h hgh => funext fun X => by
    have h1 : ∀ᶠ i in (U : Filter I), i ∈ (X : Set I) := hE X X.2
    obtain ⟨i, hi, hiX⟩ := ((ulpr_mk_eq.1 hgh).and h1).exists
    exact List.map_inj_left.1 (c.injective hi) X (hl i X hiX)
  exact Cardinal.mk_le_of_injective (f := fun g : I → M => a fun X => g (d X)) fun g h hgh =>
    funext fun i => by simpa using congrFun (ha hgh) (d.symm i)

end Math3.F8
