/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Encoding
import Math3.F8.Ch01Structures
import Math3.F8.Ch03Ultraproducts

/-!
# F8 Chapter 3: countably many conditions have a common solution

This module ties Section 3.4 of the volume F8: countably incomplete ultrafilters, and the theorem
that an ultraproduct over such an ultrafilter solves countably many conditions with countably
many parameters, when it solves each finite part of them.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2

universe u v w w'

/-- **Definition (Countably incomplete ultrafilter).** A countably incomplete ultrafilter on `I`
is an ultrafilter `U` on `I` for which there are sets `X₀, X₁, X₂, …` in `U` with empty
intersection. -/
@[book "def:ulpr-countably-incomplete"]
def UlprIsCountablyIncomplete {I : Type w} (U : Ultrafilter I) : Prop :=
  ∃ X : ℕ → Set I, (∀ n, X n ∈ U) ∧ ⋂ n, X n = ∅

/-- Each nonprincipal ultrafilter on `ℕ` is countably incomplete. -/
theorem ulpr_incomplete_nat {U : Ultrafilter ℕ} (hU : UlprIsNonprincipal U) :
    UlprIsCountablyIncomplete U := by
  refine ⟨Set.Ici, fun n => ?_, Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_⟩
  · refine (ulpr_nonprincipal_iff.1 hU) (Filter.mem_cofinite.2 ((Set.finite_lt_nat n).subset ?_))
    exact fun i hi => by simpa using hi
  · exact absurd (Set.mem_iInter.1 hi (i + 1)) (not_le.2 (Nat.lt_succ_self i))

/-- A countable language has countably many formulas with countably many variables. -/
theorem ulpr_countable_formula {L : Language.{u, v}} [Countable L.Symbols] {α : Type w}
    [Countable α] : Countable (L.Formula α) := by
  have h1 : Countable (Σ n, L.BoundedFormula α n) :=
    Cardinal.mk_le_aleph0_iff.1 (BoundedFormula.card_le.trans (max_le le_rfl
      (Cardinal.add_le_aleph0.2 ⟨Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 ‹_›),
        Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 ‹_›)⟩)))
  exact Function.Injective.countable (f := fun φ : L.Formula α =>
    (⟨0, φ⟩ : Σ n, L.BoundedFormula α n)) fun φ ψ hφψ => by simpa using hφψ

section Saturation

variable {L : Language.{u, v}} {I : Type w} {U : Ultrafilter I} {M : I → Type w'}
  [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]

/-- The heart of the theorem. The conditions `φ₀, φ₁, …` are given in a list, and their
parameters are classes of functions `a p`. If for each `n` the conditions `φ₀, …, φₙ` have a common
solution, then all have a common solution. -/
theorem ulpr_solve_list (hU : UlprIsCountablyIncomplete U) {κ ρ : Type*} [Finite κ]
    (a : ρ → ∀ i, M i) (φ : ℕ → L.Formula (ρ ⊕ κ))
    (h : ∀ n, ∃ x : κ → LskUltraproduct U M, ∀ m ≤ n,
      (φ m).Realize (Sum.elim (ulprTuple U a) x)) :
    ∃ x : κ → LskUltraproduct U M, ∀ m, (φ m).Realize (Sum.elim (ulprTuple U a) x) := by
  classical
  obtain ⟨X, hX, hempty⟩ := hU
  have los : ∀ (m : ℕ) (b : κ → ∀ i, M i),
      (φ m).Realize (Sum.elim (ulprTuple U a) (ulprTuple U b)) ↔
        ∀ᶠ i in (U : Filter I), (φ m).Realize (Sum.elim (fun p => a p i) fun j => b j i) :=
    fun m b => by
      have h1 : Sum.elim (ulprTuple U a) (ulprTuple U b) = ulprTuple U (Sum.elim a b) :=
        funext fun s => by cases s <;> rfl
      have h2 : ∀ i, (Sum.elim (fun p => a p i) fun j => b j i) = fun s => Sum.elim a b s i :=
        fun i => funext fun s => by cases s <;> rfl
      rw [h1]
      simp only [h2]
      exact Ultraproduct.realize_formula_cast (φ m) (Sum.elim a b)
  let Y : ℕ → Set I := fun n => {i | (∀ m ≤ n, i ∈ X m) ∧
    ∃ y : κ → M i, ∀ m ≤ n, (φ m).Realize (Sum.elim (fun p => a p i) y)}
  have hY : ∀ n, ∀ᶠ i in (U : Filter I), i ∈ Y n := fun n => by
    obtain ⟨x, hx⟩ := h n
    obtain ⟨b, rfl⟩ := ulpr_exists_tuple x
    have h1 : ∀ᶠ i in (U : Filter I), ∀ m ∈ Set.Iic n, i ∈ X m :=
      (Filter.eventually_all_finite (Set.finite_Iic n)).2 fun m _ => hX m
    have h2 : ∀ᶠ i in (U : Filter I), ∀ m ∈ Set.Iic n,
        (φ m).Realize (Sum.elim (fun p => a p i) fun j => b j i) :=
      (Filter.eventually_all_finite (Set.finite_Iic n)).2 fun m hm => (los m b).1 (hx m hm)
    exact (h1.and h2).mono fun i hi => ⟨hi.1, fun j => b j i, hi.2⟩
  have hbound : ∀ i, ∃ n, i ∉ Y n := fun i => by
    by_contra hcon
    push Not at hcon
    have h1 : i ∈ ⋂ n, X n := Set.mem_iInter.2 fun n => (hcon n).1 n le_rfl
    rw [hempty] at h1
    exact h1
  have hchoice : ∀ i, ∃ y : κ → M i, ∀ m, i ∈ Y m →
      (φ m).Realize (Sum.elim (fun p => a p i) y) := fun i => by
    by_cases h0 : i ∈ Y 0
    · have hlast : ∃ n, i ∈ Y n ∧ i ∉ Y (n + 1) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨n, hn⟩ := hbound i
        exact hn (Nat.rec h0 (fun n hn => hcon n hn) n)
      obtain ⟨n, ⟨-, y, hy⟩, hn'⟩ := hlast
      refine ⟨y, fun m hm => ?_⟩
      by_cases hmn : m ≤ n
      · exact hy m hmn
      · have hle : n + 1 ≤ m := by omega
        obtain ⟨h1, z, hz⟩ := hm
        exact absurd ⟨fun j hj => h1 j (hj.trans hle), z, fun j hj => hz j (hj.trans hle)⟩ hn'
    · refine ⟨fun _ => Classical.arbitrary (M i), fun m hm => absurd ?_ h0⟩
      obtain ⟨h1, z, hz⟩ := hm
      exact ⟨fun j hj => h1 j (hj.trans (Nat.zero_le m)), z,
        fun j hj => hz j (hj.trans (Nat.zero_le m))⟩
  choose y hy using hchoice
  exact ⟨ulprTuple U fun j i => y i j, fun m => (los m _).2 ((hY m).mono fun i hi => hy i m hi)⟩

/-- **Theorem (Countably many conditions have a common solution).** Let `L` be countable, let `U`
be a countably incomplete ultrafilter on `I`, and let `M = ∏ Mᵢ / U`. Let `A ⊆ M` be countable,
and let `Σ(x)` be a set of `L(A)`-formulas in the variables `x = (x₁, …, x_k)`. If for each finite
`Σ₀ ⊆ Σ` there is a tuple in `M^k` that satisfies all formulas of `Σ₀`, then there is a tuple in
`M^k` that satisfies all formulas of `Σ`.

In Lean: an `L(A)`-formula in the variables `x` is an `L`-formula with the free variables
`A ⊕ Fin k`, where the variable of `a ∈ A` has the value `a`. "`L` is countable" says that there
are countably many symbols. -/
@[book "thm:ulpr-countable-saturation"]
theorem ulpr_countable_saturation [Countable L.Symbols] (hU : UlprIsCountablyIncomplete U)
    (A : Set (LskUltraproduct U M)) (hA : A.Countable) {k : ℕ}
    (Γ : Set (L.Formula (A ⊕ Fin k)))
    (h : ∀ Γ₀ ⊆ Γ, Γ₀.Finite → ∃ x : Fin k → LskUltraproduct U M,
      ∀ φ ∈ Γ₀, φ.Realize (Sum.elim (fun p : A => (p : LskUltraproduct U M)) x)) :
    ∃ x : Fin k → LskUltraproduct U M,
      ∀ φ ∈ Γ, φ.Realize (Sum.elim (fun p : A => (p : LskUltraproduct U M)) x) := by
  have hA' : Countable A := hA.to_subtype
  have hcount : Countable (L.Formula (A ⊕ Fin k)) := ulpr_countable_formula
  obtain ⟨a, ha⟩ := ulpr_exists_tuple (fun p : A => (p : LskUltraproduct U M))
  rcases Γ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨x, -⟩ := h ∅ (Set.empty_subset _) Set.finite_empty
    exact ⟨x, fun φ hφ => absurd hφ (Set.notMem_empty φ)⟩
  · obtain ⟨φ, rfl⟩ := (Set.to_countable Γ).exists_eq_range hne
    obtain ⟨x, hx⟩ := ulpr_solve_list hU a φ fun n => by
      obtain ⟨x, hx⟩ := h (φ '' Set.Iic n) (Set.image_subset_range φ _)
        ((Set.finite_Iic n).image φ)
      exact ⟨x, fun m hm => by rw [ha]; exact hx _ (Set.mem_image_of_mem φ hm)⟩
    rw [ha] at hx
    refine ⟨x, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hx m

end Saturation

end Math3.F8
