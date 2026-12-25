/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# D4 Chapter 1: the first moment method

This module states and proves results of Chapter 1 of the volume D4.

* Tournaments, the property `S_k`, and the theorem of Erdős that a tournament with property `S_k`
  exists when `C(n, k) (1 - 2^{-k})^{n - k} < 1`.
* Hypergraphs, uniform hypergraphs, property B and the number `m(k)`, with the bound
  `m(k) ≥ 2^{k - 1}`.

The proofs count: a random object of the book is here a function to `Bool`, and a probability
is a number of functions over the number of all of them. The lemma `card_filter_xor_book` counts
the functions whose values at some points satisfy a condition.

Not stated here: the sharper Ramsey bound, the set-pairs inequality of Bollobás, the list
colouring of `K_{n,n}`, the sum-free subsets, and the bound `n ≥ 2k² 2^k` of the second part of
the theorem on tournaments.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open Finset

section Count

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The number of functions `f : α → Bool` whose values at the points `ι b`, each flipped when
`h b` holds, satisfy a condition `P`: it is the number of `g : β → Bool` with `P g`, times one
factor 2 for each point of `α` outside the image of `ι`. -/
theorem card_filter_xor_book (ι : β ↪ α) (h : β → Bool) (P : (β → Bool) → Prop)
    [DecidablePred P] :
    #{f : α → Bool | P fun b => xor (h b) (f (ι b))} =
      #{g : β → Bool | P g} * 2 ^ (Fintype.card α - Fintype.card β) := by
  classical
  let e : (α → Bool) ≃ (β → Bool) × ({a // a ∉ Set.range ι} → Bool) :=
    { toFun := fun f => (fun b => xor (h b) (f (ι b)), fun a => f a)
      invFun := fun p a =>
        if ha : a ∈ Set.range ι then xor (h ha.choose) (p.1 ha.choose) else p.2 ⟨a, ha⟩
      left_inv := by
        intro f
        funext a
        by_cases ha : a ∈ Set.range ι
        · simp only [ha, dite_true, ha.choose_spec]
          cases h ha.choose <;> simp
        · simp [ha]
      right_inv := by
        intro p
        refine Prod.ext ?_ ?_
        · funext b
          have hb : ι b ∈ Set.range ι := ⟨b, rfl⟩
          have hc : hb.choose = b := ι.injective hb.choose_spec
          simp only [hb, dite_true, hc]
          cases h b <;> simp
        · funext a
          simp [a.2] }
  have h1 : #{f : α → Bool | P fun b => xor (h b) (f (ι b))} =
      #{p : (β → Bool) × ({a // a ∉ Set.range ι} → Bool) | P p.1} :=
    Finset.card_equiv e (by simp [e])
  rw [h1, ← Finset.univ_product_univ, Finset.filter_product_left, Finset.card_product,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Set.card_range_of_injective ι.injective]

end Count

/-! ## Tournaments -/

/-- A tournament on `n` players: for two different players, exactly one beats the other, and no
player beats himself. -/
structure TournamentBook (n : ℕ) where
  /-- `beats v u`: the player `v` beats the player `u`. -/
  beats : Fin n → Fin n → Prop
  irrefl : ∀ v, ¬ beats v v
  total : ∀ v u, v ≠ u → (beats v u ↔ ¬ beats u v)

/-- **Property `S_k`.** Let `1 ≤ k < n`. A tournament `T` on `n` players has property `S_k` if
for every set `K` of `k` players there is a player outside `K` who beats every player of `K`. A
tournament with property `S_k` is a `k`-paradoxical tournament.

In Lean: the definition does not need the bounds on `k`. -/
@[book "def:fmm-property-sk"]
def TournamentBook.HasPropertyS {n : ℕ} (T : TournamentBook n) (k : ℕ) : Prop :=
  ∀ K : Finset (Fin n), #K = k → ∃ v ∉ K, ∀ u ∈ K, T.beats v u

/-- The tournament of a choice of one bit for each ordered pair: for `v < u`, the player `v` beats
`u` when the bit of `(v, u)` is `true`. The bits of the pairs `(v, u)` with `u ≤ v` are not
used. -/
def tournamentOfBits {n : ℕ} (f : Fin n × Fin n → Bool) : TournamentBook n where
  beats v u := v ≠ u ∧ (if v < u then f (v, u) = true else f (u, v) = false)
  irrefl v h := h.1 rfl
  total v u hvu := by
    rcases lt_or_gt_of_ne hvu with h | h
    · simp [hvu, hvu.symm, h, h.not_gt]
    · simp [hvu, hvu.symm, h, h.not_gt]

instance {n : ℕ} (f : Fin n × Fin n → Bool) : DecidableRel (tournamentOfBits f).beats :=
  fun v u => inferInstanceAs (Decidable (v ≠ u ∧ _))

/-- The pair `(v, u)` with the smaller player first, as an embedding of the pairs of a player
outside `K` and a player of `K`. -/
def pairOutIn {n : ℕ} (K : Finset (Fin n)) : {v // v ∉ K} × {u // u ∈ K} ↪ Fin n × Fin n where
  toFun p := if p.1.1 < p.2.1 then (p.1.1, p.2.1) else (p.2.1, p.1.1)
  inj' := by
    rintro ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ ⟨⟨v', hv'⟩, ⟨u', hu'⟩⟩ h
    have key : ∀ {a b c d : Fin n}, a ∉ K → b ∈ K → c ∉ K → d ∈ K → (a, b) = (d, c) → False := by
      intro a b c d ha _ _ hd h
      simp only [Prod.mk.injEq] at h
      exact ha (h.1 ▸ hd)
    simp only at h
    split_ifs at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · exact (key hv hu hv' hu' h).elim
    · exact (key hv' hu' hv hu h.symm).elim
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem pairOutIn_apply {n : ℕ} (K : Finset (Fin n)) (p : {v // v ∉ K} × {u // u ∈ K}) :
    pairOutIn K p = if p.1.1 < p.2.1 then (p.1.1, p.2.1) else (p.2.1, p.1.1) :=
  rfl

/-- The number of choices of bits for which the tournament fails at one set `K` of `k` players:
no player outside `K` beats all of `K`. -/
theorem card_bad_tournament {n : ℕ} (K : Finset (Fin n)) :
    #{f : Fin n × Fin n → Bool |
        ∀ v ∉ K, ∃ u ∈ K, ¬ (tournamentOfBits f).beats v u} =
      (2 ^ #K - 1) ^ (n - #K) * 2 ^ (n * n - (n - #K) * #K) := by
  have hP : ∀ f : Fin n × Fin n → Bool,
      (∀ v ∉ K, ∃ u ∈ K, ¬ (tournamentOfBits f).beats v u) ↔
        (fun g : {v // v ∉ K} × {u // u ∈ K} → Bool => ∀ v, ∃ u, g (v, u) = false)
          fun b => xor (decide (b.2.1 < b.1.1)) (f (pairOutIn K b)) := by
    intro f
    have key : ∀ (v : {v // v ∉ K}) (u : {u // u ∈ K}), (tournamentOfBits f).beats v u ↔
        xor (decide (u.1 < v.1)) (f (pairOutIn K (v, u))) = true := by
      rintro ⟨v, hv⟩ ⟨u, hu⟩
      have hvu : v ≠ u := fun h => hv (h ▸ hu)
      rcases lt_or_gt_of_ne hvu with h | h
      · simp [tournamentOfBits, pairOutIn_apply, hvu, h, h.not_gt]
      · simp [tournamentOfBits, pairOutIn_apply, hvu, h, h.not_gt]
    constructor
    · intro H v
      obtain ⟨u, hu, hb⟩ := H v.1 v.2
      exact ⟨⟨u, hu⟩, by simpa using (key v ⟨u, hu⟩).not.1 hb⟩
    · intro H v hv
      obtain ⟨u, hu⟩ := H ⟨v, hv⟩
      exact ⟨u.1, u.2, fun hb => absurd ((key ⟨v, hv⟩ u).1 hb) (by simp [hu])⟩
  rw [Finset.filter_congr (fun f _ => hP f)]
  refine (card_filter_xor_book (pairOutIn K) (fun b => decide (b.2.1 < b.1.1))
    (fun g : {v // v ∉ K} × {u // u ∈ K} → Bool => ∀ v, ∃ u, g (v, u) = false)).trans ?_
  have hcount : #{g : {v // v ∉ K} × {u // u ∈ K} → Bool | ∀ v, ∃ u, g (v, u) = false} =
      (2 ^ #K - 1) ^ (n - #K) := by
    let e := Equiv.curry {v // v ∉ K} {u // u ∈ K} Bool
    have : #{g : {v // v ∉ K} × {u // u ∈ K} → Bool | ∀ v, ∃ u, g (v, u) = false} =
        #(Fintype.piFinset fun _ : {v // v ∉ K} => ({x | ∃ u, x u = false} :
          Finset ({u // u ∈ K} → Bool))) :=
      Finset.card_equiv e (by simp [e])
    rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    congr 1
    have : ({x | ∃ u, x u = false} : Finset ({u // u ∈ K} → Bool)) =
        univ.erase fun _ => true := by
      ext x
      simp [funext_iff]
    rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  rw [hcount, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

/-- **Erdős.** Let `1 ≤ k < n`. If `C(n, k) (1 - 2^{-k})^{n - k} < 1`, then some tournament on `n`
players has property `S_k`. For `k ≥ 2` this holds when `n ≥ 2k² 2^k`.

In Lean: the first sentence, with no bounds on `k`.

Partial: The second sentence, that the condition holds for `k ≥ 2` and `n ≥ 2k² 2^k`, is left
out. -/
@[book "thm:fmm-erdos-tournament"]
theorem exists_tournament_hasPropertyS_book {n k : ℕ}
    (hb : (n.choose k : ℝ) * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) < 1) :
    ∃ T : TournamentBook n, T.HasPropertyS k := by
  classical
  -- the choices of bits that fail at some `k`-set
  let bad : Finset (Fin n × Fin n → Bool) := (Finset.powersetCard k univ).biUnion fun K =>
    {f | ∀ v ∉ K, ∃ u ∈ K, ¬ (tournamentOfBits f).beats v u}
  have hcard : #bad ≤ n.choose k * ((2 ^ k - 1) ^ (n - k) * 2 ^ (n * n - (n - k) * k)) := by
    calc #bad ≤ ∑ K ∈ Finset.powersetCard k (univ : Finset (Fin n)),
          #{f : Fin n × Fin n → Bool | ∀ v ∉ K, ∃ u ∈ K, ¬ (tournamentOfBits f).beats v u} :=
          Finset.card_biUnion_le
      _ = ∑ _K ∈ Finset.powersetCard k (univ : Finset (Fin n)),
          (2 ^ k - 1) ^ (n - k) * 2 ^ (n * n - (n - k) * k) :=
          Finset.sum_congr rfl fun K hK => by
            rw [card_bad_tournament, (Finset.mem_powersetCard.1 hK).2]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  -- the bound of the book, cleared of the powers of `2`
  have hk2 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have hreal : ((n.choose k * (2 ^ k - 1) ^ (n - k) : ℕ) : ℝ) < ((2 ^ ((n - k) * k) : ℕ) : ℝ) := by
    have h2 : (1 - (2 : ℝ)⁻¹ ^ k) * 2 ^ k = 2 ^ k - 1 := by
      rw [sub_mul, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    have hpos : (0 : ℝ) < 2 ^ ((n - k) * k) := by positivity
    push_cast [Nat.cast_sub hk2]
    rw [← h2, mul_pow, ← pow_mul, mul_comm k (n - k), ← mul_assoc]
    calc _ < 1 * (2 : ℝ) ^ ((n - k) * k) := mul_lt_mul_of_pos_right hb hpos
      _ = _ := one_mul _
  have hnat : n.choose k * (2 ^ k - 1) ^ (n - k) < 2 ^ ((n - k) * k) := by exact_mod_cast hreal
  have hle : (n - k) * k ≤ n * n := by
    rcases le_or_gt k n with h | h
    · exact Nat.mul_le_mul (Nat.sub_le n k) h
    · simp [Nat.sub_eq_zero_of_le h.le]
  have hlt : #bad < #(univ : Finset (Fin n × Fin n → Bool)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    refine hcard.trans_lt ?_
    calc n.choose k * ((2 ^ k - 1) ^ (n - k) * 2 ^ (n * n - (n - k) * k))
        = n.choose k * (2 ^ k - 1) ^ (n - k) * 2 ^ (n * n - (n - k) * k) := by ring
      _ < 2 ^ ((n - k) * k) * 2 ^ (n * n - (n - k) * k) :=
        Nat.mul_lt_mul_of_pos_right hnat (by positivity)
      _ = 2 ^ (n * n) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨tournamentOfBits f, fun K hK => ?_⟩
  by_contra hK'
  exact hf (Finset.mem_biUnion.2 ⟨K, Finset.mem_powersetCard.2 ⟨subset_univ _, hK⟩,
    by simpa using hK'⟩)

/-! ## Hypergraphs and property B -/

/-- **Hypergraph.** A hypergraph `H = (V, E)` is a finite set `V` of points, also called vertices,
with a set `E` of nonempty subsets of `V`, called edges. Let `k ≥ 1`. The hypergraph `H` is a
`k`-uniform hypergraph when every edge has exactly `k` points. A uniform hypergraph is a
hypergraph that is `k`-uniform for some `k`.

In Lean: the points are a type `V`, finite where a statement needs it; `k`-uniform is
`HypergraphBook.IsUniform`. -/
@[book "def:fmm-hypergraph"]
structure HypergraphBook (V : Type*) where
  /-- The edges. -/
  edges : Finset (Finset V)
  nonempty : ∀ e ∈ edges, e.Nonempty

variable {V : Type*}

/-- The hypergraph `H` is `k`-uniform: every edge has exactly `k` points. -/
def HypergraphBook.IsUniform (H : HypergraphBook V) (k : ℕ) : Prop :=
  ∀ e ∈ H.edges, #e = k

/-- **Property B.** A hypergraph `H = (V, E)` has property B if there is a coloring of `V` in two
colors, red and blue, such that no edge is monochromatic. Such a coloring is good for `H`.

In Lean: the two colors are `true` and `false`. -/
@[book "def:fmm-property-b"]
def HypergraphBook.HasPropertyB (H : HypergraphBook V) : Prop :=
  ∃ c : V → Bool, ∀ e ∈ H.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- **The number `m(k)`.** For `k ≥ 2`, let `m(k)` be the least number of edges of a `k`-uniform
hypergraph without property B.

In Lean: the points are `Fin N` for some `N`, which is no loss, as each finite hypergraph is a copy
of one on `Fin N`. -/
@[book "def:fmm-m-k"]
noncomputable def mBook (k : ℕ) : ℕ :=
  sInf {m | ∃ (N : ℕ) (H : HypergraphBook (Fin N)), H.IsUniform k ∧ ¬ H.HasPropertyB ∧
    #H.edges = m}

/-- The number of colorings for which one set `e` is monochromatic is at most
`2 · 2^{|V| - |e|}`. -/
theorem card_mono_le [Fintype V] [DecidableEq V] (e : Finset V) :
    #{c : V → Bool | ∀ x ∈ e, ∀ y ∈ e, c x = c y} ≤ 2 * 2 ^ (Fintype.card V - #e) := by
  classical
  have h := card_filter_xor_book (Function.Embedding.subtype (· ∈ e)) (fun _ => false)
    (fun g => ∀ x y, g x = g y)
  simp only [Bool.false_xor, Function.Embedding.subtype_apply, Fintype.card_coe] at h
  have h' : #{c : V → Bool | ∀ x ∈ e, ∀ y ∈ e, c x = c y} =
      #{f : V → Bool | ∀ x y : {x // x ∈ e}, f x = f y} := by
    congr 1
    ext c
    simp
  rw [h', h]
  refine Nat.mul_le_mul_right _ ?_
  have hsub : ({g | ∀ x y, g x = g y} : Finset ({x // x ∈ e} → Bool)) ⊆
      {fun _ => true, fun _ => false} := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff]
    by_cases ht : ∀ x, g x = true
    · exact Or.inl ht
    · simp only [not_forall] at ht
      obtain ⟨x, hx⟩ := ht
      exact Or.inr fun y => by rw [hg y x]; simpa using hx
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A `k`-uniform hypergraph with fewer than `2^{k - 1}` edges has property B, for `k ≥ 1`. -/
theorem hasPropertyB_of_card_lt [Finite V] {k : ℕ} (hk : 1 ≤ k)
    (H : HypergraphBook V) (hu : H.IsUniform k) (hE : #H.edges < 2 ^ (k - 1)) :
    H.HasPropertyB := by
  classical
  cases nonempty_fintype V
  rcases H.edges.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · exact ⟨fun _ => true, by simp [h0]⟩
  have hkV : k ≤ Fintype.card V := (hu e0 he0) ▸ Finset.card_le_univ e0
  let bad : Finset (V → Bool) :=
    H.edges.biUnion fun e => {c | ∀ x ∈ e, ∀ y ∈ e, c x = c y}
  have hbad : #bad < #(univ : Finset (V → Bool)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    calc #bad ≤ ∑ e ∈ H.edges, #{c : V → Bool | ∀ x ∈ e, ∀ y ∈ e, c x = c y} :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ H.edges, 2 * 2 ^ (Fintype.card V - k) :=
          Finset.sum_le_sum fun e he => (hu e he) ▸ card_mono_le e
      _ = #H.edges * (2 * 2 ^ (Fintype.card V - k)) := by rw [Finset.sum_const, smul_eq_mul]
      _ < 2 ^ (k - 1) * (2 * 2 ^ (Fintype.card V - k)) :=
          Nat.mul_lt_mul_of_pos_right hE (by positivity)
      _ = 2 ^ Fintype.card V := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨c, fun e he => ?_⟩
  by_contra h
  exact hc (Finset.mem_biUnion.2 ⟨e, he, by simpa using h⟩)

/-- The complete `k`-uniform hypergraph on `2k - 1` points has no property B: one color has at
least `k` points. -/
theorem exists_not_hasPropertyB {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N : ℕ) (H : HypergraphBook (Fin N)), H.IsUniform k ∧ ¬ H.HasPropertyB := by
  refine ⟨2 * k - 1, ⟨Finset.powersetCard k univ, fun e he => ?_⟩, fun e he => ?_, ?_⟩
  · rw [Finset.mem_powersetCard] at he
    exact Finset.card_pos.1 (by omega)
  · exact (Finset.mem_powersetCard.1 he).2
  · rintro ⟨c, hc⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k - 1))))
      (fun x => c x = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∃ b : Bool, k ≤ #{x : Fin (2 * k - 1) | c x = b} := by
      by_contra hn
      simp only [not_exists, not_le] at hn
      have h1 := hn true
      have h2 := hn false
      simp only [Bool.not_eq_true] at hsum
      omega
    obtain ⟨b, hb⟩ := this
    obtain ⟨e, hes, hec⟩ := Finset.exists_subset_card_eq hb
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e (Finset.mem_powersetCard.2 ⟨subset_univ _, hec⟩)
    have hx' := (Finset.mem_filter.1 (hes hx)).2
    have hy' := (Finset.mem_filter.1 (hes hy)).2
    exact hxy (hx'.trans hy'.symm)

/-- **Erdős.** Let `k ≥ 2`. Every `k`-uniform hypergraph with fewer than `2^{k - 1}` edges has
property B. Hence `m(k) ≥ 2^{k - 1}`.

In Lean: both parts hold for `k ≥ 1`. -/
@[book "thm:fmm-property-b-lower"]
theorem property_b_lower_book [Finite V] {k : ℕ} (hk : 1 ≤ k) :
    (∀ H : HypergraphBook V, H.IsUniform k → #H.edges < 2 ^ (k - 1) → H.HasPropertyB) ∧
      2 ^ (k - 1) ≤ mBook k := by
  refine ⟨fun H hu hE => hasPropertyB_of_card_lt hk H hu hE, ?_⟩
  obtain ⟨N, H, hu, hB⟩ := exists_not_hasPropertyB hk
  refine le_csInf ⟨_, by simp only [Set.mem_ofPred_eq]; exact ⟨N, H, hu, hB, rfl⟩⟩ ?_
  rintro m ⟨N', H', hu', hB', rfl⟩
  by_contra h
  exact hB' (hasPropertyB_of_card_lt hk H' hu' (not_le.1 h))

end Math3.D4
