/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch09Homogeneous

/-!
# F8 Chapter 9: the theorem of Fraïssé

This module ties the second part of Section 9.3 of the volume F8. Each Fraïssé class is the age of a
countable ultrahomogeneous structure, its Fraïssé limit, which is unique up to isomorphism.

The limit is the union of a chain `D 0 → D 1 → D 2 → ...` in the class. At the step `s` we have
listed the tasks of `D 0, ..., D s`. A task asks to extend an embedding of a member of the class
into `D n` to a larger member. The step solves the task number `s` by amalgamation, and it puts in
the member number `s + 1` of a list of all isomorphism types by joint embedding.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language CategoryTheory

universe u v w

variable {L : Language.{u, v}}

/-! ### Tasks -/

/-- A task for the structure `D`: two numbers `i` and `j`, an embedding of `B i` into `B j`, and an
embedding of `B i` into `D`. To solve it is to extend the second embedding along the first one. -/
def FraiTask (B : ℕ → Bundled.{w} L.Structure) (D : Bundled.{w} L.Structure) : Type w :=
  Σ p : ℕ × ℕ, (B p.1 ↪[L] B p.2) × (B p.1 ↪[L] D)

/-- An embedding of `D` into `E` carries the tasks for `D` to tasks for `E`. -/
def FraiTask.push {B : ℕ → Bundled.{w} L.Structure} {D E : Bundled.{w} L.Structure}
    (i : D ↪[L] E) (t : FraiTask B D) : FraiTask B E :=
  ⟨t.1, t.2.1, i.comp t.2.2⟩

/-- The tasks for a countable structure can be listed. -/
theorem frai_task_list {B : ℕ → Bundled.{w} L.Structure} (hB : ∀ n, Structure.FG L (B n))
    (D : Bundled.{w} L.Structure) [Countable D] (hBc : ∀ n, Countable (B n)) :
    ∃ r : ℕ → Option (FraiTask B D), Function.Surjective r := by
  have h1 : ∀ p : ℕ × ℕ, Countable ((B p.1 ↪[L] B p.2) × (B p.1 ↪[L] D)) := fun p =>
    have := hB p.1
    have := hBc p.2
    inferInstance
  have h2 : Countable (FraiTask B D) :=
    inferInstanceAs (Countable (Σ p : ℕ × ℕ, (B p.1 ↪[L] B p.2) × (B p.1 ↪[L] D)))
  exact exists_surjective_nat _

/-- The state of the construction: a member `D` of the class and rows of tasks for `D`. -/
structure FraiState (K : Set (Bundled.{w} L.Structure)) (B : ℕ → Bundled.{w} L.Structure) where
  /-- The structure that is built so far. -/
  D : Bundled.{w} L.Structure
  /-- It belongs to the class. -/
  mem : D ∈ K
  /-- The task number `k` of the row `n`. -/
  row : ℕ → ℕ → Option (FraiTask B D)

/-- One step of the construction. The member `B (s + 1)` embeds into the new structure, the task
with the number `s` is solved, the rows up to `s` are carried along, and the row `s + 1` lists all
tasks for the new structure. -/
def FraiStep {K : Set (Bundled.{w} L.Structure)} {B : ℕ → Bundled.{w} L.Structure} (s : ℕ)
    (S T : FraiState K B) (i : S.D ↪[L] T.D) : Prop :=
  Nonempty (B (s + 1) ↪[L] T.D) ∧
  (∀ t : FraiTask B S.D, S.row s.unpair.1 s.unpair.2 = some t →
    ∃ h : B t.1.2 ↪[L] T.D, h.comp t.2.1 = i.comp t.2.2) ∧
  (∀ n ≤ s, ∀ k, T.row n k = (S.row n k).map (FraiTask.push i)) ∧
  Function.Surjective (T.row (s + 1))

/-- Each state has a next state. -/
theorem frai_step [Countable (Σ l, L.Functions l)] {K : Set (Bundled.{w} L.Structure)}
    (hK : FraiIsClass K) {B : ℕ → Bundled.{w} L.Structure} (hB : ∀ n, B n ∈ K) (s : ℕ)
    (S : FraiState K B) : ∃ (T : FraiState K B) (i : S.D ↪[L] T.D), FraiStep s S T i := by
  have hc : ∀ A ∈ K, Countable A := fun A hA =>
    Structure.cg_iff_countable.1 (hK.pieces.fg A hA).cg
  obtain ⟨C, hC, a, ha⟩ : ∃ C ∈ K, ∃ a : S.D ↪[L] C, ∀ t : FraiTask B S.D,
      S.row s.unpair.1 s.unpair.2 = some t →
        ∃ h : B t.1.2 ↪[L] C, h.comp t.2.1 = a.comp t.2.2 := by
    cases hr : S.row s.unpair.1 s.unpair.2 with
    | none => exact ⟨S.D, S.mem, Embedding.refl L _, fun t ht => by cases ht⟩
    | some t =>
      obtain ⟨C, hC, a, h, hah⟩ :=
        hK.amalgamation _ (hB t.1.1) _ S.mem _ (hB t.1.2) t.2.2 t.2.1
      refine ⟨C, hC, a, fun t' ht' => ?_⟩
      cases ht'
      exact ⟨h, hah.symm⟩
  obtain ⟨D, hD, ⟨b⟩, ⟨g⟩⟩ := hK.jointEmbedding C hC (B (s + 1)) (hB _)
  have := hc D hD
  obtain ⟨r, hr⟩ := frai_task_list (fun n => hK.pieces.fg _ (hB n)) D fun n => hc _ (hB n)
  refine ⟨⟨D, hD, fun n k => if n = s + 1 then r k else
    (S.row n k).map (FraiTask.push (b.comp a))⟩, b.comp a, ⟨g⟩, fun t ht => ?_,
    fun n hn k => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := ha t ht
    refine ⟨b.comp h, ?_⟩
    rw [Embedding.comp_assoc, hh, Embedding.comp_assoc]
  · have h1 : n ≠ s + 1 := by omega
    simp [h1]
  · simpa using hr

/-! ### The limit -/

/-- The structure `M` is a Fraïssé limit of the class `K` if it is countable and ultrahomogeneous
and its age is `K`. -/
structure FraiIsLimit (K : Set (Bundled.{w} L.Structure)) (M : Type w) [L.Structure M] : Prop where
  /-- The universe is not empty. -/
  nonempty : Nonempty M
  /-- The structure is countable. -/
  countable : Countable M
  /-- The structure is ultrahomogeneous. -/
  ultrahomogeneous : L.IsUltrahomogeneous M
  /-- The age is the class. -/
  age : fraiAge L M = K

/-- A Fraïssé class has a limit. -/
theorem frai_exists_limit [Countable (Σ l, L.Functions l)] {K : Set (Bundled.{w} L.Structure)}
    (hK : FraiIsClass K) : ∃ M : Bundled.{w} L.Structure, FraiIsLimit K M := by
  obtain ⟨B, hB, hBK⟩ := frai_types_seq hK.pieces hK.countableTypes
  have hc : ∀ A ∈ K, Countable A := fun A hA =>
    Structure.cg_iff_countable.1 (hK.pieces.fg A hA).cg
  obtain ⟨G, i, hG0, hG1, hG⟩ : ∃ (G : ℕ → FraiState K B) (i : ∀ s, (G s).D ↪[L] (G (s + 1)).D),
      (G 0).D = B 0 ∧ Function.Surjective ((G 0).row 0) ∧
        ∀ s, FraiStep s (G s) (G (s + 1)) (i s) := by
    have := hc _ (hB 0)
    obtain ⟨r, hr⟩ := frai_task_list (fun n => hK.pieces.fg _ (hB n)) (B 0) fun n => hc _ (hB n)
    choose T i hT using frai_step hK hB
    exact ⟨fun n => Nat.rec ⟨B 0, hB 0, fun _ => r⟩ (fun s S => T s S) n, fun s => i s _, rfl, hr,
      fun s => hT s _⟩
  obtain ⟨M, j, hne, hcM, hj, hf⟩ := frai_chain (fun n => (G n).D) i
    (hK.pieces.nonempty _ (G 0).mem) fun n => hc _ (G n).mem
  have hj' : ∀ n, (j (n + 1)).comp (i n) = j n := fun n => Embedding.ext (hj n)
  -- the rows are full lists
  have hrow : ∀ n, Function.Surjective ((G n).row n) := by
    intro n
    cases n with
    | zero => exact hG1
    | succ n => exact (hG n).2.2.2
  -- a task that is listed at the step `n` is carried along
  have hcarry : ∀ (n k : ℕ) (t : FraiTask B (G n).D), (G n).row n k = some t → ∀ m,
      ∃ f : B t.1.1 ↪[L] (G (n + m)).D, (G (n + m)).row n k = some ⟨t.1, t.2.1, f⟩ ∧
        (j (n + m)).comp f = (j n).comp t.2.2 := by
    intro n k t ht m
    induction m with
    | zero => exact ⟨t.2.2, ht, rfl⟩
    | succ m ih =>
      obtain ⟨f, h1, h2⟩ := ih
      refine ⟨(i (n + m)).comp f, ?_, ?_⟩
      · have h3 := (hG (n + m)).2.2.1 n (Nat.le_add_right n m) k
        rw [h1] at h3
        exact h3
      · change (j (n + m + 1)).comp ((i (n + m)).comp f) = _
        rw [← Embedding.comp_assoc, hj', h2]
  -- each task is solved in the union
  have hsolve : ∀ (p : ℕ × ℕ) (e : B p.1 ↪[L] B p.2) (f : B p.1 ↪[L] M),
      ∃ g : B p.2 ↪[L] M, g.comp e = f := by
    intro p e f
    obtain ⟨n, f', hf'⟩ := hf (B p.1) (hK.pieces.fg _ (hB _)) f
    obtain ⟨k, hk⟩ := hrow n (some ⟨p, e, f'⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.left_le_pair n k)
    obtain ⟨f'', h1, h2⟩ := hcarry n k _ hk m
    have hs := (hG (n + m)).2.1
    have hu : (n + m).unpair = (n, k) := by rw [← hm, Nat.unpair_pair]
    rw [hu] at hs
    obtain ⟨h, hh⟩ := hs ⟨p, e, f''⟩ h1
    refine ⟨(j (n + m + 1)).comp h, ?_⟩
    rw [Embedding.comp_assoc]
    refine (congrArg (j (n + m + 1)).comp hh).trans ?_
    rw [← Embedding.comp_assoc, hj']
    exact h2.trans hf'
  have hage : fraiAge L M = K := by
    refine Set.Subset.antisymm ?_ fun A hA => ?_
    · rintro A ⟨hA, hfg, ⟨g⟩⟩
      obtain ⟨n, h, _⟩ := hf A hfg g
      exact frai_mem_of_embedding hK.pieces hK.hereditary hA hfg (G n).mem h
    · obtain ⟨n, ⟨e⟩⟩ := hBK A hA
      have h1 : Nonempty (B n ↪[L] (G n).D) := by
        cases n with
        | zero => rw [hG0]; exact ⟨Embedding.refl L _⟩
        | succ n => exact (hG n).1
      obtain ⟨g⟩ := h1
      exact ⟨hK.pieces.nonempty A hA, hK.pieces.fg A hA, ⟨(j n).comp (g.comp e.toEmbedding)⟩⟩
  refine ⟨M, hne, hcM, (frai_extension_homogeneous M).1.2 ?_, hage⟩
  rw [hage]
  intro A hA S hS f
  obtain ⟨a, ⟨ea⟩⟩ := hBK _ hS
  obtain ⟨b, ⟨eb⟩⟩ := hBK A hA
  obtain ⟨g, hg⟩ := hsolve (a, b)
    (eb.toEmbedding.comp (S.subtype.comp ea.symm.toEmbedding)) (f.comp ea.symm.toEmbedding)
  refine ⟨g.comp eb.toEmbedding, Embedding.ext fun x => ?_⟩
  have h1 := DFunLike.congr_fun hg (ea x)
  have h2 : ea.symm (ea x) = x := ea.symm_apply_apply x
  change g (eb (S.subtype (ea.symm (ea x)))) = f (ea.symm (ea x)) at h1
  rw [h2] at h1
  exact h1

/-- **Theorem (Fraïssé).** Let `K` be a Fraïssé class of finitely generated `L`-structures. Then
there is a countable ultrahomogeneous structure `M` with `Age(M) = K`, and it is unique up to
isomorphism. Conversely, the age of each countable ultrahomogeneous structure is a Fraïssé class.

In Lean: `FraiIsLimit K M` says that `M` is countable and ultrahomogeneous with `Age(M) = K`. It is
enough that `L` has countably many function symbols and constants. -/
@[book "thm:frai-fraisse"]
theorem frai_fraisse [Countable (Σ l, L.Functions l)] :
    (∀ K : Set (Bundled.{w} L.Structure), FraiIsClass K →
      (∃ M : Bundled.{w} L.Structure, FraiIsLimit K M) ∧
      ∀ (M N : Type w) [L.Structure M] [L.Structure N], FraiIsLimit K M → FraiIsLimit K N →
        Nonempty (M ≃[L] N)) ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [Countable M], L.IsUltrahomogeneous M →
      FraiIsClass (fraiAge L M) := by
  refine ⟨fun K hK => ⟨frai_exists_limit hK, fun M N _ _ hM hN => ?_⟩, fun M _ _ _ h => ?_⟩
  · have := hM.countable
    have := hN.countable
    have := hN.nonempty
    exact (frai_extension_homogeneous M).2.2 N hM.ultrahomogeneous hN.ultrahomogeneous
      (hM.age.trans hN.age.symm)
  · refine ⟨frai_age_pieces L M, frai_age_countableTypes L M, frai_age_hereditary L M,
      frai_age_jointEmbedding L M, ?_⟩
    rintro A ⟨_, hA, hA'⟩ B₁ ⟨h1, hB₁, hB₁'⟩ B₂ ⟨_, hB₂, hB₂'⟩ f₁ f₂
    obtain ⟨C, g₁, g₂, ⟨hC, hC'⟩, hg⟩ :=
      h.amalgamation_age A B₁ B₂ f₁ f₂ ⟨hA, hA'⟩ ⟨hB₁, hB₁'⟩ ⟨hB₂, hB₂'⟩
    exact ⟨C, ⟨h1.map g₁, hC, hC'⟩, g₁, g₂, hg⟩

end Math3.F8
