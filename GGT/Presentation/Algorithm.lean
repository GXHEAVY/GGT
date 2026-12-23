/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Dehn

/-!
# Dehn's algorithm on a finite list of shortening rules

**Source.** Löh,
[Proposition 6.4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178).
The test needs equality on the alphabet. It never evaluates equality in
the group. Existence of a suitable list is separate from running the test.
-/

@[expose] public section

namespace Group

variable {ι G : Type*} [Group G]

/-- A pair of signed words, read from left to right. -/
abbrev DehnRule (ι : Type*) := List (ι × Bool) × List (ι × Bool)

/-- Sound, strictly shortening replacements that cover every nonempty null word. -/
structure Generators.IsDehnTable (P : Generators G ι) (T : List (DehnRule ι)) : Prop where
  sound : ∀ p ∈ T, p.2.length < p.1.length ∧ P.wordProd p.1 = P.wordProd p.2
  complete : ∀ w, w ≠ [] → P.wordProd w = 1 →
    ∃ a b p, p ∈ T ∧ w = a ++ p.1 ++ b

theorem Generators.HasShortcuts.exists_dehnTable [Finite ι] {P : Generators G ι}
    {L : ℕ} (h : P.HasShortcuts L) : ∃ T, P.IsDehnTable T := by
  classical
  let T := (P.finite_shortRules L).toFinset.toList
  have he (p : DehnRule ι) : p ∈ T ↔ p ∈ P.shortRules L := by simp [T]
  refine ⟨T, fun p hp ↦ ((he p).mp hp).2, ?_⟩
  intro w hw hn
  obtain ⟨a, u, b, v, hsplit, hu, hv, heq⟩ := h w hw hn
  exact ⟨a, b, (u, v), (he _).mpr ⟨hu, hv, heq⟩, hsplit⟩

namespace DehnRule

variable [DecidableEq ι] (T : List (DehnRule ι))

/-- Search positions from left to right, breaking ties by table order. -/
def locate (w : List (ι × Bool)) : Option (ℕ × DehnRule ι) :=
  ((List.range (w.length + 1)) ×ˢ T).find? fun (i, u, _) ↦
    decide ((w.drop i).take u.length = u)

/-- Apply one matching rule or return none. -/
def step (w : List (ι × Bool)) : Option (List (ι × Bool)) :=
  (locate T w).map fun (i, u, v) ↦ w.take i ++ v ++ (w.drop i).drop u.length

/-- After at most one replacement per original letter, test for the empty word. -/
def run : ℕ → List (ι × Bool) → Bool
  | 0, w => w.isEmpty
  | k + 1, w => match step T w with
    | none => w.isEmpty
    | some v => run k v

def accepts (w : List (ι × Bool)) : Bool := run T w.length w

variable {T} {P : Generators G ι} {w v : List (ι × Bool)}

/-- A successful step preserves the word product and decreases length. -/
theorem step_some (ht : P.IsDehnTable T) (hs : step T w = some v) :
    v.length < w.length ∧ P.wordProd v = P.wordProd w := by
  unfold step at hs
  obtain ⟨⟨i, u, t⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hp : (u, t) ∈ T := (List.mem_product.mp (List.mem_of_find?_eq_some he)).2
  unfold locate at he
  have htest := List.find?_some he
  have hu : (w.drop i).take u.length = u := of_decide_eq_true htest
  have hw : w.take i ++ u ++ (w.drop i).drop u.length = w := by
    have hh := List.take_append_drop u.length (w.drop i)
    rw [hu] at hh
    rw [List.append_assoc, hh, List.take_append_drop]
  obtain ⟨hl, heq⟩ := ht.sound _ hp
  dsimp only at hl heq ⊢
  constructor
  · conv_rhs => rw [← hw]
    simp only [List.length_append]
    omega
  · conv_rhs => rw [← hw]
    simp only [Generators.wordProd_append, heq]

theorem step_none (ht : P.IsDehnTable T) (hs : step T w = none) (hw : P.wordProd w = 1) :
    w = [] := by
  by_contra hn
  obtain ⟨a, b, ⟨u, t⟩, hp, rfl⟩ := ht.complete w hn hw
  simp only [step, Option.map_eq_none_iff, locate, List.find?_eq_none] at hs
  exact hs (a.length, u, t) (List.mem_product.mpr
    ⟨List.mem_range.mpr (by simp only [List.length_append]; omega), hp⟩)
    (by simp [List.append_assoc])

theorem run_iff (ht : P.IsDehnTable T) {k : ℕ} (hk : w.length ≤ k) :
    run T k w = true ↔ P.wordProd w = 1 := by
  induction k generalizing w with
  | zero =>
    have hw : w = [] := by simpa using hk
    simp [hw, run]
  | succ k ih =>
    rw [run]
    cases he : step T w with
    | none =>
      simp only [List.isEmpty_iff]
      exact ⟨fun h ↦ by simp [h], step_none ht he⟩
    | some v =>
      obtain ⟨hl, hp⟩ := step_some ht he
      exact (ih (w := v) (by omega)).trans (by rw [hp])

theorem accepts_iff (ht : P.IsDehnTable T) (w : List (ι × Bool)) :
    accepts T w = true ↔ P.wordProd w = 1 :=
  run_iff ht le_rfl

end DehnRule

/-- A finite table for the given alphabet suffices to decide triviality.
The choice of a table here is existential. -/
theorem WordHyperbolic.exists_dehn_algorithm (h : WordHyperbolic G) [Finite ι] [DecidableEq ι]
    (P : Generators G ι) :
    ∃ T : List (DehnRule ι), P.IsDehnTable T ∧
      ∀ w, DehnRule.accepts T w = true ↔ P.wordProd w = 1 := by
  obtain ⟨L, hl⟩ := P.exists_shortcuts (P.wordHyperbolic_iff.mp h)
  obtain ⟨T, ht⟩ := hl.exists_dehnTable
  exact ⟨T, ht, DehnRule.accepts_iff ht⟩

end Group
