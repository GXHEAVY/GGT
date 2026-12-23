/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Algorithm
public import GGT.FreeGroup.CayleyTree

/-!
# An explicit Dehn table on a free basis

**Sources.** Löh,
[Proposition 6.4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178)
and Mathlib's
[free reduction](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/FreeGroup/Reduce.lean).
We test the general algorithm using the two cancellations per basis element.
-/

@[expose] public section

namespace FreeGroup

variable {α : Type*}

/-- The two possible orders of a letter and its inverse. -/
def cancellationTable (s : List α) : List (Group.DehnRule α) :=
  (s ×ˢ [true, false]).map fun (x, b) ↦ ([(x, b), (x, !b)], [])

theorem isDehnTable_cancellationTable {s : List α} (hs : ∀ x, x ∈ s) :
    (standardGenerators α).IsDehnTable (cancellationTable s) := by
  classical
  constructor
  · intro p hp
    obtain ⟨⟨x, b⟩, _, rfl⟩ := List.mem_map.mp hp
    simp only [standard_wordProd]
    exact ⟨by simp, Quot.sound (Red.Step.cons_not (x := x) (b := b))⟩
  · intro w hw he
    rw [standard_wordProd] at he
    have hn : ¬IsReduced w := by
      intro hr
      apply hw
      rw [← hr.reduce_eq, ← toWord_mk, he, toWord_one]
    rw [isReduced_iff_not_step] at hn
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    cases hv with
    | @not a b x e =>
      refine ⟨a, b, ([(x, e), (x, !e)], []), ?_, by simp⟩
      exact List.mem_map.mpr ⟨(x, e), List.mem_product.mpr ⟨hs x, by cases e <;> simp⟩, rfl⟩

theorem cancellationTable_accepts_iff [DecidableEq α] {s : List α} (hs : ∀ x, x ∈ s)
    (w : List (α × Bool)) :
    Group.DehnRule.accepts (cancellationTable s) w = true ↔ mk w = 1 := by
  rw [Group.DehnRule.accepts_iff (isDehnTable_cancellationTable hs), standard_wordProd]

end FreeGroup
