/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Amenability.TranslationLike
import GGT.Ends.Hamiltonian
import GGT.FreeGroup.Ends

/-!
# Translation-like integer actions need not be transitive

**Source.** Brandon Seward, [Theorem 3.3](https://arxiv.org/pdf/1104.1231#page=8).
On a nonabelian free group, bounded free integer actions exist but no
such action has just one orbit.
-/

open SimpleGraph Metric

example {α ι : Type*} [Finite α] [Nontrivial α] [Finite ι]
    (P : Group.Generators (FreeGroup α) ι) :
    let := P.normedGroup
    (∃ ρ : Multiplicative ℤ →* Equiv.Perm (FreeGroup α), TranslationLike ρ) ∧
    ¬ HasTransitiveIntAction (FreeGroup α) := by
  let := P.normedGroup
  have hd := P.not_amenable_iff_metric_doubling.mp (FreeGroup.not_hasInvariantProbability α)
  refine ⟨hd.exists_int_translationLike P.uniformlyLocallyFinite, fun h ↦ ?_⟩
  have hα : 2 ≤ Nat.card α := by
    let := Fintype.ofFinite α
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have := FreeGroup.uncountable_ends_of_generators hα P
  have ht := P.card_end_le_two_of_transitiveIntAction h
  rw [ENat.card_eq_top_of_infinite] at ht
  exact (by decide : ¬ (⊤ : ℕ∞) ≤ 2) ht
