/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SchreierMetric
public import GGT.Tree.Descent
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The Cayley tree of a free group

**Source.** Clara Löh, *Geometric Group Theory*,
[Thm. 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55).
We use Mathlib's reduced normal form. Each vertex has at most one neighbour
whose reduced word is no longer, which rules out cycles.
-/

@[expose] public section

open SimpleGraph

namespace FreeGroup

variable {α : Type*}

/-- The canonical generating family. -/
def standardGenerators (α : Type*) : Group.Generators (FreeGroup α) α where
  val := of
  closure_eq_top := closure_range_of α

theorem standard_wordProd (w : List (α × Bool)) :
    (standardGenerators α).wordProd w = mk w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [Group.Generators.wordProd_cons, ih]
    cases b <;> rfl

/-- Reduced length computes the abstract word length. -/
theorem standard_wordLength [DecidableEq α] (x : FreeGroup α) :
    (standardGenerators α).wordLength x = x.toWord.length := by
  apply le_antisymm
  · exact ((standardGenerators α).wordLength_le_iff x).mpr
      ⟨x.toWord, le_rfl, by rw [standard_wordProd, mk_toWord]⟩
  · obtain ⟨w, hw, rfl⟩ := (standardGenerators α).exists_isGeodesic x
    rw [hw.eq, standard_wordProd]
    exact norm_mk_le

theorem cayley_dist [DecidableEq α] (x y : FreeGroup α) :
    (mulCayley (Set.range (of (α := α)))).dist x y = (x⁻¹ * y).toWord.length :=
  ((standardGenerators α).mulCayley_dist x y).trans (standard_wordLength _)

/-- A step that does not increase length must delete the final letter. -/
theorem toWord_of_adj_of_length_le [DecidableEq α] {x y : FreeGroup α}
    (ha : (mulCayley (Set.range of)).Adj x y) (hl : y.toWord.length ≤ x.toWord.length) :
    y.toWord = x.toWord.dropLast := by
  obtain ⟨_, _, ⟨a, rfl⟩, ha⟩ := (mulCayley_adj' _ x y).mp ha
  obtain ⟨b, rfl⟩ : ∃ b : Bool, y = x * mk [(a, b)] := by
    rcases ha with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, show y = x * (of a)⁻¹ by rw [h, mul_inv_cancel_right]⟩
  rw [toWord_mul_mk_eq] at hl ⊢
  split <;> simp_all

/-- The Cayley graph of the free basis is a tree, including the empty basis. -/
theorem isTree_mulCayley (α : Type*) :
    (mulCayley (Set.range (of (α := α)))).IsTree := by
  classical
  refine ⟨(standardGenerators α).mulCayley_connected, ?_⟩
  apply SimpleGraph.isAcyclic_of_unique_descent _ (fun x ↦ x.toWord.length)
  exact fun _ _ _ h k hy hz ↦ toWord_injective
    ((toWord_of_adj_of_length_le h hy).trans (toWord_of_adj_of_length_le k hz).symm)

end FreeGroup
