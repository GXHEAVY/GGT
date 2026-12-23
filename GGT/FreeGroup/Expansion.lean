/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.Growth
public import GGT.Tree.Expansion

/-!
# Expansion of the free Cayley tree

**Sources.** Löh, *Geometric Group Theory*,
[Example 5.1.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
and Riley,
[*What is amenability?*](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=5).
We apply the tree estimate using the size of the sphere of radius one.
-/

public section

open SimpleGraph Set

namespace FreeGroup

variable {α : Type*} [Finite α]

theorem ncard_mulCayley_neighborSet (x : FreeGroup α) :
    ((mulCayley (range of)).neighborSet x).ncard = 2 * Nat.card α := by
  change ((mulCayley (range (standardGenerators α).val)).neighborSet x).ncard = _
  rw [(standardGenerators α).mulCayley_neighborSet,
    ncard_image_of_injective _ (mul_right_injective x)]
  simpa using ncard_wordSphere_succ α 0

/-- Every finite set in the free Cayley tree has at least `2k - 2` times as many
outside neighbours, where `k` is the rank. -/
theorem mul_ncard_le_externalBoundary {s : Set (FreeGroup α)} (hs : s.Finite) :
    (2 * Nat.card α - 2) * s.ncard ≤ ((mulCayley (range of)).externalBoundary s).ncard := by
  by_cases h : 2 ≤ 2 * Nat.card α
  · apply (isTree_mulCayley α).mul_ncard_le_externalBoundary _ _ hs
    · intro x
      change ((mulCayley (range (standardGenerators α).val)).neighborSet x).Finite
      rw [(standardGenerators α).mulCayley_neighborSet]
      exact ((standardGenerators α).finite_wordSphere 1).image _
    · intro x
      rw [ncard_mulCayley_neighborSet, Nat.sub_add_cancel h]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

end FreeGroup
