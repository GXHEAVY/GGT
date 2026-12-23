/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Integers
public import GGT.BassSerre.HNNAmenable
public import GGT.Examples.BaumslagSolitar

/-!
# Amenability of Baumslag–Solitar groups

**Source.** *On the space of subgroups of Baumslag–Solitar groups I*,
[page 3](https://arxiv.org/pdf/2210.14990#page=3) states the criterion.
It follows from the HNN criterion and the indices of two cyclic subgroups.
-/

public section

open MulAction

namespace BaumslagSolitar

theorem amenable_iff (m n : ℤ) [NeZero m] [NeZero n] :
    HasInvariantProbability (BS m n) (BS m n) ↔ m.natAbs = 1 ∨ n.natAbs = 1 := by
  have h : HasInvariantProbability Z Z := Int.exists_translation_invariant_probability
  rw [BassSerre.HNN.amenable_iff (attach m n), and_iff_right h,
    ← Subgroup.index_eq_one, ← Subgroup.index_eq_one, index, index]

end BaumslagSolitar
