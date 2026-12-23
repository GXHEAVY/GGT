/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.AbelianDeadEnds
public import GGT.Examples.IntegerDeadEnds
meta import GGT.Examples.IntegerDeadEnds

/-!
# Dead ends for a nonstandard word metric on the line

**Sources.** Lehnert, [Theorem 1](https://arxiv.org/pdf/math/0703636#page=4),
and Šunić, [Theorem 2(ii)](https://arxiv.org/pdf/math/0612271#page=3).
-/

open Multiplicative Int Int.twoThreeSteps

set_option linter.hashCommand false

#guard ((List.range 8).map fun n ↦ cost n) == [0, 2, 1, 1, 2, 2, 2, 3]
#guard cost (-1) == 2
#guard cost (-7) == 3

example : {x | twoThreeSteps.IsDeadEnd x}.Finite := twoThreeSteps.finite_deadEnds

example : {x | twoThreeSteps.IsDeadEnd x} = {ofAdd (1 : ℤ), ofAdd (-1 : ℤ)} := by
  ext x
  obtain ⟨z, rfl⟩ := ofAdd.surjective x
  simp only [Set.mem_ofPred_eq, isDeadEnd_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    ofAdd.injective.eq_iff]
  omega

example : twoThreeSteps.HasEscapeDepth (ofAdd (-1 : ℤ)) 2 := escapeDepth_two rfl

example : ¬twoThreeSteps.HasUniformEscape 1 := by
  intro h
  have := h.depth_le (escapeDepth_two (z := 1) rfl)
  omega

example {ι : Type*} [Finite ι] (P : Group.Generators (Multiplicative ℤ) ι) :
    ∃ R, P.HasUniformEscape R := P.uniformEscape_of_commGroup
