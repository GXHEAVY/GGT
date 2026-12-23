/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.FreeGroup.Expansion
import GGT.Examples.PeriodicLine

/-!
# Boundary checks

**Source.** Riley,
[*What is amenability?*](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=5).
The two vertices of the disconnected set in the line have a common neighbour.
-/

open SimpleGraph Set PeriodicLine

example {s : Set (FreeGroup (Fin 2))} (hs : s.Finite) :
    2 * s.ncard ≤ ((mulCayley (range FreeGroup.of)).externalBoundary s).ncard := by
  simpa using FreeGroup.mul_ncard_le_externalBoundary hs

example : line.externalBoundary {-1, 1} = {-2, 0, 2} := by
  ext y
  simp [mem_externalBoundary, line_adj]
  omega

example (r : ℕ) :
    (line.externalBoundary (Int.unitStep.schreierBall (0 : ℤ) r)).ncard = 2 := by
  rw [Int.unitStep_schreierBall, ncard_externalBoundary_Icc _ _ (by omega)]
