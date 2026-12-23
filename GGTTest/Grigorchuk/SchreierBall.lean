/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Grigorchuk.SchreierBall

/-!
# Regression checks for balls in the Grigorchuk action

**Source.** The level-three counts come from `Grigorchuk.ncard_schreierBall_111`.
-/

open Grigorchuk

set_option linter.hashCommand false

-- Starting at 111, each step adds one vertex until the whole level has been reached.
#guard ((List.range 9).map fun r ↦
  (letterGenerators.schreierBallFinset ([1, 1, 1] : InfiniteBinaryTree) r).card) ==
  [1, 2, 3, 4, 5, 6, 7, 8, 8]

-- The same action on the root has a singleton orbit.
#guard letterGenerators.schreierBallFinset ([] : InfiniteBinaryTree) 7 == {[]}
