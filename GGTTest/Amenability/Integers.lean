/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Amenability.Integers

/-!
# Two generating families on the integer line

**Source.** See `Int.unitStep_schreierBall` and `Int.oneTwoSteps_schreierBall`.
-/

set_option linter.hashCommand false

-- Only +1 was supplied. Inverse steps must reach the negative integers as well.
#guard Int.unitStep.schreierBallFinset (0 : ℤ) 3 == Finset.Icc (-3) 3
#guard Int.unitStep.schreierBallFinset (5 : ℤ) 2 == Finset.Icc 3 7

-- In the same number of steps we can now go twice as far.
#guard Int.oneTwoSteps.schreierBallFinset (0 : ℤ) 3 == Finset.Icc (-6) 6
