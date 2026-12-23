/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Examples.PeriodicLine

/-!
# Counting on the periodic line

**Source.** `PeriodicLine.orbit_iff` distinguishes the even and odd orbits.
The underlying unit-step graph reaches both parities.
-/

open PeriodicLine IntLattice

set_option linter.hashCommand false

#guard (cube 1).schreierBallFinset (0 : ℤ) 2 == {-4, -2, 0, 2, 4}
#guard (cube 1).schreierBallFinset (1 : ℤ) 2 == {-3, -1, 1, 3, 5}
#guard Int.unitStep.schreierBallFinset (0 : ℤ) 2 == {-2, -1, 0, 1, 2}
