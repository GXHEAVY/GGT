/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Growth.Lattice

/-!
# Cube counts

**Source.** `IntLattice.cube_wordGrowth` proves the formula for all ranks and radii.
These computations exercise the rank-zero case, radius zero and diagonal steps.
-/

open IntLattice

set_option linter.hashCommand false

#guard ((cube 0).schreierBallFinset (1 : Lattice 0) 3).card == 1
#guard ((cube 2).schreierBallFinset (1 : Lattice 2) 0).card == 1
#guard ((cube 2).schreierBallFinset (1 : Lattice 2) 2).card == 25
#guard ((cube 3).schreierBallFinset (1 : Lattice 3) 1).card == 27
