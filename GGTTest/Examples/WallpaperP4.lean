/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Examples.WallpaperP4

/-!
# Word and orbit balls for p4

**Source.** The action and the choice of generators are defined in `GGT.Examples.WallpaperP4`.
These counts include the centre of each ball.
-/

open WallpaperP4

set_option linter.hashCommand false

-- The two rotations and the identity all fix the origin.
#guard (generators.schreierBallFinset (1 : G) 1).card == 7
#guard (generators.schreierBallFinset (1 : Plane) 1).card == 5
#guard (generators.schreierBallFinset (1 : Plane) 2).card == 13

-- A right step from a nonidentity centre becomes a left step after inversion.
#guard translation east * turn ∉ generators.schreierBallFinset (translation east) 1
#guard (translation east * turn)⁻¹ ∈ generators.schreierBallFinset (translation east)⁻¹ 1
