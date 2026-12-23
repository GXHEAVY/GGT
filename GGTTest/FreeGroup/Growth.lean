/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.FreeGroup.Growth

/-!
# Counting free group balls

**Source.** `FreeGroup.standard_wordGrowth` gives the count for every radius and rank.
Compare with enumeration by the verified Schreier ball algorithm.
-/

open FreeGroup

set_option linter.hashCommand false

#guard ((standardGenerators (Fin 0)).schreierBallFinset (1 : FreeGroup (Fin 0)) 3).card == 1
#guard ((standardGenerators (Fin 1)).schreierBallFinset (1 : FreeGroup (Fin 1)) 3).card == 7
#guard ((standardGenerators (Fin 2)).schreierBallFinset (1 : FreeGroup (Fin 2)) 1).card == 5
#guard ((standardGenerators (Fin 2)).schreierBallFinset (1 : FreeGroup (Fin 2)) 2).card == 17
#guard ((standardGenerators (Fin 2)).schreierBallFinset (1 : FreeGroup (Fin 2)) 3).card == 53
