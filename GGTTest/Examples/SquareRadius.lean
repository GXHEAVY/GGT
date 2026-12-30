/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Examples.SquareRadius
import GGT.Examples.SquareRadius

/-!
# A moving centre changes the problem

**Source.** Bandelt, Chepoi and Eppstein,
[after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10),
give the closure criterion. These examples check the target-centred convention.
-/

open SimpleGraph IntegerGrid IntegerSlopes WallpaperP4 SquareRadius

set_option linter.hashCommand false in
#guard SquareRadius.depth ![0, 0, 0, 1] == 1 && radius ![0, 0, 0, 1] == 2

set_option linter.hashCommand false in
#guard SquareRadius.depth ![0, 0, 1, -1] == 1 && radius ![0, 0, 1, -1] == 3

set_option linter.hashCommand false in
#guard radius ![0, 0, 0, 0] == 0 && radius ![0, 0, 3, 1] == 7

example : (IntegerGrid.graph (Fin 4)).IsMedianVertex
    (coords forms ![0, 3]) (coords forms ![0, -1]) (coords forms ![3, 0]) ![0, 0, 3, 1] ∧
    (IntegerGrid.graph (Fin 4)).dist ![0, 1, 3, 1] (coords forms ![0, 3]) = 6 ∧
    (IntegerGrid.graph (Fin 4)).dist ![0, 1, 3, 1] (coords forms ![0, -1]) = 6 ∧
    (IntegerGrid.graph (Fin 4)).dist ![0, 1, 3, 1] (coords forms ![3, 0]) = 6 := by
  simp [IsMedianVertex, (steps _).connected.mem_vertexInterval, (steps _).dist, taxi, forms,
    coords, Fin.sum_univ_succ]
