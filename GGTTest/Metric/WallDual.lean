/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.DualCube

/-!
# The two alternating triples in the dual cube

**Source.** [Bandelt, Chepoi and Eppstein, p. 6](https://arxiv.org/pdf/1005.1721#page=6).
-/

open SimpleGraph MedianCycle
open scoped symmDiff

example (i : Fin 3) : (cycleGraph 6).IsHalfspace {v | i ∈ walls v} :=
  isWallMap.isHalfspace connected i

example : (WallDual.graph walls 0).IsMedianGraph :=
  WallDual.isMedianGraph isWallMap connected 0

example (i j : Fin 6) :
    (WallDual.graph walls 0).dist (cube (walls i)) (cube (walls j)) = (cycleGraph 6).dist i j :=
  WallDual.dist_principal isWallMap connected 0 i j

example : (WallDual.graph walls 0).IsMedianVertex (cube (walls 0)) (cube (walls 2))
    (cube (walls 4)) (cube {1}) := by
  simpa only [majority_eq] using cube_median 0 2 4

example : (WallDual.graph walls 0).IsMedianVertex (cube (walls 1)) (cube (walls 3))
    (cube (walls 5)) (cube {0, 2}) := by
  simpa only [odd_majority] using cube_median 1 3 5

example : (WallDual.graph walls 0).Adj (cube {1}) (cube {0, 1}) := by
  apply (cube_adj _ _).mpr
  exact ⟨0, by ext i; fin_cases i <;> simp [Set.mem_symmDiff]⟩

example : (WallDual.graph walls 0).dist (cube {1}) (cube {0, 2}) = 3 := by
  rw [cube_dist]
  have he : ({1} : Set (Fin 3)) ∆ {0, 2} = Set.univ := by
    ext i
    fin_cases i <;> simp [Set.mem_symmDiff]
  rw [he]
  simp
