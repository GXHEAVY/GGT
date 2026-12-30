/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DualRelabel
public import GGT.Examples.DualCube

/-!
# Moving the root across the six-cycle

**Source.** Nica, [§4, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7),
uses one change of wall for adjacency. We check the two missing corners
after changing from three bits to vertex sets based at the opposite root.
-/

public section

open Set SimpleGraph SimpleGraph.WallDual MedianCycle
open scoped symmDiff

namespace SixCycleChecks

abbrev cuts := (cycleGraph 6).edgeSides 3

theorem exact_cuts : (cycleGraph 6).IsWallMap cuts :=
  isWallMap.isWallMap_edgeSides connected 3

def move := changeIso isWallMap exact_cuts connected 0 3

example : (move (cube {1})).val = {{0, 4, 5}, {0, 1, 2}} := by
  change relabel walls ((cycleGraph 6).edgeSides 3) {1} = _
  rw [relabel_edgeSides isWallMap connected (consistent _)]
  have he : ({1} : Set (Fin 3)) ∆ walls 3 = {0, 2} := by
    ext i
    fin_cases i <;> simp [mem_symmDiff, walls, MedianCycle.code]
  rw [he, image_insert_eq, image_singleton]
  congr 1
  · ext x
    fin_cases x <;> simp [side, walls, MedianCycle.code]
  · congr 1
    ext x
    fin_cases x <;> simp [side, walls, MedianCycle.code]

example : (move (cube {0, 2})).val = {{0, 1, 5}} := by
  change relabel walls ((cycleGraph 6).edgeSides 3) {0, 2} = _
  rw [relabel_edgeSides isWallMap connected (consistent _)]
  have he : ({0, 2} : Set (Fin 3)) ∆ walls 3 = {1} := by
    ext i
    fin_cases i <;> simp [mem_symmDiff, walls, MedianCycle.code]
  rw [he, image_singleton]
  congr 1
  ext x
  fin_cases x <;> simp [side, walls, MedianCycle.code]

example : (graph cuts 3).Adj (move (cube {1})) (principal exact_cuts connected 3 0) := by
  rw [← changeIso_principal isWallMap exact_cuts connected 0 3 0]
  apply move.map_rel_iff.mpr
  exact ⟨1, by change ({1} : Set (Fin 3)) ∆ walls 0 = {1}
               ext i
               fin_cases i <;> simp [mem_symmDiff, walls, MedianCycle.code]⟩

example : (graph cuts 3).dist (move (cube {1})) (move (cube {0, 2})) = 3 := by
  rw [move.dist_eq, cube_dist]
  have he : ({1} : Set (Fin 3)) ∆ {0, 2} = univ := by
    ext i
    fin_cases i <;> simp [mem_symmDiff]
  rw [he]
  simp

end SixCycleChecks
