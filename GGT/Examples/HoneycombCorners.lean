/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.HoneycombDual

/-!
# The missing corners of one honeycomb hexagon

**Source.** Nica, [Figure 3 and Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
gives the whole cubic grid as dual. We locate both missing majority
vertices of a single hexagon in that grid.
-/

@[expose] public section

open SimpleGraph

namespace Honeycomb

def rows := axisWalls ∘ coords

theorem majority_A :
    wallMajority (rows origin) (rows (false, -1, 0)) (rows (false, 0, -1)) =
      axisWalls ![0, 0, -1] := by
  ext ⟨i, k⟩
  fin_cases i <;> simp [wallMajority, rows, origin, axisWalls, coords] <;> omega

theorem majority_B :
    wallMajority (rows (true, -1, 0)) (rows (true, 0, -1)) (rows (true, -1, -1)) =
      axisWalls ![1, 1, 0] := by
  ext ⟨i, k⟩
  fin_cases i <;> simp [wallMajority, rows, axisWalls, coords] <;> omega

theorem missing_corners :
    axisWalls ![0, 0, -1] ∉ Set.range rows ∧ axisWalls ![1, 1, 0] ∉ Set.range rows := by
  have outside (x : Fin 3 → ℤ) (hx : x ∉ IntegerGrid.layers (Fin 3)) :
      axisWalls x ∉ Set.range rows := by
    rintro ⟨v, hv⟩
    have he : coords v = x :=
      (IntegerGrid.steps _).isWallMap.injective (IntegerGrid.steps _).connected hv
    exact hx (he ▸ coords_mem v)
  constructor <;> apply outside <;> simp [IntegerGrid.layers, Fin.sum_univ_three]

theorem not_median : ¬ net.graph.IsMedianGraph := by
  intro g
  have hm := (axisSteps.isWallMap.isMedianGraph_iff axisSteps.connected).mp g
    origin (false, -1, 0) (false, 0, -1)
  exact missing_corners.1 (majority_A ▸ (show wallMajority (rows origin)
    (rows (false, -1, 0)) (rows (false, 0, -1)) ∈ Set.range rows from hm))

end Honeycomb
