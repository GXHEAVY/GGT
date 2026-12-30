/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.HoneycombOrbits
import GGT.Crystallography.HoneycombOrbits

/-!
# A median at depth two

**Source.** Nica,
[Proposition 4.9 and Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10).
Check a point beyond the first missing hexagon corner.
-/

open Honeycomb SimpleGraph IntegerGrid

set_option linter.hashCommand false in
#guard depth ![0, 0, -2] == 2

set_option linter.hashCommand false in
#guard depth ![1, 1, 1] == 2

example : (IntegerGrid.graph (Fin 3)).IsMedianVertex
    (coords (false, -2, 0)) (coords (false, 0, -2)) (coords origin) ![0, 0, -2] := by
  have he : correct ![0, 0, -2] 0 = coords (false, -2, 0) := by
    funext i
    fin_cases i <;> decide +kernel
  have hf : correct ![0, 0, -2] 1 = coords (false, 0, -2) := by
    funext i
    fin_cases i <;> decide +kernel
  have hg : correct ![0, 0, -2] 2 = coords origin := by
    funext i
    fin_cases i <;> decide +kernel
  rw [← he, ← hf, ← hg]
  exact median_correct _ (by decide) (by decide) (by decide)

example (a : Grid) : ¬ (IntegerGrid.graph (Fin 3)).IsGate (Set.range coords) ![0, 0, -2] a := by
  rw [range_coords]
  apply no_gate
  rw [← depth_eq_zero]
  decide +kernel

example : net.graph.dist (false, -2, 0) (false, 0, -2) = 4 := by
  rw [Honeycomb.dist]
  decide +kernel

example (x y : Grid) : (∃ d, slide d x = y) ↔ height x = height y :=
  same_orbit x y
