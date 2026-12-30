/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Examples.HoneycombCorners
import GGT.Examples.HoneycombCorners

/-!
# Distances and missing corners in the honeycomb

**Sources.** Eppstein, [§2, Figure 1](https://arxiv.org/pdf/0807.2218#page=2),
and Nica, [Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12).
Check two distances and locate a pair of opposite corners in the dual.
-/

open SimpleGraph Honeycomb

set_option linter.hashCommand false in
#guard taxi (coords origin) (coords (true, -1, -1)) == 3
set_option linter.hashCommand false in
#guard taxi (coords origin) (coords (false, 1, 1)) == 4

example : net.graph.dist origin (true, -1, -1) = 3 := by
  rw [Honeycomb.dist]
  decide +kernel

example : net.graph.dist origin (false, 1, 1) = 4 := by
  rw [Honeycomb.dist]
  decide +kernel

example : ¬ net.graph.IsMedianGraph := not_median

example (o p : Site) :
    dualIso o (WallDual.principal axisSteps.isWallMap axisSteps.connected o p) = coords p :=
  dualIso_principal o p

example (o : Site) :
    (WallDual.graph (axisWalls ∘ coords) o).dist ((dualIso o).symm ![0, 0, -1])
      ((dualIso o).symm ![1, 1, 0]) = 3 := by
  rw [(dualIso o).symm.dist_eq, (IntegerGrid.steps _).dist]
  decide +kernel

example : Nonempty ((WallDual.graph (axisWalls ∘ Subtype.val)
    (⟨0, Or.inl (by simp)⟩ : IntegerGrid.layers (Fin 4))) ≃g IntegerGrid.graph (Fin 4)) :=
  ⟨IntegerGrid.dualIso (by decide) _⟩
