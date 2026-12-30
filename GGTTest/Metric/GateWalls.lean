/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.DualCube
import GGT.Examples.GateCycle
import GGT.Examples.LineOrientation
import GGT.Metric.Semicube
import GGT.Tree.Walls
meta import GGT.Examples.GateCycle

/-!
# Gate and duality checks

**Source.** [Nica, Corollary 4.10](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10)
motivates the positive test. The cycles and forward tails test the hypotheses.
-/

open SimpleGraph SimpleGraph.WallDual
open scoped symmDiff

variable {V : Type*} {D : SimpleGraph V}

example (g : D.IsMedianGraph) (o : V) : Nonempty (D ≃g graph (D.edgeSides o) o) :=
  ⟨principalIso (g.isWallMap_edgeSides o) g o⟩

example (t : D.IsTree) (o : V) :
    Function.Surjective (principal (t.isWallMap_edgeWalls o) t.connected o) :=
  principal_surjective _ t.isMedianGraph o

example : ¬ Function.Surjective
    (principal MedianCycle.isWallMap MedianCycle.connected 0) :=
  mt (surjective_iff _ _ _).mp MedianCycle.not_medianGraph

example : Consistent PeriodicLine.thresholds Set.univ ∧
    (Set.univ ∆ PeriodicLine.thresholds 0).Infinite :=
  ⟨PeriodicLine.forward_consistent, PeriodicLine.forward_infinite 0⟩

example : (cycleGraph 8).IsIntervalConvex GateCycle.arc ∧
    ¬ ∃ a, (cycleGraph 8).IsGate GateCycle.arc 5 a :=
  ⟨GateCycle.convex, GateCycle.no_gate⟩

set_option linter.hashCommand false

#guard ([0, 1, 2, 3] : List (Fin 8)).map (fun i ↦
    (GateCycle.code 5 ∆ GateCycle.code i).card) == [3, 4, 3, 2]
#guard GateCycle.code 5 ∆ GateCycle.code 3 == ({0, 3} : Finset (Fin 4))
