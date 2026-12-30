/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.MedianGrid
import GGT.Examples.MedianCycle
import GGT.Tree.Walls

/-!
# Checking medians on trees, the axial grid and a six-cycle

**Sources.** Cashen,
[§1.3, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179)
and Gregor, [Lecture 5, §4](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4).
We test repeated vertices, realisation of the majority and failure of existence.
-/

open SimpleGraph

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) (x y : V) :
    ∃! m, D.IsMedianVertex x x y m :=
  t.isMedianGraph.median x x y

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) (o x y z : V) :
    wallMajority (D.edgeWalls o x) (D.edgeWalls o y) (D.edgeWalls o z) ∈
      Set.range (D.edgeWalls o) :=
  ((t.isWallMap_edgeWalls o).isMedianGraph_iff t.connected).mp t.isMedianGraph x y z

example : AxialGrid.graph.IsMedianVertex (0, 0) (2, 0) (1, 3) (1, 0) := by
  simp only [IsMedianVertex, AxialGrid.isMedianGraph.connected.mem_vertexInterval,
    AxialGrid.dist_eq]
  decide

example (k m : ℕ) : ∃ (D : SimpleGraph (ℤ × ℤ)), D.IsMedianGraph ∧
    ∃ n > m, ∃ f : ℕ → ℤ × ℤ, D.IsLocalGeodesic k n f ∧ f n = f 0 :=
  ⟨AxialGrid.graph, AxialGrid.isMedianGraph, AxialGrid.exists_closed k m⟩

example (x y m : Fin 6) : (cycleGraph 6).IsMedianVertex x x y m ↔ m = x :=
  MedianCycle.connected.isMedianVertex_self_iff x y m

example : ¬ ∃ m, (cycleGraph 6).IsMedianVertex 0 2 4 m :=
  MedianCycle.no_median

example : ∃ W : Fin 6 → Set (Fin 3),
    (cycleGraph 6).IsWallMap W ∧ ¬ (cycleGraph 6).IsMedianGraph :=
  ⟨MedianCycle.walls, MedianCycle.isWallMap, MedianCycle.not_medianGraph⟩
