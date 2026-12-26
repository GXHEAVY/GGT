/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Tree.Walls
import GGT.Examples.LineAutomorphisms

/-!
# Counting edges from any root

**Source.** Cashen,
[Corollary 1.3.39, p. 191](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
compares wall distance and vertex distance. We test independence of the root.
-/

open SimpleGraph PeriodicLine
open scoped symmDiff

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) (o o' x y : V) :
    (D.edgeWalls o x ∆ D.edgeWalls o y).ncard =
      (D.edgeWalls o' x ∆ D.edgeWalls o' y).ncard := by
  rw [← t.dist_eq_ncard_edgeWalls, ← t.dist_eq_ncard_edgeWalls]

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) (o x y : V) :
    x ∈ D.vertexInterval o y ↔ D.edgeWalls o x ⊆ D.edgeWalls o y :=
  (t.isWallMap_edgeWalls o).mem_vertexInterval_of_empty_iff t.connected (D.edgeWalls_root o)

example (o : ℤ) : (line.edgeWalls o (-2) ∆ line.edgeWalls o 3).ncard = 5 := by
  rw [← isTree.dist_eq_ncard_edgeWalls]
  exact geodesic.dist (-2) 3

example (o : ℤ) : (line.edgeWalls o 3).Finite := isTree.finite_edgeWalls o 3
