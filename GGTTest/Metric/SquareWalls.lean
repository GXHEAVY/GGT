/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.Metric.SquareWalls
import GGT.Examples.MedianGrid

/-!
# Square classes in the integer grid

**Source.** Cashen, [proof of Proposition 1.3.47](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=195).
Test arbitrary rows, ordering of endpoints and distinct cuts.
-/

-- The only named declarations are local test fixtures.
set_option linter.privateModule false

open SimpleGraph AxialGrid

private theorem step (j : ℤ) : graph.Adj (0, j) (1, j) := by
  rw [← dist_eq_one_iff_adj, AxialGrid.dist_eq]
  simp

example (j : ℤ) :
    Relation.EqvGen graph.OppositeInSquare s((0, 0), (1, 0)) s((1, j), (0, j)) := by
  apply (isMedianGraph.eqvGen_oppositeInSquare_iff
    (e := s((0, 0), (1, 0))) (f := s((1, j), (0, j))) (step 0) (step j).symm).mpr
  refine ⟨_, isMedianGraph.semicube_halfspace (step 0), ?_, ?_⟩ <;>
    simp [crossesCut_iff, semicube, AxialGrid.dist_eq]

private theorem avoids {e : Sym2 (ℤ × ℤ)}
    (h : ¬ CrossesCut (graph.semicube (0, 0) (1, 0)) e) :
    ¬ Relation.EqvGen graph.OppositeInSquare s((0, 0), (1, 0)) e := by
  intro he
  exact h (((isMedianGraph.semicube_halfspace (step 0)).crossesCut_iff_of_eqvGen
    isMedianGraph he).mp (by simp [crossesCut_iff, semicube, AxialGrid.dist_eq]))

example : ¬ Relation.EqvGen graph.OppositeInSquare s((0, 0), (1, 0)) s((0, 0), (0, 1)) := by
  apply avoids
  simp [crossesCut_iff, semicube, AxialGrid.dist_eq]

example : ¬ Relation.EqvGen graph.OppositeInSquare s((0, 0), (1, 0)) s((1, 0), (2, 0)) := by
  apply avoids
  norm_num [crossesCut_iff, semicube, AxialGrid.dist_eq]

example {V : Type*} (D : SimpleGraph V) (x : V) :
    Relation.EqvGen D.OppositeInSquare s(x, x) s(x, x) ∧ ¬ ∃ H, CrossesCut H s(x, x) :=
  ⟨.refl _, by simp [crossesCut_iff]⟩
