/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.GridGateEnd
import GGT.Ends.CubeEnd
import GGT.Ends.BoxProd

/-!
# Comparing a projected direction with its graph end

**Source.** Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29).
Test a principal image and two distinct boundary choices with the same end.
-/

open AxialGrid SimpleGraph SimpleGraph.WallDual

example : gateRow gridWalls (Set.range horizontal) north.val = gridWalls (0, 0) :=
  project_north

example : northEast ≠ eastChoice ∧ northEast.toEnd gridWalls_exact isMedianGraph =
    eastChoice.toEnd gridWalls_exact isMedianGraph := ⟨northEast_ne_east, same_end⟩

example : ¬ north.Adherent (Set.range horizontal) ∧
    ∀ K : Finset (ℤ × ℤ), ∃ x ∈ Set.range horizontal,
      x ∈ ((north.toEnd gridWalls_exact isMedianGraph).val (Opposite.op K)).supp := by
  have h : eastChoice.Adherent (Set.range horizontal) :=
    (Boundary.gateRow_fixed_iff gridWalls_exact isMedianGraph
      (Set.range_nonempty _) horizontal_convex).mp project_east
  have hc : Nat.card graph.end = 1 :=
    PeriodicLine.connected.card_ends_boxProd PeriodicLine.connected
  have := (Nat.card_eq_one_iff_unique.mp hc).1
  refine ⟨north_missed, ?_⟩
  rw [Subsingleton.elim (north.toEnd gridWalls_exact isMedianGraph)
    (eastChoice.toEnd gridWalls_exact isMedianGraph)]
  exact h.meets gridWalls_exact isMedianGraph

example (b : FiniteSupportCube.Choice ℕ) :
    ¬ b.Adherent (FiniteSupportCube.singletons ℕ) := by
  intro h
  obtain ⟨F, hf⟩ := FiniteSupportCube.misses_some_sector b
  obtain ⟨x, hx, ha⟩ := h F
  exact hf ⟨x, ha, .base hx⟩
