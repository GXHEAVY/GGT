/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallMedian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import GGT.Graph.BreadthFirst
import Mathlib.Data.Finset.SymmDiff

/-!
# A six-cycle with a missing majority

**Sources.** Cashen,
[Exercise 1.3.5, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179)
asks for a bipartite graph with a triple lacking a median. Compare Gregor,
[Lecture 5, Figure 5](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=5)
on partial cubes. We check our three-bit labelling against exact breadth-first layers.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace MedianCycle

/-- In cyclic order the codes are 000, 100, 110, 111, 011, 001. -/
def code (i : Fin 6) : Finset (Fin 3) :=
  match i.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {0, 1}
  | 3 => {0, 1, 2}
  | 4 => {1, 2}
  | _ => {2}

/-- Orient each of the three walls towards its one bits. -/
def walls (i : Fin 6) : Set (Fin 3) := ↑(code i)

theorem connected : (cycleGraph 6).Connected :=
  connected_cycleGraph_add_one (n := 5)

private def neighbours (i : Fin 6) : Finset (Fin 6) := {i - 1, i + 1}

private theorem mem_neighbours : ∀ i j, j ∈ neighbours i ↔ (cycleGraph 6).Adj i j := by
  decide +kernel

private theorem layers : ∀ i j, i ∈ bfsLayer neighbours j (code i ∆ code j).card := by
  decide +kernel

/-- Each of the 36 ordered pairs has distance equal to the number of changed bits. -/
theorem isWallMap : (cycleGraph 6).IsWallMap walls := by
  apply connected.isWallMap_iff.mpr
  intro i j
  have h := (mem_bfsLayer mem_neighbours).mp (layers i j)
  unfold walls SimpleGraph.dist
  rw [h, ENat.toNat_natCast, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

theorem majority_eq : wallMajority (walls 0) (walls 2) (walls 4) = {1} := by
  ext i
  fin_cases i <;> simp [wallMajority, walls, code]

theorem majority_missing :
    wallMajority (walls 0) (walls 2) (walls 4) ∉ Set.range walls := by
  rw [majority_eq]
  rintro ⟨i, hi⟩
  have h : code i = {1} := by
    apply Finset.coe_injective
    simpa only [walls, Finset.coe_singleton] using hi
  exact (by decide : ∀ j, code j ≠ {1}) i h

theorem no_median : ¬ ∃ m, (cycleGraph 6).IsMedianVertex 0 2 4 m := by
  rintro ⟨m, hm⟩
  exact majority_missing ⟨m, (isWallMap.isMedianVertex_iff connected).mp hm⟩

theorem not_medianGraph : ¬ (cycleGraph 6).IsMedianGraph := fun g ↦
  majority_missing ((isWallMap.isMedianGraph_iff connected).mp g 0 2 4)

end MedianCycle
