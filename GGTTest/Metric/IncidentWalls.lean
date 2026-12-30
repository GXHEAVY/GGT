/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.Metric.IncidentWalls
import GGT.Examples.MedianGrid

/-!
# Halfspaces at a grid vertex and at an isolated vertex

**Source.** Cashen, [Lemmas 1.3.45–46](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=193).
The last example tests our convention allowing the full side.
-/

-- Only the shared test fixture has a name.
set_option linter.privateModule false

open SimpleGraph Set

section
open AxialGrid

private theorem left_side : graph.IsHalfspace {p | p.1 ≤ 0} := by
  constructor <;> intro a ha b hb z hz <;>
    simp only [mem_compl_iff, mem_ofPred_eq, isMedianGraph.connected.mem_vertexInterval,
      AxialGrid.dist_eq] at * <;> omega

example (j : ℤ) : {p | p.1 ≤ 0} = graph.semicube (0, j) (1, j) := by
  apply left_side.eq_semicube isMedianGraph _ (by simp) (by simp)
  rw [← dist_eq_one_iff_adj, AxialGrid.dist_eq]
  simp

example (i j : ℤ) :
    Minimal (fun t ↦ graph.IsHalfspace t ∧ (i, j) ∈ t) {p | p.1 ≤ 0} ↔ i = 0 := by
  rw [left_side.minimal_iff_mem_innerBoundary isMedianGraph ⟨(1, j), by simp⟩]
  constructor
  · rintro ⟨hi, p, hp, e⟩
    rw [← dist_eq_one_iff_adj, AxialGrid.dist_eq] at e
    simp only [mem_ofPred_eq] at hi hp
    omega
  · rintro rfl
    refine ⟨by simp, (1, j), by simp, ?_⟩
    rw [← dist_eq_one_iff_adj, AxialGrid.dist_eq]
    simp

example (v : ℤ × ℤ) :
    BijOn (graph.semicube v) (graph.neighborSet v)
      {t | graph.IsHalfspace t ∧ v ∈ graph.innerBoundary t} :=
  isMedianGraph.bijOn_semicube v

end

example (D : SimpleGraph Unit) :
    D.IsMedianGraph ∧ Minimal (fun t ↦ D.IsHalfspace t ∧ () ∈ t) univ ∧
      () ∉ D.innerBoundary univ := by
  have c : D.Connected := Connected.of_subsingleton
  refine ⟨⟨c, ?_⟩, ⟨⟨?_, mem_univ _⟩, ?_⟩, by simp [innerBoundary]⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩
    exact ⟨(), by simp [IsMedianVertex, c.mem_vertexInterval], fun _ _ ↦ Subsingleton.elim _ _⟩
  · simp [IsHalfspace, IsIntervalConvex]
  · rintro t ⟨_, ht⟩ _ ⟨⟩ _
    exact ht
