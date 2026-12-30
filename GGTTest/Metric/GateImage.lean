/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.GateOrder
import GGT.Examples.MedianGrid

/-!
# Testing the domain of a projection and the boundary of a grid halfspace

**Source.** Dress and Scharlau,
[proof of Theorem (c)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=126)
and Cashen, [Lemma 1.3.44](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=192).
-/

open SimpleGraph

section
open GateOrder Sum

example : graph.IsGate (graph.gateImage first second) (inr 2) (inl 0) ∧
    ¬ graph.IsGate (graph.gateImage first second) (inr 2) (inr 0) :=
  two_steps_fail.2.2

example (x : Vertex) : ∃ a, graph.IsGate (graph.gateImage first second) x a :=
  connected.gateImage_gated gated.1 gated.2 x

end

open AxialGrid

example : graph.IsIntervalConvex (graph.innerBoundary {p | p.1 ≤ 0}) := by
  apply IsHalfspace.innerBoundary_convex _ isMedianGraph
  constructor <;> intro a ha b hb z hz <;>
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
      isMedianGraph.connected.mem_vertexInterval, AxialGrid.dist_eq] at * <;> omega

example (j : ℤ) : (0, j) ∈ graph.innerBoundary {p | p.1 ≤ 0} := by
  refine ⟨by simp, (1, j), by simp, ?_⟩
  rw [← dist_eq_one_iff_adj, AxialGrid.dist_eq]
  simp

example (n j : ℤ) (hn : 0 < n) :
    graph.IsGate {p | p.1 ≤ 0} (n, j) (0, j) := by
  refine ⟨by simp, fun p hp ↦ ?_⟩
  change p.1 ≤ 0 at hp
  rw [isMedianGraph.connected.mem_vertexInterval, AxialGrid.dist_eq, AxialGrid.dist_eq,
    AxialGrid.dist_eq]
  omega

example {V : Type*} (D : SimpleGraph V) :
    D.innerBoundary ∅ = ∅ ∧ D.innerBoundary Set.univ = ∅ := by
  simp [innerBoundary]
