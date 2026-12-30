/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.GateOrder
import GGT.Examples.MedianGrid

/-!
# Two projections onto opposite edges of a grid square

**Source.** [Behrstock, Hagen and Sisto, proof of Lemma 2.6](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=15).
We start outside both edges and also test the five-vertex obstruction.
-/

open SimpleGraph AxialGrid

example :
    graph.IsGate (graph.gateImage {(0, 0), (1, 0)} {(0, 1), (1, 1)}) (2, 2) (1, 0) := by
  apply isMedianGraph.gateImage_two_steps (b := (1, 1))
  all_goals
    simp only [IsGate, Set.mem_insert_iff, Set.mem_singleton_iff,
      isMedianGraph.connected.mem_vertexInterval, AxialGrid.dist_eq]
    simp

example {ι : Type*} (W : GateOrder.Vertex → Set ι) : ¬ GateOrder.graph.IsWallMap W :=
  GateOrder.no_wallMap W

example : ¬ GateOrder.graph.IsMedianGraph := by
  intro g
  exact GateOrder.no_wallMap _ (g.isWallMap_edgeSides (.inl 0))

example {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {s t : Set V}
    (h : D.IsWallMap W) (c : D.Connected) (hs : ∀ x, ∃ a, D.IsGate s x a)
    (ht : ∀ x, ∃ b, D.IsGate t x b) (i : ι) :
    wallCuts W (D.gateImage s t) i ↔ wallCuts W (D.gateImage t s) i := by
  rw [h.cuts_gateImage_iff c (fun x _ ↦ hs x), h.cuts_gateImage_iff c (fun x _ ↦ ht x),
    and_comm]
