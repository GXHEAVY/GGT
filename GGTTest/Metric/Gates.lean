/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.GridProjection

/-!
# Gates and the two routes around a square

**Source.** [Cashen, remark after Corollary 1.3.22](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185).
-/

open SimpleGraph AxialGrid

example :
    graph.IsGate (Set.range horizontal) (0, 1) (0, 0) ∧
    graph.Adj (0, 1) (1, 1) ∧ graph.Adj (1, 1) (1, 0) ∧
    graph.dist (0, 1) (1, 0) = 2 ∧ (1, 1) ≠ ((0, 0) : ℤ × ℤ) := by
  refine ⟨horizontal_gate (0, 1), ?_⟩
  simp only [← dist_eq_one_iff_adj, AxialGrid.dist_eq]
  decide

example (p q : ℤ × ℤ) :
    graph.dist (horizontal p.1) (horizontal q.1) ≤ graph.dist p q :=
  (horizontal_gate p).dist_le (horizontal_gate q) isMedianGraph.connected

example (p : ℤ × ℤ) :
    ∃! q, q ∈ Set.range horizontal ∧
      ∀ r ∈ Set.range horizontal, graph.dist p q ≤ graph.dist p r :=
  isMedianGraph.existsUnique_nearest (Set.range_nonempty _) horizontal_convex p

example : TranslatesLine east horizontal 1 ∧
    graph.dist (0, 2) (east (0, 2)) < 1 + 2 * graph.dist (0, 2) (horizontal 0) :=
  ⟨east_translates, east_off_axis (p := (0, 2)) (by decide)⟩

example : (∀ i j, graph.dist (bend i) (bend j) = PeriodicLine.line.dist i j) ∧
    ¬ graph.IsIntervalConvex (Set.range bend) :=
  ⟨bend_dist, bend_not_convex⟩

example {s t : Set ℤ} {x y a b : ℤ} (h : PeriodicLine.line.IsGate s x a)
    (k : PeriodicLine.line.IsGate t y b) : graph.IsGate (s ×ˢ t) (x, y) (a, b) :=
  h.boxProd k PeriodicLine.connected PeriodicLine.connected

example (r : Set (ℤ × ℤ)) : graph.IsIntervalConvex r ↔
    ∃ s t, PeriodicLine.line.IsIntervalConvex s ∧
      PeriodicLine.line.IsIntervalConvex t ∧ r = s ×ˢ t :=
  PeriodicLine.connected.isIntervalConvex_boxProd_iff PeriodicLine.connected r
