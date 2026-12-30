/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.MedianGrid
public import GGT.Metric.GateProduct
public import GGT.Metric.ProductEmbedding

/-!
# Two lines in the axial grid

**Sources.** Cashen's [square after Corollary 1.3.22](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185)
explains the quantifier in the gate property. Compare the tree axis in
[de la Harpe and Préaux, p. 10](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10).
We compare a line with a turn and a horizontal translation in the Cartesian grid.
-/

@[expose] public section

namespace AxialGrid

open SimpleGraph

/-- Follow the negative horizontal ray into the origin and leave along the vertical ray. -/
def bend (i : ℤ) : ℤ × ℤ := (min i 0, max i 0)

theorem bend_dist (i j : ℤ) :
    graph.dist (bend i) (bend j) = PeriodicLine.line.dist i j := by
  have hd (u v : ℤ) : PeriodicLine.line.dist u v = (v - u).natAbs :=
    PeriodicLine.geodesic.dist u v
  apply (PeriodicLine.connected.dist_boxProd_map_iff PeriodicLine.connected
    PeriodicLine.connected bend).mpr _ i j
  constructor
  · intro a b hab
    rw [PeriodicLine.line_adj] at hab
    simp only [boxProd_adj, PeriodicLine.line_adj, bend]
    omega
  · intro a b z hab hlt
    rw [PeriodicLine.line_adj] at hab
    rw [hd, hd] at hlt
    simp only [PeriodicLine.connected.mem_vertexInterval, hd, bend]
    omega

theorem bend_not_convex : ¬ graph.IsIntervalConvex (Set.range bend) := by
  intro hc
  have h : (-1, 1) ∈ graph.vertexInterval (bend (-1)) (bend 1) := by
    rw [isMedianGraph.connected.mem_vertexInterval, dist_eq, dist_eq, dist_eq]
    decide
  obtain ⟨i, hi⟩ := hc _ (Set.mem_range_self _) _ (Set.mem_range_self _) h
  simp only [bend, Prod.mk.injEq] at hi
  omega

def horizontal (i : ℤ) : ℤ × ℤ := (i, 0)

theorem horizontal_gate (p : ℤ × ℤ) :
    graph.IsGate (Set.range horizontal) p (horizontal p.1) := by
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨i, rfl⟩
  simp only [isMedianGraph.connected.mem_vertexInterval, dist_eq, horizontal]
  omega

theorem horizontal_convex : graph.IsIntervalConvex (Set.range horizontal) :=
  isMedianGraph.connected.convex_of_gates fun p ↦ ⟨_, horizontal_gate p⟩

/-- Unit translation parallel to the horizontal axis. -/
def east : graph ≃g graph where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' := by
    intro p q
    change graph.Adj (p.1 + 1, p.2) (q.1 + 1, q.2) ↔ graph.Adj p q
    simp only [graph, boxProd_adj, PeriodicLine.line_adj]
    omega

theorem east_translates : TranslatesLine east horizontal 1 := by
  refine ⟨?_, by decide, fun i ↦ rfl⟩
  intro i n
  simp only [dist_eq, horizontal]
  omega

theorem east_dist (p : ℤ × ℤ) : graph.dist p (east p) = 1 := by
  change graph.dist p (p.1 + 1, p.2) = 1
  rw [dist_eq]
  simp

/-- The tree formula fails at every vertex outside this line. -/
theorem east_off_axis {p : ℤ × ℤ} (hp : p.2 ≠ 0) :
    graph.dist p (east p) < 1 + 2 * graph.dist p (horizontal p.1) := by
  rw [east_dist, dist_eq]
  simp only [horizontal]
  omega

end AxialGrid
