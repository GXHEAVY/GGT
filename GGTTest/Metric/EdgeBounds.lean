/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.EdgeBounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Three vertices and two metrics

**Source.** Druţu and Kapovich,
[Exercise 9.40(2)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=321).
Test the direction of the estimate with a three-vertex path and the unit discrete metric.
-/

public section

namespace EdgeBoundsTest

open SimpleGraph

abbrev path := pathGraph 3
abbrev full := completeGraph (Fin 3)

theorem pc : path.Connected := connected_pathGraph_add_one 2

theorem fc : full.Connected := connected_top

theorem unit_dist {x y : Fin 3} (h : x ≠ y) : full.vertexDist x y = 1 := by
  have ha : full.Adj x y := h
  simp [vertexDist, dist_eq_one_iff_adj.mpr ha]

theorem short (x : Fin 3) : path.dist x 1 ≤ 1 := by
  by_cases h : x = 1
  · simp [h]
  have ha : path.Adj x 1 := by
    rw [path, pathGraph_adj]
    omega
  exact (dist_eq_one_iff_adj.mpr ha).le

theorem diameter (x y : Fin 3) : path.dist x y ≤ 2 :=
  pc.dist_triangle.trans (Nat.add_le_add (short x) (dist_comm.trans_le (short y)))

theorem endpoints : path.vertexDist 0 2 = 2 := by
  have hn : path.dist 0 2 ≠ 0 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (pc.dist_eq_zero_iff.mp h)
  have ho : path.dist 0 2 ≠ 1 := by
    rw [Ne, dist_eq_one_iff_adj, path, pathGraph_adj]
    decide
  have ht := diameter 0 2
  have he : path.dist 0 2 = 2 := by omega
  simp [vertexDist, he]

theorem comparison : @Metric.QuasiIsometry _ _ fc.vertexMetric.toPseudoMetricSpace
    pc.preconnected.vertexMetric.toPseudoMetricSpace id := by
  refine ⟨⟨2, 0, by norm_num, le_rfl, fun x y ↦ ?_⟩, 0, le_rfl, fun y ↦ ⟨y, ?_⟩⟩
  · change path.vertexDist x y ≤ 2 * full.vertexDist x y + 0 ∧
      full.vertexDist x y ≤ 2 * path.vertexDist x y + 0
    by_cases he : x = y
    · simp [he]
    rw [unit_dist he]
    have hu : path.vertexDist x y ≤ 2 := by
      unfold vertexDist
      exact_mod_cast diameter x y
    have hl : 1 ≤ path.vertexDist x y := by
      unfold vertexDist
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt pc.dist_eq_zero_iff.mp he)
    constructor <;> linarith
  · exact (path.vertexDist_self y).le

theorem inclusion :
    let := fc.vertexMetric
    Metric.QuasiIsometry (Realisation.vertex pc.preconnected) := by
  let := fc.vertexMetric
  exact @Metric.QuasiIsometry.comp _ _ _ _ pc.preconnected.vertexMetric.toPseudoMetricSpace
    _ id _ (Realisation.vertex_quasiIsometry pc.preconnected) comparison

theorem edge_bound (x y : Fin 3) (h : path.Adj x y) : full.vertexDist x y ≤ 1 :=
  (unit_dist h.ne).le

example (x y : Fin 3) : full.vertexDist x y ≤ 1 * path.vertexDist x y := by
  let := fc.vertexMetric
  exact (pc.edge_bound_iff (f := id) (r := 1)).mp edge_bound x y

theorem reverse_fails : ¬ ∀ x y, path.vertexDist x y ≤ 1 * full.vertexDist x y := by
  intro h
  have hh := h 0 2
  rw [endpoints, unit_dist (by decide : (0 : Fin 3) ≠ 2)] at hh
  norm_num at hh

end EdgeBoundsTest
