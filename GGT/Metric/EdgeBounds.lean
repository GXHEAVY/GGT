/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RipsChains
public import GGT.Metric.Graph

/-!
# What does a uniform edge bound control?

**Source.** Druţu and Kapovich,
[Exercise 9.40(2)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=321)
and [§2.3](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=47).
We use the graph on the source vertices with unit edge lengths.
The estimate goes from the graph metric to the control metric.
-/

public section

namespace SimpleGraph

variable {V X : Type*} [PseudoMetricSpace X] {D : SimpleGraph V}
  {f : V → X} {r : ℝ} {u v : V}

/-- A uniform edge bound gives a chain in the target even if some steps collapse. -/
theorem Reachable.proximityGraph (h : D.Reachable u v)
    (hf : ∀ a b, D.Adj a b → Dist.dist (f a) (f b) ≤ r) :
    (Metric.proximityGraph X r).Reachable (f u) (f v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .rfl
  | cons ha _ ih =>
    exact (Metric.proximityGraph.reachable_of_dist_le (hf _ _ ha)).trans ih

/-- Use the shortest walk to count how many edge bounds must be added. -/
theorem Reachable.dist_le_mul_vertexDist (h : D.Reachable u v)
    (hf : ∀ a b, D.Adj a b → Dist.dist (f a) (f b) ≤ r) :
    Dist.dist (f u) (f v) ≤ r * D.vertexDist u v := by
  have aux {a b} (w : D.Walk a b) : Dist.dist (f a) (f b) ≤ r * (w.length : ℝ) := by
    induction w with
    | nil => simp
    | cons ha w ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
      exact (_root_.dist_triangle _ _ _).trans (add_le_add (hf _ _ ha) ih)
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  simpa [hw, vertexDist] using aux w

/-- For a connected graph, testing edges suffices for the global estimate. -/
theorem Connected.edge_bound_iff (c : D.Connected) :
    (∀ a b, D.Adj a b → Dist.dist (f a) (f b) ≤ r) ↔
      ∀ a b, Dist.dist (f a) (f b) ≤ r * D.vertexDist a b := by
  constructor
  · exact fun hf a b ↦ (c a b).dist_le_mul_vertexDist hf
  · intro h a b ha
    simpa [vertexDist, dist_eq_one_iff_adj.mpr ha] using h a b

end SimpleGraph
