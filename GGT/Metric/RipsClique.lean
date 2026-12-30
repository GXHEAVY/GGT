/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RipsChains
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Graph powers and Rips faces

**Source.** Druţu and Kapovich,
[§9.2.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=317)
define Rips faces by diameter. Here we characterise them by adjacency
in an integer graph power.
-/

public section

/-- Nonempty cliques of a graph power are exactly the Rips faces in the vertex metric. -/
theorem SimpleGraph.Connected.mem_ripsComplex_iff_clique {V : Type*} {D : SimpleGraph V}
    (c : D.Connected) (r : ℕ) (s : Finset V) :
    let := c.vertexMetric
    s ∈ Metric.ripsComplex V r ↔ s.Nonempty ∧ (D.stepGraph r).IsClique s := by
  let := c.vertexMetric
  rw [← c.proximityGraph_eq_stepGraph]
  refine (Metric.mem_ripsComplex (s := s) (r := r)).trans ?_
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hne ↦ ⟨hne, h x hx y hy⟩, ?_⟩
  intro h x hx y hy
  by_cases he : x = y
  · simp [he]
  · exact (h hx hy he).2
