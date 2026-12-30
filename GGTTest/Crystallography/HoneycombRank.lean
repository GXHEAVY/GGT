/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.Crystallography.HoneycombRank

/-!
# Checks for the rank comparison

**Source.** Löh,
[Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141).
Test the zero-rank case and the two directions for the honeycomb.
-/

open SimpleGraph IntegerGrid Honeycomb

-- The lowest-dimensional slab is an edge above a single point.
example :
    let := (steps (Fin 0)).connected.vertexMetric.toPseudoMetricSpace
    let := (diamond_steps (Fin 1)).connected.vertexMetric.toPseudoMetricSpace
    ∃ f : (Fin 0 → ℤ) → layers (Fin 1), Metric.QuasiIsometricEmbedding f :=
  (grid_embeds_diamond_iff 0 0).mpr le_rfl

example :
    let := (steps (Fin 1)).connected.vertexMetric.toPseudoMetricSpace
    let := (diamond_steps (Fin 1)).connected.vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : (Fin 1 → ℤ) → layers (Fin 1), Metric.QuasiIsometricEmbedding f :=
  no_embedding 0

example :
    let := (steps (Fin 2)).connected.vertexMetric.toPseudoMetricSpace
    let := (diamond_steps (Fin 3)).connected.vertexMetric.toPseudoMetricSpace
    ∃ f : (Fin 2 → ℤ) → layers (Fin 3), Metric.QuasiIsometricEmbedding f :=
  (grid_embeds_diamond_iff 2 2).mpr le_rfl

example (o : Site) :
    let := axisSteps.connected.vertexMetric.toPseudoMetricSpace
    let := (WallDual.connected axisSteps.isWallMap
      axisSteps.connected o).vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : Site → WallDual.Vertex (axisWalls ∘ coords) o, Metric.QuasiIsometry f :=
  no_quasiIsometry_to_dual axisSteps.isWallMap o

example (o : Site) :
    let := (WallDual.connected axisSteps.isWallMap
      axisSteps.connected o).vertexMetric.toPseudoMetricSpace
    let := axisSteps.connected.vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : WallDual.Vertex (axisWalls ∘ coords) o → Site, Metric.QuasiIsometricEmbedding f :=
  no_dual_embedding axisSteps.isWallMap o
